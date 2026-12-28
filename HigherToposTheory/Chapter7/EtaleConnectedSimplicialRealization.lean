module

public import HigherToposTheory.Chapter7.ConnectedAffineHypercoverRefinement
public import HigherToposTheory.Chapter7.EtaleConnectedCoproductRealization
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Strict maps of connected affine étale hypercovers

For the original terminal augmentation, strict refinements are exactly the
maps of the realized simplicial étale schemes on the connected affine stages.
The comparison uses the original formal stages and the original stage maps.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open HypercoverIndex HypercoverFiniteRefinement SmallEtaleLimitSite

universe u

private def splitLevelsForget {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (T : C) :
    Index (ObjectClass.split J T) ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  (ObjectClass.split J T).property.ι ⋙ Over.forget _

private def splitLevelsForgetFullyFaithful {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (T : C) (hT : IsTerminal T) :
    (splitLevelsForget J T).FullyFaithful where
  preimage {a b} r := ObjectProperty.homMk (Over.homMk r (by
    ext V n x
    exact hT.hom_ext _ _))
  map_preimage _ := rfl
  preimage_map r := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    rfl

set_option backward.isDefEq.respectTransparency false in
private def splitLevelsFullyFaithfulTerminal {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (T : C) (hT : IsTerminal T) :
    (splitLevels J T).FullyFaithful :=
  let flip : (Cᵒᵖ ⥤ SSet.{u}) ≌ (SimplexCategoryᵒᵖ ⥤ Cᵒᵖ ⥤ Type u) := Functor.flipping
  ((splitLevelsForgetFullyFaithful J T hT).comp
    flip.fullyFaithfulFunctor).ofIso (Iso.refl _)

private def formalStagesFullyFaithfulTerminal {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (T : C) (hT : IsTerminal T) :
    (formalStages J T).FullyFaithful :=
  let ff := (formalYonedaFullyFaithful (C := C)).whiskeringRight SimplexCategoryᵒᵖ
  letI := ff.faithful
  Functor.FullyFaithful.ofCompFaithful
    ((splitLevelsFullyFaithfulTerminal J T hT).ofIso (formalStagesYonedaIso J T).symm)

variable (X : Scheme.{u})

private theorem connectedFormalStage_of_iso {A B : FormalCoproduct.{u} (Site X)}
    (e : A ≅ B) (hB : connectedFormalStage X B) : connectedFormalStage X A := by
  intro i
  obtain ⟨h, hh⟩ := (FormalCoproduct.hom_ext_iff' _ _).1 e.hom_inv_id i
  let r := e.inv.φ (e.hom.f i) ≫ eqToHom (congrArg A.obj h)
  have hr : e.hom.φ i ≫ r = 𝟙 (A.obj i) :=
    (Category.assoc _ _ _).symm.trans hh
  let F := inclusion X ⋙ underlying X
  have he : F.map (e.hom.φ i) ≫ F.map r = 𝟙 _ := by
    rw [← F.map_comp, hr, F.map_id]
  have hs : Function.Surjective (F.map r) := fun x ↦
    ⟨F.map (e.hom.φ i) x, congrArg (fun f : F.obj (A.obj i) ⟶ _ ↦ f x) he⟩
  let : ConnectedSpace (F.obj (B.obj (e.hom.f i))) := hB (e.hom.f i)
  exact hs.connectedSpace (F.map r).continuous

/-- The chosen formal stage of a connected affine hypercover has connected summands.
This holds even when the given connected chart presentation differs from the chosen one. -/
theorem connectedFormalStages (a : SplitEtaleIndex X) (ha : IsConnectedAffineHypercover X a)
    (n : SimplexCategoryᵒᵖ) :
    connectedFormalStage X (((formalStages (topology X) (⊤_ (Site X))).obj a).obj n) := by
  let eA := ((formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a).app n
  have hB : ∃ (B : FormalCoproduct.{u} (Site X)), connectedFormalStage X B ∧
      Nonempty (((splitLevels (topology X) (⊤_ (Site X))).obj a).obj n ≅ FormalCoproduct.yoneda.obj B) := by
    obtain ⟨⟨m⟩⟩ := n
    obtain ⟨I, U, ⟨e⟩⟩ := ha m
    exact ⟨⟨I, fun i ↦ (U i).obj⟩, fun i ↦ (U i).property.2, ⟨e⟩⟩
  obtain ⟨B, hB, ⟨eB⟩⟩ := hB
  exact connectedFormalStage_of_iso X (formalYonedaFullyFaithful.preimageIso (eA ≪≫ eB)) hB

/-- The ordinary category of the original split hypercovers with connected affine stage
presentations and all their strict refinements over the identity representative. -/
abbrev ConnectedAffineSplitEtaleIndex :=
  ObjectProperty.FullSubcategory (IsConnectedAffineHypercover X)

/-- Simplicial formal stages with connected summands in every degree. -/
@[expose]
def connectedFormalDiagrams :
    ObjectProperty (SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} (Site X)) :=
  fun A ↦ ∀ n, connectedFormalStage X (A.obj n)

private abbrev connectedFormalStageDiagram :
    ConnectedAffineSplitEtaleIndex X ⥤ (SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} (Site X)) :=
  ObjectProperty.ι (IsConnectedAffineHypercover X) ⋙
    formalStages (topology X) (⊤_ (Site X))

private abbrev connectedFormalStageDiagramLift :
    ConnectedAffineSplitEtaleIndex X ⥤ (connectedFormalDiagrams X).FullSubcategory :=
  (connectedFormalDiagrams X).lift (connectedFormalStageDiagram X)
    (fun a ↦ connectedFormalStages X a.obj a.property)

set_option backward.isDefEq.respectTransparency false in
private abbrev degreewiseLift :
    (connectedFormalDiagrams X).FullSubcategory ⥤
      (SimplexCategoryᵒᵖ ⥤ (connectedFormalStage X).FullSubcategory) where
  obj A := (connectedFormalStage X).lift A.obj A.property
  map f :=
    { app := fun n ↦ ObjectProperty.homMk (f.hom.app n)
      naturality := fun n m g ↦ ObjectProperty.hom_ext _ (f.hom.naturality g) }

set_option backward.isDefEq.respectTransparency false in
private def degreewiseLiftFullyFaithful : (degreewiseLift X).FullyFaithful where
  preimage f := ObjectProperty.homMk
    { app := fun n ↦ (f.app n).hom
      naturality := fun n m g ↦ congrArg InducedCategory.Hom.hom (f.naturality g) }
  map_preimage f := NatTrans.ext (by funext n; apply ObjectProperty.hom_ext; rfl)
  preimage_map f := ObjectProperty.hom_ext _ (NatTrans.ext (by funext n; rfl))

/-- Realize the original simplicial diagrams with connected formal stages. -/
abbrev realizeConnectedDiagrams :
    (connectedFormalDiagrams X).FullSubcategory ⥤ (SimplexCategoryᵒᵖ ⥤ X.Etale) :=
  (connectedFormalDiagrams X).ι ⋙ (Functor.whiskeringRight _ _ _).obj (realize X)

/-- A map of realized simplicial schemes between connected formal diagrams has a unique
formal lift, compatible with all simplicial operators. -/
def realizeConnectedDiagramsFullyFaithful : (realizeConnectedDiagrams X).FullyFaithful :=
  ((degreewiseLiftFullyFaithful X).comp
    ((realizeConnectedFullyFaithful X).whiskeringRight SimplexCategoryᵒᵖ)).ofIso (Iso.refl _)

/-- The exact original simplicial scheme realization restricted to connected affine stages. -/
abbrev connectedSplitSchemeDiagram :
    ConnectedAffineSplitEtaleIndex X ⥤ (SimplexCategoryᵒᵖ ⥤ X.Etale) :=
  ObjectProperty.ι (IsConnectedAffineHypercover X) ⋙ splitSchemeDiagram X

set_option backward.isDefEq.respectTransparency false in
/-- Strict refinements of the original connected affine stages correspond bijectively to
natural transformations of their realized simplicial schemes in the actual étale slice. -/
def connectedSplitSchemeDiagramFullyFaithful : (connectedSplitSchemeDiagram X).FullyFaithful := by
  let h := (ObjectProperty.fullyFaithfulι (IsConnectedAffineHypercover X)).comp
    (formalStagesFullyFaithfulTerminal (topology X) _ terminalIsTerminal)
  letI := h.full
  letI := h.faithful
  let hLift := Functor.FullyFaithful.ofFullyFaithful (connectedFormalStageDiagramLift X)
  exact (hLift.comp (realizeConnectedDiagramsFullyFaithful X)).ofIso (Iso.refl _)

end HigherToposTheory.EtaleSchemeComponents
