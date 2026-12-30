module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter3.SharpMappingRightFibration
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.CofinalPointedColimits
import LeanFormalizations.Quasicategories.CofinalComposition
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Cartesian sections of a categorical classifier

The restriction in [HTT Proposition 3.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=232)
is over the inclusion of an arbitrary simplicial set into its right cone. In
the printed variance the limit condition is a colimit condition in
`Cat∞ᵒᵖ`. We compare restriction on the actual marked section objects with
the pullback formulation and identify the parameterized tests needed for the
categorical limit comparison.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory
namespace MarkedSSet

noncomputable section

variable {A B S : SSet.{u}}

/-- A maximally marked diagram considered over its target. -/
abbrev sharpDiagram (b : B ⟶ S) : MarkedSSetOver S :=
  Over.mk (sharp.map b)

/-- The map in the marked slice induced by an inclusion of indexing shapes. -/
@[expose] def sharpDiagramRestriction (i : A ⟶ B) (b : B ⟶ S) :
    sharpDiagram (i ≫ b) ⟶ sharpDiagram b :=
  Over.homMk (sharp.map i) (sharp.map_comp i b).symm

/-- Product with a marked parameter, keeping the structure map of the diagram. -/
abbrev diagramParameter (X : MarkedSSetOver S) (P : MarkedSSet.{u}) : MarkedSSetOver S :=
  Over.mk (fst X.left P ≫ X.hom)

/-- The product of a slice map with a map of marked parameters. -/
def diagramParameterMap {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    {P Q : MarkedSSet.{u}} (k : P ⟶ Q) :
    diagramParameter X P ⟶ diagramParameter Y Q :=
  Over.homMk (i.left ⊗ₘ k) (by
    change (i.left ⊗ₘ k) ≫ fst _ _ ≫ Y.hom = fst _ _ ≫ X.hom
    rw [tensorHom_fst_assoc, Over.w])

private def markedMapSliceHomEquiv (X Y : MarkedSSetOver S) (P : MarkedSSet.{u}) :
    (P ⟶ markedMapOver X Y) ≃ (diagramParameter X P ⟶ Y) :=
  (markedMapOverEquiv X Y P).trans
    { toFun := fun f ↦ Over.homMk f.1 f.2
      invFun := fun f ↦ ⟨f.left, Over.w f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem markedMapSliceHomEquiv_parameter (X Y : MarkedSSetOver S)
    {P Q : MarkedSSet.{u}} (k : P ⟶ Q) (f : Q ⟶ markedMapOver X Y) :
    markedMapSliceHomEquiv X Y P (k ≫ f) =
      diagramParameterMap (𝟙 X) k ≫ markedMapSliceHomEquiv X Y Q f := by
  apply Over.OverMorphism.ext
  change (markedMapOverEquiv X Y P (k ≫ f)).1 =
    (𝟙 X.left ⊗ₘ k) ≫ (markedMapOverEquiv X Y Q f).1
  rw [markedMapOverEquiv_comp, id_tensorHom]

private theorem markedMapSliceHomEquiv_precomp {X Y : MarkedSSetOver S}
    (i : X ⟶ Y) (Z : MarkedSSetOver S) (P : MarkedSSet.{u}) (f : P ⟶ markedMapOver Y Z) :
    markedMapSliceHomEquiv X Z P (f ≫ markedMapOverPrecomp i Z) =
      diagramParameterMap i (𝟙 P) ≫ markedMapSliceHomEquiv Y Z P f := by
  apply Over.OverMorphism.ext
  change (markedMapOverEquiv X Z P (f ≫ markedMapOverPrecomp i Z)).1 =
    (i.left ⊗ₘ 𝟙 P) ≫ (markedMapOverEquiv Y Z P f).1
  rw [markedMapOverEquiv_comp_precomp, tensorHom_id]

private def isoOfNaturalHomEquiv {C : Type*} [Category* C] {X Y : C}
    (e : ∀ P : C, (P ⟶ X) ≃ (P ⟶ Y))
    (h : ∀ {P Q : C} (k : P ⟶ Q) (f : Q ⟶ X), e P (k ≫ f) = k ≫ e Q f) : X ≅ Y where
  hom := e X (𝟙 X)
  inv := (e Y).symm (𝟙 Y)
  hom_inv_id := (e X).injective (by rw [h, Equiv.apply_symm_apply, Category.comp_id])
  inv_hom_id := by
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using
      (h ((e Y).symm (𝟙 Y)) (𝟙 X)).symm

def diagramParameterMapBaseIso (b : B ⟶ S) (P : MarkedSSet.{u}) :
    (Over.map (sharp.map b)).obj (diagramParameter (sharpDiagram (𝟙 B)) P) ≅
      diagramParameter (sharpDiagram b) P :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (fst _ _ ≫ sharp.map b) = (fst _ _ ≫ sharp.map (𝟙 B)) ≫ sharp.map b
    rw [Category.id_comp, sharp.map_id, Category.comp_id])

private def markedSectionPullbackHomEquiv (b : B ⟶ S) (Z : MarkedSSetOver S)
    (P : MarkedSSet.{u}) :
    (P ⟶ markedMapOver (sharpDiagram b) Z) ≃
      (P ⟶ markedMapOver (sharpDiagram (𝟙 B)) ((Over.pullback (sharp.map b)).obj Z)) :=
  (markedMapSliceHomEquiv _ _ P).trans
    (((diagramParameterMapBaseIso b P).symm.homCongr (Iso.refl Z)).trans
      (((Over.mapPullbackAdj (sharp.map b)).homEquiv _ _).trans
        (markedMapSliceHomEquiv _ _ P).symm))

private theorem markedSectionPullbackHomEquiv_natural (b : B ⟶ S) (Z : MarkedSSetOver S)
    {P Q : MarkedSSet.{u}} (k : P ⟶ Q) (f : Q ⟶ markedMapOver (sharpDiagram b) Z) :
    markedSectionPullbackHomEquiv b Z P (k ≫ f) =
      k ≫ markedSectionPullbackHomEquiv b Z Q f := by
  apply (markedMapSliceHomEquiv _ _ P).injective
  rw [markedMapSliceHomEquiv_parameter]
  simp only [markedSectionPullbackHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id,
    markedMapSliceHomEquiv_parameter]
  rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc]
  rfl

/-- Maps into (Z) over (b) are sections of the actual marked pullback of
(Z) along (b), with the same parameter and marking. -/
def markedSectionPullbackIso (b : B ⟶ S) (Z : MarkedSSetOver S) :
    markedMapOver (sharpDiagram b) Z ≅
      markedMapOver (sharpDiagram (𝟙 B)) ((Over.pullback (sharp.map b)).obj Z) :=
  isoOfNaturalHomEquiv (markedSectionPullbackHomEquiv b Z)
    (markedSectionPullbackHomEquiv_natural b Z)

private theorem markedSectionPullbackIso_family (b : B ⟶ S) (Z : MarkedSSetOver S)
    {P : MarkedSSet.{u}} (f : P ⟶ markedMapOver (sharpDiagram b) Z) :
    (markedMapOverEquiv _ _ P (f ≫ (markedSectionPullbackIso b Z).hom)).1 ≫
        pullback.fst Z.hom (sharp.map b) =
      (markedMapOverEquiv _ _ P f).1 := by
  have hf : f ≫ (markedSectionPullbackIso b Z).hom = markedSectionPullbackHomEquiv b Z P f :=
    (markedSectionPullbackHomEquiv_natural b Z f (𝟙 _)).symm.trans
      (congrArg (markedSectionPullbackHomEquiv b Z P) (Category.comp_id f))
  rw [hf]
  change (markedMapSliceHomEquiv _ _ P (markedSectionPullbackHomEquiv b Z P f)).left ≫ _ =
    (markedMapSliceHomEquiv _ _ P f).left
  simp only [markedSectionPullbackHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  let adj := Over.mapPullbackAdj (sharp.map b)
  let g := (diagramParameterMapBaseIso b P).hom ≫
    markedMapSliceHomEquiv (sharpDiagram b) Z P f
  have h := adj.homEquiv_counit _ _ (adj.homEquiv _ _ g)
  rw [Equiv.symm_apply_apply] at h
  have w := congrArg (fun m ↦ Over.Hom.left m) h
  exact w.symm.trans (Category.id_comp _)

/-- The original restriction map, with its codomain identified as sections
of the actual marked pullback along the given map. -/
def markedSectionRestriction (i : A ⟶ B) (Z : MarkedSSetOver B) :
    markedMapOver (sharpDiagram (𝟙 B)) Z ⟶
      markedMapOver (sharpDiagram (𝟙 A)) ((Over.pullback (sharp.map i)).obj Z) :=
  markedMapOverPrecomp (Over.homMk (sharp.map i) (by
    change sharp.map i ≫ sharp.map (𝟙 B) = sharp.map i
    rw [sharp.map_id, Category.comp_id]) : sharpDiagram i ⟶ sharpDiagram (𝟙 B)) Z ≫
      (markedSectionPullbackIso i Z).hom

/-- Evaluating a restricted section and projecting out of the pullback is
precomposition of its original family by the indexing inclusion. -/
theorem markedSectionRestriction_family (i : A ⟶ B) (Z : MarkedSSetOver B)
    {P : MarkedSSet.{u}} (f : P ⟶ markedMapOver (sharpDiagram (𝟙 B)) Z) :
    (markedMapOverEquiv _ _ P (f ≫ markedSectionRestriction i Z)).1 ≫
        pullback.fst Z.hom (sharp.map i) =
      sharp.map i ▷ P ≫ (markedMapOverEquiv _ _ P f).1 := by
  rw [markedSectionRestriction, ← Category.assoc, markedSectionPullbackIso_family,
    markedMapOverEquiv_comp_precomp]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The categorical equivalence test agrees with the test on the restriction
whose target is the marked section object of the actual pullback. -/
theorem categoricalEquivalences_markedSectionRestriction_iff
    (i : A ⟶ B) (Z : MarkedSSetOver B) :
    categoricalEquivalences (markedSectionRestriction i Z).hom ↔
      categoricalEquivalences (flatMapOverPrecomp (sharpDiagramRestriction i (𝟙 B)) Z) := by
  let e : sharpDiagram (i ≫ 𝟙 B) ≅ sharpDiagram i :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ sharp.map i = sharp.map (i ≫ 𝟙 B)
      rw [Category.id_comp, Category.comp_id])
  let j : sharpDiagram i ⟶ sharpDiagram (𝟙 B) :=
    Over.homMk (sharp.map i) (by
      change sharp.map i ≫ sharp.map (𝟙 B) = sharp.map i
      rw [sharp.map_id, Category.comp_id])
  have hj : j = e.inv ≫ sharpDiagramRestriction i (𝟙 B) := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp _).symm
  have hp {X Y W : MarkedSSetOver B} (f : X ⟶ Y) (g : Y ⟶ W) :
      flatMapOverPrecomp (f ≫ g) Z = flatMapOverPrecomp g Z ≫ flatMapOverPrecomp f Z :=
    congrArg Hom.hom (markedMapOverPrecomp_comp f g Z)
  let : IsIso (flatMapOverPrecomp e.inv Z) :=
    ⟨⟨flatMapOverPrecomp e.hom Z,
      by rw [← hp, e.hom_inv_id]; exact congrArg Hom.hom (markedMapOverPrecomp_id _ Z),
      by rw [← hp, e.inv_hom_id]; exact congrArg Hom.hom (markedMapOverPrecomp_id _ Z)⟩⟩
  let pullbackIso := forget.mapIso (markedSectionPullbackIso i Z)
  let : IsIso pullbackIso.hom := ⟨⟨pullbackIso.inv, pullbackIso.hom_inv_id, pullbackIso.inv_hom_id⟩⟩
  change categoricalEquivalences (flatMapOverPrecomp j Z ≫ pullbackIso.hom) ↔ _
  refine (categoricalEquivalences.cancel_right_of_respectsIso (flatMapOverPrecomp j Z)
    pullbackIso.hom).trans ?_
  rw [hj, hp]
  exact categoricalEquivalences.cancel_right_of_respectsIso _ _

private def diagramParameterBaseMapIso (b : B ⟶ S) (X : MarkedSSetOver B) (T : MarkedSSet.{u}) :
    (Over.map (sharp.map b)).obj (diagramParameter X T) ≅
      diagramParameter ((Over.map (sharp.map b)).obj X) T :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (fst _ _ ≫ X.hom ≫ sharp.map b) = (fst _ _ ≫ X.hom) ≫ sharp.map b
    rw [Category.id_comp, Category.assoc])

private def markedMapPullbackHomEquiv (b : B ⟶ S) (X : MarkedSSetOver B)
    (Z : MarkedSSetOver S) (P : MarkedSSet.{u}) :
    (P ⟶ markedMapOver ((Over.map (sharp.map b)).obj X) Z) ≃
      (P ⟶ markedMapOver X ((Over.pullback (sharp.map b)).obj Z)) :=
  (markedMapSliceHomEquiv _ _ P).trans
    (((diagramParameterBaseMapIso b X P).symm.homCongr (Iso.refl Z)).trans
      (((Over.mapPullbackAdj (sharp.map b)).homEquiv _ _).trans
        (markedMapSliceHomEquiv _ _ P).symm))

private theorem markedMapPullbackHomEquiv_natural (b : B ⟶ S) (X : MarkedSSetOver B)
    (Z : MarkedSSetOver S) {P Q : MarkedSSet.{u}} (k : P ⟶ Q)
    (f : Q ⟶ markedMapOver ((Over.map (sharp.map b)).obj X) Z) :
    markedMapPullbackHomEquiv b X Z P (k ≫ f) = k ≫ markedMapPullbackHomEquiv b X Z Q f := by
  apply (markedMapSliceHomEquiv _ _ P).injective
  rw [markedMapSliceHomEquiv_parameter]
  simp only [markedMapPullbackHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, markedMapSliceHomEquiv_parameter]
  rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc]
  rfl

private theorem markedMapPullbackHomEquiv_precomp (b : B ⟶ S) {X Y : MarkedSSetOver B}
    (i : X ⟶ Y) (Z : MarkedSSetOver S) {P : MarkedSSet.{u}}
    (f : P ⟶ markedMapOver ((Over.map (sharp.map b)).obj Y) Z) :
    markedMapPullbackHomEquiv b X Z P (f ≫ markedMapOverPrecomp ((Over.map (sharp.map b)).map i) Z) =
      markedMapPullbackHomEquiv b Y Z P f ≫ markedMapOverPrecomp i ((Over.pullback (sharp.map b)).obj Z) := by
  apply (markedMapSliceHomEquiv _ _ P).injective
  rw [markedMapSliceHomEquiv_precomp]
  simp only [markedMapPullbackHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, markedMapSliceHomEquiv_precomp]
  rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc]
  rfl

/-- Restriction with the original target is identified with restriction
after pulling that target back to the indexing base. -/
def markedMapPullbackArrowIso (b : B ⟶ S) {X Y : MarkedSSetOver B} (i : X ⟶ Y)
    (Z : MarkedSSetOver S) :
    Arrow.mk (markedMapOverPrecomp ((Over.map (sharp.map b)).map i) Z) ≅
      Arrow.mk (markedMapOverPrecomp i ((Over.pullback (sharp.map b)).obj Z)) := by
  let e (W : MarkedSSetOver B) := isoOfNaturalHomEquiv (markedMapPullbackHomEquiv b W Z)
    (markedMapPullbackHomEquiv_natural b W Z)
  refine Arrow.isoMk (e Y) (e X) ?_
  symm
  change markedMapOverPrecomp ((Over.map (sharp.map b)).map i) Z ≫
      markedMapPullbackHomEquiv b X Z _ (𝟙 _) =
    markedMapPullbackHomEquiv b Y Z _ (𝟙 _) ≫
      markedMapOverPrecomp i ((Over.pullback (sharp.map b)).obj Z)
  rw [← markedMapPullbackHomEquiv_natural, Category.comp_id, ← markedMapPullbackHomEquiv_precomp,
    Category.id_comp]

private def diagramParameterAssoc (X : MarkedSSetOver S) (M P : MarkedSSet.{u}) :
    diagramParameter X (M ⊗ P) ≅ diagramParameter (diagramParameter X M) P :=
  Over.isoMk (α_ X.left M P).symm (by
    change (α_ X.left M P).inv ≫ fst _ _ ≫ fst _ _ ≫ X.hom = fst _ _ ≫ X.hom
    rw [associator_inv_fst_fst_assoc])

private def markedMapOverParameterHomEquiv (X Y : MarkedSSetOver S) (M P : MarkedSSet.{u}) :
    (P ⟶ markedMapOver (diagramParameter X M) Y) ≃ (P ⟶ (ihom M).obj (markedMapOver X Y)) :=
  (markedMapSliceHomEquiv _ _ P).trans
    (((diagramParameterAssoc X M P).symm.homCongr (Iso.refl Y)).trans
      ((markedMapSliceHomEquiv X Y (M ⊗ P)).symm.trans ((ihom.adjunction M).homEquiv _ _)))

private theorem markedMapOverParameterHomEquiv_natural (X Y : MarkedSSetOver S) (M : MarkedSSet.{u})
    {P Q : MarkedSSet.{u}} (k : P ⟶ Q) (f : Q ⟶ markedMapOver (diagramParameter X M) Y) :
    markedMapOverParameterHomEquiv X Y M P (k ≫ f) =
      k ≫ markedMapOverParameterHomEquiv X Y M Q f := by
  apply ((ihom.adjunction M).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm]
  apply (markedMapSliceHomEquiv X Y (M ⊗ P)).injective
  rw [markedMapSliceHomEquiv_parameter]
  simp only [markedMapOverParameterHomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id,
    markedMapSliceHomEquiv_parameter]
  change _ = diagramParameterMap (𝟙 X) (M ◁ k) ≫
    (markedMapSliceHomEquiv X Y (M ⊗ Q))
      ((markedMapSliceHomEquiv X Y (M ⊗ Q)).symm _)
  rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Currying in the marked slice identifies coefficient-parameterized
families with the marked internal hom into the original section object. -/
def markedMapOverParameterIso (X Y : MarkedSSetOver S) (M : MarkedSSet.{u}) :
    markedMapOver (diagramParameter X M) Y ≅ (ihom M).obj (markedMapOver X Y) :=
  isoOfNaturalHomEquiv (markedMapOverParameterHomEquiv X Y M)
    (markedMapOverParameterHomEquiv_natural X Y M)

private theorem markedMapOverParameterHomEquiv_precomp {X Y : MarkedSSetOver S}
    (i : X ⟶ Y) (Z : MarkedSSetOver S) (M P : MarkedSSet.{u})
    (f : P ⟶ markedMapOver (diagramParameter Y M) Z) :
    markedMapOverParameterHomEquiv X Z M P
        (f ≫ markedMapOverPrecomp (diagramParameterMap i (𝟙 M)) Z) =
      markedMapOverParameterHomEquiv Y Z M P f ≫ (ihom M).map (markedMapOverPrecomp i Z) := by
  apply ((ihom.adjunction M).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply (markedMapSliceHomEquiv X Z (M ⊗ P)).injective
  rw [markedMapSliceHomEquiv_precomp]
  simp only [markedMapOverParameterHomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id,
    markedMapSliceHomEquiv_precomp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- Currying carries literal precomposition on the parameterized diagram
to postcomposition in the coefficient internal hom. -/
theorem markedMapOverParameterIso_precomp {X Y : MarkedSSetOver S}
    (i : X ⟶ Y) (Z : MarkedSSetOver S) (M : MarkedSSet.{u}) :
    markedMapOverPrecomp (diagramParameterMap i (𝟙 M)) Z ≫ (markedMapOverParameterIso X Z M).hom =
      (markedMapOverParameterIso Y Z M).hom ≫ (ihom M).map (markedMapOverPrecomp i Z) := by
  change _ ≫ markedMapOverParameterHomEquiv X Z M _ (𝟙 _) =
    markedMapOverParameterHomEquiv Y Z M _ (𝟙 _) ≫ _
  rw [← markedMapOverParameterHomEquiv_natural, Category.comp_id,
    ← markedMapOverParameterHomEquiv_precomp, Category.id_comp]

/-- The map on sharp families with a fixed coefficient and varying sharp
simplicial parameter, induced by precomposition of the original diagram. -/
abbrev coefficientRestriction {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    (Z : MarkedSSetOver S) (C : SSet.{u}) :=
  sharpMapOverPrecomp (diagramParameterMap i (𝟙 (flat.obj C))) Z

private def markedCoreFlatExpIso (C : SSet.{u}) (W : MarkedSSet.{u}) :
    markedCoreFunctor.obj ((ihom (flat.obj C)).obj W) ≅
      (markedCore (flatExp C W) : SSet.{u}) :=
  markedCoreFunctor.mapIso (ihomFlatIso C W)

private theorem isIso_homMk_of_edge_eq {D : SSet.{u}} [D.Quasicategory]
    {a b a' b' : D _⦋0⦌} (d : D.Edge a b) (d' : D.Edge a' b')
    (h : d.edge = d'.edge) (hd : IsIso (HomotopyCategory.homMk d)) :
    IsIso (HomotopyCategory.homMk d') := by
  have ha : a = a' := by rw [← d.src_eq, h, d'.src_eq]
  have hb : b = b' := by rw [← d.tgt_eq, h, d'.tgt_eq]
  subst a'
  subst b'
  exact Edge.ext h ▸ hd

private theorem markedCore_flatExp_eq (C : SSet.{u}) (X : MarkedSSetOver S)
    {Z : MarkedSSetOver S} (hZ : markedAnodyne.rlp Z.hom) :
    markedCore (flatExp C (markedMapOver X Z)) =
      equivalenceCore ((ihom C).obj (flatMapOver X Z : SSet.{u})) := by
  apply markedCore_eq_equivalenceCore
  intro e
  rw [mem_flatExp_marked_iff]
  let : (flatMapOver X Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hZ
  let : ((ihom C).obj (flatMapOver X Z : SSet.{u})).Quasicategory := quasicategory_ihom _ _
  rw [← isIso_homMk_iff_nonempty_invStruct, PointwiseIsomorphisms.isIso_homMk_iff]
  -- Invertibility in a functor quasicategory is detected at vertices.
  apply forall_congr'
  intro c
  let v := evalAtVertex c (markedMapOver X Z).obj
  change yonedaEquiv.symm e ≫ v ∈ (markedMapOver X Z).marked ↔
    IsIso (HomotopyCategory.homMk ((Edge.mk' e).map v))
  have hv : yonedaEquiv.symm e ≫ v = yonedaEquiv.symm ((Edge.mk' e).map v).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, yonedaEquiv_symm_comp]
  rw [hv, mem_markedMapOver_marked_iff X hZ]
  let d := (Edge.mk' e).map v
  change Nonempty (Edge.mk' d.edge).InvStruct ↔ IsIso (HomotopyCategory.homMk d)
  exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' d.edge)).symm.trans
    ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' d.edge) d rfl h,
      fun h ↦ isIso_homMk_of_edge_eq d (Edge.mk' d.edge) rfl h⟩


/-- The coefficient test on the actual marked families is the equivalence
core of the map of functor quasicategories induced by section restriction. -/
theorem coefficientRestriction_iff {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) (C : SSet.{u}) :
    HasSimplicialHomotopyInverse (coefficientRestriction i Z C) ↔
      HasSimplicialHomotopyInverse
        (equivalenceCoreMap ((ihom C).map (flatMapOverPrecomp i Z))) := by
  let M := flat.obj C
  let F := markedCoreFunctor.{u}
  let g := markedMapOverPrecomp i Z
  let j := diagramParameterMap i (𝟙 M)
  let a (W : MarkedSSetOver S) :=
    F.mapIso (markedMapOverParameterIso W Z M) ≪≫
      markedCoreFlatExpIso C (markedMapOver W Z) ≪≫
      Subcomplex.eqToIso (markedCore_flatExp_eq C W hZ)
  have w₁ : F.map (markedMapOverPrecomp j Z) ≫ (F.mapIso (markedMapOverParameterIso X Z M)).hom =
      (F.mapIso (markedMapOverParameterIso Y Z M)).hom ≫ F.map ((ihom M).map g) := by
    change _ ≫ F.map _ = F.map _ ≫ _
    rw [← F.map_comp, ← F.map_comp, markedMapOverParameterIso_precomp]
  have w₂ : F.map ((ihom M).map g) ≫ (markedCoreFlatExpIso C (markedMapOver X Z)).hom =
      (markedCoreFlatExpIso C (markedMapOver Y Z)).hom ≫ F.map (flatExpMap C g) := by
    change _ ≫ F.map _ = F.map _ ≫ _
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Arrow.w (ihomFlatArrowIso C g).hom).symm
  have w₃ :
      F.map (flatExpMap C g) ≫ (Subcomplex.eqToIso (markedCore_flatExp_eq C X hZ)).hom =
      (Subcomplex.eqToIso (markedCore_flatExp_eq C Y hZ)).hom ≫
        equivalenceCoreMap ((ihom C).map (flatMapOverPrecomp i Z)) := by
    apply (cancel_mono (equivalenceCore _).ι).1
    simp only [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, equivalenceCoreMap_ι]
    exact markedCoreMap_ι _
  have w : coefficientRestriction i Z C ≫ (a X).hom =
      (a Y).hom ≫ equivalenceCoreMap ((ihom C).map (flatMapOverPrecomp i Z)) := by
    rw [coefficientRestriction, sharpMapOverPrecomp_eq_markedCoreMap]
    change F.map (markedMapOverPrecomp j Z) ≫ _ = _
    simp only [a, Iso.trans_hom]
    rw [← Category.assoc, w₁, Category.assoc, ← Category.assoc (F.map ((ihom M).map g)),
      w₂, Category.assoc, w₃]
    simp only [Category.assoc]
  let : (sharpMapOver (diagramParameter X M) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  let : (sharpMapOver (diagramParameter Y M) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  let : (flatMapOver X Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hZ
  let : (flatMapOver Y Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hZ
  let : (equivalenceCore ((ihom C).obj (flatMapOver X Z : SSet.{u})) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  let : (equivalenceCore ((ihom C).obj (flatMapOver Y Z : SSet.{u})) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ (a Y).hom (a X).hom w, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ (a Y).inv (a X).inv
  apply (cancel_mono (a X).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, w, Iso.inv_hom_id_assoc]




/-- The marked slice exponential by a constant coefficient. The pullback
forces the base diagram of every coefficient family to be constant. -/
abbrev coefficientCotensor (C : SSet.{u}) (Z : MarkedSSetOver S) : MarkedSSetOver S :=
  Over.mk (pullback.snd ((ihom (flat.obj C)).map Z.hom)
    (curry (snd (flat.obj C) (sharp.obj S))))

theorem rlp_coefficientCotensor (C : SSet.{u}) (Z : MarkedSSetOver S)
    (hZ : markedAnodyne.rlp Z.hom) : markedAnodyne.rlp (coefficientCotensor C Z).hom :=
  markedAnodyne.rlp.pullback_snd _ _ (rlp_markedAnodyne_ihom_map (flat.obj C) hZ)

/-- The core of the constant-coefficient cotensor, projected to the actual base. -/
abbrev coefficientProjection (C : SSet.{u}) (Z : MarkedSSetOver S) :
    (markedCore (coefficientCotensor C Z).left : SSet.{u}) ⟶ S :=
  (markedCore (coefficientCotensor C Z).left).ι ≫ (coefficientCotensor C Z).hom.hom

theorem rightFibrations_coefficientProjection (C : SSet.{u}) (Z : MarkedSSetOver S)
    (hZ : markedAnodyne.rlp Z.hom) : rightFibrations (coefficientProjection C Z) := by
  let G := markedCoreFunctor.{u}
  have h : rightFibrations (G.map (coefficientCotensor C Z).hom) :=
    rightFibrations_markedCoreMap (rlp_coefficientCotensor C Z hZ)
  have hw : markedCore (sharp.obj S) = ⊤ := by ext; simp [markedCore]
  have he : IsIso (markedCore (sharp.obj S)).ι := by
    rw [hw]
    exact inferInstanceAs (IsIso (Subcomplex.topIso S).hom)
  rw [coefficientProjection, ← markedCoreMap_ι]
  exact rightFibrations.comp_mem _ _ h (rightFibrations.of_isIso _)

private def coefficientCotensorHomEquiv (C : SSet.{u}) (X Z : MarkedSSetOver S) :
    (diagramParameter X (flat.obj C) ⟶ Z) ≃ (X ⟶ coefficientCotensor C Z) where
  toFun f := Over.homMk (pullback.lift (curry ((β_ (flat.obj C) X.left).hom ≫ f.left)) X.hom
    (by
      rw [← curry_natural_right, Category.assoc, Over.w f]
      change curry ((β_ (flat.obj C) X.left).hom ≫ fst X.left (flat.obj C) ≫ X.hom) =
        X.hom ≫ curry (snd (flat.obj C) (sharp.obj S))
      rw [braiding_hom_fst_assoc, ← curry_natural_left, whiskerLeft_snd]))
  invFun f := Over.homMk ((β_ (flat.obj C) X.left).inv ≫ uncurry (f.left ≫ pullback.fst _ _))
    (by
      change (_ ≫ _) ≫ Z.hom = fst _ _ ≫ X.hom
      rw [Category.assoc, ← uncurry_natural_right, Category.assoc,
        pullback.condition, ← Category.assoc]
      have hf : f.left ≫ pullback.snd ((ihom (flat.obj C)).map Z.hom)
          (curry (snd (flat.obj C) (sharp.obj S))) = X.hom := Over.w f
      rw [hf, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, braiding_inv_snd_assoc])
  left_inv f := by
    apply Over.OverMorphism.ext
    change (β_ (flat.obj C) X.left).inv ≫ uncurry (pullback.lift _ X.hom _ ≫
      pullback.fst ((ihom (flat.obj C)).map Z.hom) _) = f.left
    rw [pullback.lift_fst, uncurry_curry, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  right_inv f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ X.hom _ ≫
        pullback.fst ((ihom (flat.obj C)).map Z.hom) _ = _
      rw [pullback.lift_fst]
      change curry ((β_ (flat.obj C) X.left).hom ≫ (β_ (flat.obj C) X.left).inv ≫
        uncurry (f.left ≫ pullback.fst ((ihom (flat.obj C)).map Z.hom) _)) = _
      rw [Iso.hom_inv_id_assoc, curry_uncurry]
    · change pullback.lift _ X.hom _ ≫
        pullback.snd ((ihom (flat.obj C)).map Z.hom) _ = _
      rw [pullback.lift_snd]
      exact (Over.w f).symm

private theorem coefficientCotensorHomEquiv_natural (C : SSet.{u}) {X Y Z : MarkedSSetOver S}
    (i : X ⟶ Y) (f : diagramParameter Y (flat.obj C) ⟶ Z) :
    coefficientCotensorHomEquiv C X Z (diagramParameterMap i (𝟙 (flat.obj C)) ≫ f) =
      i ≫ coefficientCotensorHomEquiv C Y Z f := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift _ X.hom _ ≫ pullback.fst ((ihom (flat.obj C)).map Z.hom) _ =
      (i.left ≫ pullback.lift _ Y.hom _) ≫ pullback.fst ((ihom (flat.obj C)).map Z.hom) _
    rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← curry_natural_left]
    rfl
  · change pullback.lift _ X.hom _ ≫ pullback.snd ((ihom (flat.obj C)).map Z.hom) _ =
      (i.left ≫ pullback.lift _ Y.hom _) ≫ pullback.snd ((ihom (flat.obj C)).map Z.hom) _
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Over.w]


private def diagramParameterSwap (X : MarkedSSetOver S) (M P : MarkedSSet.{u}) :
    diagramParameter (diagramParameter X P) M ≅ diagramParameter (diagramParameter X M) P :=
  (diagramParameterAssoc X P M).symm ≪≫
    (Over.isoMk (whiskerLeftIso X.left (β_ P M))
      (by
        change (X.left ◁ (β_ P M).hom) ≫ fst _ _ ≫ X.hom = fst _ _ ≫ X.hom
        rw [whiskerLeft_fst_assoc]) : diagramParameter X (P ⊗ M) ≅ diagramParameter X (M ⊗ P)) ≪≫
    diagramParameterAssoc X M P

private def sharpFamilyIso (b : B ⟶ S) (T : SSet.{u}) :
    sharpDiagram (fst B T ≫ b) ≅ diagramParameter (sharpDiagram b) (sharp.obj T) :=
  Over.isoMk
    { hom := ⟨𝟙 _, fun _ ↦ ⟨trivial, trivial⟩⟩
      inv := ⟨𝟙 _, fun _ ↦ trivial⟩
      hom_inv_id := hom_ext (Category.id_comp _)
      inv_hom_id := hom_ext (Category.id_comp _) }
    (hom_ext (Category.id_comp _))

private def markedCoreSliceHomEquiv (b : B ⟶ S) (Y : MarkedSSetOver S) :
    (sharpDiagram b ⟶ Y) ≃
      {g : B ⟶ (markedCore Y.left : SSet.{u}) // g ≫ (markedCore Y.left).ι ≫ Y.hom.hom = b} :=
  ({ toFun := fun f ↦ ⟨f.left, congrArg Hom.hom (Over.w f)⟩
     invFun := fun f ↦ Over.homMk f.1 (hom_ext f.2)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
     (sharpDiagram b ⟶ Y) ≃ {f : sharp.obj B ⟶ Y.left // f.hom ≫ Y.hom.hom = b}).trans
    ((sharpHomEquivMarkedCore B Y.left).subtypeEquiv (fun f ↦ by
      have h : sharpHomEquivMarkedCore B Y.left f ≫ (markedCore Y.left).ι = f.hom :=
        Subcomplex.lift_ι _ (range_le_markedCore f)
      rw [← Category.assoc, h]))

private theorem markedCoreSliceHomEquiv_ι (b : B ⟶ S) (Y : MarkedSSetOver S)
    (f : sharpDiagram b ⟶ Y) :
    (markedCoreSliceHomEquiv b Y f).1 ≫ (markedCore Y.left).ι = f.left.hom :=
  Subcomplex.lift_ι _ (range_le_markedCore f.left)

private def coefficientSectionsHomEquiv (b : B ⟶ S) (C T : SSet.{u}) (Z : MarkedSSetOver S) :
    (T ⟶ (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u})) ≃
      (T ⟶ sectionSpace (coefficientProjection C Z) b) :=
  (sharpCoreAdjunction.homEquiv T _).symm.trans
    ((markedMapSliceHomEquiv _ _ _).trans
      (((diagramParameterSwap (sharpDiagram b) (flat.obj C) (sharp.obj T)).symm.homCongr (Iso.refl Z)).trans
        ((coefficientCotensorHomEquiv C _ Z).trans
          (((sharpFamilyIso b T).symm.homCongr (Iso.refl _)).trans
            ((markedCoreSliceHomEquiv (fst B T ≫ b) _).trans
              (sectionSpaceHomEquiv (coefficientProjection C Z) b T).symm)))))

private theorem coefficientSectionsHomEquiv_family (b : B ⟶ S) (C T : SSet.{u})
    (Z : MarkedSSetOver S)
    (f : T ⟶ (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u})) :
    (sectionSpaceHomEquiv (coefficientProjection C Z) b T
      (coefficientSectionsHomEquiv b C T Z f)).1 ≫ (markedCore (coefficientCotensor C Z).left).ι =
      ((coefficientCotensorHomEquiv C (diagramParameter (sharpDiagram b) (sharp.obj T)) Z
        ((diagramParameterSwap (sharpDiagram b) (flat.obj C) (sharp.obj T)).hom ≫
          markedMapSliceHomEquiv _ _ _ ((sharpCoreAdjunction.homEquiv T _).symm f))).left).hom := by
  let e := sectionSpaceHomEquiv (coefficientProjection C Z) b T
  change (e (e.symm _)).1 ≫ (markedCore (coefficientCotensor C Z).left).ι = _
  simp only [e, Equiv.apply_symm_apply, markedCoreSliceHomEquiv_ι,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, Over.comp_left, comp_hom]
  exact Category.id_comp _

private theorem coefficientSectionsHomEquiv_precomp {A' B' : SSet.{u}}
    {a : A' ⟶ S} {b : B' ⟶ S} (i : sharpDiagram a ⟶ sharpDiagram b)
    (C : SSet.{u}) (Z : MarkedSSetOver S) {P Q : SSet.{u}} (k : P ⟶ Q)
    (f : Q ⟶ (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u})) :
    (sectionSpaceHomEquiv (coefficientProjection C Z) a P
      (coefficientSectionsHomEquiv a C P Z
        (k ≫ f ≫ coefficientRestriction i Z C))).1 =
      (i.left.hom ⊗ₘ k) ≫ (sectionSpaceHomEquiv (coefficientProjection C Z) b Q
        (coefficientSectionsHomEquiv b C Q Z f)).1 := by
  apply (cancel_mono (markedCore (coefficientCotensor C Z).left).ι).1
  rw [Category.assoc, coefficientSectionsHomEquiv_family, coefficientSectionsHomEquiv_family]
  have hpre (g : Q ⟶ (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u})) :
      (sharpCoreAdjunction.homEquiv Q _).symm (g ≫ coefficientRestriction i Z C) =
        (sharpCoreAdjunction.homEquiv Q _).symm g ≫
          markedMapOverPrecomp (diagramParameterMap i (𝟙 (flat.obj C))) Z := by
    rw [coefficientRestriction, sharpMapOverPrecomp_eq_markedCoreMap]
    exact Adjunction.homEquiv_naturality_right_symm sharpCoreAdjunction _ _
  rw [Adjunction.homEquiv_naturality_left_symm, hpre,
    markedMapSliceHomEquiv_parameter, markedMapSliceHomEquiv_precomp]
  let M := flat.obj C
  let g := markedMapSliceHomEquiv (diagramParameter (sharpDiagram b) M) Z (sharp.obj Q)
    ((sharpCoreAdjunction.homEquiv Q _).symm f)
  have hs :
      (diagramParameterSwap (sharpDiagram a) M (sharp.obj P)).hom ≫
        diagramParameterMap (𝟙 (diagramParameter (sharpDiagram a) M)) (sharp.map k) ≫
          diagramParameterMap (diagramParameterMap i (𝟙 M)) (𝟙 (sharp.obj Q)) ≫ g =
      diagramParameterMap (diagramParameterMap i (sharp.map k)) (𝟙 M) ≫
        ((diagramParameterSwap (sharpDiagram b) M (sharp.obj Q)).hom ≫ g) := by
    apply Over.OverMorphism.ext
    apply hom_ext
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  change (coefficientCotensorHomEquiv C _ Z (_ ≫ _ ≫ _ ≫ g)).left.hom = _
  rw [hs, coefficientCotensorHomEquiv_natural]
  rfl

private theorem coefficientSectionsHomEquiv_parameter (b : B ⟶ S) (C : SSet.{u}) (Z : MarkedSSetOver S)
    {P Q : SSet.{u}} (k : P ⟶ Q)
    (f : Q ⟶ (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u})) :
    coefficientSectionsHomEquiv b C P Z (k ≫ f) =
      k ≫ coefficientSectionsHomEquiv b C Q Z f := by
  have h := coefficientSectionsHomEquiv_precomp (𝟙 (sharpDiagram b)) C Z k f
  have hId : diagramParameterMap (𝟙 (sharpDiagram b)) (𝟙 (flat.obj C)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ⊗ₘ 𝟙 _ = 𝟙 _
    simp
  have hr : coefficientRestriction (𝟙 (sharpDiagram b)) Z C = 𝟙 _ := by
    rw [coefficientRestriction, hId, sharpMapOverPrecomp_eq_markedCoreMap, markedMapOverPrecomp_id]
    exact markedCoreFunctor.map_id _
  rw [hr, Category.comp_id] at h
  apply (sectionSpaceHomEquiv (coefficientProjection C Z) b P).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  rw [Over.id_left, id_hom, id_tensorHom] at h
  exact h

/-- The sharp spaces of coefficient families are the section spaces of the
right fibration obtained by taking cores of the coefficient cotensor. -/
def coefficientSectionsIso (b : B ⟶ S) (C : SSet.{u}) (Z : MarkedSSetOver S) :
    (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u}) ≅
      sectionSpace (coefficientProjection C Z) b :=
  isoOfNaturalHomEquiv (fun T ↦ coefficientSectionsHomEquiv b C T Z)
    (coefficientSectionsHomEquiv_parameter b C Z)

/-- The comparison with the coefficient right fibration intertwines both
literal precomposition maps. -/
theorem coefficientSectionsIso_restriction (i : A ⟶ B) (b : B ⟶ S)
    (C : SSet.{u}) (Z : MarkedSSetOver S) :
    coefficientRestriction (sharpDiagramRestriction i b) Z C ≫ (coefficientSectionsIso (i ≫ b) C Z).hom =
      (coefficientSectionsIso b C Z).hom ≫ sectionSpaceRestriction i (coefficientProjection C Z) b := by
  change _ ≫ coefficientSectionsHomEquiv (i ≫ b) C _ Z (𝟙 _) =
    coefficientSectionsHomEquiv b C _ Z (𝟙 _) ≫ _
  rw [← coefficientSectionsHomEquiv_parameter, Category.comp_id]
  apply (sectionSpaceHomEquiv (coefficientProjection C Z) (i ≫ b) _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_restriction]
  have h := coefficientSectionsHomEquiv_precomp (sharpDiagramRestriction i b) C Z (𝟙 _) (𝟙 _)
  rw [Category.id_comp, tensorHom_id] at h
  exact h

/-- The sharp coefficient restriction is a homotopy equivalence exactly when
restriction on sections of the coefficient right fibration is one. -/
theorem coefficientRestriction_iff_sectionSpace (i : A ⟶ B) (b : B ⟶ S)
    (C : SSet.{u}) (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    HasSimplicialHomotopyInverse (coefficientRestriction (sharpDiagramRestriction i b) Z C) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (coefficientProjection C Z) b) := by
  have h := rightFibrations_coefficientProjection C Z hZ
  let : (sectionSpace (coefficientProjection C Z) b).KanComplex := kanComplex_sectionSpace_right h _
  let : (sectionSpace (coefficientProjection C Z) (i ≫ b)).KanComplex := kanComplex_sectionSpace_right h _
  let : (sharpMapOver (diagramParameter (sharpDiagram b) (flat.obj C)) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  let : (sharpMapOver (diagramParameter (sharpDiagram (i ≫ b)) (flat.obj C)) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  let e := coefficientSectionsIso b C Z
  let e' := coefficientSectionsIso (i ≫ b) C Z
  have w := coefficientSectionsIso_restriction i b C Z
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ e.hom e'.hom w, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ e.inv e'.inv
  apply (cancel_mono e'.hom).1
  have w' : coefficientRestriction (sharpDiagramRestriction i b) Z C ≫ e'.hom =
      e.hom ≫ sectionSpaceRestriction i (coefficientProjection C Z) b := w
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, w', Iso.inv_hom_id_assoc]

/-- Cofinal changes of shape act by categorical equivalences on flat
Cartesian section objects. The proof tests all coefficient right fibrations. -/
theorem categoricalEquivalences_sharpDiagramRestriction_of_isCofinal
    (i : A ⟶ B) (b : B ⟶ S) (hi : IsCofinal i)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    categoricalEquivalences (flatMapOverPrecomp (sharpDiagramRestriction i b) Z) := by
  let : (flatMapOver (sharpDiagram b) Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver _ hZ
  let : (flatMapOver (sharpDiagram (i ≫ b)) Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver _ hZ
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
  apply ((categoricalEquivalence_functorSpaces_tfae _).out 3 1).1
  intro C
  apply (coefficientRestriction_iff _ _ hZ C).1
  apply (coefficientRestriction_iff_sectionSpace i b C Z hZ).2
  exact ((isCofinal_iff_isRightCofinal _).1 hi).hasSimplicialHomotopyInverse_restriction
    (rightFibrations_coefficientProjection C Z hZ) b

private theorem categoricalEquivalences_sharpDiagramChange_of_isCofinal
    (i : A ⟶ B) {a : A ⟶ S} (b : B ⟶ S) (w : i ≫ b = a) (hi : IsCofinal i)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    categoricalEquivalences (flatMapOverPrecomp
      (Over.homMk (sharp.map i) (hom_ext w) : sharpDiagram a ⟶ sharpDiagram b) Z) := by
  subst a
  exact categoricalEquivalences_sharpDiagramRestriction_of_isCofinal i b hi Z hZ

set_option backward.isDefEq.respectTransparency false in
/-- Restriction for the actual right cone can be checked after a cofinal
change of its base, retaining the original target marked fibration. -/
theorem categoricalEquivalences_rightConeRestriction_iff_cofinal
    {L K : SSet.{u}} (t : L ⟶ K) (ht : IsCofinal t)
    (b : simplicialRightCone K ⟶ S) (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    categoricalEquivalences (flatMapOverPrecomp
      (sharpDiagramRestriction (simplicialRightConeDiagram.app K) b) Z) ↔
    categoricalEquivalences (flatMapOverPrecomp
      (sharpDiagramRestriction (simplicialRightConeDiagram.app L) (simplicialRightConeFunctor.map t ≫ b)) Z) := by
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app L
  let r := simplicialRightConeFunctor.map t
  have hNat : t ≫ j = j' ≫ r := simplicialRightConeDiagram.naturality t
  have w : t ≫ (j ≫ b) = j' ≫ (r ≫ b) := by rw [← Category.assoc, hNat, Category.assoc]
  let top := sharpDiagramRestriction j' (r ≫ b)
  let bottom := sharpDiagramRestriction j b
  let right := sharpDiagramRestriction r b
  let left : sharpDiagram (j' ≫ (r ≫ b)) ⟶ sharpDiagram (j ≫ b) :=
    Over.homMk (sharp.map t) (hom_ext w)
  have h : left ≫ bottom = top ≫ right := Over.OverMorphism.ext (hom_ext hNat)
  have hp {X Y V : MarkedSSetOver S} (a : X ⟶ Y) (c : Y ⟶ V) :
      flatMapOverPrecomp (a ≫ c) Z = flatMapOverPrecomp c Z ≫ flatMapOverPrecomp a Z :=
    congrArg Hom.hom (markedMapOverPrecomp_comp a c Z)
  have hL : categoricalEquivalences (flatMapOverPrecomp left Z) :=
    categoricalEquivalences_sharpDiagramChange_of_isCofinal t (j ≫ b) w ht Z hZ
  have hR := categoricalEquivalences_sharpDiagramRestriction_of_isCofinal r b
    (isCofinal_simplicialRightCone_map t) Z hZ
  have h' := congrArg (fun f ↦ flatMapOverPrecomp f Z) h
  rw [hp, hp] at h'
  calc
    categoricalEquivalences (flatMapOverPrecomp bottom Z) ↔
        categoricalEquivalences (flatMapOverPrecomp bottom Z ≫ flatMapOverPrecomp left Z) :=
      (categoricalEquivalences.postcomp_iff _ _ hL).symm
    _ ↔ categoricalEquivalences (flatMapOverPrecomp right Z ≫ flatMapOverPrecomp top Z) := by rw [h']
    _ ↔ categoricalEquivalences (flatMapOverPrecomp top Z) :=
      categoricalEquivalences.precomp_iff _ _ hR


end
end MarkedSSet

noncomputable section

private abbrev nativeLift := SSet.uliftFunctor.{v, u}

private theorem lift_horn_arrow (n : ℕ) (i : Fin (n + 1)) :
    Nonempty (Arrow.mk (nativeLift.{u, v}.map (horn n i).ι) ≅ Arrow.mk (horn.{max u v} n i).ι) :=
  ⟨Arrow.isoMk (uliftHornIso n i) (uliftStdIso ⦋n⦌) (uliftHornIso_ι n i).symm⟩

private def probeLiftEquiv {A X : SSet.{u}} {A' : SSet.{max u v}} (e : nativeLift.{u, v}.obj A ≅ A') :
    (A ⟶ X) ≃ (A' ⟶ nativeLift.{u, v}.obj X) :=
  (fullyFaithfulSSetULift.{u, v}.homEquiv).trans (e.homCongr (Iso.refl _))

private theorem probeLiftEquiv_eq {A X : SSet.{u}} {A' : SSet.{max u v}}
    (e : nativeLift.{u, v}.obj A ≅ A') (f : A ⟶ X) :
    probeLiftEquiv e f = e.inv ≫ nativeLift.{u, v}.map f :=
  by
    change e.inv ≫ nativeLift.{u, v}.map f ≫ 𝟙 _ = _
    rw [Category.comp_id]

private theorem probeLiftEquiv_naturality {A B X Y : SSet.{u}} {A' B' : SSet.{max u v}}
    (a : nativeLift.{u, v}.obj A ≅ A') (b : nativeLift.{u, v}.obj B ≅ B')
    {i : A ⟶ B} {j : A' ⟶ B'} (h : nativeLift.{u, v}.map i ≫ b.hom = a.hom ≫ j)
    (f : B ⟶ X) (g : X ⟶ Y) :
    probeLiftEquiv a (i ≫ f ≫ g) = j ≫ probeLiftEquiv b f ≫ nativeLift.{u, v}.map g := by
  have w : a.inv ≫ nativeLift.{u, v}.map i = j ≫ b.inv := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, h, a.inv_hom_id_assoc, Category.assoc, b.inv_hom_id, Category.comp_id]
  rw [probeLiftEquiv_eq, probeLiftEquiv_eq, Functor.map_comp, Functor.map_comp, ← Category.assoc, w,
    Category.assoc, Category.assoc]

private theorem lift_lastOuterHornFinalEdge (n : ℕ) :
    nativeLift.{u, v}.map (lastOuterHornFinalEdge.{u} n) ≫
      (uliftHornIso.{u, v} (0 + n + 2) (Fin.last (0 + n + 2))).hom =
      (uliftStdIso.{u, v} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{max u v} n := by
  apply (cancel_mono (horn.{max u v} (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  rw [Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc, lastOuterHornFinalEdge_comp_inclusion,
    Category.assoc, lastOuterHornFinalEdge_comp_inclusion]
  rfl

private theorem isCartesianEdge_probeLiftEquiv {X S : SSet.{u}} (p : X ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : IsCartesianEdge p f) :
    IsCartesianEdge (nativeLift.{u, v}.map p) (probeLiftEquiv (uliftStdIso.{u, v} ⦋1⦌) f) := by
  apply (HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq he
  let a := uliftHornIso.{u, v} (0 + n + 2) (Fin.last (0 + n + 2))
  let b := uliftStdIso.{u, v} ⦋0 + n + 2⦌
  let i := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let j := (horn.{max u v} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let d₀ := (probeLiftEquiv a).symm d
  let c₀ := (probeLiftEquiv b).symm c
  have w : nativeLift.{u, v}.map i ≫ b.hom = a.hom ≫ j := (uliftHornIso_ι _ _).symm
  have hd₀ : probeLiftEquiv a d₀ = d := (probeLiftEquiv a).apply_symm_apply d
  have hc₀ : probeLiftEquiv b c₀ = c := (probeLiftEquiv b).apply_symm_apply c
  have sq₀ : CommSq d₀ i p c₀ := by
    constructor
    apply (probeLiftEquiv a).injective
    have h₁ : probeLiftEquiv a (d₀ ≫ p) = d ≫ nativeLift.{u, v}.map p := by
      rw [probeLiftEquiv_eq, Functor.map_comp, ← Category.assoc, ← probeLiftEquiv_eq, hd₀]
    have h₂ : probeLiftEquiv a (i ≫ c₀) = j ≫ c := by
      have h := probeLiftEquiv_naturality a b w c₀ (𝟙 S)
      rwa [Category.comp_id, nativeLift.map_id, Category.comp_id, hc₀] at h
    rw [h₁, h₂, sq.w]
  have hedge : lastOuterHornFinalEdge n ≫ d₀ = f := by
    apply (probeLiftEquiv (uliftStdIso.{u, v} ⦋1⦌)).injective
    have h := probeLiftEquiv_naturality (uliftStdIso.{u, v} ⦋1⦌) a
      (lift_lastOuterHornFinalEdge.{u, v} n) d₀ (𝟙 X)
    rw [Category.comp_id, nativeLift.map_id, Category.comp_id, hd₀, he] at h
    exact h
  obtain ⟨l⟩ := ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p f).1 hf n sq₀ hedge).exists_lift
  refine CommSq.HasLift.mk' ⟨probeLiftEquiv b l.l, ?_, ?_⟩
  · have h := probeLiftEquiv_naturality a b w l.l (𝟙 X)
    rwa [Category.comp_id, nativeLift.map_id, Category.comp_id, l.fac_left, hd₀, eq_comm] at h
  · rw [probeLiftEquiv_eq, Category.assoc, ← nativeLift.map_comp, l.fac_right, ← probeLiftEquiv_eq, hc₀]

private theorem isCartesianEdge_of_probeLiftEquiv {X S : SSet.{u}} (p : X ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : IsCartesianEdge (nativeLift.{u, v}.map p) (probeLiftEquiv (uliftStdIso.{u, v} ⦋1⦌) f)) :
    IsCartesianEdge p f := by
  apply (HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq he
  let a := uliftHornIso.{u, v} (0 + n + 2) (Fin.last (0 + n + 2))
  let b := uliftStdIso.{u, v} ⦋0 + n + 2⦌
  let i := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let j := (horn.{max u v} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let d' := probeLiftEquiv a d
  let c' := probeLiftEquiv b c
  have w : nativeLift.{u, v}.map i ≫ b.hom = a.hom ≫ j := (uliftHornIso_ι _ _).symm
  have sq' : CommSq d' j (nativeLift.{u, v}.map p) c' := by
    constructor
    have hd : d' ≫ nativeLift.{u, v}.map p = probeLiftEquiv a (d ≫ p) := by
      rw [probeLiftEquiv_eq, Functor.map_comp, ← Category.assoc]
      rfl
    have hc := probeLiftEquiv_naturality a b w c (𝟙 S)
    rw [Category.comp_id, nativeLift.map_id, Category.comp_id] at hc
    exact hd.trans (sq.w.symm ▸ hc)
  have hedge : lastOuterHornFinalEdge n ≫ d' = probeLiftEquiv (uliftStdIso.{u, v} ⦋1⦌) f := by
    have h := probeLiftEquiv_naturality (uliftStdIso.{u, v} ⦋1⦌) a
      (lift_lastOuterHornFinalEdge.{u, v} n) d (𝟙 X)
    rw [Category.comp_id, nativeLift.map_id, Category.comp_id, he] at h
    exact h.symm
  obtain ⟨l⟩ := ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hf n sq' hedge).exists_lift
  let l₀ := (probeLiftEquiv b).symm l.l
  have hl₀ : probeLiftEquiv b l₀ = l.l := (probeLiftEquiv b).apply_symm_apply _
  refine CommSq.HasLift.mk' ⟨l₀, ?_, ?_⟩
  · apply (probeLiftEquiv a).injective
    have hl := probeLiftEquiv_naturality a b w l₀ (𝟙 X)
    rw [Category.comp_id, nativeLift.map_id, Category.comp_id, hl₀, l.fac_left] at hl
    exact hl
  · apply (probeLiftEquiv b).injective
    rw [probeLiftEquiv_eq, nativeLift.map_comp, ← Category.assoc, ← probeLiftEquiv_eq, hl₀, l.fac_right]

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial universe lift preserves Cartesian fibrations. -/
theorem isCartesianFibration_ulift {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : IsCartesianFibration ((SSet.uliftFunctor.{v,u}).map p) := by
  constructor
  · apply (innerFibration_iff _).2
    rintro _ _ _ ⟨i, hi, hi'⟩
    obtain ⟨e⟩ := lift_horn_arrow.{u, v} _ i
    apply (HasLiftingProperty.iff_of_arrow_iso_left e _).mp
    let ff := fullyFaithfulSSetULift.{u, v}
    refine ⟨fun {f g} sq ↦ ?_⟩
    have down : CommSq (ff.preimage f) (horn _ i).ι p (ff.preimage g) := by
      constructor
      apply ff.map_injective
      rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
    have hi₀ := (innerFibration_iff p).1 hp.1
    obtain ⟨l⟩ := ((hi₀ _ (innerHornInclusions.intro i hi hi')).sq_hasLift down).exists_lift
    refine CommSq.HasLift.mk' ⟨nativeLift.{u, v}.map l.l, ?_, ?_⟩
    · rw [← nativeLift.map_comp, l.fac_left, ff.map_preimage]
    · rw [← nativeLift.map_comp, l.fac_right, ff.map_preimage]
  · intro f y h
    let a := uliftStdIso.{u, v} ⦋0⦌
    let b := uliftStdIso.{u, v} ⦋1⦌
    let f₀ := (probeLiftEquiv b).symm f
    let y₀ := (probeLiftEquiv a).symm y
    have hf : probeLiftEquiv b f₀ = f := (probeLiftEquiv b).apply_symm_apply f
    have hy : probeLiftEquiv a y₀ = y := (probeLiftEquiv a).apply_symm_apply y
    have w : nativeLift.{u, v}.map (stdSimplex.δ (0 : Fin 2)) ≫ b.hom =
        a.hom ≫ stdSimplex.δ (0 : Fin 2) := rfl
    have hy₀ : y₀ ≫ p = stdSimplex.δ (0 : Fin 2) ≫ f₀ := by
      apply (probeLiftEquiv a).injective
      have ht := probeLiftEquiv_naturality a b w f₀ (𝟙 S)
      rw [Category.comp_id, nativeLift.map_id, Category.comp_id, hf] at ht
      rw [ht, ← h, probeLiftEquiv_eq, nativeLift.map_comp, ← Category.assoc, ← probeLiftEquiv_eq, hy]
    obtain ⟨g, hg, hgp, hcart⟩ := hp.2 f₀ y₀ hy₀
    refine ⟨probeLiftEquiv b g, ?_, ?_, isCartesianEdge_probeLiftEquiv p g hcart⟩
    · have ht := probeLiftEquiv_naturality a b w g (𝟙 X)
      rw [Category.comp_id, nativeLift.map_id, Category.comp_id, hg, hy] at ht
      exact ht.symm
    · rw [probeLiftEquiv_eq, Category.assoc, ← nativeLift.map_comp, hgp, ← probeLiftEquiv_eq, hf]



namespace MarkedSSet

private abbrev sectionLift := SSet.uliftFunctor.{v, u}

private abbrev NatOver {E S : SSet.{u}} (p : E ⟶ S) (hp : IsCartesianFibration p) :=
  MarkedSSetOver.mk (natural p hp) p

private abbrev Sections {B E S : SSet.{u}} (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S) :=
  (flatMapOver (sharpDiagram b) (NatOver p hp) : SSet.{u})

private def SectionMark {B E S T : SSet.{u}} (p : E ⟶ S) (f : B ⊗ T ⟶ E) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ B ⊗ T,
    (∃ t : T _⦋0⦌, e ≫ snd B T = SSet.const t) → IsCartesianEdge p (e ≫ f)

private def flatFamilyEquiv {B E S T : SSet.{u}} (p : E ⟶ S) (hp : IsCartesianFibration p)
    (b : B ⟶ S) :
    (T ⟶ Sections p hp b) ≃
      {f : T ⟶ sectionSpace p b // SectionMark p (sectionSpaceHomEquiv p b T f).1} :=
  (flatHomEquiv T _).symm.trans ((markedMapOverEquiv _ _ _).trans
    (({ toFun := fun f ↦ ⟨⟨f.1.hom, congrArg Hom.hom f.2⟩, fun e he ↦
          f.1.map_mem ((mem_tensorObj_marked_iff _ _ _).2 ⟨trivial, (mem_flat_marked_iff _ _).2 ((exists_congr fun _ ↦ eq_comm).1 he)⟩)⟩
        invFun := fun f ↦ ⟨⟨f.1.1, fun {e} he ↦ f.2 e
          ((exists_congr fun _ ↦ eq_comm).1 ((mem_flat_marked_iff _ _).1 ((mem_tensorObj_marked_iff _ _ _).1 he).2))⟩, hom_ext f.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :
        {f : sharp.obj B ⊗ flat.obj T ⟶ natural p hp // f ≫ (NatOver p hp).hom =
            fst _ _ ≫ (sharpDiagram b).hom} ≃
          {f : {g : B ⊗ T ⟶ E // g ≫ p = fst B T ≫ b} // SectionMark p f.1}).trans
        ((sectionSpaceHomEquiv p b T).symm.subtypeEquiv (fun f ↦ by
          rw [Equiv.apply_symm_apply]))))

private theorem flatFamilyEquiv_parameter {B E S T U : SSet.{u}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S)
    (k : T ⟶ U) (f : U ⟶ Sections p hp b) :
    (flatFamilyEquiv p hp b (k ≫ f)).1 = k ≫ (flatFamilyEquiv p hp b f).1 := by
  apply (sectionSpaceHomEquiv p b T).injective
  apply Subtype.ext
  let F := (flatHomEquiv U (markedMapOver (sharpDiagram b) (NatOver p hp))).symm f
  have h : (flatHomEquiv T (markedMapOver (sharpDiagram b) (NatOver p hp))).symm (k ≫ f) =
      flat.map k ≫ F := rfl
  rw [sectionSpaceHomEquiv_comp_parameter]
  simp only [flatFamilyEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.apply_symm_apply, h]
  rfl

private theorem flatFamilyEquiv_restriction {A B E S T : SSet.{u}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S)
    (i : A ⟶ B) (f : T ⟶ Sections p hp b) :
    (flatFamilyEquiv p hp (i ≫ b)
      (f ≫ flatMapOverPrecomp (sharpDiagramRestriction i b) (NatOver p hp))).1 =
      (flatFamilyEquiv p hp b f).1 ≫ sectionSpaceRestriction i p b := by
  apply (sectionSpaceHomEquiv p (i ≫ b) T).injective
  apply Subtype.ext
  let F := (flatHomEquiv T (markedMapOver (sharpDiagram b) (NatOver p hp))).symm f
  have h : (flatHomEquiv T (markedMapOver (sharpDiagram (i ≫ b)) (NatOver p hp))).symm
      (f ≫ flatMapOverPrecomp (sharpDiagramRestriction i b) (NatOver p hp)) =
        F ≫ markedMapOverPrecomp (sharpDiagramRestriction i b) (NatOver p hp) := rfl
  rw [sectionSpaceHomEquiv_comp_restriction]
  simp only [flatFamilyEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.apply_symm_apply, h]
  rfl

private theorem sectionMark_lift {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (b : sectionLift.{u, v}.obj B ≅ B') (n : SimplexCategory)
    (g : B ⊗ stdSimplex.obj n ⟶ E) :
    SectionMark p g ↔ SectionMark (sectionLift.{u, v}.map p)
      ((liftTensorIso b (uliftStdIso.{u, v} n)).inv ≫ sectionLift.{u, v}.map g) := by
  let a := uliftStdIso.{u, v} ⦋1⦌
  let d := uliftStdIso.{u, v} n
  let t := liftTensorIso b d
  let E₁ : ((Δ[1] : SSet.{u}) ⟶ B ⊗ stdSimplex.obj n) ≃
      ((Δ[1] : SSet.{max u v}) ⟶ B' ⊗ stdSimplex.obj n) :=
    (probeLiftEquiv a).trans ((Iso.refl _).homCongr t)
  have fstEq (e : (Δ[1] : SSet.{u}) ⟶ B ⊗ stdSimplex.obj n) :
      E₁ e ≫ snd _ _ = probeLiftEquiv a (e ≫ snd _ _) ≫ d.hom := by
    change (𝟙 _ ≫ probeLiftEquiv a e ≫ t.hom) ≫ snd _ _ = _
    rw [Category.id_comp, Category.assoc, probeLiftEquiv_eq, probeLiftEquiv_eq,
      Functor.map_comp, Category.assoc]
    change _ ≫ _ ≫ (Functor.OplaxMonoidal.δ L _ _ ≫ (b.hom ⊗ₘ d.hom)) ≫ snd _ _ = _
    simp only [Category.assoc, tensorHom_snd, Functor.OplaxMonoidal.δ_snd_assoc]
  have hc (e : (Δ[1] : SSet.{u}) ⟶ B ⊗ stdSimplex.obj n) :
      (∃ v, e ≫ snd _ _ = SSet.const v) ↔ (∃ v, E₁ e ≫ snd _ _ = SSet.const v) := by
    rw [fstEq]
    have constEq (v : (stdSimplex.{u}.obj n) _⦋0⦌) :
        probeLiftEquiv a (SSet.const v) ≫ d.hom =
          (SSet.const (d.hom.app (Opposite.op ⦋0⦌) (ULift.up v)) : Δ[1] ⟶ _) := by
      rw [probeLiftEquiv_eq]
      rfl
    constructor
    · rintro ⟨v, hv⟩
      rw [hv, constEq]
      exact ⟨_, rfl⟩
    · rintro ⟨v, hv⟩
      have hd : IsIso (d.hom.app (Opposite.op ⦋0⦌)) := inferInstance
      obtain ⟨⟨z⟩, hz⟩ := (CategoryTheory.isIso_iff_bijective (d.hom.app (Opposite.op ⦋0⦌))).1 hd |>.2 v
      refine ⟨z, (probeLiftEquiv a).injective ((cancel_mono d.hom).1 ?_)⟩
      rw [hv, constEq, hz]
  have hm (e : (Δ[1] : SSet.{u}) ⟶ B ⊗ stdSimplex.obj n) :
      E₁ e ≫ t.inv ≫ sectionLift.{u, v}.map g = probeLiftEquiv a (e ≫ g) := by
    change (𝟙 _ ≫ probeLiftEquiv a e ≫ t.hom) ≫ t.inv ≫ _ = _
    rw [Category.id_comp, Category.assoc, t.hom_inv_id_assoc, probeLiftEquiv_eq,
      probeLiftEquiv_eq, sectionLift.map_comp, Category.assoc]
  constructor
  · intro h e he
    obtain ⟨e, rfl⟩ := E₁.surjective e
    rw [hm]
    exact isCartesianEdge_probeLiftEquiv p _ (h e ((hc e).2 he))
  · intro h e he
    apply isCartesianEdge_of_probeLiftEquiv p
    rw [← hm]
    exact h (E₁ e) ((hc e).1 he)

private def plainSimplexLiftEquiv {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (b : B ⟶ S) (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b') (n : SimplexCategory) :
    (stdSimplex.obj n ⟶ sectionSpace p b) ≃
      (stdSimplex.obj n ⟶ sectionSpace (sectionLift.{u, v}.map p) b') :=
  (sectionSpaceHomEquiv p b _).trans
    ((sectionFamilyLiftEquiv p b e (Iso.refl _) b' (by simpa only [Iso.refl_hom, Category.comp_id]) n).trans
      (((Equiv.refl _).subtypeEquiv (fun _ ↦ by simp only [Equiv.refl_apply, Iso.refl_hom, Category.comp_id])).trans
        (sectionSpaceHomEquiv _ _ _).symm))

private theorem plainSimplexLiftEquiv_family {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (b : B ⟶ S) (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b') (n : SimplexCategory)
    (s : stdSimplex.obj n ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv (sectionLift.{u, v}.map p) b' _ (plainSimplexLiftEquiv p b e b' h n s)).1 =
      (liftTensorIso e (uliftStdIso.{u, v} n)).inv ≫ sectionLift.{u, v}.map (sectionSpaceHomEquiv p b _ s).1 := by
  simp only [plainSimplexLiftEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (liftTensorIso e (uliftStdIso.{u, v} n)).inv ≫
      sectionLift.{u, v}.map (sectionSpaceHomEquiv p b _ s).1 ≫ 𝟙 _ = _
  rw [Category.comp_id]

private def markedSimplexLiftEquiv {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S) (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b') (n : SimplexCategory) :
    (stdSimplex.obj n ⟶ Sections p hp b) ≃
      (stdSimplex.obj n ⟶ Sections (sectionLift.{u, v}.map p) (isCartesianFibration_ulift hp) b') :=
  (flatFamilyEquiv p hp b).trans
    (((plainSimplexLiftEquiv p b e b' h n).subtypeEquiv (fun s ↦ by
        rw [plainSimplexLiftEquiv_family]
        exact sectionMark_lift p e n _)).trans (flatFamilyEquiv _ _ b').symm)

private theorem markedSimplexLiftEquiv_family {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S) (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b') (n : SimplexCategory)
    (s : stdSimplex.obj n ⟶ Sections p hp b) :
    (sectionSpaceHomEquiv (sectionLift.{u, v}.map p) b' _
      (flatFamilyEquiv _ _ b' (markedSimplexLiftEquiv p hp b e b' h n s)).1).1 =
      (liftTensorIso e (uliftStdIso.{u, v} n)).inv ≫
        sectionLift.{u, v}.map (sectionSpaceHomEquiv p b _ (flatFamilyEquiv p hp b s).1).1 := by
  simp only [markedSimplexLiftEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.subtypeEquiv_apply, plainSimplexLiftEquiv_family]

/-- The native flat marked section object, lifted to the working universe,
is the flat marked section object of the lifted fibration and diagram. -/
private def uliftFlatSectionsIso {B E S : SSet.{u}} {B' : SSet.{max u v}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S) (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b') :
    sectionLift.{u, v}.obj (Sections p hp b) ≅ Sections (sectionLift.{u, v}.map p) (isCartesianFibration_ulift hp) b' := by
  let J (n : SimplexCategory) := markedSimplexLiftEquiv p hp b e b' h n
  let iso (n : SimplexCategoryᵒᵖ) :=
    (Equiv.ulift.trans (yonedaEquiv.symm.trans ((J n.unop).trans yonedaEquiv))).toIso
  refine NatIso.ofComponents iso ?_
  intro n m f
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change yonedaEquiv (J m.unop (yonedaEquiv.symm ((Sections p hp b).map f.unop.op s))) =
    (Sections (sectionLift.{u, v}.map p) (isCartesianFibration_ulift hp) b').map f.unop.op
      (yonedaEquiv (J n.unop (yonedaEquiv.symm s)))
  rw [← SSet.yonedaEquiv_symm_naturality_left f.unop, SSet.yonedaEquiv_naturality f.unop]
  apply congrArg yonedaEquiv
  apply (flatFamilyEquiv _ _ b').injective
  apply Subtype.ext
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [flatFamilyEquiv_parameter, sectionSpaceHomEquiv_comp_parameter]
  simp only [J, markedSimplexLiftEquiv_family, flatFamilyEquiv_parameter,
    sectionSpaceHomEquiv_comp_parameter]
  rw [← id_tensorHom, ← id_tensorHom, Functor.map_comp, ← Category.assoc,
    ← liftTensorIso_inv_naturality e e (uliftStdIso m.unop) (uliftStdIso n.unop)
      (f := 𝟙 B) (f' := 𝟙 B') (g := stdSimplex.map f.unop) (g' := stdSimplex.map f.unop)
      (by simp) (by rfl), Category.assoc]

private theorem uliftFlatSectionsIso_restriction {A B E S : SSet.{u}} {A' B' : SSet.{max u v}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S)
    (a : sectionLift.{u, v}.obj A ≅ A') (e : sectionLift.{u, v}.obj B ≅ B')
    (b' : B' ⟶ sectionLift.{u, v}.obj S) (h : sectionLift.{u, v}.map b = e.hom ≫ b')
    (i : A ⟶ B) (i' : A' ⟶ B') (hi : sectionLift.{u, v}.map i ≫ e.hom = a.hom ≫ i') :
    sectionLift.{u, v}.map (flatMapOverPrecomp (sharpDiagramRestriction i b) (NatOver p hp)) ≫
        (uliftFlatSectionsIso p hp (i ≫ b) a (i' ≫ b') (by
          rw [sectionLift.map_comp, h, ← Category.assoc, hi, Category.assoc])).hom =
      (uliftFlatSectionsIso p hp b e b' h).hom ≫ flatMapOverPrecomp
        (sharpDiagramRestriction i' b') (NatOver (sectionLift.{u, v}.map p) (isCartesianFibration_ulift hp)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change yonedaEquiv
      (markedSimplexLiftEquiv p hp (i ≫ b) a (i' ≫ b') _
        n.unop (yonedaEquiv.symm ((flatMapOverPrecomp (sharpDiagramRestriction i b) (NatOver p hp)).app n s))) =
    (flatMapOverPrecomp (sharpDiagramRestriction i' b') (NatOver _ (isCartesianFibration_ulift hp))).app n
      (yonedaEquiv (markedSimplexLiftEquiv p hp b e b' h n.unop (yonedaEquiv.symm s)))
  rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_comp]
  apply congrArg yonedaEquiv
  apply (flatFamilyEquiv _ _ (i' ≫ b')).injective
  apply Subtype.ext
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [flatFamilyEquiv_restriction, sectionSpaceHomEquiv_comp_restriction]
  simp only [markedSimplexLiftEquiv_family, flatFamilyEquiv_restriction, sectionSpaceHomEquiv_comp_restriction]
  rw [← tensorHom_id, ← tensorHom_id, sectionLift.map_comp, ← Category.assoc,
    ← liftTensorIso_inv_naturality a e (uliftStdIso n.unop) (uliftStdIso n.unop) hi
      (g := 𝟙 _) (g' := 𝟙 _) (by simp), Category.assoc]


/-- Universe lift carries the literal flat marked restriction arrow to
restriction of the lifted naturally marked Cartesian fibration. Both
shapes may be replaced by specified, compatible isomorphisms. -/
def uliftFlatSectionRestrictionIso {A B E S : SSet.{u}} {A' B' : SSet.{max u v}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) (b : B ⟶ S)
    (a : (SSet.uliftFunctor.{v, u}).obj A ≅ A') (e : (SSet.uliftFunctor.{v, u}).obj B ≅ B')
    (b' : B' ⟶ (SSet.uliftFunctor.{v, u}).obj S)
    (h : (SSet.uliftFunctor.{v, u}).map b = e.hom ≫ b')
    (i : A ⟶ B) (i' : A' ⟶ B') (hi : (SSet.uliftFunctor.{v, u}).map i ≫ e.hom = a.hom ≫ i') :
    Arrow.mk ((SSet.uliftFunctor.{v, u}).map (flatMapOverPrecomp (sharpDiagramRestriction i b)
        (MarkedSSetOver.mk (natural p hp) p))) ≅
      Arrow.mk (flatMapOverPrecomp (sharpDiagramRestriction i' b')
        (MarkedSSetOver.mk (natural _ (isCartesianFibration_ulift hp))
          ((SSet.uliftFunctor.{v, u}).map p))) :=
  Arrow.isoMk (uliftFlatSectionsIso p hp b e b' h)
    (uliftFlatSectionsIso p hp (i ≫ b) a (i' ≫ b') (by
      rw [sectionLift.map_comp, h, ← Category.assoc, hi, Category.assoc]))
    (uliftFlatSectionsIso_restriction p hp b a e b' h i i' hi).symm

end MarkedSSet

set_option backward.isDefEq.respectTransparency false in
/-- Categorical equivalence is preserved and reflected by change of
simplicial universe. For reflection, test restriction into a lifted
quasicategory and descend the geometric equivalence on equivalence cores. -/
theorem categoricalEquivalences_uliftFunctor_map_iff {D E : SSet.{u}} (f : D ⟶ E) :
    categoricalEquivalences ((SSet.uliftFunctor.{v, u}).map f) ↔ categoricalEquivalences f := by
  refine ⟨?_, categoricalEquivalences_uliftFunctor_map⟩
  intro h Q hQ
  let L := SSet.uliftFunctor.{v, u}
  let g := (pre f).app Q
  let Q' := L.obj Q
  let : Q'.Quasicategory := (quasicategory_ulift_iff Q).2 hQ
  let : ((ihom E).obj Q).Quasicategory := quasicategory_ihom _ _
  let : ((ihom D).obj Q).Quasicategory := quasicategory_ihom _ _
  let : (L.obj ((ihom E).obj Q)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj ((ihom D).obj Q)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let e (A : SSet.{u}) := @asIso _ _ _ _ (simplicialULiftExpComparison.{u, v} A Q)
    (isIso_simplicialULiftExpComparison A Q)
  have w : L.map g ≫ (e D).hom = (e E).hom ≫ (pre (L.map f)).app Q' :=
    simplicialULiftExpComparison_pre f Q
  have hg : categoricalEquivalences (L.map g) := by
    rw [← categoricalEquivalences.cancel_right_of_respectsIso _ (e D).hom, w,
      categoricalEquivalences.cancel_left_of_respectsIso]
    exact (categoricalEquivalences_iff_pre _).1 h Q'
  let cD := uliftEquivalenceCoreIso.{v, u} ((ihom D).obj Q)
  let cE := uliftEquivalenceCoreIso.{v, u} ((ihom E).obj Q)
  let inc := L.map (equivalenceCore ((ihom D).obj Q)).ι
  have hi : cD.hom ≫ inc = (equivalenceCore (L.obj ((ihom D).obj Q))).ι :=
    uliftEquivalenceCoreIso_hom_ι _
  let : Mono inc := by
    rw [← cD.inv_hom_id_assoc inc, hi]
    infer_instance
  have w' : equivalenceCoreMap (L.map g) ≫ cD.hom = cE.hom ≫ L.map (equivalenceCoreMap g) := by
    apply (cancel_mono inc).1
    rw [Category.assoc, hi, equivalenceCoreMap_ι, Category.assoc, ← L.map_comp,
      equivalenceCoreMap_ι, L.map_comp]
    exact (uliftEquivalenceCoreIso_hom_ι_assoc _ _).symm
  have hCore : simplicialGeometricWeakEquivalences (L.map (equivalenceCoreMap g)) := by
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso cE.hom, ← w',
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hg)
  have hCore' := (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v}
    (equivalenceCoreMap g)).1 hCore
  let : (equivalenceCore ((ihom E).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
  let : (equivalenceCore ((ihom D).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
  have hInv : HasSimplicialHomotopyInverse (equivalenceCoreMap g) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hCore')
  let H := hoFunctor ⋙ isomorphismClasses
  let iE := (equivalenceCore ((ihom E).obj Q)).ι
  let iD := (equivalenceCore ((ihom D).obj Q)).ι
  let : IsIso (H.map iE) := (CategoryTheory.isIso_iff_bijective _).2
    (bijective_hoIsoClasses_equivalenceCore_inclusion _)
  let : IsIso (H.map iD) := (CategoryTheory.isIso_iff_bijective _).2
    (bijective_hoIsoClasses_equivalenceCore_inclusion _)
  let : IsIso (H.map (equivalenceCoreMap g)) := (CategoryTheory.isIso_iff_bijective _).2
    (bijective_hoIsoClasses_of_kanHomotopyInverse hInv)
  have : IsIso (H.map iE ≫ H.map g) := by
    rw [← H.map_comp, ← equivalenceCoreMap_ι, H.map_comp]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1 (IsIso.of_isIso_comp_left (H.map iE) _)


private def liftBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{u + 1, u}).obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{u + 1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- Small quasicategory coefficients detect categorical equivalences in the
working universe of `Cat∞`. Lifted inner-anodyne replacements provide
coefficient quasicategories for the standard simplices and their boundaries. -/
theorem categoricalEquivalences_iff_smallCoefficientTests
    {D E : SSet.{u + 1}} [D.Quasicategory] [E.Quasicategory] (f : D ⟶ E) :
    categoricalEquivalences f ↔ ∀ C : SmallQuasicategory.{u},
      HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom (catInfinity.lift C)).map f)) := by
  refine ⟨fun hf C ↦ hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    (hf.ihom_map (catInfinity.lift C)), ?_⟩
  intro h
  let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have test (A : SSet.{u}) (B : SSet.{u + 1}) (e : (SSet.uliftFunctor.{u + 1, u}).obj A ≅ B) :
      simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom B).map f)) := by
    let R := quasicategoryReplacement.{u}
    let C : SmallQuasicategory.{u} := ⟨R.obj A, inferInstance⟩
    let v : B ⟶ catInfinity.lift C := e.inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (quasicategoryReplacementUnit.app A)
    have hv : categoricalEquivalences v :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_uliftFunctor_map
          (innerAnodyneExtensions_quasicategoryReplacementUnit A).categoricalEquivalence)
    let F := equivalenceCoreFunctor.{u + 1}
    have hD : simplicialGeometricWeakEquivalences (F.map ((pre v).app D)) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
          ((categoricalEquivalences_iff_pre v).1 hv D))
    have hE : simplicialGeometricWeakEquivalences (F.map ((pre v).app E)) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
          ((categoricalEquivalences_iff_pre v).1 hv E))
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hD
    change simplicialGeometricWeakEquivalences (F.map ((pre v).app D) ≫ F.map ((ihom B).map f))
    rw [← F.map_comp, ← (pre v).naturality f, F.map_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (h C)) hE
  exact (categoricalEquivalences_iff_coreCotensorTests f).2
    ⟨fun n ↦ test (Δ[n] : SSet.{u}) _ (uliftStdIso ⦋n⦌),
      fun n ↦ test (∂Δ[n] : SSet.{u}) _ (liftBoundaryIso n)⟩


/-- The vertex of the printed classifier corresponding to a small
coefficient quasicategory. -/
abbrev categoricalClassifierVertex (C : SmallQuasicategory.{u}) : catInfinity.{u}.op _⦋0⦌ :=
  opObjEquiv.symm (catInfinity.vertexEquiv.symm C)

/-- Pull back the point overcategory of the coefficient vertex of the
supplied opposite classifier. This is the right fibration testing maps
from the coefficient into the values of the classifier. -/
abbrev classifierCoefficientOver {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) : Over S :=
  (Over.pullback p).obj (Over.mk (simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : Δ[0] ⟶ catInfinity.{u}.op)))

/-- The geometric comparison required of a supplied categorical
classification. At each coefficient, compare the two concrete right
fibrations over the original base by a map inducing equivalences on
strict vertex fibers. -/
@[expose] def CartesianClassifierCoefficientComparison {S : SSet.{u + 1}}
    (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S) : Prop :=
  ∀ C : SmallQuasicategory.{u},
    ∃ m : classifierCoefficientOver p C ⟶ Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift C) Z),
      RightFibrationPointwiseEquivalence m

private theorem hasInverse_sectionSpaceRestriction_baseChange {E S A B : SSet.{u}}
    (f : E ⟶ S) (p : B ⟶ S) (i : A ⟶ B) (hf : rightFibrations f) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i f p) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd f p) (𝟙 B)) := by
  have hp : rightFibrations (pullback.snd f p) := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback f p) hf
  let : (sectionSpace f p).KanComplex := kanComplex_sectionSpace_right hf _
  let : (sectionSpace f (i ≫ p)).KanComplex := kanComplex_sectionSpace_right hf _
  let : (sectionSpace (pullback.snd f p) (𝟙 B)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace (pullback.snd f p) (i ≫ 𝟙 B)).KanComplex := kanComplex_sectionSpace_right hp _
  let e := asIso (sectionSpaceBaseChange f p (𝟙 B) p (Category.id_comp _))
  let e' := asIso (sectionSpaceBaseChange f p (i ≫ 𝟙 B) (i ≫ p) (by simp))
  have h := sectionSpaceRestriction_baseChange i f p
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ e.hom e'.hom h, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ e.inv e'.inv
  have w : sectionSpaceRestriction i f p ≫ e'.hom =
      e.hom ≫ sectionSpaceRestriction i (pullback.snd f p) (𝟙 B) := h
  apply (cancel_mono e'.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, w, Iso.inv_hom_id_assoc]

/-- Both directions of the categorical section test, conditional on the
fiberwise comparison with the actual representable right fibrations.
The base inclusion is the original right-cone inclusion. -/
theorem isColimitDiagram_iff_cartesianSectionRestriction_of_coefficientComparison
    {K : SSet.{u + 1}} (p : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver (simplicialRightCone K)) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (h : CartesianClassifierCoefficientComparison p Z) :
    IsColimitDiagram p ↔ categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
      (MarkedSSet.sharpDiagramRestriction (simplicialRightConeDiagram.app K) (𝟙 _)) Z) := by
  let i := simplicialRightConeDiagram.app K
  let j := MarkedSSet.sharpDiagramRestriction i (𝟙 _)
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  let : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) Z :
      SSet.{u + 1}).Quasicategory := MarkedSSet.quasicategory_flatMapOver _ hZ
  let : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (i ≫ 𝟙 _)) Z :
      SSet.{u + 1}).Quasicategory := MarkedSSet.quasicategory_flatMapOver _ hZ
  refine (isColimitDiagram_iff_representableSectionRestriction (B := K) p).trans ?_
  refine Iff.trans ?_ (categoricalEquivalences_iff_smallCoefficientTests
    (MarkedSSet.flatMapOverPrecomp j Z)).symm
  let v : SmallQuasicategory.{u} ≃ catInfinity.{u}.op _⦋0⦌ :=
    catInfinity.vertexEquiv.symm.trans (opObjEquiv.symm)
  symm
  refine v.forall_congr (fun C ↦ ?_)
  symm
  let f := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : Δ[0] ⟶ catInfinity.{u}.op)
  have hf : rightFibrations f :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨m, hm⟩ := h C
  have hq : rightFibrations (classifierCoefficientOver p C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback f p) hf
  have hr := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift C) Z hZ
  have hw := ((rightFibrationPointwiseEquivalence_tfae m hq hr).out 1 3).1 hm
  exact (hasInverse_sectionSpaceRestriction_baseChange f p i hf).trans
    ((sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence m hw (𝟙 _) i).trans
      ((MarkedSSet.coefficientRestriction_iff_sectionSpace i (𝟙 _) (catInfinity.lift C) Z hZ).symm.trans
        (MarkedSSet.coefficientRestriction_iff j Z hZ (catInfinity.lift C))))

/-- The standard marked unstraightening of the supplied categorical
classifier, pulled back along the literal diagram. -/
abbrev cartesianClassifierPullback {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) : MarkedSSetOver S :=
  (Over.pullback (MarkedSSet.sharp.map (p ≫ catInfinity.oppositeIso.hom))).obj
    ambientMarkedUniversalProjection

/-- Classification of the given marked fibration by the specified diagram,
via Cartesian equivalences over the given base. -/
@[expose] def CartesianFibrationClassifiedBy {S : SSet.{u + 1}}
    (Z : MarkedSSetOver S) (p : S ⟶ catInfinity.{u}.op) : Prop :=
  Relation.EqvGen (fun X Y : MarkedSSetOver S ↦ ∃ f : X ⟶ Y, MarkedSSet.IsCartesianEquivalence f)
    Z (cartesianClassifierPullback p)

/-- A marked object with a Cartesian equivalence to the classifier pullback is classified by
the diagram. -/
theorem cartesianFibrationClassifiedBy_of_isCartesianEquivalence {S : SSet.{u + 1}}
    {Z : MarkedSSetOver S} {p : S ⟶ catInfinity.{u}.op} (f : Z ⟶ cartesianClassifierPullback p)
    (hf : MarkedSSet.IsCartesianEquivalence f) : CartesianFibrationClassifiedBy Z p :=
  Relation.EqvGen.rel _ _ ⟨f, hf⟩

/-- A coefficient comparison for each Cartesian classification. It relates
the representable right fibration of every small coefficient to the
coefficient cotensor right fibration of the classified marked object. -/
@[expose] def CartesianClassifierCoefficientProvider : Prop :=
  ∀ {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S),
    MarkedSSet.markedAnodyne.rlp Z.hom → CartesianFibrationClassifiedBy Z p →
      CartesianClassifierCoefficientComparison p Z

/-- The categorical limit criterion for the supplied classifier follows
from its coefficient right-fibration comparison. -/
theorem isColimitDiagram_iff_cartesianSectionRestriction_of_provider
    (provider : CartesianClassifierCoefficientProvider.{u})
    {K : SSet.{u + 1}} (p : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver (simplicialRightCone K)) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    IsColimitDiagram p ↔ categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
      (MarkedSSet.sharpDiagramRestriction (simplicialRightConeDiagram.app K) (𝟙 _)) Z) :=
  isColimitDiagram_iff_cartesianSectionRestriction_of_coefficientComparison p Z hZ (provider p Z hZ hp)


/-- HTT Proposition 3.3.3.1 in the printed variance, conditional on the
coefficient provider. The left-hand side is the limit cone after opposition.
The right-hand side is the literal restriction into sections of the marked
pullback along the original inclusion. -/
theorem isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction_of_provider
    (provider : CartesianClassifierCoefficientProvider.{u})
    {K : SSet.{u + 1}} (p : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver (simplicialRightCone K)) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    IsLimitDiagram (oppositeCoconeDiagram p) ↔ categoricalEquivalences
      (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z).hom :=
  (isColimitDiagram_iff_isLimitDiagram_opposite p).symm.trans
    ((isColimitDiagram_iff_cartesianSectionRestriction_of_provider provider p Z hZ hp).trans
      (MarkedSSet.categoricalEquivalences_markedSectionRestriction_iff _ _).symm)


end

end HigherToposTheory
