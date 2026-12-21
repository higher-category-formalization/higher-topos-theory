module

public import HigherToposTheory.Chapter4.StrictKanSquareSections
public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter3.PointedSpacesComparisonIso
public import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter4.StrictKanSquareSections
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison

/-!
# Strict pullbacks of Kan complexes are pullbacks in spaces

A commutative square of Kan complexes defines a square in `spaces`, the simplicial nerve of
the simplicial category of Kan complexes (`strictKanSquareNerve`). If the square is a strict
pullback and its right leg is a Kan fibration, this square in `spaces` is a pullback square
(`isPullbackSquare_strictKanSquareNerve`). This is the case of the shape `Λ²₂` of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for the
simplicial category of Kan complexes: the strict pullback of a cospan with a fibration leg is
its homotopy pullback.

The book proves Theorem 4.2.4.1 through Proposition 4.2.4.4 on diagram categories. Here the
limit is tested instead with the section criterion of Corollary 3.3.3.3
(`isLimitDiagram_iff_pointedSectionRestriction`). The pullback of pointed spaces along a strict
Kan diagram is classified by the relative nerve of the objectwise opposite diagram
(`strictKanDiagram_relativeNerve_classifies`, the comparison of
`Chapter5/CompactOpenSpaces.lean` for an arbitrary strict Kan diagram). The sections of that
relative nerve are computed in `HigherToposTheory.Chapter4.StrictKanSquareSections`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

section Classification

variable {C : Type u} [SmallCategory C]

private abbrev oppositeBase (C : Type u) [SmallCategory C] :
    liftOpposite.obj (nerve C).op ≅ UL.obj (nerve C) :=
  SSet.opFunctorCompOpFunctorIso.app (UL.obj (nerve C))

private abbrev oppositeTransport (C : Type u) [SmallCategory C] :
    Over (nerve C).op ⥤ Over (UL.obj (nerve C)) :=
  Over.post liftOpposite ⋙ Over.map (oppositeBase C).hom

private def relativeNerveSourceIso (F : C ⥤ SSet.{u}) :
    Over.mk (UL.map (relativeNerveProjection F)) ≅
      (oppositeTransport C).obj (Over.mk (SSet.opFunctor.map (relativeNerveProjection F))) := by
  refine Over.isoMk (SSet.opFunctorCompOpFunctorIso.app (UL.obj (relativeNerve F))).symm ?_
  change (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
    (SSet.opFunctor.map (SSet.opFunctor.map (UL.map (relativeNerveProjection F))) ≫
      (SSet.opFunctorCompOpFunctorIso.app _).hom) = _
  let j := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let r := UL.map (relativeNerveProjection F)
  have hn : SSet.opFunctor.map (SSet.opFunctor.map r) ≫ (j.app _).hom = (j.app _).hom ≫ r :=
    j.hom.naturality r
  rw [hn]
  exact Iso.inv_hom_id_assoc (j.app (UL.obj (relativeNerve F))) r

set_option backward.isDefEq.respectTransparency false in
private def strictPointedTargetIso (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    (oppositeTransport C).obj (ordinaryOppositeUnstraightening (F ⋙ SSet.opFunctor)) ≅
      Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF)) := by
  let t := strictKanDiagramPointedLeftComparison F hF
  letI := isIso_strictKanDiagramPointedLeftComparison F hF
  refine Over.isoMk (asIso t) ?_
  change t ≫ pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF) = _
  rw [strictKanDiagramPointedLeftComparison_projection]
  rfl

private def strictKanDiagramComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    Over.mk (UL.map (relativeNerveProjection (F ⋙ SSet.opFunctor))) ⟶
      Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF)) :=
  (relativeNerveSourceIso (F ⋙ SSet.opFunctor)).hom ≫
    (oppositeTransport C).map (relativeNerveToCoherentUnstraightening (F ⋙ SSet.opFunctor)) ≫
    (strictPointedTargetIso F hF).hom

private theorem leftFibrations_uliftFunctor_map {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p) : leftFibrations (UL.map p) := by
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (UL.map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

/-- The pullback of pointed spaces along the actual spaces-valued nerve of a strict Kan
diagram is classified by the lifted relative nerve of the objectwise opposite diagram. -/
theorem strictKanDiagram_relativeNerve_classifies (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection (F ⋙ SSet.opFunctor))))
      (Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF))) := by
  have hFop : ∀ a, ((F ⋙ SSet.opFunctor).obj a).KanComplex := fun a ↦ by
    let : (F.obj a).KanComplex := hF a
    exact inferInstanceAs (F.obj a).op.KanComplex
  apply LeftFibrationCovariantZigzag.of_vertexFibres (strictKanDiagramComparison F hF)
  · exact leftFibrations_uliftFunctor_map (leftFibrations_relativeNerveProjection _ hFop)
  · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  · intro v
    have hw := geometric_liftOpposite_vertexFiberMap
      (relativeNerveToCoherentUnstraightening (F ⋙ SSet.opFunctor))
      (relativeNerveToCoherentUnstraightening_pointwise _ hFop) (oppositeBase C) v
    change simplicialGeometricWeakEquivalences
      (((Over.pullback v).map (strictKanDiagramComparison F hF)).left)
    rw [strictKanDiagramComparison, Functor.map_comp, Functor.map_comp, Over.comp_left,
      Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact hw

end Classification

section Sections

/-- Restricting sections over a composite base diagram is computed by the pullback of the
fibration along the second map. -/
private theorem sectionRestriction_iff_comp {E S T B A : SSet.{u}} {p : E ⟶ S}
    (hp : leftFibrations p) (N : T ⟶ S) (β : B ⟶ T) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (β ≫ N)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd p N) β) := by
  have hq : leftFibrations (pullback.snd p N) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p N) hp
  rw [sectionRestriction_iff_baseChange hp (β ≫ N) i, sectionRestriction_iff_baseChange hq β i]
  have hr : leftFibrations (pullback.snd (pullback.snd p N) β) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq
  let e : Over.mk (pullback.snd p (β ≫ N)) ≅ Over.mk (pullback.snd (pullback.snd p N) β) :=
    Over.isoMk (pullbackLeftPullbackSndIso p N β).symm (by simp)
  exact (LeftFibrationCovariantZigzag.of_iso e hr).sectionRestriction_iff (𝟙 B) i

/-- Lifting to the next universe preserves and reflects the homotopy equivalence of a
section restriction, with the shapes identified by isomorphisms. -/
private theorem hasSimplicialHomotopyInverse_uliftSectionRestriction_iff {A B X Y : SSet.{u}}
    {A' B' : SSet.{u + 1}} (i : A ⟶ B) {p : X ⟶ Y} (hp : leftFibrations p) (g : B ⟶ Y)
    (a : UL.obj A ≅ A') (b : UL.obj B ≅ B') (i' : A' ⟶ B')
    (hi : UL.map i ≫ b.hom = a.hom ≫ i') :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i' (UL.map p) (b.inv ≫ UL.map g)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i p g) := by
  let y := Iso.refl (UL.obj Y)
  have hg : UL.map g ≫ y.hom = b.hom ≫ (b.inv ≫ UL.map g) := by simp [y]
  have hsq := uliftSectionSpaceIso_restriction.{u, u + 1} i p g a b y i' _ hi hg
  have hq : leftFibrations (UL.map p ≫ y.hom) :=
    leftFibrations.comp_mem _ _ (leftFibrations_uliftFunctor_map hp) (leftFibrations.of_isIso _)
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace (UL.map p ≫ y.hom) (b.inv ≫ UL.map g)).KanComplex :=
    kanComplex_sectionSpace_left hq _
  let : (sectionSpace (UL.map p ≫ y.hom) (i' ≫ b.inv ≫ UL.map g)).KanComplex :=
    kanComplex_sectionSpace_left hq _
  let r := sectionSpaceRestriction i p g
  change HasSimplicialHomotopyInverse
    (sectionSpaceRestriction i' (UL.map p ≫ y.hom) (b.inv ≫ UL.map g)) ↔ _
  rw [← geometric_iff_homotopyInverse, ← geometric_iff_homotopyInverse r,
    ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} r,
    ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (UL.map r)
      (uliftSectionSpaceIso.{u, u + 1} p (i ≫ g) a y (i' ≫ b.inv ≫ UL.map g) (by
        rw [Functor.map_comp, Category.assoc, hg, ← Category.assoc, hi, Category.assoc])).hom]
  change _ ↔ simplicialGeometricWeakEquivalences (UL.map (sectionSpaceRestriction i p g) ≫ _)
  rw [hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

end Sections

/-- The universe lift of the left cone on `Λ²₂`, identified with the left cone on `Λ²₂` in the
next universe. -/
private def liftedHornConeIso :
    UL.obj (simplicialLeftCone (Λ[2, 2] : SSet.{u})) ≅
      simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) :=
  liftLeftConeIso.{u, u + 1} (Λ[2, 2] : SSet.{u}) ≪≫
    simplicialLeftConeFunctor.mapIso (uliftHornIso.{u, u + 1} 2 2)

private theorem liftedHornConeIso_inclusion :
    UL.map (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫ liftedHornConeIso.hom =
      (uliftHornIso.{u, u + 1} 2 2).hom ≫
        simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) := by
  rw [liftedHornConeIso, Iso.trans_hom, ← Category.assoc, liftLeftConeIso_inclusion]
  exact (simplicialLeftConeDiagram.naturality (uliftHornIso.{u, u + 1} 2 2).hom).symm

/-- The chart of the left cone on `Λ²₂` in the universe of spaces on the lifted nerve of the
square poset, sending the cone point to `(0, 0)`. -/
def liftedSquareConeChart :
    simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) :=
  liftedHornConeIso.inv ≫ UL.map squareConeChart

/-- On `Λ²₂` the lifted chart is the lift of the inclusion of the cospan into the square. -/
theorem liftedSquareConeChart_base :
    simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedSquareConeChart =
      (uliftHornIso.{u, u + 1} 2 2).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion) := by
  have hi : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedHornConeIso.inv =
      (uliftHornIso.{u, u + 1} 2 2).inv ≫
        UL.map (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) := by
    rw [Iso.comp_inv_eq, Category.assoc, liftedHornConeIso_inclusion, Iso.inv_hom_id_assoc]
  have h := congrArg (· ≫ UL.map squareConeChart) hi
  simp only [Category.assoc, ← Functor.map_comp] at h
  rw [squareConeChart_base] at h
  exact h

/-- The lifted chart sends the cone point to `(0, 0)`. -/
theorem liftedSquareConeChart_apex :
    simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedSquareConeChart =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (SSet.const (nerveEquiv.symm (⟨(0, 0)⟩ : SquarePoset.{u}))) := by
  have h₁ := uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ (Λ[2, 2] : SSet.{u})
  have h₂ := simplicialLeftConePoint.naturality (uliftHornIso.{u, u + 1} 2 2).hom
  have h : UL.map (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})) ≫ liftedHornConeIso.hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) := by
    change UL.map (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})) ≫
      (liftLeftConeIso.{u, u + 1} (Λ[2, 2] : SSet.{u})).hom ≫
        simplicialLeftConeFunctor.map (uliftHornIso.{u, u + 1} 2 2).hom = _
    rw [← Category.assoc]
    erw [h₁]
    exact (Category.assoc _ _ _).trans (congrArg ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ ·)
      (h₂.symm.trans (Category.id_comp _)))
  have hi : simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedHornConeIso.inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})) := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have h' := congrArg (· ≫ UL.map squareConeChart) hi
  simp only [Category.assoc, ← Functor.map_comp] at h'
  rw [squareConeChart_apex] at h'
  exact h'

/-- **Strict pullbacks of Kan complexes are limits in spaces (cone form).** The cone in `spaces`
on `Λ²₂` given by a strict diagram of Kan complexes on the square poset is a limit cone when
the diagram is a strict pullback whose right leg `g₁` is a Kan fibration. -/
theorem isLimitDiagram_strictKanSquare (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂)) [Fibration (H.map g₁)] :
    IsLimitDiagram (liftedSquareConeChart ≫ strictKanDiagramNerve H hH) := by
  refine (isLimitDiagram_iff_pointedSectionRestriction (K := (Λ[2, 2] : SSet.{u + 1}))
    (liftedSquareConeChart ≫ strictKanDiagramNerve H hH)).2 ?_
  rw [sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection]
  refine ((strictKanDiagram_relativeNerve_classifies H hH).sectionRestriction_iff _ _).1 ?_
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction _
    (UL.map (relativeNerveProjection (H ⋙ SSet.opFunctor))) (liftedHornConeIso.inv ≫ UL.map _))
  have hHop : ∀ a, ((H ⋙ SSet.opFunctor).obj a).KanComplex := fun a ↦ by
    let : (H.obj a).KanComplex := hH a
    exact inferInstanceAs (H.obj a).op.KanComplex
  rw [hasSimplicialHomotopyInverse_uliftSectionRestriction_iff _
    (leftFibrations_relativeNerveProjection _ hHop) _ _ _ _ liftedHornConeIso_inclusion]
  let : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have : Fibration ((H ⋙ SSet.opFunctor).map g₁) :=
    (HomotopicalAlgebra.fibration_iff _).2
      (fibrations_opFunctor_map ((HomotopicalAlgebra.fibration_iff _).1 inferInstance))
  exact hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction (H ⋙ SSet.opFunctor)
    hHop f₁ f₂ g₁ g₂ (hpb.map SSet.opFunctor)

/-- **Strict pullbacks of Kan complexes are pullbacks in spaces.** The square in `spaces` given
by a strict diagram of Kan complexes on the square poset is a pullback square when the
diagram is a strict pullback whose right leg is a Kan fibration. -/
theorem isPullbackSquare_strictKanDiagram (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂)) [Fibration (H.map g₁)] :
    IsPullbackSquare (horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
      strictKanDiagramNerve H hH) := by
  rw [IsPullbackSquare, Iso.hom_inv_id_assoc]
  exact isLimitDiagram_strictKanSquare H hH f₁ f₂ g₁ g₂ hpb

/-! ### Commutative squares of Kan complexes -/

/-- The diagram on the square poset of a diagram on `[1] × [1]` given in two stages. -/
private def squarePosetDiagram {D : Type*} [Category D] (G : Fin 2 ⥤ Fin 2 ⥤ D) :
    SquarePoset.{u} ⥤ D where
  obj p := (G.obj p.down.1).obj p.down.2
  map {p q} h := (G.map (homOfLE (leOfHom h).1)).app p.down.2 ≫
    (G.obj q.down.1).map (homOfLE (leOfHom h).2)
  map_id p := by
    rw [show (homOfLE (leOfHom (𝟙 p)).1 : p.down.1 ⟶ p.down.1) = 𝟙 _ from Subsingleton.elim _ _,
      show (homOfLE (leOfHom (𝟙 p)).2 : p.down.2 ⟶ p.down.2) = 𝟙 _ from Subsingleton.elim _ _]
    simp
  map_comp {p q r} h h' := by
    rw [show (homOfLE (leOfHom (h ≫ h')).1 : p.down.1 ⟶ r.down.1) =
        homOfLE (leOfHom h).1 ≫ homOfLE (leOfHom h').1 from Subsingleton.elim _ _,
      show (homOfLE (leOfHom (h ≫ h')).2 : p.down.2 ⟶ r.down.2) =
        homOfLE (leOfHom h).2 ≫ homOfLE (leOfHom h').2 from Subsingleton.elim _ _]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← Category.assoc ((G.obj q.down.1).map _), NatTrans.naturality, Category.assoc]

/-- The diagram on the square poset of a commutative square `fst ≫ f = snd ≫ g`, with
`(0, 0) ↦ P`, `(1, 0) ↦ A`, `(0, 1) ↦ B` and `(1, 1) ↦ S`. -/
def strictSquareDiagram {P A B S : SSet.{u}} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S)
    (g : B ⟶ S) (w : fst ≫ f = snd ≫ g) : SquarePoset.{u} ⥤ SSet.{u} :=
  squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ fst g w.symm :
    ComposableArrows.mk₁ snd ⟶ ComposableArrows.mk₁ f))

section StrictSquare

variable {P A B S : SSet.{u}} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S)
  (w : fst ≫ f = snd ≫ g)

private theorem strictSquareDiagram_map₁ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) :
    (strictSquareDiagram fst snd f g w).map h = fst := by
  simp [strictSquareDiagram, squarePosetDiagram]

private theorem strictSquareDiagram_map₂ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) :
    (strictSquareDiagram fst snd f g w).map h = snd := by
  simp [strictSquareDiagram, squarePosetDiagram]

private theorem strictSquareDiagram_map₃ (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (strictSquareDiagram fst snd f g w).map h = f := by
  simp [strictSquareDiagram, squarePosetDiagram]

private theorem strictSquareDiagram_map₄ (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (strictSquareDiagram fst snd f g w).map h = g := by
  simp [strictSquareDiagram, squarePosetDiagram]

variable [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]

theorem strictSquareDiagram_kanComplex (a : SquarePoset.{u}) :
    ((strictSquareDiagram fst snd f g w).obj a).KanComplex := by
  rcases a with ⟨⟨i, j⟩⟩
  fin_cases i <;> fin_cases j
  · exact inferInstanceAs P.KanComplex
  · exact inferInstanceAs B.KanComplex
  · exact inferInstanceAs A.KanComplex
  · exact inferInstanceAs S.KanComplex

/-- The square in `spaces` of a commutative square of Kan complexes: the actual nerve of the
strict diagram (`strictKanDiagramNerve`), read on `Δ¹ × Δ¹` through the left cone on `Λ²₂`.
The cone point goes to `P` (`liftedSquareConeChart_apex`) and `Λ²₂` to the cospan
`A ⟶ S ⟵ B` (`liftedSquareConeChart_base`). -/
def strictKanSquareNerve : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
  horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
    strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
      (strictSquareDiagram_kanComplex fst snd f g w)

/-- **Strict pullbacks along Kan fibrations are pullbacks in spaces.** A strict pullback square
of Kan complexes whose right leg `f` is a Kan fibration gives a pullback square in the
infinity-category of spaces. This is the `Λ²₂` case of HTT Theorem 4.2.4.1 for spaces. -/
theorem isPullbackSquare_strictKanSquareNerve (h : IsPullback fst snd f g) [Fibration f] :
    IsPullbackSquare (strictKanSquareNerve fst snd f g h.w) := by
  let H := strictSquareDiagram fst snd f g h.w
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  have h₁ := strictSquareDiagram_map₁ fst snd f g h.w f₁
  have h₂ := strictSquareDiagram_map₂ fst snd f g h.w f₂
  have h₃ := strictSquareDiagram_map₃ fst snd f g h.w g₁
  have h₄ := strictSquareDiagram_map₄ fst snd f g h.w g₂
  have : Fibration (H.map g₁) := by
    change Fibration ((strictSquareDiagram fst snd f g h.w).map g₁)
    rwa [h₃]
  refine isPullbackSquare_strictKanDiagram H _ f₁ f₂ g₁ g₂ ?_
  change IsPullback ((strictSquareDiagram fst snd f g h.w).map f₁)
    ((strictSquareDiagram fst snd f g h.w).map f₂) ((strictSquareDiagram fst snd f g h.w).map g₁)
    ((strictSquareDiagram fst snd f g h.w).map g₂)
  rw [h₁, h₂, h₃, h₄]
  exact h

end StrictSquare

end

end HigherToposTheory
