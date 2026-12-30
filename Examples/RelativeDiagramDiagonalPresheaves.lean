module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalPresheaves
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.PresheafConnectivity
import all Examples.CompactArrowPointComma

/-! Restriction to the fixed diagonal of the actual compact comma is an equivalence
of presheaf categories and carries the moving empty-to-point pointed family. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S.op spaces.{0} := curry (snd S.op X ≫ baseChange)
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let P := diagonal.obj (relativeDiagramCoreSimplicialProducts
        (opFunctor.map (pullback.snd pointedSpacesProjection (uncurry R))) hQ)
      let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq.1)
      let r := relativeDiagramCoreDiagonalPresheafRestriction hq.1
      categoricalEquivalences r ∧
      ∃ (w : P.op ⟶ simplicialUndercategory (onePointSpaceVertex.{0})) (l : P.op ⟶ D.op ⊗ X),
        IsPullback w l pointedSpacesProjection (uncurry (R ≫ (pre q).app spaces.{0} ≫ r)) := by
  intro S X R
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction hq.1,
    exists_parameterizedRelativeCoreDiagonal_pointedRestriction q hq.1 R⟩

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let X := (Δ[2] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S spaces.{0} :=
      curry (snd S X ≫ stdSimplex.σ (1 : Fin 2) ≫ baseChange)
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let r := relativeDiagramCoreDiagonalPresheafRestriction hq.1
      let b := R ≫ (pre q).app spaces.{0}
      ∃ (c : simplicialRightCone X ⟶ functorSimplicialSet J spaces.{0})
        (l : simplicialLeftCone X ⟶ functorSimplicialSet J spaces.{0}),
        simplicialRightConeDiagram.app X ≫ (c ≫ r) = b ≫ r ∧
        simplicialLeftConeDiagram.app X ≫ (l ≫ r) = b ≫ r ∧
        IsColimitDiagram (c ≫ r) ∧ IsLimitDiagram (l ≫ r) ∧
        (∀ j : J _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex j spaces.{0})) ∧
        (∀ j : J _⦋0⦌, IsLimitDiagram (l ≫ evalAtVertex j spaces.{0})) := by
  intro S X R
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro r b
  let : FunctorToTypes.Small.{0} X := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  obtain ⟨c, hcb, hc⟩ := exists_colimitDiagram_functorSpaces b
  obtain ⟨l, hlb, hl⟩ := presheaves.exists_limitDiagram_functorSpaces b
  have hc' := (isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff hq.1 c).2 hc
  have hl' := (isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff hq.1 l).2 hl
  refine ⟨c, l, ?_, ?_, hc', hl', ?_, ?_⟩
  · rw [← Category.assoc, hcb]
  · rw [← Category.assoc, hlb]
  · exact (pointwise_isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff hq.1 c).1
      ((isColimitDiagram_functorSpaces_iff (c ≫ r)).1 hc')
  · exact (pointwise_isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff hq.1 l).1
      ((presheaves.isLimitDiagram_functorSpaces_iff (l ≫ r)).1 hl')
