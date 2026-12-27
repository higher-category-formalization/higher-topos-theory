module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalPresheafAdjunction
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all Examples.CompactArrowPointComma

/-! The identity realization on the actual compact comma's fixed diagonal
gives a realization back on the original index. Its readback recovers the
literal restriction of the moving empty-to-point presheaf family. -/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.LeftExactInfinityCategories (isLeftExact_id)
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S spaces.{0} := curry (snd S X ≫ baseChange)
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq.1)
      let A := functorSimplicialSet D.op spaces.{0}
      let r := relativeDiagramCoreDiagonalPresheafRestriction hq.1
      ∃ i : A ⟶ functorSimplicialSet J spaces.{0},
        SimplicialMap.IsFullyFaithful i ∧ IsLeftExact i ∧
        AreHomotopic (i ≫ r) (𝟙 A) ∧
        AreHomotopic ((R ≫ (pre q).app spaces.{0} ≫ r) ≫ i)
          (R ≫ (pre q).app spaces.{0}) := by
  intro S X R
  obtain ⟨χ, J, q, -, hq, -⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro D A r
  let : A.Quasicategory := functorSimplicialSet_quasicategory D.op spaces.{0}
  let d : X ⟶ A := R ≫ (pre q).app spaces.{0} ≫ r
  have hId : SimplicialMap.IsFullyFaithful (𝟙 A) :=
    categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso _)
  have hd : AreHomotopic (d ≫ 𝟙 A) d := by
    rw [Category.comp_id]
    exact AreHomotopic.refl d
  exact exists_relativeDiagramCoreDiagonal_realization_toOriginal hq.1 (𝟙 A) d R hId
    (isLeftExact_id A) hd
