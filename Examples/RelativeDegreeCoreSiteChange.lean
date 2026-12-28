module

import HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The original moving compact comma has its whole relative degree-core
diagram pulled back over the independent walking-arrow parameter. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let X := (Δ[1] : SSet.{1})
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let hQ : IsCartesianFibration (opFunctor.map (q ▷ X)) :=
        isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let hq' : IsCartesianFibration (opFunctor.map q) := hq.1
      Nonempty (relativeDiagramDegreeCoresOverOpposite hQ ≅
        relativeDiagramDegreeCoresOverOpposite hq' ⋙
          Over.pullback (opFunctor.map (opFunctor.map (fst S X)))) := by
  intro S X
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, ⟨parameterizedPresheafIndexDegreeCoresIso hq.1⟩⟩
