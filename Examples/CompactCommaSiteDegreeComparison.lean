module

import HigherToposTheory.Chapter7.CompactCommaSiteDegreeComparison
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents

/-! Test all degrees on the empty-to-point map of spaces with a three-point target. -/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let T := (Δ[1] : SSet.{1})
    let i : T ⟶ spaces.{0} := SSet.yonedaEquiv.symm (spacesEdgeOfHom
      (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))).edge
    let F := spaces.ofKan (discreteKan (Fin 3))
    let p := pullback.snd (compactArrowPointCommaBase spaces.{0} F) i
    ∃ (χ : T.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ T.op),
      ∃ hq : ClassifiesLargeCocartesianFibration q χ,
      (∀ n : ℕ, CartesianFibrationsEquivalent (relativeDiagramCoreBase (opFunctor.map q) Δ[n])
        (relativeDiagramCoreBase (pullback.snd p (opFunctorCompOpFunctorIso.app T).hom) Δ[n])) ∧
      ∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d)
        ((Over.pullback ((opFunctorCompOpFunctorIso.app T.op).hom ≫ opFunctor.map i)).obj
          ((relativeDiagramDegreeCoresOverOpposite
            (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F)).obj d)) := by
  intro T i F p
  obtain ⟨χ, J, q, hp, hq, -⟩ := exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F i
  exact ⟨χ, J, q, hq, cartesianFibrationsEquivalent_oppositeSiteDegreeCore hp hq,
    compactCommaSiteDegreeZigzag isInfinityTopos_spaces F i hp hq⟩
