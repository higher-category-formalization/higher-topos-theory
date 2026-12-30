module

public import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFactorizationAdapter
import HigherToposTheory.Chapter6.FiniteLimitCategorySmallColimits

/-!
# Unconditional Pullbacks in `RTop` (HTT Proposition 6.3.4.6)

This module discharges the final remaining hypothesis
`HigherToposTheory.RTopPullbacks.CatInfinityLexAdmitsSmallColimitsHypothesis` (HTT Lemma 6.3.4.4)
from `HigherToposTheory.FiniteLimitColimit.catInfinityLex_admitsSmallColimits`, assembling the
unconditional proof of
[HTT Proposition 6.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=631)
(April 9, 2017, printed pp. 613–615): the ∞-category `RTop` of ∞-topoi and geometric morphisms
admits pullbacks.

* `HigherToposTheory.catInfinityLexAdmitsSmallColimitsHypothesis_of_pr2020`: discharges
  `RTopPullbacks.CatInfinityLexAdmitsSmallColimitsHypothesis` directly from
  `FiniteLimitColimit.catInfinityLex_admitsSmallColimits`.
* `HigherToposTheory.exists_isPullbackSquare_rTop`: unconditional existence of pullback squares in
  `rTop.{u}` for every cospan `(g : X ⟶ Z, f : Y ⟶ Z)` of geometric morphisms.
* `HigherToposTheory.admitsPullbacks_rTop`: **HTT Proposition 6.3.4.6**, unconditional
  `AdmitsPullbacks (rTop.{u} : SSet.{u + 2})`.
-/

public section

open CategoryTheory MonoidalCategory SSet
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Adapter theorem (HTT Lemma 6.3.4.4):** `FiniteLimitColimit.catInfinityLex_admitsSmallColimits`
unconditionally discharges `RTopPullbacks.CatInfinityLexAdmitsSmallColimitsHypothesis.{u}`. -/
theorem catInfinityLexAdmitsSmallColimitsHypothesis_of_pr2020 :
    RTopPullbacks.CatInfinityLexAdmitsSmallColimitsHypothesis.{u} :=
  FiniteLimitColimit.catInfinityLex_admitsSmallColimits

/-- Every cospan `(g : X ⟶ Z, f : Y ⟶ Z)` of geometric morphisms between ∞-topoi admits a
pullback square in `RTop` (`rTop.{u}`). -/
theorem exists_isPullbackSquare_rTop
    {X Y Z : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z) :
    ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (wx : Edge w (toposVertex g.sourceTopos))
      (wy : Edge w (toposVertex f.sourceTopos))
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧
        IsSquareWithSides s wx wy (RTopPullbacks.rTopSide g) (RTopPullbacks.rTopSide f) :=
  RTopPullbacks.exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits
    catInfinityLexAdmitsSmallColimitsHypothesis_of_pr2020 g f

/-- **HTT Proposition 6.3.4.6.** The ∞-category `RTop` of ∞-topoi admits pullbacks. -/
theorem admitsPullbacks_rTop :
    AdmitsPullbacks (rTop.{u} : SSet.{u + 2}) :=
  RTopPullbacks.admitsPullbacks_rTop_of_catInfinityLexAdmitsSmallColimits
    catInfinityLexAdmitsSmallColimitsHypothesis_of_pr2020

end HigherToposTheory
