module

import HigherToposTheory.Chapter4.RelativeColimitEquivalence

/-!
Narrow-import checks for HTT Remark 4.3.1.2. The module alone exports both assertions and the
homotopy-pullback property of the strict square of undercategories, and the counterexample
for a base that is not a quasicategory.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u

-- Over an ∞-category the two characterizations of a relative colimit agree.
example {K C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) [InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) ↔
      IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := p ≫ f) p (𝟙 _) f (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
          (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f) (p ≫ f)
          (simplicialJoinInl K Δ[0]) (𝟙 D) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f)
          (simplicialJoinInl K Δ[0] ≫ p) (𝟙 K) f (by simp)) :=
  (isPRelativeColimitDiagram_iff_isCategoricalEquivalence f p).symm.trans
    (isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian f p)

example : List Lean.Name :=
  [``trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences,
    ``isPRelativeColimitDiagram_iff_isCategoricalEquivalence,
    ``isPRelativeColimitDiagram_iff_categoricalEquivalences,
    ``isJoyalHomotopyCartesian_relativeSimplicialUndercategory,
    ``isJoyalHomotopyCartesian_simplicialUndercategory_iff_categoricalEquivalences,
    ``isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian,
    ``not_isLeftFibration_simplicialUndercategoryProjection_horn_two_one]
