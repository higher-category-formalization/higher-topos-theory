module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.LocalicEnvelopeAlgebraicComparison
import HigherToposTheory.Chapter7.InfinityToposPoints

/-! # Tests of the finite localic envelope comparison in HTT Remark 6.3.6.9 -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalicAlgebraicComparison
open HigherToposTheory.LocalicEnvelopeAlgebraicComparison
open scoped Simplicial

namespace HigherToposTheory.Examples.LocalicEnvelopeAlgebraicComparison

noncomputable section

/-! ### 1. Unconditional `2`-localic envelope wiring on `spaces.{0}` (`𝒮`) -/

/-- The ∞-topos of spaces `𝒮` unconditionally admits a `2`-localic envelope `Y` for `τ≤1 𝒮` and
an algebraic canonical geometric morphism `f : 𝒮 → Y` inducing equivalences on `τ≤1`. -/
example :
    let : (truncatedObjects 1 spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsLocalic.{0, 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{1}) ⟶ (truncatedObjects 1 spaces.{0} : SSet.{1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{0, 1} spaces.{0} Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367
    isInfinityTopos_spaces.{0} satisfiesCorollary6367_spaces.{0}

/-- Every `n`-localic ∞-topos `X : SSet.{1}` (for arbitrary finite `n : ℕ`, including `n ≥ 3`)
unconditionally admits a `2`-localic envelope `Y` for `τ≤1 X` and an algebraic canonical geometric
morphism `f : X → Y` inducing equivalences on `τ≤1`. -/
example {X : SSet.{1}} {n : ℕ} (hX : IsLocalic.{0, 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsLocalic.{0, 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{1}) ⟶ (truncatedObjects 1 X : SSet.{1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{0, 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional hX

/-! ### 2. Finite `m ≤ n` envelope pushforward (`m = 2 ≤ n = 3` on `τ≤2 𝒮`) -/

/-- For the `3`-topos `X = τ≤2 𝒮`, `exists_nLocalicEnvelopePushforward` produces a `2`-localic
`3`-topos `Y` (`IsNLocalic 2 3 Y`) and a canonical geometric pushforward `X ⟶ Y` inducing an
equivalence on `1`-truncated objects. -/
example :
    let X : SSet.{1} := (truncatedObjects (((3 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1})
    let : X.Quasicategory := fullSubcategory_quasicategory _
    let : (truncatedObjects (((2 : ℕ) : ℤ) - 1) X : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsNLocalic.{0, 1} 2 3 Y)
      (e : (truncatedObjects (((2 : ℕ) : ℤ) - 1) Y : SSet.{1}) ⟶
        (truncatedObjects (((2 : ℕ) : ℤ) - 1) X : SSet.{1}))
      (_ : categoricalEquivalences e)
      (g : X ⟶ Y) (hg : IsGeometricPushforward g),
      categoricalEquivalences (truncatedObjectsMap g (((2 : ℕ) : ℤ) - 1)
        (hg.isTruncatedObject_map
          (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 3).admitsFiniteColimits_op _)) := by
  obtain ⟨Y, hY, e, he, g, hg, -, hEq, -⟩ :=
    exists_nLocalicEnvelopePushforward (by omega : 2 ≤ 3)
      (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 3)
  exact ⟨Y, hY, e, he, g, hg, hEq⟩

end

end HigherToposTheory.Examples.LocalicEnvelopeAlgebraicComparison
