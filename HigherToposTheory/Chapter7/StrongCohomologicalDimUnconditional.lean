module

public import HigherToposTheory.Chapter7.GerbeObstructionConstruction
public import HigherToposTheory.Chapter7.StrongCohomologicalDimBridge

/-!
# Strong and abelian cohomological dimension without the gerbe obstruction hypothesis (HTT Remark 7.2.2.19)

[HTT Remark 7.2.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748) (Lurie, *Higher
Topos Theory*, April 9, 2017, printed p. 730) says that for small `n` some authors require a
stronger vanishing condition than Definition 7.2.2.18, one which also covers nonabelian coefficient
systems, and that with the appropriate modifications Theorem 7.2.2.29 remains valid for `n < 2`.

The Book models the stronger condition by
`LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE`: every `k`-gerbe with `k ≥ n` has a
global section. `HigherToposTheory.Chapter7.StrongCohomologicalDimBridge` compares it with the
literal Definition 7.2.2.18 (`AbelianSheafCohomology.HasAbelianCohomologicalDimensionLE`) in the
degrees `n ≥ 2`, `n = 1` and `n = 0`, each time assuming `GerbeObstructionClasses X t`.
`IsInfinityTopos.gerbeObstructionClasses` now proves that hypothesis for every `∞`-topos. This
module applies it, so the comparisons below carry no hypothesis beyond the `∞`-topos and its final
object.

## Main results

- `hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_unconditional`: for
  `n ≥ 2` the strong condition and Definition 7.2.2.18 agree.
- `hasStrongCohomologicalDimLE_one_iff_unconditional` and
  `hasStrongCohomologicalDimLE_one_iff_gerbe1_and_abelianTwo_unconditional`: for `n = 1` the strong
  condition is Definition 7.2.2.18 together with the existence of global sections of `1`-gerbes.
- `hasStrongCohomologicalDimLE_zero_iff_unconditional`: for `n = 0` it is Definition 7.2.2.18
  together with the existence of global sections of `0`-gerbes and of `1`-gerbes.
- `hasTruncatedSectionProperty_iff_hasAbelianCohomologicalDimensionLE`,
  `hasTruncatedSectionProperty_one_iff` and `hasTruncatedSectionProperty_zero_iff`: the condition of
  Theorem 7.2.2.29, that every `n`-connective truncated object has a global section, in the same
  three ranges. For `n ≥ 2` this is Theorem 7.2.2.29 for the literal Definition 7.2.2.18. For
  `n = 1` and `n = 0` it is the modified statement of the remark, with the gerbe conditions as the
  modification.

## Scope

The conditions on `0`-gerbes and `1`-gerbes are stated as existence of global sections. The remark
describes them as vanishing of cohomology with coefficient systems defined up to inner
automorphisms, as in Giraud. That description needs the classification of bands and gerbes in an
arbitrary `∞`-topos, which is not in the Book, so the ledger row for Remark 7.2.2.19 stays
`planned`.
-/

public section

open CategoryTheory MonoidalCategory SSet
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.StrongCohomologicalDimBridge

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-- **HTT Remark 7.2.2.19 against Definition 7.2.2.18, `n ≥ 2`.** In every `∞`-topos `X` with final
object `t` and for every `n ≥ 2`, every `k`-gerbe with `k ≥ n` has a global section if and only if
`X` has cohomological dimension `≤ n` in the sense of Definition 7.2.2.18. -/
theorem hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_unconditional
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n) :
    HasStrongCohomologicalDimLE X t n ↔
      HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) :=
  hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le hX ht hn
    (hX.gerbeObstructionClasses ht)

/-- **HTT Remark 7.2.2.19 against Definition 7.2.2.18, `n = 1`.** In every `∞`-topos `X` with
final object `t`, every `k`-gerbe with `k ≥ 1` has a global section if and only if every `1`-gerbe
has a global section and `X` has cohomological dimension `≤ 1` in the sense of Definition
7.2.2.18. -/
theorem hasStrongCohomologicalDimLE_one_iff_unconditional
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasStrongCohomologicalDimLE X t 1 ↔
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) :=
  hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses hX ht
    (hX.gerbeObstructionClasses ht)

/-- The `n = 1` comparison with cohomological dimension `≤ 2` in place of `≤ 1`: global sections of
all `1`-gerbes already give the vanishing of `H²`. -/
theorem hasStrongCohomologicalDimLE_one_iff_gerbe1_and_abelianTwo_unconditional
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasStrongCohomologicalDimLE X t 1 ↔
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((2 : ℕ) : WithBot ℕ) :=
  hasStrongCohomologicalDimLE_one_iff_gerbe1_and_abelianTwo hX ht
    (hX.gerbeObstructionClasses ht)

/-- **HTT Remark 7.2.2.19 against Definition 7.2.2.18, `n = 0`.** In every `∞`-topos `X` with
final object `t`, every gerbe has a global section if and only if every `0`-gerbe and every
`1`-gerbe has a global section and `X` has cohomological dimension `≤ 0` in the sense of
Definition 7.2.2.18. -/
theorem hasStrongCohomologicalDimLE_zero_iff_unconditional
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasStrongCohomologicalDimLE X t 0 ↔
      (∀ x : X _⦋0⦌, IsGerbe 0 x → Nonempty (Edge t x)) ∧
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) :=
  hasStrongCohomologicalDimLE_zero_iff_of_gerbeObstructionClasses hX ht
    (hX.gerbeObstructionClasses ht)

/-- **HTT Theorem 7.2.2.29 for the literal Definition 7.2.2.18.** In every `∞`-topos `X` with final
object `t` and for every `n ≥ 2`, every `n`-connective truncated object has a global section if and
only if `X` has cohomological dimension `≤ n`. -/
theorem hasTruncatedSectionProperty_iff_hasAbelianCohomologicalDimensionLE
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n) :
    HasTruncatedSectionProperty X t n ↔
      HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) :=
  (hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty hX ht n).symm.trans
    (hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_unconditional hX ht hn)

/-- **HTT Theorem 7.2.2.29 modified for `n = 1` (Remark 7.2.2.19).** In every `∞`-topos `X` with
final object `t`, every `1`-connective truncated object has a global section if and only if every
`1`-gerbe has a global section and `X` has cohomological dimension `≤ 1`. -/
theorem hasTruncatedSectionProperty_one_iff
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasTruncatedSectionProperty X t 1 ↔
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) :=
  (hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty hX ht 1).symm.trans
    (hasStrongCohomologicalDimLE_one_iff_unconditional hX ht)

/-- **HTT Theorem 7.2.2.29 modified for `n = 0` (Remark 7.2.2.19).** In every `∞`-topos `X` with
final object `t`, every `0`-connective truncated object has a global section if and only if every
`0`-gerbe and every `1`-gerbe has a global section and `X` has cohomological dimension `≤ 0`. -/
theorem hasTruncatedSectionProperty_zero_iff
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasTruncatedSectionProperty X t 0 ↔
      (∀ x : X _⦋0⦌, IsGerbe 0 x → Nonempty (Edge t x)) ∧
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) :=
  (hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty hX ht 0).symm.trans
    (hasStrongCohomologicalDimLE_zero_iff_unconditional hX ht)

end HigherToposTheory.StrongCohomologicalDimBridge
