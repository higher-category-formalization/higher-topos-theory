module

public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.CohomologicalDimensionComparison
public import HigherToposTheory.Chapter7.GerbeObstructionConstruction

/-!
# Homotopy dimension and cohomological dimension (HTT Corollary 7.2.2.30)

HTT Corollary 7.2.2.30 (April 9, 2017 edition, printed p. 736): let `X` be an `∞`-topos. If `X`
has homotopy dimension `≤ n`, then `X` has cohomological dimension `≤ n`. The converse holds
provided that `X` has finite homotopy dimension and `n ≥ 2`.

The first sentence is `IsInfinityTopos.hasCohomologicalDimensionLE`
(`HigherToposTheory.Chapter7.CohomologicalDimension`). The converse was proved in
`HigherToposTheory.Chapter7.CohomologicalDimensionComparison` for the canonical predicate
`HasCohomologicalDimensionLE` of HTT Definition 7.2.2.18 under the explicit hypothesis
`GerbeObstructionClasses X t` (HTT Corollary 7.2.2.27 with Remark 7.2.2.28), and
`HigherToposTheory.Chapter7.GerbeObstructionConstruction` proves that hypothesis in every
`∞`-topos. This module combines the two, so that the corollary carries exactly the printed
hypotheses.

## Main results

- `IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE`: the converse, for
  `n ≥ 2` and finite homotopy dimension.
- `IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE`: the resulting
  equivalence.
- `IsInfinityTopos.hasHomotopyDimensionLE_of_hasAbelianCohomologicalDimensionLE` and
  `IsInfinityTopos.hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE`: the same
  statements for the literal printed form of Definition 7.2.2.18, vanishing of
  `H^k(X; A) = π₀ Map_X(1, K(A, k))` for every `k > n` and every abelian group object `A` of the
  discrete objects (`AbelianSheafCohomology.HasAbelianCohomologicalDimensionLE`).
- `IsInfinityTopos.homotopyDimension_cohomologicalDimension`: both sentences of the corollary in
  one statement.

The bound `n ≥ 2` and finite homotopy dimension are kept as printed. The proof of the converse is
the one on p. 736: Theorem 7.2.2.29 gives a global section of a truncation of an `n`-connective
object, and the finite bound on the homotopy dimension gives a section of the fiber.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.AbelianSheafCohomology (HasAbelianCohomologicalDimensionLE
  hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : SSet.{u + 1}} {t : X _⦋0⦌}

/-- **HTT Corollary 7.2.2.30 (converse).** Let `X` be an `∞`-topos of finite homotopy dimension
with final object `t`, and let `n ≥ 2`. If `X` has cohomological dimension `≤ n` (HTT
Definition 7.2.2.18), then `X` has homotopy dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t) (hCoh : HasCohomologicalDimensionLE X t n) :
    HasHomotopyDimensionLE X t n :=
  hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses ht hn hFin
    (hX.gerbeObstructionClasses ht) hCoh

/-- **HTT Corollary 7.2.2.30 (equivalence for `n ≥ 2`).** Let `X` be an `∞`-topos of finite
homotopy dimension with final object `t`, and let `n ≥ 2`. Then `X` has homotopy dimension `≤ n`
if and only if `X` has cohomological dimension `≤ n` (HTT Definition 7.2.2.18). -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t) :
    HasHomotopyDimensionLE X t n ↔ HasCohomologicalDimensionLE X t n :=
  ⟨hX.hasCohomologicalDimensionLE ht,
    hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE ht hn hFin⟩

section Literal

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-- **HTT Corollary 7.2.2.30 (converse, literal printed Definition 7.2.2.18).** Let `X` be an
`∞`-topos of finite homotopy dimension with final object `t`, and let `n ≥ 2`. If
`H^k(X; A)` vanishes for every `k > n` and every abelian group object `A` of the discrete objects
of `X`, then `X` has homotopy dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_of_hasAbelianCohomologicalDimensionLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t)
    (hCoh : HasAbelianCohomologicalDimensionLE X hX t n) :
    HasHomotopyDimensionLE X t n :=
  hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE ht hn hFin
    ((hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX n).1 hCoh)

/-- **HTT Corollary 7.2.2.30 (equivalence for `n ≥ 2`, literal printed Definition 7.2.2.18).**
Let `X` be an `∞`-topos of finite homotopy dimension with final object `t`, and let `n ≥ 2`.
Then `X` has homotopy dimension `≤ n` if and only if `H^k(X; A)` vanishes for every `k > n` and
every abelian group object `A` of the discrete objects of `X`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t) :
    HasHomotopyDimensionLE X t n ↔ HasAbelianCohomologicalDimensionLE X hX t n :=
  (hX.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE ht hn hFin).trans
    (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX n).symm

end Literal

/-- **HTT Corollary 7.2.2.30.** Let `X` be an `∞`-topos with final object `t`. If `X` has
homotopy dimension `≤ n` (for any `n ≥ -1`, with `⊥` standing for `-1`), then `X` has
cohomological dimension `≤ n`. The converse holds provided that `X` has finite homotopy dimension
and `n ≥ 2`. -/
theorem IsInfinityTopos.homotopyDimension_cohomologicalDimension
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) :
    (∀ n : WithBot ℕ, HasHomotopyDimensionLE X t n → HasCohomologicalDimensionLE X t n) ∧
      (HasFiniteHomotopyDimension X t → ∀ n : ℕ, 2 ≤ n →
        HasCohomologicalDimensionLE X t n → HasHomotopyDimensionLE X t n) :=
  ⟨fun _ ↦ hX.hasCohomologicalDimensionLE ht,
    fun hFin _ hn ↦ hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE ht hn hFin⟩

end HigherToposTheory
