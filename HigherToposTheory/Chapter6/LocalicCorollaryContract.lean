module

public import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
public import HigherToposTheory.Chapter6.LocalicEquivalenceCriterion

/-!
# HTT Corollary 6.3.6.7 in low localic degree, and the Corollary 6.3.6.7 contract

[HTT Corollary 6.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656)
(April 9, 2017, printed p. 638): let `f : X → Y` be a geometric morphism of ∞-topoi such that
`f^*` is fully faithful and essentially surjective on `1`-truncated objects, and such that `X` is
`n`-localic. Then `f` is an equivalence of ∞-topoi.

The localic step `GeometricMorphism.categoricalEquivalences_of_isLocalic_of_essSurj` needs `f^*`
to be essentially surjective on `(n-1)`-truncated objects. For `n ≤ 2` every `(n-1)`-truncated
object is `1`-truncated, so Proposition 6.3.6.6 is not needed and the corollary holds without
further hypotheses (`GeometricMorphism.categoricalEquivalences_of_isLocalic_of_le_two`). For
`n ≥ 3` the Book still proves the corollary only relative to Proposition 6.3.6.6
(`TruncatedEssentialSurjectivity`) or to the gerbe-delooping boundary `HasGerbeDelooping`.

The second part connects Corollary 6.3.6.7 with the contract `SatisfiesCorollary6367` used for
[HTT Remark 6.3.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656). For an
`n`-localic ∞-topos `X` the contract holds unconditionally when `n ≤ 2`, and for every `n` when `X`
satisfies `HasGerbeDelooping` or Proposition 6.3.6.6 holds. In those cases the algebraicity
statement of Remark 6.3.6.9 for `k > 2` follows (`isAlgebraic_of_isLocalic_of_le_two`,
`isAlgebraic_of_isLocalic_of_hasGerbeDelooping`).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

open LocalicAlgebraicComparison

/-- **HTT Corollary 6.3.6.7 for `n ≤ 2`.** Let `f : X → Y` be a geometric morphism of ∞-topoi
such that `f^*` is fully faithful and essentially surjective on `1`-truncated objects, and let `X`
be `n`-localic with `n ≤ 2`. Then `f^*` and `f_*` are categorical equivalences. No form of
Proposition 6.3.6.6 is used. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocalic_of_le_two
    {X Y : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} X Y) {n : ℕ} (hn : n ≤ 2)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hX : IsLocalic.{u, v} n X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  have : X.Quasicategory := f.leftExact.2.1
  exact f.categoricalEquivalences_of_isLocalic_of_essSurj hX hFF fun x hx ↦
    hEss x (hx.mono (by omega))

/-- Essential surjectivity on `1`-truncated objects in the form of `IsEssSurjOnTruncated` gives
the essential-image form used by the Corollary 6.3.6.7 theorems. -/
theorem LocalicAlgebraicComparison.IsEssSurjOnTruncated.mem_essImage {Y X : SSet.{v}} {k : ℤ} {F : Y ⟶ X}
    (h : IsEssSurjOnTruncated k F) (x : X _⦋0⦌) (hx : IsTruncatedObject k x) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk x) := by
  obtain ⟨y, -, ⟨e⟩⟩ := h x hx
  exact ⟨HomotopyCategory.mk y, ⟨e⟩⟩

/-- **The Corollary 6.3.6.7 contract for `n`-localic ∞-topoi, `n ≤ 2`.** Every `n`-localic
∞-topos with `n ≤ 2` satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_isLocalic_of_le_two {X : SSet.{u + 1}} {n : ℕ} (hn : n ≤ 2)
    (hX : IsLocalic.{u, u + 1} n X) : SatisfiesCorollary6367.{u} X :=
  fun _ g hFF hEss ↦
    (g.categoricalEquivalences_of_isLocalic_of_le_two hn hFF hEss.mem_essImage hX).1

/-- **The Corollary 6.3.6.7 contract for `n`-localic ∞-topoi, relative to gerbe delooping.**
Every `n`-localic ∞-topos `X` with `HasGerbeDelooping X` satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_isLocalic_of_hasGerbeDelooping {X : SSet.{u + 1}} {n : ℕ}
    (hX : IsLocalic.{u, u + 1} n X) (hDeloop : HasGerbeDelooping X) :
    SatisfiesCorollary6367.{u} X :=
  fun _ g hFF hEss ↦
    (g.categoricalEquivalences_of_isLocalic_of_hasGerbeDelooping hFF hEss.mem_essImage
      hDeloop hX).1

/-- **The Corollary 6.3.6.7 contract for `n`-localic ∞-topoi, relative to Proposition 6.3.6.6.**
If the statement of Proposition 6.3.6.6 holds, every `n`-localic ∞-topos satisfies
`SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_isLocalic (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) :
    SatisfiesCorollary6367.{u} X :=
  fun _ g hFF hEss ↦ (g.categoricalEquivalences_of_isLocalic h6366 hFF hEss.mem_essImage hX).1

/-- **HTT Remark 6.3.6.9 (`k > 2`) for `n`-localic `X` with `n ≤ 2`.** If `f : X → Y` induces a
categorical equivalence `τ≤1 f_* : τ≤1 X ⟶ τ≤1 Y`, then `f` is algebraic. -/
theorem isAlgebraic_of_isLocalic_of_le_two {X Y : SSet.{u + 1}} {n : ℕ} (hn : n ≤ 2)
    (hX : IsLocalic.{u, u + 1} n X) (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f 1)) : f.IsAlgebraic :=
  isAlgebraic_of_truncatedPushforward_one_equiv (satisfiesCorollary6367_of_isLocalic_of_le_two hn hX)
    f hEq

/-- **HTT Remark 6.3.6.9 (`k > 2`) for `n`-localic `X`, relative to gerbe delooping.** If `X` is
`n`-localic and satisfies `HasGerbeDelooping`, and `f : X → Y` induces a categorical equivalence
`τ≤1 f_* : τ≤1 X ⟶ τ≤1 Y`, then `f` is algebraic. -/
theorem isAlgebraic_of_isLocalic_of_hasGerbeDelooping {X Y : SSet.{u + 1}} {n : ℕ}
    (hX : IsLocalic.{u, u + 1} n X) (hDeloop : HasGerbeDelooping X)
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f 1)) : f.IsAlgebraic :=
  isAlgebraic_of_truncatedPushforward_one_equiv
    (satisfiesCorollary6367_of_isLocalic_of_hasGerbeDelooping hX hDeloop) f hEq

end HigherToposTheory
