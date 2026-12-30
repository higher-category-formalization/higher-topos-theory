module

public import HigherToposTheory.Chapter6.ConvergentPostnikovEquivalenceCriterion
public import HigherToposTheory.Chapter6.GerbeDeloopingReduction
public import HigherToposTheory.Chapter6.GerbeDeloopingSquare
public import HigherToposTheory.Chapter6.LocalicCorollaryContract
public import HigherToposTheory.Chapter6.LocalicEquivalenceCriterion

import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter6.GerbeDeloopingReduction

/-!
# The gerbe-delooping boundary holds in every ∞-topos

The printed proof of
[HTT Proposition 6.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=655)
(April 9, 2017, printed pp. 637–638) ends with a pullback square
```
  X ────→ 1
  │       │
  ↓       ↓
  1 ────→ K(A, n + 1)
```
for an `n`-gerbe `X` banded by `A`, with `n ≥ 2`, which it takes from Theorem 7.2.2.26.
`HigherToposTheory.Chapter6.GerbeDeloopingReduction` proves the proposition relative to the
existence of such squares in the point slices of the source ∞-topos, the property
`HasGerbeDelooping`.

This module proves `HasGerbeDelooping X` for every ∞-topos `X` in `SSet.{u + 1}` and removes the
hypothesis from its consumers.

## Main statements

- `IsInfinityTopos.hasGerbeDelooping`: every ∞-topos satisfies `HasGerbeDelooping`.
- `GeometricMorphism.essSurj_truncated` and `truncatedEssentialSurjectivity`:
  **HTT Proposition 6.3.6.6**.
- `GeometricMorphism.categoricalEquivalences_of_isLocalic_unconditional`:
  **HTT Corollary 6.3.6.7**.
- `GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_unconditional` and
  `GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_unconditional`:
  **HTT Remark 6.3.6.8**, for ∞-topoi locally of finite homotopy dimension and for ∞-topoi with
  convergent Postnikov towers.
- `satisfiesCorollary6367_of_isLocalic_unconditional` and `isAlgebraic_of_isLocalic_unconditional`:
  the `k > 2` clause of HTT Remark 6.3.6.9 for every `n`-localic ∞-topos.

## The pullback square

The square is `IsInfinityTopos.exists_isPullbackSquare_of_isGerbe`
(`HigherToposTheory.Chapter6.GerbeDeloopingSquare`), taken in the slice `X_{/u}`, which is an
∞-topos (HTT Proposition 6.3.5.1). Its apex `E` is `(k + 1)`-truncated and `(k + 1)`-connective,
hence `2`-connective. The two maps from final objects to `E` need not agree, and
`HasGerbeDelooping` does not ask for it.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The gerbe-delooping boundary -/

/-- An edge with prescribed connectivity, transported along equalities of its endpoints. -/
private theorem exists_edge_isNConnective_of_eq {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : SSet.Edge a b) (ha : a' = a) (hb : b' = b) {n : WithBot (WithTop ℕ)}
    (he : IsNConnective n e) : ∃ s : SSet.Edge a' b', IsNConnective n s := by
  subst ha hb
  exact ⟨e, he⟩

/-- **Gerbe delooping in point slices.** Every ∞-topos `X` satisfies `HasGerbeDelooping`: for
`k ≥ 2` and every object `u` of `X`, every `k`-truncated object of `X_{/u}` with a `k`-connective
morphism to a final object is the fibre of a pullback square of `X_{/u}` whose other two source
corners are final and whose apex is `(k + 1)`-truncated and `2`-connective. The hypothesis of
`HasGerbeDelooping` that `u` is `(k - 1)`-truncated is not used.

This is the input which the printed proof of HTT Proposition 6.3.6.6 takes from Proposition
7.2.1.13 and Theorem 7.2.2.26. The square is the one of
`IsInfinityTopos.exists_isPullbackSquare_of_isGerbe` in the ∞-topos `X_{/u}`
(HTT Proposition 6.3.5.1); its apex is the target of an Eilenberg–MacLane object of degree
`k + 1`. -/
theorem IsInfinityTopos.hasGerbeDelooping {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasGerbeDelooping X := by
  intro k hk u _ Xu x' t' q ht' hq hx'
  have hXu : IsInfinityTopos.{u, u + 1} Xu := isInfinityTopos_simplicialOvercategory hX u
  have : Xu.Quasicategory := hXu.connectivityAmbient.quasicategory
  obtain ⟨p, f, q', c, S, hp, hS, hsq⟩ :=
    hXu.exists_isPullbackSquare_of_isGerbe ht' hk
      ⟨hx', isNConnectiveObject_iff_exists.2 ⟨t', q, ht', hq⟩⟩
  obtain ⟨hs, hE, hEconn⟩ := isEilenbergMacLaneObject_iff.1 hp
  obtain ⟨h00, h10, h01, h11⟩ := hsq.corners
  obtain ⟨e, he₀, he₁⟩ := ht'.exists_hom ((arrowEndpoint Xu 1).app (op ⦋0⦌) p)
  have he : IsNConnective (2 : WithBot (WithTop ℕ)) (SSet.Edge.mk e he₀ he₁) :=
    ((isNConnectiveObject_iff ht' (SSet.Edge.mk e he₀ he₁)).1 hEconn).mono
      (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (show 2 ≤ k + 1 by omega)))
  refine ⟨S, hS, ?_, ?_, ?_, ?_, exists_edge_isNConnective_of_eq _ h11 h10 he⟩
  · rw [h00]
    exact ⟨Iso.refl _⟩
  · rw [h10]
    exact ht'
  · rw [h01]
    exact hs
  · rw [h11]
    exact_mod_cast hE

/-! ### HTT Proposition 6.3.6.6 -/

/-- **HTT Proposition 6.3.6.6**, printed p. 637. Let `f : X → Y` be a geometric morphism of
∞-topoi such that `f^*` is fully faithful and essentially surjective on `1`-truncated objects.
Then `f^*` is essentially surjective on `n`-truncated objects for every `n`. -/
theorem GeometricMorphism.essSurj_truncated {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (n : ℤ) (x : X _⦋0⦌) (hx : IsTruncatedObject n x) :
    (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x) :=
  f.essSurj_truncated_of_hasGerbeDelooping hFF hEss f.sourceTopos.hasGerbeDelooping n x hx

/-- **HTT Proposition 6.3.6.6** in the form `TruncatedEssentialSurjectivity` used as a hypothesis
by the conditional forms of Corollary 6.3.6.7 and Remark 6.3.6.8, for ∞-topoi in
`SSet.{u + 1}`. -/
theorem truncatedEssentialSurjectivity : TruncatedEssentialSurjectivity.{u, u + 1} :=
  fun _ _ f hFF hEss n x hx ↦ f.essSurj_truncated hFF hEss n x hx

/-! ### HTT Corollary 6.3.6.7 -/

/-- **HTT Corollary 6.3.6.7**, printed p. 638. Let `f : X → Y` be a geometric morphism of ∞-topoi
such that `f^*` is fully faithful and essentially surjective on `1`-truncated objects, and such
that `X` is `n`-localic. Then `f` is an equivalence of ∞-topoi: `f^*` and `f_*` are categorical
equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocalic_unconditional
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y) {n : ℕ}
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hX : IsLocalic.{u, u + 1} n X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocalic_of_hasGerbeDelooping hFF hEss
    f.sourceTopos.hasGerbeDelooping hX

/-! ### HTT Remark 6.3.6.8 -/

/-- **HTT Remark 6.3.6.8**, printed p. 638, for local finite homotopy dimension (§7.2.1). Let
`f : X → Y` be a geometric morphism of ∞-topoi such that `f^*` is fully faithful and essentially
surjective on `1`-truncated objects. If `X` is locally of homotopy dimension `≤ m` and `Y` is
locally of homotopy dimension `≤ n`, then `f^*` and `f_*` are categorical equivalences. The
hypothesis of Corollary 6.3.6.7 that `X` is localic is not needed. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_unconditional
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y) {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_hasGerbeDelooping hDimX hDimY
    hFF hEss f.sourceTopos.hasGerbeDelooping

/-- **HTT Remark 6.3.6.8** for convergent Postnikov towers. Let `f : X → Y` be a geometric
morphism of ∞-topoi such that `f^*` is fully faithful and essentially surjective on `1`-truncated
objects. If Postnikov towers are convergent in `X` and in `Y`, then `f^*` and `f_*` are
categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_unconditional
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_hasGerbeDelooping hConvX hConvY
    hFF hEss f.sourceTopos.hasGerbeDelooping

/-! ### The Corollary 6.3.6.7 contract of HTT Remark 6.3.6.9 -/

open LocalicAlgebraicComparison

/-- **The Corollary 6.3.6.7 contract for `n`-localic ∞-topoi.** Every `n`-localic ∞-topos
satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_isLocalic_unconditional {X : SSet.{u + 1}} {n : ℕ}
    (hX : IsLocalic.{u, u + 1} n X) : SatisfiesCorollary6367.{u} X :=
  satisfiesCorollary6367_of_isLocalic truncatedEssentialSurjectivity hX

/-- **HTT Remark 6.3.6.9 (`k > 2`) for `n`-localic `X`.** If `X` is `n`-localic and
`f : X → Y` induces a categorical equivalence `τ≤1 f_* : τ≤1 X ⟶ τ≤1 Y`, then `f` is
algebraic. -/
theorem isAlgebraic_of_isLocalic_unconditional {X Y : SSet.{u + 1}} {n : ℕ}
    (hX : IsLocalic.{u, u + 1} n X) (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f 1)) : f.IsAlgebraic :=
  isAlgebraic_of_truncatedPushforward_one_equiv
    (satisfiesCorollary6367_of_isLocalic_unconditional hX) f hEq

end

end HigherToposTheory
