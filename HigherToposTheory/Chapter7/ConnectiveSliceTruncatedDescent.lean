module

public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter6.ZeroToposTheorem
import all HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms

/-!
# Truncated objects descend along a connective slice base

Formalization of
[HTT Lemma 7.2.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740)
(April 9, 2017, printed p. 722):

> Let `𝒳` be an `∞`-topos, `n ≥ 0`, `X` an `(n + 1)`-connective object of `𝒳`, and
> `f^* : 𝒳 → 𝒳_{/X}` a right adjoint to the projection `𝒳_{/X} → 𝒳`. Then `f^*` induces a fully
> faithful functor `τ≤n 𝒳 → τ≤n 𝒳_{/X}` which restricts to an equivalence from `τ≤(n - 1) 𝒳` to
> `τ≤(n - 1) 𝒳_{/X}`.

The `∞`-topos is `IsInfinityTopos.{u, u + 1} 𝒳` with `𝒳 : SSet.{u + 1}`, the convention of the
Book. The right adjoint `f^*` is arbitrary. It carries `k`-truncated objects to `k`-truncated
objects for every `k` (`isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint`), so its
restrictions `truncatedObjectsMap f^* k _` to the full subcategories of `k`-truncated objects are
defined.

## Main results

- `isFullyFaithful_truncatedObjectsMap_sliceRightAdjoint`: for an `(m + 1)`-connective object
  `X` (`-1 ≤ m`) and `k ≤ m`, the restriction of `f^*` to `k`-truncated objects is fully faithful.
- `categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint`: for `-2 ≤ k ≤ m - 1`, the
  restriction is a categorical equivalence.
- `lemma_7_2_1_13`: the printed statement, `n : ℕ`, `k = n` and `k = n - 1`.

## Proofs

Both statements are already proved in `TruncatedSubcategoryLocalMorphisms` for a morphism `X → t`
to a final object, with the preservation of truncated objects as a hypothesis, as steps of the
general slice-pullback form of the lemma used for HTT Proposition 6.4.4.7. Here the connectivity
of the object `X` is unfolded into such a morphism, and the hypothesis is discharged.

The printed proof of full faithfulness uses Lemma 6.5.1.2 to compare `τ≤n (X × Y)` and
`τ≤n Y`. The proof used here avoids it: the counit `X × Y → Y` is a base change of `X → 1`, hence
`(n + 1)`-connective, and precomposition with it is an equivalence on maps into `n`-truncated
objects (HTT Proposition 6.5.1.16 with the orthogonality of connective and truncated morphisms).
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.ConnectiveSliceTruncatedDescent

open HigherToposTheory.TruncatedSubcategoryLocalMorphisms

variable {Y : SSet.{u + 1}} [Y.Quasicategory]

/-- The right adjoint `f^* : 𝒳 → 𝒳_{/X}` of the slice projection carries `k`-truncated objects to
`k`-truncated objects, for every `k`. -/
theorem isTruncatedObject_sliceRightAdjoint {X : Y _⦋0⦌}
    (r : Y ⟶ simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r) :
    let : (simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∀ (k : ℤ) (y : Y _⦋0⦌), IsTruncatedObject k y → IsTruncatedObject k (r.app (op ⦋0⦌) y) :=
  let : (simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  fun k _ hy ↦ isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint hrAdj k hy

/-- **HTT Lemma 7.2.1.13, full faithfulness, general degree.** Let `𝒳` be an `∞`-topos, `-1 ≤ m`,
`X` an `(m + 1)`-connective object, and `f^*` a right adjoint of the projection `𝒳_{/X} → 𝒳`.
For every `k ≤ m`, the restriction `τ≤k 𝒳 → τ≤k 𝒳_{/X}` of `f^*` is fully faithful. -/
theorem isFullyFaithful_truncatedObjectsMap_sliceRightAdjoint
    (hY : IsInfinityTopos.{u, u + 1} Y) {m k : ℤ} (hm : -1 ≤ m) (hkm : k ≤ m) {X : Y _⦋0⦌}
    (hX : IsNConnectiveObject (connectivityDegreeOfInt (m + 1)) X)
    (r : Y ⟶ simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r) :
    let : (simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    SimplicialMap.IsFullyFaithful
      (truncatedObjectsMap r k (isTruncatedObject_sliceRightAdjoint r hrAdj k)) := by
  obtain ⟨t, ut, ht, hut⟩ := isNConnectiveObject_iff_exists.1 hX
  exact isFullyFaithful_sliceRightAdjoint_truncated hY ht ut hm hkm hut r hrAdj
    (isTruncatedObject_sliceRightAdjoint r hrAdj k)

/-- **HTT Lemma 7.2.1.13, equivalence, general degree.** Let `𝒳` be an `∞`-topos, `-1 ≤ m`,
`X` an `(m + 1)`-connective object, and `f^*` a right adjoint of the projection `𝒳_{/X} → 𝒳`.
For every `-2 ≤ k ≤ m - 1`, the restriction `τ≤k 𝒳 → τ≤k 𝒳_{/X}` of `f^*` is a categorical
equivalence. -/
theorem categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint
    (hY : IsInfinityTopos.{u, u + 1} Y) {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1)
    {X : Y _⦋0⦌} (hX : IsNConnectiveObject (connectivityDegreeOfInt (m + 1)) X)
    (r : Y ⟶ simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r) :
    let : (simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    categoricalEquivalences
      (truncatedObjectsMap r k (isTruncatedObject_sliceRightAdjoint r hrAdj k)) := by
  obtain ⟨t, ut, ht, hut⟩ := isNConnectiveObject_iff_exists.1 hX
  exact categoricalEquivalences_sliceRightAdjoint_truncated hY ht ut hm hk hkm hut r hrAdj
    (isTruncatedObject_sliceRightAdjoint r hrAdj k)

/-- **HTT Lemma 7.2.1.13.** Let `𝒳` be an `∞`-topos, `n ≥ 0`, `X` an `(n + 1)`-connective object
of `𝒳`, and `f^* : 𝒳 → 𝒳_{/X}` a right adjoint to the projection `𝒳_{/X} → 𝒳`. Then `f^*`
induces a fully faithful functor `τ≤n 𝒳 → τ≤n 𝒳_{/X}`, which restricts to a categorical
equivalence `τ≤(n - 1) 𝒳 → τ≤(n - 1) 𝒳_{/X}`. -/
theorem lemma_7_2_1_13 (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) {X : Y _⦋0⦌}
    (hX : IsNConnectiveObject (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) X)
    (r : Y ⟶ simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r) :
    let : (simplicialOvercategory (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    SimplicialMap.IsFullyFaithful
        (truncatedObjectsMap r (n : ℤ) (isTruncatedObject_sliceRightAdjoint r hrAdj n)) ∧
      categoricalEquivalences
        (truncatedObjectsMap r ((n : ℤ) - 1)
          (isTruncatedObject_sliceRightAdjoint r hrAdj ((n : ℤ) - 1))) := by
  have hX' : IsNConnectiveObject (connectivityDegreeOfInt ((n : ℤ) + 1)) X := by
    have h : connectivityDegreeOfInt ((n : ℤ) + 1) =
        (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
      rfl
    rwa [h]
  exact ⟨isFullyFaithful_truncatedObjectsMap_sliceRightAdjoint hY (by omega) le_rfl hX' r hrAdj,
    categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint hY (by omega) (by omega)
      le_rfl hX' r hrAdj⟩

end HigherToposTheory.ConnectiveSliceTruncatedDescent
