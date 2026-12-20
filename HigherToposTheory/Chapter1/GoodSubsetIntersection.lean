module

public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Extending small good subsets

Claim (*) in the proof of
[HTT Lemma A.2.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=840)
(April 2017, printed pp. 822–823) enlarges a small seed by alternating choices inside
the ambient good set and inside the earlier good set. The small good extension
property used in observation (ii) and stability under increasing countable unions
are supplied as hypotheses. The selections following (ii) require the extension
to be good, as supplied by condition (2′_τ) of Proposition A.2.6.5. The inner stages
contain the intersections of the outer stages with the earlier good set.
-/

public section

open Set

namespace HigherToposTheory

universe u v

/-- Enlarge a small seed inside a good ambient set so that its intersection with an earlier
good subset is also good. The two unions are identified using the inclusions in both directions
between the alternating stages. -/
theorem exists_small_good_subset_with_good_intersection
    {X : Type u} {τ : Cardinal.{v}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (Good : Set X → Prop)
    (hUnion : ∀ B : ℕ → Set X, Monotone B → (∀ n, Good (B n)) → Good (⋃ n, B n))
    (hExtend : ∀ A S : Set X, Good A → S ⊆ A → HasCardinalLT S τ →
      ∃ B : Set X, S ⊆ B ∧ B ⊆ A ∧ HasCardinalLT B τ ∧ Good B)
    {A A₀ S : Set X} (hA : Good A) (hA₀ : Good A₀) (hA₀A : A₀ ⊆ A)
    (hSA : S ⊆ A) (hSmall : HasCardinalLT S τ) :
    ∃ B : Set X, S ⊆ B ∧ B ⊆ A ∧ HasCardinalLT B τ ∧ Good B ∧ Good (B ∩ A₀) := by
  classical
  let SmallGood (U : Set X) := {B : Set X // B ⊆ U ∧ HasCardinalLT B τ ∧ Good B}
  have extend (U T : Set X) (hU : Good U) (hTU : T ⊆ U) (hT : HasCardinalLT T τ) :
      ∃ B : SmallGood U, T ⊆ B.val := by
    obtain ⟨B, hTB, hBU, hB, hGood⟩ := hExtend U T hU hTU hT
    exact ⟨⟨B, hBU, hB, hGood⟩, hTB⟩
  choose enlarge enlarge_contains using extend
  let inner (B : SmallGood A) : SmallGood A₀ :=
    enlarge A₀ (B.val ∩ A₀) hA₀ inter_subset_right
      (B.property.2.1.of_injective _ (inclusion_injective inter_subset_left))
  let next (B : SmallGood A) : SmallGood A :=
    enlarge A (B.val ∪ (inner B).val) hA
      (union_subset B.property.1 ((inner B).property.1.trans hA₀A))
      (hasCardinalLT_union hτ.le B.property.2.1 (inner B).property.2.1)
  let outer : ℕ → SmallGood A := Nat.rec (enlarge A S hA hSA hSmall) (fun _ B ↦ next B)
  have hInner (B : SmallGood A) : B.val ∩ A₀ ⊆ (inner B).val :=
    enlarge_contains _ _ _ _ _
  have hNext (n : ℕ) : (outer n).val ∪ (inner (outer n)).val ⊆ (outer (n + 1)).val :=
    enlarge_contains _ _ _ _ _
  have outerMono : Monotone (fun n ↦ (outer n).val) :=
    monotone_nat_of_le_succ fun n ↦ subset_union_left.trans (hNext n)
  have innerMono : Monotone (fun n ↦ (inner (outer n)).val) :=
    monotone_nat_of_le_succ fun n ↦
      (subset_inter (subset_union_right.trans (hNext n)) (inner (outer n)).property.1).trans
        (hInner (outer (n + 1)))
  have hIntersection : (⋃ n, (outer n).val) ∩ A₀ = ⋃ n, (inner (outer n)).val := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨n, hx⟩, hxA₀⟩
      exact ⟨n, hInner (outer n) ⟨hx, hxA₀⟩⟩
    · rintro ⟨n, hx⟩
      exact ⟨⟨n + 1, hNext n (Or.inr hx)⟩, (inner (outer n)).property.1 hx⟩
  have hNat : HasCardinalLT ℕ τ := by simpa [HasCardinalLT] using hτ
  have hSeed : S ⊆ (outer 0).val := enlarge_contains A S hA hSA hSmall
  refine ⟨⋃ n, (outer n).val, hSeed.trans (subset_iUnion (fun n ↦ (outer n).val) 0),
    iUnion_subset (fun n ↦ (outer n).property.1),
    hasCardinalLT_iUnion _ hNat (fun n ↦ (outer n).property.2.1),
    hUnion _ outerMono (fun n ↦ (outer n).property.2.2), ?_⟩
  rw [hIntersection]
  exact hUnion _ innerMono (fun n ↦ (inner (outer n)).property.2.2)

end HigherToposTheory
