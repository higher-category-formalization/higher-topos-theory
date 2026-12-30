module

public import HigherToposTheory.Chapter7.OrderedFormulaLoci

/-!
# Relative-frontier formulas and modelwise rank transfer (HTT Example 7.2.4.21, prerequisite)

Constructs a uniform formula `relFrontierFormula κ φ` for the image of the relative frontier of
the trace of `φ` inside the locus of `κ`, both on model tuple spaces and on `T.CompleteType α`
equipped with `coarseTypes T h`. Transfers a modelwise shifted natural rank with strict drop on
relative frontiers into `HigherToposTheory.HasHeytingDimLE` on `T.CompleteType α`.

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766. Source handoff: Hub #3678. Conditional on supplying the modelwise rank; does not
construct an o-minimal cell decomposition.
-/

@[expose] public section

open Set Topology TopologicalSpace FirstOrder Language Language.Theory HigherToposTheory
open scoped FirstOrder

namespace HigherToposTheory.FormulaLoci

universe u v w
variable {L : Language.{u, v}} [L.IsOrdered]
variable {α : Type w} [Finite α]
variable (T : L.Theory) (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo)

noncomputable def closureFormula (φ : L.Formula α) : L.Formula α :=
  ∼(orderedInteriorFormula (∼φ))

noncomputable def relFrontierFormula (κ φ : L.Formula α) : L.Formula α :=
  κ ⊓ (closureFormula (φ ⊓ κ) ⊓ closureFormula ((∼φ) ⊓ κ))

noncomputable abbrev coarseTypes : TopologicalSpace (T.CompleteType α) :=
  typeTopology T (orderedTupleTop T h)

include h in
theorem U_closureFormula (φ : L.Formula α) :
    let := coarseTypes T h (α := α)
    U T (closureFormula φ) = closure (U T φ) := by
  let := coarseTypes T h (α := α)
  change U T (closureFormula φ) = @closure _ (coarseTypes T h) (U T φ)
  rw [closureFormula, U_not, closure_eq_compl_interior_compl]
  congr 1
  rw [← U_not φ, interior_U (orderedTupleTop T h) _ _ (modelwise_interior_locus T h _)]

theorem image_frontier_trace {X : Type*} [TopologicalSpace X] (K A : Set X) :
    Subtype.val '' frontier ((Subtype.val : K → X) ⁻¹' A) =
      K ∩ (closure (A ∩ K) ∩ closure (Aᶜ ∩ K)) := by
  have ei (Q : Set X) : (Subtype.val : K → X) '' (Subtype.val ⁻¹' Q) = Q ∩ K := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [frontier_eq_closure_inter_closure] at hp
    refine ⟨p.2, ?_, ?_⟩
    · simpa only [ei] using closure_subtype.mp hp.1
    · simpa only [← preimage_compl, ei] using closure_subtype.mp hp.2
  · rintro ⟨hK, h₁, h₂⟩
    refine ⟨⟨x, hK⟩, ?_, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    constructor
    · apply closure_subtype.mpr; simpa only [ei] using h₁
    · apply closure_subtype.mpr; simpa only [← preimage_compl, ei] using h₂

theorem U_relFrontierFormula (κ φ : L.Formula α) :
    let := coarseTypes T h (α := α)
    U T (relFrontierFormula κ φ) =
      Subtype.val '' frontier ((Subtype.val : U T κ → T.CompleteType α) ⁻¹' U T φ) := by
  let := coarseTypes T h (α := α)
  simp only [relFrontierFormula, U_inf, U_closureFormula T h, U_not, image_frontier_trace]

theorem hasHeytingDimLE_of_relativeFrontierRank
    (ρ : L.Formula α → WithBot Ordinal.{max u v w})
    (hbot : ∀ κ, ρ κ = ⊥ → U T κ = ∅)
    (hdrop : ∀ κ φ, ρ κ ≠ ⊥ →
      (∀ M : Models.{u, v, w} T, (orderedTupleTop T h M).IsOpen (locus T φ M)) →
      ρ (relFrontierFormula κ φ) < ρ κ) (κ : L.Formula α) :
    let := coarseTypes T h (α := α)
    HasHeytingDimLE (U T κ) (ρ κ) := by
  let : TopologicalSpace (T.CompleteType α) := coarseTypes T h
  let : IsHeytingSpace (T.CompleteType α) := typesOfModelsOfDLO_areHeyting T h
  generalize he : ρ κ = β
  induction β using WellFoundedLT.induction generalizing κ with
  | ind β ih =>
    cases β with
    | bot =>
      rw [hasHeytingDimLE_bot_iff, Set.isEmpty_coe_sort]
      exact hbot κ he
    | coe β =>
      rw [hasHeytingDimLE_coe_iff]
      intro W hWo hWc
      obtain ⟨A, hAo, hAc, rfl⟩ := exists_compactOpen_preimage_eq hWo hWc
      obtain ⟨φ, hφ, rfl⟩ := (U_compactOpen (orderedTupleTop T h) A).mp ⟨hAc, hAo⟩
      have hlt := hdrop κ φ (by rw [he]; exact WithBot.coe_ne_bot) hφ
      rw [he] at hlt
      refine ⟨ρ (relFrontierFormula κ φ), hlt, ?_⟩
      have hb := ih (ρ (relFrontierFormula κ φ)) hlt (relFrontierFormula κ φ) rfl
      let S : Set (U T κ) :=
        frontier ((Subtype.val : U T κ → T.CompleteType α) ⁻¹' U T φ)
      have e : S ≃ₜ U T (relFrontierFormula κ φ) :=
        (Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans
          (Homeomorph.setCongr (U_relFrontierFormula T h κ φ).symm)
      exact hb.of_homeomorph e.symm

theorem modelwise_closureFormula (φ : L.Formula α) (M : Models.{u, v, w} T) :
    let : TopologicalSpace (α → M) := orderedTupleTop T h M
    locus T (closureFormula φ) M = closure (locus T φ M) := by
  let : TopologicalSpace (α → M) := orderedTupleTop T h M
  have hn (ψ : L.Formula α) : locus T (∼ψ) M = (locus T ψ M)ᶜ := by ext; simp [locus]
  change locus T (closureFormula φ) M = @closure _ (orderedTupleTop T h M) (locus T φ M)
  rw [closureFormula, hn, modelwise_interior_locus T h, hn, closure_eq_compl_interior_compl]

theorem modelwise_relFrontierFormula (κ φ : L.Formula α) (M : Models.{u, v, w} T) :
    let : TopologicalSpace (α → M) := orderedTupleTop T h M
    locus T (relFrontierFormula κ φ) M =
      Subtype.val '' frontier ((Subtype.val : locus T κ M → (α → M)) ⁻¹' locus T φ M) := by
  let : TopologicalSpace (α → M) := orderedTupleTop T h M
  have hn (ψ : L.Formula α) : locus T (∼ψ) M = (locus T ψ M)ᶜ := by ext; simp [locus]
  have hi (a b : L.Formula α) : locus T (a ⊓ b) M = locus T a M ∩ locus T b M := by
    ext; simp [locus]
  simp only [relFrontierFormula, hi, modelwise_closureFormula T h, hn, image_frontier_trace]

def dimBound : Nat → WithBot Ordinal.{u}
  | 0 => ⊥
  | n + 1 => ↑(n : Ordinal.{u})

private theorem dimBound_lt_succ (k : Nat) :
    dimBound.{u} k < dimBound (k + 1) := by
  cases k with
  | zero => exact WithBot.bot_lt_coe 0
  | succ n =>
    change (↑(n : Ordinal.{u}) : WithBot _) <
      ((↑((n + 1 : Nat) : Ordinal.{u}) : WithBot Ordinal.{u}))
    exact WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self n)

theorem hasHeytingDimLE_of_modelwise_rank
    (rank : ∀ M : Models.{u, v, w} T, Set (α → M) → Nat)
    (hzero : ∀ M κ, rank M (locus T κ M) = 0 ↔ locus T κ M = ∅)
    (hdrop : ∀ (M : Models.{u, v, w} T) (κ φ : L.Formula α),
      let : TopologicalSpace (α → M) := orderedTupleTop T h M
      IsOpen (locus T φ M) → rank M (locus T κ M) ≠ 0 →
      rank M (Subtype.val '' frontier ((Subtype.val : locus T κ M → (α → M)) ⁻¹' locus T φ M)) <
        rank M (locus T κ M))
    (d : Nat) (κ : L.Formula α) (hbound : ∀ M, rank M (locus T κ M) ≤ d) :
    let := coarseTypes T h (α := α)
    HasHeytingDimLE (U T κ) (dimBound d) := by
  let : TopologicalSpace (T.CompleteType α) := coarseTypes T h
  let : IsHeytingSpace (T.CompleteType α) := typesOfModelsOfDLO_areHeyting T h
  induction d generalizing κ with
  | zero =>
    rw [dimBound, hasHeytingDimLE_bot_iff, Set.isEmpty_coe_sort, ← subset_empty_iff]
    rw [← U_bot (T := T), U_sub_iff]
    intro M
    rw [(hzero M κ).mp (Nat.eq_zero_of_le_zero (hbound M))]
    exact empty_subset _
  | succ d ih =>
    rw [dimBound, hasHeytingDimLE_coe_iff]
    intro W hWo hWc
    obtain ⟨A, hAo, hAc, rfl⟩ := exists_compactOpen_preimage_eq hWo hWc
    obtain ⟨φ, hφ, rfl⟩ := (U_compactOpen (orderedTupleTop T h) A).mp ⟨hAc, hAo⟩
    have hb (M : Models.{u, v, w} T) : rank M (locus T (relFrontierFormula κ φ) M) ≤ d := by
      let : TopologicalSpace (α → M) := orderedTupleTop T h M
      by_cases hk : rank M (locus T κ M) = 0
      · have hempty := (hzero M κ).mp hk
        have hre : locus T (relFrontierFormula κ φ) M = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact Set.notMem_empty x
            (hempty ▸ (show x ∈ locus T κ M from (Formula.realize_inf.mp hx).1))
        rw [(hzero _ _).mpr hre]; exact Nat.zero_le _
      · rw [modelwise_relFrontierFormula T h]
        exact Nat.le_of_lt_succ ((hdrop M κ φ (hφ M) hk).trans_le (hbound M))
    refine ⟨dimBound d, dimBound_lt_succ d, ?_⟩
    let S : Set (U T κ) := frontier ((Subtype.val : U T κ → T.CompleteType α) ⁻¹' U T φ)
    have e : S ≃ₜ U T (relFrontierFormula κ φ) :=
      (Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans
        (Homeomorph.setCongr (U_relFrontierFormula T h κ φ).symm)
    exact (ih _ hb).of_homeomorph e.symm

theorem typeSpace_dimLE_of_modelwise_rank
    (rank : ∀ M : Models.{u, v, w} T, Set (α → M) → Nat)
    (hzero : ∀ M κ, rank M (locus T κ M) = 0 ↔ locus T κ M = ∅)
    (hdrop : ∀ (M : Models.{u, v, w} T) (κ φ : L.Formula α),
      let : TopologicalSpace (α → M) := orderedTupleTop T h M
      IsOpen (locus T φ M) → rank M (locus T κ M) ≠ 0 →
      rank M (Subtype.val '' frontier ((Subtype.val : locus T κ M → (α → M)) ⁻¹' locus T φ M)) <
        rank M (locus T κ M))
    (n : Nat) (hbound : ∀ M, rank M Set.univ ≤ n + 1) :
    let := coarseTypes T h (α := α)
    HasHeytingDimLE (T.CompleteType α) ((n : Ordinal.{max u v w}) : WithBot Ordinal) := by
  let : TopologicalSpace (T.CompleteType α) := coarseTypes T h
  have h₁ : ∀ M : Models.{u, v, w} T, rank M (locus T (⊤ : L.Formula α) M) ≤ n + 1 := by
    intro M
    have e : locus T (⊤ : L.Formula α) M = Set.univ := by ext; simp [locus]
    rw [e]; exact hbound M
  have hr := hasHeytingDimLE_of_modelwise_rank T h rank hzero hdrop (n + 1) ⊤ h₁
  exact hr.of_homeomorph ((Homeomorph.setCongr U_top).trans (Homeomorph.Set.univ _))

end HigherToposTheory.FormulaLoci
