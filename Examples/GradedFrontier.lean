module
import HigherToposTheory.Chapter7.GradedFrontier
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Basic

open Set Topology HigherToposTheory.GradedFrontier
namespace GradedFrontierExamples

noncomputable def puncture {X : Type*} [TopologicalSpace X] [T1Space X] (a : X) :
    Stratification X Bool := by
  classical
  let t : X → Bool := fun x ↦ decide (x ≠ a)
  refine ⟨t, (fun b ↦ if b then 1 else 0), ?_⟩
  intro x j hx hn
  cases j with
  | false =>
    have e : {y | t y = false} = {a} := by ext y; simp [t]
    rw [e,closure_singleton] at hx
    exact False.elim (hn (by simp [t,show x = a from hx]))
  | true =>
    cases ht : t x
    · decide
    · exact False.elim (hn ht)

variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M] [DenselyOrdered M]

/-- For the nonclosed domain (-∞,b), cutting away a < b leaves exactly the frontier {a}. -/
theorem trace_puncture (a b : M) (hab : a < b) :
    trace (Iio b) ((puncture a).tag ⁻¹' {true}) = {a} := by
  classical
  have e : (puncture a).tag ⁻¹' {true} = {a}ᶜ := by ext y; simp [puncture]
  rw [e,trace_eq,compl_compl,show ({a} : Set M) ∩ Iio b = {a} from
    inter_eq_left.mpr (singleton_subset_iff.mpr hab),closure_singleton]
  apply Set.Subset.antisymm
  · exact fun x hx ↦ hx.2.2
  · intro x hx
    have hx' : x = a := hx
    subst x
    refine ⟨hab,?_,rfl⟩
    have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl,hab.le⟩
    exact closure_mono (s := Ioo a b) (t := {a}ᶜ ∩ Iio b) (fun y hy ↦ ⟨ne_of_gt hy.1,hy.2⟩) ha

omit [DenselyOrdered M] in
theorem point_rank (a : M) : (puncture a).rank {a} = 1 := by
  apply Nat.le_antisymm
  · apply ((puncture a).rank_le_iff _ _).mpr
    intro x hx
    have hx' : x = a := hx
    subst x
    simp [puncture]
  · have hn : (puncture a).rank {a} ≠ 0 := fun h ↦
      Set.singleton_ne_empty _ (((puncture a).rank_zero_iff _).mp h)
    omega

theorem nonclosed_domain_rank (a b : M) (hab : a < b) : (puncture a).rank (Iio b) = 2 := by
  classical
  apply Nat.le_antisymm
  · apply ((puncture a).rank_le_iff _ _).mpr
    intro x _
    by_cases hx : x = a <;> simp [puncture,hx]
  · by_contra! h
    obtain ⟨w,hw,hw'⟩ := exists_between hab
    have ht := ((puncture a).rank_le_iff _ 1).mp (Nat.le_of_lt_succ h) w hw'
    simp [puncture,hw.ne'] at ht

/-- The rank-2 test domain really is nonclosed. -/
theorem domain_not_closed (a b : M) (hab : a < b) : ¬ IsClosed (Iio b) := by
  intro h
  have hb : b ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨hab.le,le_rfl⟩
  have hc := closure_mono (Ioo_subset_Iio_self : Ioo a b ⊆ Iio b) hb
  rw [h.closure_eq] at hc
  exact (lt_irrefl b) hc

/-- The order inequality assigned to meeting distinct strata is essential. -/
example (a b : M) (hab : a < b) (p : Stratification M Bool)
    (ht : p.tag = (puncture a).tag) : p.weight false ≠ p.weight true := by
  classical
  have hp : a ∈ closure {y | p.tag y = true} := by
    have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl,hab.le⟩
    exact closure_mono (fun y hy ↦ by simp [ht,puncture,ne_of_gt hy.1]) ha
  have hat : p.tag a = false := by simp [ht,puncture]
  exact ((hat ▸ p.lower hp (by simp [hat])) : p.weight false < p.weight true).ne


/-- The comparison uses a fixed global rank, not a hidden identification of all
relative frontiers with unions of full strata. -/
example {X J : Type*} [TopologicalSpace X] [Fintype J] (D : DefinableRank X) (p : Stratification X J)
    (c : Calibrated D p) (K A : Set X) (C V : Set J)
    (hK : K = p.tag ⁻¹' C) (hA : A = p.tag ⁻¹' V) (dK : D.Def K) (dA : D.Def A) (hn : D.r K ≠ 0) :
    D.r (trace K A) < D.r K := by
  subst K; subst A; exact c.relative_drop C V dK dA hn

end GradedFrontierExamples
