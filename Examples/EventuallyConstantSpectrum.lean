module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A nonopen connected component in an affine scheme

In the spectrum of the eventually constant `𝔽₂`-valued sequences, the prime of evaluation
at infinity is a singleton connected component. Every neighborhood of that prime contains a
finite evaluation prime.
-/

@[expose] public section

namespace HigherToposTheory.EventuallyConstantSpectrum

/-- The Boolean ring of eventually constant sequences with values in `𝔽₂`. -/
def sequences : Subring (ℕ → ZMod 2) where
  carrier := {f | ∃ a N, ∀ n, N ≤ n → f n = a}
  zero_mem' := ⟨0, 0, fun _ _ => rfl⟩
  one_mem' := ⟨1, 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨a, N, hf⟩ ⟨b, M, hg⟩
    exact ⟨a + b, max N M, fun n hn =>
      congrArg₂ (· + ·) (hf n ((le_max_left N M).trans hn))
        (hg n ((le_max_right N M).trans hn))⟩
  mul_mem' := by
    rintro f g ⟨a, N, hf⟩ ⟨b, M, hg⟩
    exact ⟨a * b, max N M, fun n hn =>
      congrArg₂ (· * ·) (hf n ((le_max_left N M).trans hn))
        (hg n ((le_max_right N M).trans hn))⟩
  neg_mem' := by
    rintro f ⟨a, N, hf⟩
    exact ⟨-a, N, fun n hn => congrArg Neg.neg (hf n hn)⟩

/-- Evaluation at a finite index. -/
def evalFinite (n : ℕ) : sequences →+* ZMod 2 where
  toFun f := f.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The unique value of a sequence on a tail. -/
noncomputable def eventualValue (f : sequences) : ZMod 2 :=
  f.property.choose

private theorem eventualValue_spec (f : sequences) :
    ∃ N, ∀ n, N ≤ n → evalFinite n f = eventualValue f :=
  f.property.choose_spec

/-- Any value on a tail agrees with the chosen eventual value. -/
theorem eventualValue_eq (f : sequences) (a : ZMod 2)
    (h : ∃ N, ∀ n, N ≤ n → evalFinite n f = a) : eventualValue f = a := by
  obtain ⟨N, hN⟩ := eventualValue_spec f
  obtain ⟨M, hM⟩ := h
  exact (hN _ (le_max_left N M)).symm.trans (hM _ (le_max_right N M))

/-- Evaluation at infinity sends a sequence to its eventual value. -/
noncomputable def evalInfinity : sequences →+* ZMod 2 where
  toFun := eventualValue
  map_zero' := eventualValue_eq _ _ ⟨0, fun _ _ => rfl⟩
  map_one' := eventualValue_eq _ _ ⟨0, fun _ _ => rfl⟩
  map_add' f g := by
    obtain ⟨N, hN⟩ := eventualValue_spec f
    obtain ⟨M, hM⟩ := eventualValue_spec g
    apply eventualValue_eq
    exact ⟨max N M, fun n hn => ((evalFinite n).map_add f g).trans
      (congrArg₂ (· + ·) (hN n ((le_max_left N M).trans hn))
        (hM n ((le_max_right N M).trans hn)))⟩
  map_mul' f g := by
    obtain ⟨N, hN⟩ := eventualValue_spec f
    obtain ⟨M, hM⟩ := eventualValue_spec g
    apply eventualValue_eq
    exact ⟨max N M, fun n hn => ((evalFinite n).map_mul f g).trans
      (congrArg₂ (· * ·) (hN n ((le_max_left N M).trans hn))
        (hM n ((le_max_right N M).trans hn)))⟩

/-- Finite evaluations agree with evaluation at infinity on the tail of each sequence. -/
theorem evalFinite_eventually_eq (f : sequences) :
    ∃ N, ∀ n, N ≤ n → evalFinite n f = evalInfinity f :=
  eventualValue_spec f

/-- The prime kernel of an evaluation into the two-element field. -/
def evaluationPrime (e : sequences →+* ZMod 2) : PrimeSpectrum sequences :=
  ⟨RingHom.ker e, RingHom.ker_isPrime e⟩

/-- The prime of evaluation at a finite point. -/
def finitePoint (n : ℕ) : PrimeSpectrum sequences :=
  evaluationPrime (evalFinite n)

/-- The prime of evaluation at infinity. -/
noncomputable def infinityPoint : PrimeSpectrum sequences :=
  evaluationPrime evalInfinity

private theorem mem_basicOpen_evaluation (f : sequences) (e : sequences →+* ZMod 2) :
    evaluationPrime e ∈ PrimeSpectrum.basicOpen f ↔ e f ≠ 0 :=
  PrimeSpectrum.mem_basicOpen _ _

/-- The sequence supported at a single finite index. -/
def delta (n : ℕ) : sequences :=
  ⟨fun m => if m = n then 1 else 0, 0, n + 1,
    fun _ hm => ite_eq_right (by omega)⟩

theorem finitePoint_ne_infinityPoint (n : ℕ) : finitePoint n ≠ infinityPoint := by
  have hfin : finitePoint n ∈ PrimeSpectrum.basicOpen (delta n) := by
    apply (mem_basicOpen_evaluation _ _).2
    change (if n = n then (1 : ZMod 2) else 0) ≠ 0
    simp
  have hinf : infinityPoint ∉ PrimeSpectrum.basicOpen (delta n) := by
    have he : evalInfinity (delta n) = 0 := by
      apply eventualValue_eq
      exact ⟨n + 1, fun m hm => show (if m = n then (1 : ZMod 2) else 0) = 0 from
        ite_eq_right (by omega)⟩
    exact fun h => (mem_basicOpen_evaluation _ _).1 h he
  exact fun h => hinf (h ▸ hfin)

/-- A basic open containing infinity contains all sufficiently late finite evaluation primes. -/
theorem eventually_finitePoint_mem_basicOpen (f : sequences)
    (h : infinityPoint ∈ PrimeSpectrum.basicOpen f) :
    ∃ N, ∀ n, N ≤ n → finitePoint n ∈ PrimeSpectrum.basicOpen f := by
  obtain ⟨N, hN⟩ := evalFinite_eventually_eq f
  refine ⟨N, fun n hn => (mem_basicOpen_evaluation _ _).2 ?_⟩
  rw [hN n hn]
  exact (mem_basicOpen_evaluation _ _).1 h

theorem isIdempotentElem (f : sequences) : IsIdempotentElem f := by
  apply Subtype.ext
  funext n
  change f.val n * f.val n = f.val n
  generalize f.val n = a
  have ha : a.val = 0 ∨ a.val = 1 := by have := a.val_lt; omega
  rcases ha with ha | ha
  · have : a = 0 := ZMod.val_injective 2 ha
    simp [this]
  · have : a = 1 := ZMod.val_injective 2 ha
    simp [this]

theorem isClopen_basicOpen (f : sequences) :
    IsClopen (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum sequences)) := by
  apply PrimeSpectrum.isClopen_basicOpen_of_mul_add f (1 - f)
  · rw [mul_sub, mul_one, isIdempotentElem f, sub_self]
  · exact add_sub_cancel f 1

/-- All components are singletons, by separation with clopen basic opens. -/
theorem component_eq_singleton (p : PrimeSpectrum sequences) :
    connectedComponent p = {p} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro q hq
  suffices q.asIdeal = p.asIdeal from Set.mem_singleton_iff.mpr (PrimeSpectrum.ext this)
  ext f
  have mem_imp (r t : PrimeSpectrum sequences) (ht : t ∈ connectedComponent r)
      (hr : f ∉ r.asIdeal) : f ∉ t.asIdeal :=
    (PrimeSpectrum.mem_basicOpen f t).1
      ((isClopen_basicOpen f).connectedComponent_subset ((PrimeSpectrum.mem_basicOpen f r).2 hr) ht)
  have hp : p ∈ connectedComponent q := by
    rw [← connectedComponent_eq hq]
    exact mem_connectedComponent
  exact not_iff_not.mp ⟨mem_imp q p hp, mem_imp p q hq⟩

/-- The component of evaluation at infinity is not open in the actual prime spectrum. -/
theorem not_isOpen_infinityComponent : ¬ IsOpen (connectedComponent infinityPoint) := by
  intro h
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp h _ mem_connectedComponent
  obtain ⟨N, hN⟩ := eventually_finitePoint_mem_basicOpen f hf
  have hmem := hsub (hN N le_rfl)
  rw [component_eq_singleton, Set.mem_singleton_iff] at hmem
  exact finitePoint_ne_infinityPoint N hmem

end HigherToposTheory.EventuallyConstantSpectrum
