module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Lower cycles in Wall's finiteness argument

This is the chain complex input to the finite generation step in Wall's proof
of Theorem A (printed p. 60), cited in HTT Remark 5.4.1.6. Exactness in lower
degrees makes the corresponding sequences of cycles split over an arbitrary
coefficient ring.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ)

private theorem iCycles_comp_toCycles (k : ℕ) :
    C.iCycles (k + 1) ≫ C.toCycles (k + 1) k = 0 := by
  simp [← cancel_mono (C.iCycles k)]

/-- If the complex is exact in degree `k` and its cycles there are projective,
the actual inclusion of cycles in degree `k+1` and the differential into cycles
in degree `k` form a split short exact sequence. -/
noncomputable def lowerCyclesSplitting (k : ℕ) (h : C.ExactAt k)
    [Module.Projective R (C.cycles k)] :
    (ShortComplex.mk (C.iCycles (k + 1)) (C.toCycles (k + 1) k)
      (by simp [← cancel_mono (C.iCycles k)])).Splitting := by
  have epiToCycles (j : ℕ) (hj : (ComplexShape.down ℕ).prev k = j) :
      Epi (C.toCycles j k) := by
    subst j
    have heq : C.toCycles ((ComplexShape.down ℕ).prev k) k = (C.sc k).toCycles := by
      apply (cancel_mono (C.iCycles k)).1
      rw [C.toCycles_i]
      exact ((C.sc k).toCycles_i).symm
    rw [heq]
    exact ((C.sc k).exact_iff_epi_toCycles).1 h
  let p := C.toCycles (k + 1) k
  haveI : Epi p := epiToCycles _ (ChainComplex.prev _ _)
  let s := Projective.factorThru (𝟙 (C.cycles k)) p
  have hs : s ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let S := ShortComplex.mk (C.iCycles (k + 1)) p (iCycles_comp_toCycles C k)
  have hkernel : IsLimit (KernelFork.ofι S.f S.zero) :=
    isKernelOfComp (C.iCycles k) (C.d (k + 1) k)
      (C.cyclesIsKernel (k + 1) k (ChainComplex.next_nat_succ k)) S.zero
      (C.toCycles_i (k + 1) k)
  exact ShortComplex.Splitting.ofExactOfSection S (ShortComplex.exact_of_f_is_kernel S hkernel)
    s hs (inferInstance : Mono (C.iCycles (k + 1)))

/-- Over any ring, exactness strictly below degree `n` makes the cycles in
degree `n` finitely generated and projective when the chain modules are so. -/
theorem finite_projective_cycles_of_exactAt_below (n : ℕ)
    (hfinite : ∀ i, Module.Finite R (C.X i))
    (hprojective : ∀ i, Module.Projective R (C.X i))
    (hexact : ∀ k < n, C.ExactAt k) :
    Module.Finite R (C.cycles n) ∧ Module.Projective R (C.cycles n) := by
  induction n with
  | zero =>
    have := hfinite 0
    have := hprojective 0
    let e := C.iCyclesIso 0 0 ChainComplex.next_nat_zero (C.shape 0 0 (by decide))
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Projective.of_equiv e.symm.toLinearEquiv⟩
  | succ k ih =>
    have := (ih (fun j hj => hexact j (Nat.lt_succ_of_lt hj))).2
    have := hfinite (k + 1)
    have := hprojective (k + 1)
    let split := lowerCyclesSplitting C k (hexact k (Nat.lt_succ_self k))
    have hr : split.r.hom.comp (C.iCycles (k + 1)).hom = LinearMap.id :=
      ModuleCat.hom_ext_iff.mp split.f_r
    exact ⟨Module.Finite.of_surjective split.r.hom
      (Function.RightInverse.surjective (LinearMap.congr_fun hr)),
      Module.Projective.of_split (C.iCycles (k + 1)).hom split.r.hom hr⟩

/-- If the lower homology vanishes, the first possible homology module is
finitely generated. It is a quotient of the finitely generated cycles by the
actual homology class map. -/
theorem finite_homology_of_exactAt_below (n : ℕ)
    (hfinite : ∀ i, Module.Finite R (C.X i))
    (hprojective : ∀ i, Module.Projective R (C.X i))
    (hexact : ∀ k < n, C.ExactAt k) :
    Module.Finite R (C.homology n) := by
  have := (finite_projective_cycles_of_exactAt_below C n hfinite hprojective hexact).1
  exact Module.Finite.of_surjective (C.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The finite generation result expressed using vanishing of the lower
homology objects. -/
theorem finite_homology_of_isZero_below (n : ℕ)
    (hfinite : ∀ i, Module.Finite R (C.X i))
    (hprojective : ∀ i, Module.Projective R (C.X i))
    (hzero : ∀ k < n, IsZero (C.homology k)) :
    Module.Finite R (C.homology n) :=
  finite_homology_of_exactAt_below C n hfinite hprojective
    (fun k hk => (C.exactAt_iff_isZero_homology k).2 (hzero k hk))

end HigherToposTheory
