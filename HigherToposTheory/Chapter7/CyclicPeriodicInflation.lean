module

public import HigherToposTheory.Chapter7.CyclicPeriodicBarHomotopy
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic inflation and divisibility

The actual inflation map for a finite cyclic quotient becomes scalar
multiplication by the kernel cardinality to the power `i / 2`, followed
by the coefficient intertwiner, in the native periodic cochain complex.
This gives divisibility criteria for vanishing in the calculation cited
in HTT Warning 7.2.2.31 (April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Rep HomologicalComplex
open HigherToposTheory.CyclicPeriodicBarHomotopy
open HigherToposTheory.CyclicPeriodicRefinement
open HigherToposTheory.BarCohomologyInflation

universe u

namespace HigherToposTheory.CyclicPeriodicInflation

variable {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
variable (q : G →* H) (hq : Function.Surjective q) (g : G)
  (hg : ∀ x, x ∈ Subgroup.zpowers g)
variable {A : Rep R H} {B : Rep R G} (f : Rep.res q A ⟶ B)

/-- The actual periodic pullback, evaluated at the regular basis unit. -/
theorem periodicPullback_eval (i : ℕ) (σ : leftRegular R H ⟶ A) :
    ((pullbackHomCochains q (periodicQuotientMap q hq g hg) f).f i σ).hom
      (MonoidAlgebra.single 1 1) =
      (Nat.card q.ker) ^ (i / 2) • f.hom (σ.hom (MonoidAlgebra.single 1 1)) := by
  change ((periodicQuotientMap q hq g hg).f i ≫
    (Rep.resFunctor q).map σ ≫ f).hom (MonoidAlgebra.single 1 1) = _
  rw [periodicQuotientMap_f]
  change (((Nat.card q.ker) ^ (i / 2) • regularQuotient (R := R) q) ≫
    (Rep.resFunctor q).map σ ≫ f).hom (MonoidAlgebra.single 1 1) = _
  rw [Preadditive.nsmul_comp]
  simp only [Rep.nsmul_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply]
  rw [regularQuotient_single, map_one, Rep.resMap_hom_apply]

/-- The actual pullback expressed in Mathlib's periodic module cochain complexes. -/
def periodicModuleMap :
    Rep.FiniteCyclicGroup.moduleCatCochainComplex A (q g) ⟶
      Rep.FiniteCyclicGroup.moduleCatCochainComplex B g :=
  (Rep.FiniteCyclicGroup.homResolutionIso A (q g)
    (generator_image_of_surjective q hq g hg)).inv ≫
    pullbackHomCochains q (periodicQuotientMap q hq g hg) f ≫
      (Rep.FiniteCyclicGroup.homResolutionIso B g hg).hom

set_option backward.isDefEq.respectTransparency false in
/-- The genuine inflation on periodic module cochains is the stated scalar
multiple of the coefficient map in every degree, including zero and one. -/
theorem periodicModuleMap_f_apply (i : ℕ) (x : A) :
    (periodicModuleMap q hq g hg f).f i x =
      (Nat.card q.ker) ^ (i / 2) • f.hom x := by
  change ((pullbackHomCochains q (periodicQuotientMap q hq g hg) f).f i
    ((leftRegularHomEquiv A).symm x)).hom (MonoidAlgebra.single 1 1) = _
  rw [periodicPullback_eval, leftRegularHomEquiv_symm_single, map_one, one_apply_eq_self]

/-- The comparison of actual ordinary group cohomology with the cohomology of
Mathlib's periodic module cochain complex. -/
def periodicModuleHomologyIso (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (B : Rep R G) (i : ℕ) :
    groupCohomology B i ≅ (Rep.FiniteCyclicGroup.moduleCatCochainComplex B g).homology i :=
  periodicHomologyIso g hg B i ≪≫
    homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso B g hg) i

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordinary group cohomology map is conjugate to the homology map
of the periodic module cochain map. -/
theorem periodicModuleHomologyIso_natural (i : ℕ) :
    groupCohomology.map q f i ≫ (periodicModuleHomologyIso g hg B i).hom =
      (periodicModuleHomologyIso (q g) (generator_image_of_surjective q hq g hg) A i).hom ≫
        homologyMap (periodicModuleMap q hq g hg f) i := by
  let I := Rep.FiniteCyclicGroup.homResolutionIso A (q g)
    (generator_image_of_surjective q hq g hg)
  let J := Rep.FiniteCyclicGroup.homResolutionIso B g hg
  let m := pullbackHomCochains q (periodicQuotientMap q hq g hg) f
  change groupCohomology.map q f i ≫ (periodicHomologyIso g hg B i).hom ≫
      homologyMap J.hom i =
    ((periodicHomologyIso (q g) (generator_image_of_surjective q hq g hg) A i).hom ≫
      homologyMap I.hom i) ≫ homologyMap (I.inv ≫ m ≫ J.hom) i
  rw [← Category.assoc, periodicHomologyIso_natural q hq g hg f i, Category.assoc]
  simp only [homologyMap_comp, Category.assoc]
  rw [← homologyMap_comp_assoc, Iso.hom_inv_id, homologyMap_id, Category.id_comp]

section Boundaries

variable {K L : CochainComplex (ModuleCat R) ℕ}

/-- If the image of every degree-`i` cycle is a boundary, the actual homology
map is zero. Here `j` is any degree from which the exhibited boundary comes. -/
theorem homologyMap_eq_zero_of_cycles (m : K ⟶ L) (i j : ℕ)
    (h : ∀ x : K.X i, K.d i (i + 1) x = 0 →
      ∃ y : L.X j, L.d j i y = m.f i x) : homologyMap m i = 0 := by
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change L.homologyπ i (cyclesMap m i z) = 0
  have hz := congrArg (fun a : K.cycles i ⟶ K.X (i + 1) => a z) (K.iCycles_d (j := i + 1) i)
  change K.d i (i + 1) (K.iCycles i z) = 0 at hz
  obtain ⟨y, hy⟩ := h (K.iCycles i z) hz
  have h₁ := congrArg (fun a : K.cycles i ⟶ L.X i => a z) (cyclesMap_i m i)
  change L.iCycles i (cyclesMap m i z) = m.f i (K.iCycles i z) at h₁
  have h₂ := congrArg (fun a : L.X j ⟶ L.X i => a y) (L.toCycles_i (i := j) (j := i))
  change L.iCycles i (L.toCycles j i y) = L.d j i y at h₂
  have heq : cyclesMap m i z = L.toCycles j i y :=
    (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance (h₁.trans (hy.symm.trans h₂.symm))
  rw [heq]
  exact congrArg (fun a : L.X j ⟶ L.homology i => a y) (L.toCycles_comp_homologyπ j i)

end Boundaries

/-- The actual periodic differential in adjacent degrees, expressed on elements. -/
theorem periodicModule_d_succ (B : Rep R G) (g : G) (i : ℕ) (x : B) :
    (Rep.FiniteCyclicGroup.moduleCatCochainComplex B g).d i (i + 1) x =
      if Even i then B.ρ g x - x else B.ρ.norm x := by
  classical
  have hrel : (ComplexShape.up ℕ).Rel i (i + 1) := rfl
  change (if _ : (ComplexShape.up ℕ).Rel i (i + 1) then
      if Even i then ModuleCat.ofHom (applyAsHom B g - 𝟙 B).hom.toLinearMap
      else ModuleCat.ofHom B.norm.asHom.hom.toLinearMap else 0) x = _
  by_cases hi : Even i
  · simp only [hrel, hi, ↓reduceDIte, ↓reduceIte]
    change (applyAsHom B g - 𝟙 B).hom x = _
    simp [Rep.sub_hom, Rep.applyAsHom]
  · simp only [hrel, hi, ↓reduceDIte, ↓reduceIte]
    rfl

/-- The norm of an invariant element is the cardinality times that element. -/
theorem norm_eq_card_nsmul (B : Rep R G) (x : B) (hx : ∀ a : G, B.ρ a x = x) :
    B.ρ.norm x = Nat.card G • x := by
  simp [Representation.norm, LinearMap.sum_apply, hx, Nat.card_eq_fintype_card]

/-- If the norm is zero, the cardinality multiple lies in the range of the
generator-minus-identity operator. This follows from Mathlib's coinvariant
quotient and its cyclic description. -/
theorem card_nsmul_mem_range_of_norm_eq_zero (B : Rep R G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (x : B) (hx : B.ρ.norm x = 0) :
    Nat.card G • x ∈ LinearMap.range (B.ρ g - LinearMap.id) := by
  rw [← Representation.FiniteCyclicGroup.coinvariantsKer_eq_range B.ρ g hg,
    ← Representation.Coinvariants.mk_eq_zero]
  have h := congrArg (Representation.Coinvariants.mk B.ρ) hx
  simpa [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card] using h

set_option backward.isDefEq.respectTransparency false in
/-- Positive even-degree inflation vanishes if the kernel-cardinality multiplier
is divisible by the cardinality of the larger group. -/
theorem periodicModuleMap_homology_even_eq_zero (i : ℕ) (hi : Even i) (h₀ : i ≠ 0)
    (hdvd : Nat.card G ∣ (Nat.card q.ker) ^ (i / 2)) :
    homologyMap (periodicModuleMap q hq g hg f) i = 0 := by
  apply homologyMap_eq_zero_of_cycles _ i (i - 1)
  intro x hx
  change A at x
  rw [periodicModule_d_succ] at hx
  simp only [hi, ↓reduceIte, sub_eq_zero] at hx
  have hfix : B.ρ g (f.hom x) = f.hom x := by
    rw [← Rep.hom_comm_apply f g]
    change f.hom (A.ρ (q g) x) = f.hom x
    rw [hx]
  have hinv := (Representation.mem_invariants_iff_of_forall_mem_zpowers B.ρ g hg _).2 hfix
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k • f.hom x, ?_⟩
  have hidx : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.pos_of_ne_zero h₀)
  have hodd : ¬ Even (i - 1) := by
    intro he
    have h := Nat.even_add_one.not_left.mpr he
    rw [hidx] at h
    exact h hi
  have hn := periodicModule_d_succ B g (i - 1) (k • f.hom x)
  rw [hidx] at hn
  simp only [hodd, ↓reduceIte] at hn
  rw [hn, periodicModuleMap_f_apply, hk]
  rw [map_nsmul, norm_eq_card_nsmul B _ hinv, mul_nsmul, smul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Odd-degree inflation vanishes if the kernel-cardinality multiplier is
divisible by the cardinality of the smaller group. -/
theorem periodicModuleMap_homology_odd_eq_zero (i : ℕ) (hi : Odd i)
    (hdvd : Nat.card H ∣ (Nat.card q.ker) ^ (i / 2)) :
    homologyMap (periodicModuleMap q hq g hg f) i = 0 := by
  apply homologyMap_eq_zero_of_cycles _ i (i - 1)
  intro x hx
  change A at x
  rw [periodicModule_d_succ] at hx
  simp only [Nat.not_even_iff_odd.mpr hi, ↓reduceIte] at hx
  obtain ⟨y, hy⟩ := card_nsmul_mem_range_of_norm_eq_zero A (q g)
    (generator_image_of_surjective q hq g hg) x hx
  change A.ρ (q g) y - y = Nat.card H • x at hy
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k • f.hom y, ?_⟩
  have hidx : i - 1 + 1 = i := Nat.sub_add_cancel (by obtain ⟨m, hm⟩ := hi; omega)
  have heven : Even (i - 1) := by
    rw [← hidx, Nat.odd_add_one] at hi
    exact Nat.not_odd_iff_even.mp hi
  have hn := periodicModule_d_succ B g (i - 1) (k • f.hom y)
  rw [hidx] at hn
  simp only [heven, ↓reduceIte] at hn
  rw [hn, periodicModuleMap_f_apply, hk, map_nsmul, ← nsmul_sub,
    ← Rep.hom_comm_apply f g]
  change k • (f.hom (A.ρ (q g) y) - f.hom y) = _
  rw [← map_sub, hy, map_nsmul, mul_nsmul, smul_comm]

include hq g hg in
/-- Vanishing in positive even degree of the actual ordinary cohomology map. -/
theorem groupCohomology_map_even_eq_zero (i : ℕ) (hi : Even i) (h₀ : i ≠ 0)
    (hdvd : Nat.card G ∣ (Nat.card q.ker) ^ (i / 2)) : groupCohomology.map q f i = 0 := by
  rw [← cancel_mono (periodicModuleHomologyIso g hg B i).hom,
    periodicModuleHomologyIso_natural q hq g hg f i, periodicModuleMap_homology_even_eq_zero q hq g hg f i hi h₀ hdvd,
    comp_zero, zero_comp]

include hq g hg in
/-- Vanishing in odd degree of the actual ordinary cohomology map. -/
theorem groupCohomology_map_odd_eq_zero (i : ℕ) (hi : Odd i)
    (hdvd : Nat.card H ∣ (Nat.card q.ker) ^ (i / 2)) : groupCohomology.map q f i = 0 := by
  rw [← cancel_mono (periodicModuleHomologyIso g hg B i).hom,
    periodicModuleHomologyIso_natural q hq g hg f i, periodicModuleMap_homology_odd_eq_zero q hq g hg f i hi hdvd,
    comp_zero, zero_comp]

end HigherToposTheory.CyclicPeriodicInflation
