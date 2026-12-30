module

public import HigherToposTheory.Chapter7.PadicCarryCocycle
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# The carry class in Mathlib's continuous cohomology

The explicit integral carry from the reduction of p-adic integers modulo `p`
represents a nonzero class in Mathlib's continuous group cohomology in degree
2, with trivial discrete integral coefficients. This is the lower-bound input
for the group cohomological dimension cited in HTT Warning 7.2.2.31 (April 2017,
printed p. 736 / PDF p. 754). The upper bound and comparison to the topos
cohomology are separate steps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopRep ContRepresentation

namespace HigherToposTheory.WielandProfiniteSite

/-- The trivial continuous representation of the p-adic group on the discrete integers. -/
abbrev integralTrivialRep (p : ℕ) [Fact p.Prime] : TopRep ℤ (Multiplicative ℤ_[p]) :=
  TopRep.of (ContRepresentation.trivial ℤ (Multiplicative ℤ_[p]) ℤ)

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "PC" p => TopRep.homogeneousCochains (integralTrivialRep p)

/-- The homogeneous continuous cochain obtained by taking consecutive differences
in the three variables. -/
def homogeneousCarryMap (p : ℕ) [Fact p.Prime] : C(PG p, C(PG p, C(PG p, ℤ))) := by
  let f : C((PG p) × (PG p) × (PG p), ℤ) := (carryCochain p).comp ⟨fun q ↦
      (q.2.1.toAdd - q.1.toAdd, q.2.2.toAdd - q.2.1.toAdd), by
        change Continuous (fun q : ℤ_[p] × ℤ_[p] × ℤ_[p] ↦
          (q.2.1 - q.1, q.2.2 - q.2.1))
        fun_prop⟩
  exact ⟨fun x ↦ (f.curry x).curry, ContinuousMap.continuous_curry.comp f.curry.continuous⟩

@[simp]
theorem homogeneousCarryMap_apply (x y z : PG p) :
    homogeneousCarryMap p x y z = carry (y.toAdd - x.toAdd) (z.toAdd - y.toAdd) := rfl

/-- The homogeneous carry is invariant under the diagonal group action. -/
def homogeneousCarry (p : ℕ) [Fact p.Prime] : (PC p).X 2 :=
  ⟨homogeneousCarryMap p, by
    intro g
    ext x y z
    simp only [coind₁_apply_apply, integralTrivialRep, trivial_apply,
      homogeneousCarryMap_apply]
    change carry ((-g.toAdd + y.toAdd) - (-g.toAdd + x.toAdd))
      ((-g.toAdd + z.toAdd) - (-g.toAdd + y.toAdd)) =
      carry (y.toAdd - x.toAdd) (z.toAdd - y.toAdd)
    congr 1 <;> abel⟩

/-- The degree-one homogeneous differential evaluated on three group elements. -/
theorem degreeOneHomogeneousDifferential_apply (τ : (PC p).X 1) (x y z : PG p) :
    (((PC p).d 1 2).hom τ).val x y z = τ.val y z - τ.val x z + τ.val x y := by
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.comp_apply,
    ContinuousMap.const_apply, ContinuousMap.sub_apply, ContinuousMap.coe_mk]
  ring

/-- The degree-two homogeneous differential evaluated on four group elements. -/
theorem degreeTwoHomogeneousDifferential_apply (σ : (PC p).X 2) (w x y z : PG p) :
    (((PC p).d 2 3).hom σ).val w x y z =
      σ.val x y z - σ.val w y z + σ.val w x z - σ.val w x y := by
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.comp_apply,
    ContinuousMap.const_apply, ContinuousMap.sub_apply, ContinuousMap.coe_mk]
  ring

/-- The degree-two differential vanishes on the invariant homogeneous carry. -/
theorem homogeneousCarry_closed : ((PC p).d 2 3).hom (homogeneousCarry p) = 0 := by
  apply Subtype.ext
  ext w x y z
  rw [degreeTwoHomogeneousDifferential_apply]
  simp only [ZeroMemClass.coe_zero, ContinuousMap.zero_apply]
  change carry (y.toAdd - x.toAdd) (z.toAdd - y.toAdd) -
      carry (y.toAdd - w.toAdd) (z.toAdd - y.toAdd) +
      carry (x.toAdd - w.toAdd) (z.toAdd - x.toAdd) -
      carry (x.toAdd - w.toAdd) (y.toAdd - x.toAdd) = 0
  have h := carry_cocycle (x.toAdd - w.toAdd) (y.toAdd - x.toAdd) (z.toAdd - y.toAdd)
  have h₁ : x.toAdd - w.toAdd + (y.toAdd - x.toAdd) = y.toAdd - w.toAdd := by abel
  have h₂ : y.toAdd - x.toAdd + (z.toAdd - y.toAdd) = z.toAdd - x.toAdd := by abel
  simpa only [h₁, h₂] using h

/-- Identify the actual degree-two cycles with the kernel of the continuous differential. -/
abbrev degreeTwoCyclesIso (p : ℕ) [Fact p.Prime] : (PC p).cycles 2 ≅
    TopModuleCat.ker ((PC p).d 2 3) :=
  KernelFork.mapIsoOfIsLimit ((PC p).cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

/-- The carry as an element of the actual homogeneous cycle object. -/
def carryCycle (p : ℕ) [Fact p.Prime] : (PC p).cycles 2 :=
  (degreeTwoCyclesIso p).inv ⟨homogeneousCarry p, homogeneousCarry_closed⟩

/-- The cycle includes into the original cochain object as the homogeneous carry. -/
theorem carryCycle_iCycles (p : ℕ) [Fact p.Prime] :
    (PC p).iCycles 2 (carryCycle p) = homogeneousCarry p := by
  have hi : (degreeTwoCyclesIso p).inv ≫ (PC p).iCycles 2 =
      TopModuleCat.kerι ((PC p).d 2 3) := by
    have h := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι ((PC p).d 2 3)) (TopModuleCat.kerι_comp _))
      ((PC p).cyclesIsKernel 2 3 (by simp)) (𝟙 (Arrow.mk ((PC p).d 2 3)))
    change (degreeTwoCyclesIso p).inv ≫ (PC p).iCycles 2 =
      TopModuleCat.kerι ((PC p).d 2 3) ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  exact ConcreteCategory.congr_hom hi ⟨homogeneousCarry p, homogeneousCarry_closed⟩

/-- The image of the carry in Mathlib's actual degree-two continuous cohomology group. -/
def carryClass (p : ℕ) [Fact p.Prime] : continuousCohomology 2 (integralTrivialRep p) :=
  (PC p).homologyπ 2 (carryCycle p)

/-- If the class were zero, its homogeneous cochain would be a genuine boundary in
Mathlib's complex. The proof uses the cokernel of the differential into cycles. -/
private theorem exists_primitive_of_carryClass_eq_zero (h : carryClass p = 0) :
    ∃ τ : (PC p).X 1, ((PC p).d 1 2).hom τ = homogeneousCarry p := by
  let d := (PC p).toCycles 1 2
  let E := CokernelCofork.mapIsoOfIsColimit ((PC p).homologyIsCokernel 1 2 (by simp))
    (TopModuleCat.isColimitCoker d) (Iso.refl _)
  have hπ : (PC p).homologyπ 2 ≫ E.hom = TopModuleCat.cokerπ d := by
    have he := CokernelCofork.π_mapOfIsColimit ((PC p).homologyIsCokernel 1 2 (by simp))
      (CokernelCofork.ofπ (TopModuleCat.cokerπ d) (TopModuleCat.comp_cokerπ _))
      (𝟙 (Arrow.mk d))
    change (PC p).homologyπ 2 ≫ E.hom = 𝟙 _ ≫ TopModuleCat.cokerπ d at he
    simpa only [Category.id_comp] using he
  have hq := ConcreteCategory.congr_hom hπ (carryCycle p)
  change E.hom (carryClass p) = d.hom.range.mkQ (carryCycle p) at hq
  rw [h] at hq
  have hq' : d.hom.range.mkQ (carryCycle p) = 0 := by simpa using hq.symm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq'
  obtain ⟨τ, hτ⟩ := hq'
  refine ⟨τ, ?_⟩
  have hd := congrArg (fun t : (PC p).cycles 2 ↦ (PC p).iCycles 2 t) hτ
  change (d ≫ (PC p).iCycles 2) τ = (PC p).iCycles 2 (carryCycle p) at hd
  rwa [HomologicalComplex.toCycles_i, carryCycle_iCycles] at hd

/-- Diagonal invariance of a degree-one homogeneous cochain identifies its values
on `(g, gh)` and `(1, h)`. -/
theorem degreeOneHomogeneousCochain_shift (τ : (PC p).X 1) (g h : PG p) :
    τ.val g (g * h) = τ.val 1 h := by
  have he := congrArg (fun f : C(PG p, C(PG p, ℤ)) ↦ f g (g * h)) (τ.property g)
  simp only [coind₁_apply_apply, integralTrivialRep, trivial_apply, inv_mul_cancel,
    inv_mul_cancel_left] at he
  exact he.symm

/-- The homogeneous carry cannot be a boundary of an actual first cochain. -/
theorem homogeneousCarry_not_boundary :
    ¬ ∃ τ : (PC p).X 1, ((PC p).d 1 2).hom τ = homogeneousCarry p := by
  rintro ⟨τ, hτ⟩
  let b : C(ℤ_[p], ℤ) := (τ.val 1).comp ⟨Multiplicative.ofAdd, continuous_id⟩
  apply carry_not_coboundary (p := p)
  refine ⟨b, fun g h ↦ ?_⟩
  let x : PG p := Multiplicative.ofAdd g
  let y : PG p := Multiplicative.ofAdd h
  have he := congrArg (fun σ : (PC p).X 2 ↦ σ.val 1 x (x * y)) hτ
  rw [degreeOneHomogeneousDifferential_apply, degreeOneHomogeneousCochain_shift] at he
  change τ.val 1 (Multiplicative.ofAdd h) - τ.val 1 (Multiplicative.ofAdd (g + h)) +
      τ.val 1 (Multiplicative.ofAdd g) = carry (g - 0) (g + h - g) at he
  rw [sub_zero, add_sub_cancel_left] at he
  change carry g h = τ.val 1 (Multiplicative.ofAdd g) + τ.val 1 (Multiplicative.ofAdd h) -
    τ.val 1 (Multiplicative.ofAdd (g + h))
  linarith

/-- The actual degree-two continuous cohomology class of the carry is nonzero. -/
theorem carryClass_ne_zero (p : ℕ) [Fact p.Prime] : carryClass p ≠ 0 := by
  intro h
  exact homogeneousCarry_not_boundary (exists_primitive_of_carryClass_eq_zero h)

/-- Mathlib's actual continuous integral cohomology in degree two is nontrivial. -/
theorem nontrivial_continuousH2 (p : ℕ) [Fact p.Prime] :
    Nontrivial (continuousCohomology 2 (integralTrivialRep p)) :=
  ⟨⟨carryClass p, 0, carryClass_ne_zero p⟩⟩

end HigherToposTheory.WielandProfiniteSite
