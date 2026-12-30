module

public import HigherToposTheory.Chapter7.WielandCircleDiagram
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# The period maps on the positive generators

For the tower in HTT Warning 7.2.2.31 (April 2017, printed p. 737), going
from period `p^m` to period `p^n` multiplies winding numbers by `p^(m-n)`.
The computation also gives a relative nullhomotopy after restriction for
any map whose positive loop has p-power order.
-/

@[expose] public section

noncomputable section

open AddCircle unitInterval

namespace HigherToposTheory.WielandProfiniteSite

variable {p m n : ℕ} [Fact p.Prime]

/-- Period reduction, bundled for use on compact-open mapping spaces. -/
def periodMap (p : ℕ) [Fact p.Prime] (h : n ≤ m) :
    C(wielandCircle p m, wielandCircle p n) :=
  ⟨circleProjection h, continuous_circleProjection h⟩

@[simp] theorem periodMap_zero (h : n ≤ m) : periodMap p h 0 = 0 :=
  map_zero (circleProjection (p := p) h)

/-- The positively oriented generator, with basepoint the image of zero. -/
def positiveCircleClass (r : ℝ) : FundamentalGroup (AddCircle r) 0 :=
  .of (.mk (zsmulLoop r 0 1))

private theorem circleClass_pow {r : ℝ} [Fact (0 < r)] (k : ℕ) :
    FundamentalGroup.fromPath (.mk (zsmulLoop r 0 (k : ℤ))) =
      positiveCircleClass r ^ k := by
  apply (windingNumberIso (p := r) (↑(0 : ℝ))).injective
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  change windingNumber _ = k • windingNumber _
  unfold positiveCircleClass
  rw [windingNumber_zsmulLoop, windingNumber_zsmulLoop]
  simp

private theorem periodMap_positive_path (h : n ≤ m) :
    ((zsmulLoop ((p : ℝ) ^ m) 0 1).map (periodMap p h).continuous).cast
      (periodMap_zero h).symm (periodMap_zero h).symm =
      zsmulLoop ((p : ℝ) ^ n) 0 (↑(p ^ (m - n) : ℕ)) := by
  ext t
  change circleProjection (p := p) h (zsmulLoop ((p : ℝ) ^ m) 0 1 t) = _
  rw [zsmulLoop_apply, zsmulLoop_apply, one_smul, coe_zero, add_zero, coe_zero, add_zero,
    circleProjection_coe, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow]
  have he : (p : ℝ) ^ m = (p : ℝ) ^ n * (p : ℝ) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [he]
  congr 1
  ring

/-- The original projection takes the positive generator to the specified
power, with no translation or change of orientation. -/
theorem periodMap_positiveCircleClass (h : n ≤ m) :
    FundamentalGroup.mapOfEq (periodMap p h) (periodMap_zero h) (positiveCircleClass ((p : ℝ) ^ m)) =
      positiveCircleClass ((p : ℝ) ^ n) ^ (p ^ (m - n)) := by
  let : Fact (0 < (p : ℝ) ^ n) := ⟨wielandCircle_period_pos (p := p) n⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath (.mk (((zsmulLoop ((p : ℝ) ^ m) 0 1).map
    (periodMap p h).continuous).cast (periodMap_zero h).symm (periodMap_zero h).symm)) = _
  rw [periodMap_positive_path]
  exact circleClass_pow _


variable {Q : Type*} [TopologicalSpace Q]

private theorem homotopicRel_const_of_positiveCircleClass {r : ℝ} [hr : Fact (0 < r)]
    (f : C(AddCircle r, Q))
    (hf : FundamentalGroup.map f 0 (positiveCircleClass r) = 1) :
    f.HomotopicRel (ContinuousMap.const _ (f 0)) {0} := by
  have h : ((zsmulLoop r 0 1).map f.continuous).Homotopic (Path.refl (f 0)) :=
    Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hf)
  obtain ⟨H⟩ := h
  -- Regard the homotopy as a path at each circle parameter. The two
  -- endpoint paths coincide, so these paths descend to the circle.
  let u (a : ℝ) : I := Set.projIcc 0 1 zero_le_one (a / r)
  let g (a : ℝ) : C(I, Q) := ⟨fun t ↦ H (t, u a), by fun_prop⟩
  have U : ∀ a ∈ Set.Icc (0 : ℝ) r, (u a : ℝ) = a / r := by
    intro a ha
    have hd : a / r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha.1 hr.out.le, (div_le_one hr.out).2 ha.2⟩
    unfold u
    rw [Set.projIcc_of_mem zero_le_one hd]
  have h₀ : u 0 = 0 := Subtype.ext ((U _ ⟨le_rfl, hr.out.le⟩).trans (zero_div _))
  have h₁ : u r = 1 := Subtype.ext ((U _ ⟨hr.out.le, le_rfl⟩).trans (div_self hr.out.ne'))
  have hg : g 0 = g r := by
    ext t
    change H (t, u 0) = H (t, u r)
    rw [h₀, h₁, H.source, H.target]
  have hc : Continuous g := by
    have hu : Continuous u := continuous_projIcc.comp (continuous_id.div_const r)
    exact ContinuousMap.continuous_of_continuous_uncurry g
      (H.continuous.comp (continuous_snd.prodMk (hu.comp continuous_fst)))
  let G := liftIco r 0 g
  have hG : Continuous G := liftIco_zero_continuous hg hc.continuousOn
  refine ⟨{ toFun := fun z ↦ G z.2 z.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    obtain ⟨a, ha, rfl⟩ := eq_coe_Ico z
    change liftIco r 0 g _ 0 = _
    rw [liftIco_zero_coe_apply ha]
    change H (0, u a) = f _
    rw [H.apply_zero]
    change f (zsmulLoop r 0 1 (u a)) = _
    rw [zsmulLoop_apply, one_smul, coe_zero, add_zero, U _ ⟨ha.1, ha.2.le⟩, div_mul_cancel₀ _ hr.out.ne']
  · intro z
    obtain ⟨a, ha, rfl⟩ := eq_coe_Ico z
    change liftIco r 0 g _ 1 = _
    rw [liftIco_zero_coe_apply ha]
    exact H.apply_one (u a)
  · rintro t _ rfl
    change liftIco r 0 g (↑(0 : ℝ)) t = f 0
    rw [liftIco_zero_coe_apply ⟨le_rfl, hr.out⟩]
    change H (t, u 0) = f 0
    rw [h₀, H.source, coe_zero]

private theorem mapOfEq_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, Q)) (g : C(X, Y)) {x : X} {y : Y} (e : g x = y)
    (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (f.comp g) (congrArg f e) a =
      FundamentalGroup.map f y (FundamentalGroup.mapOfEq g e a) := by
  subst y
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  rcases a with ⟨a⟩
  change Path.Homotopic.Quotient x x at a
  induction a using Quotient.inductionOn with
  | _ q => rfl

private theorem mapOfEq_trivial {X : Type*} [TopologicalSpace X] (f : C(X, Q))
    {x : X} {y : Q} (e : f x = y) (a : FundamentalGroup X x)
    (h : FundamentalGroup.mapOfEq f e a = 1) : FundamentalGroup.map f x a = 1 := by
  subst y
  rw [FundamentalGroup.mapOfEq_apply] at h
  rcases a with ⟨a⟩
  change Path.Homotopic.Quotient x x at a
  induction a using Quotient.inductionOn with
  | _ q => exact h

/-- Precomposing with the reduction from level `n+k` makes a map relatively
nullhomotopic if the image of the positive generator is killed by `p^k`. -/
theorem periodMap_homotopicRel_const (f : C(wielandCircle p n, Q)) (k : ℕ)
    (hf : FundamentalGroup.map f 0 (positiveCircleClass ((p : ℝ) ^ n)) ^ (p ^ k) = 1) :
    (f.comp (periodMap p (Nat.le_add_right n k))).HomotopicRel
      (ContinuousMap.const _ (f 0)) {0} := by
  let : Fact (0 < (p : ℝ) ^ (n + k)) := ⟨wielandCircle_period_pos (p := p) (n + k)⟩
  let g := periodMap p (Nat.le_add_right n k)
  have hg : g 0 = 0 := periodMap_zero _
  have H : FundamentalGroup.mapOfEq (f.comp g) (congrArg f hg)
      (positiveCircleClass ((p : ℝ) ^ (n + k))) = 1 := by
    rw [mapOfEq_comp f g hg]
    unfold g
    rw [periodMap_positiveCircleClass, Nat.add_sub_cancel_left, map_pow]
    exact hf
  have hH := homotopicRel_const_of_positiveCircleClass (f.comp g)
    (mapOfEq_trivial _ _ _ H)
  rw [ContinuousMap.comp_apply, hg] at hH
  exact hH

end HigherToposTheory.WielandProfiniteSite
