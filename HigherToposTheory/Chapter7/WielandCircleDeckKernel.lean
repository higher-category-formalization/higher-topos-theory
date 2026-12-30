module

public import HigherToposTheory.Chapter7.WielandCircleDiagram
public import Mathlib.Topology.Covering.Quotient

/-!
# Finite translation kernels of the Wieland circle covers

For the circle diagram in HTT Warning 7.2.2.31, the kernel of the original
finite quotient reduction acts by translations on the actual period cover.
Each fiber has a unique such translation carrying any chosen point to any
other point, and the target circle is the topological additive quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AddCircle Topology

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The subgroup of finite translations preserving the period projection
is exactly the kernel of the original finite quotient reduction. -/
theorem translation_projection_eq_zero_iff {m n : ℕ} (h : n ≤ m) (a : ZMod (p ^ m)) :
    circleProjection (p := p) h (circleTranslation m a) = 0 ↔
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 := by
  rw [circleProjection_translation]
  constructor
  · intro hz
    apply circleTranslation_injective (p := p) n
    simpa using hz
  · intro hz
    rw [hz, map_zero]

/-- The original finite translations in the reduction kernel preserve
the actual covering projection. -/
theorem kernel_translation_fixes_projection {m n : ℕ} (h : n ≤ m)
    (a : ZMod (p ^ m))
    (ha : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0)
    (x : wielandCircle p m) :
    circleProjection (p := p) h (x + circleTranslation m a) =
      circleProjection h x := by
  rw [map_add, (translation_projection_eq_zero_iff h a).2 ha, add_zero]

/-- The original finite group acts freely by genuine circle translations. -/
theorem circle_translation_free (m : ℕ) (a b : ZMod (p ^ m)) (x : wielandCircle p m)
    (h : x + circleTranslation m a = x + circleTranslation m b) : a = b := by
  exact circleTranslation_injective (p := p) m (add_left_cancel h)

/-- Translation by an integer class is its literal integer representative. -/
theorem circleTranslation_intCast (m : ℕ) (j : ℤ) :
    circleTranslation (p := p) m (j : ZMod (p ^ m)) = ((j : ℝ) : wielandCircle p m) := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  change AddCircle.equivAddCircle 1 _ one_ne_zero
    (wielandCircle_period_ne_zero (p := p) m) (ZMod.toAddCircle (j : ZMod (p ^ m))) = _
  rw [ZMod.toAddCircle_intCast, AddCircle.equivAddCircle_apply_mk]
  congr 1
  simp [Nat.cast_pow, wielandCircle_period_ne_zero (p := p) m]

/-- Every element in the kernel of the actual covering projection
is the translation of some element of the kernel of finite reduction. -/
theorem kernel_translation_surjective {m n : ℕ} (h : n ≤ m)
    (x : wielandCircle p m) (hx : circleProjection h x = 0) :
    ∃ a : ZMod (p ^ m), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 ∧
      circleTranslation m a = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleProjection_coe] at hx
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff ((p : ℝ) ^ n)).1 hx
  let j : ℤ := z * (p : ℤ) ^ n
  let a : ZMod (p ^ m) := j
  have he : circleTranslation m a = (r : wielandCircle p m) := by
    change circleTranslation m (j : ZMod (p ^ m)) = _
    rw [circleTranslation_intCast]
    congr 1
    rw [← hz]
    simp [j, zsmul_eq_mul]
  refine ⟨a, (translation_projection_eq_zero_iff h a).1 ?_, he⟩
  rw [he, circleProjection_coe]
  exact hx

/-- The original finite quotient kernel is additively isomorphic to the
kernel of the actual period-reduction covering. Its forward map is the
literal native translation. -/
noncomputable def kernelCircleTranslationEquiv {m n : ℕ} (h : n ≤ m) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker ≃+
      (circleProjection (p := p) h).ker := by
  let f : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker →+
      (circleProjection (p := p) h).ker :=
    { toFun := fun a => ⟨circleTranslation m a.val,
        (translation_projection_eq_zero_iff h a.val).2 a.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' a b := Subtype.ext (map_add _ a.val b.val) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (circleTranslation_injective (p := p) m (congrArg Subtype.val hab))
  · intro x
    obtain ⟨a, ha, he⟩ := kernel_translation_surjective h x.val x.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩

/-- Every fiber of the genuine period-reduction map is a torsor under
the original finite quotient kernel, acting by actual translations. -/
theorem circleProjection_eq_iff_exists_unique_kernelTranslation {m n : ℕ} (h : n ≤ m)
    (x y : wielandCircle p m) : circleProjection h x = circleProjection h y ↔
      ∃! a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker,
        x + circleTranslation m a.val = y := by
  constructor
  · intro hxy
    have hz : circleProjection h (y - x) = 0 := by rw [map_sub, ← hxy, sub_self]
    obtain ⟨a, ha, he⟩ := kernel_translation_surjective h (y - x) hz
    refine ⟨⟨a, ha⟩, ?_, ?_⟩
    · change x + circleTranslation m a = y
      rw [he]
      abel
    · intro b hb
      apply Subtype.ext
      apply circle_translation_free m b.val a x
      rw [hb, he]
      abel
  · rintro ⟨a, ha, _⟩
    rw [← ha, kernel_translation_fixes_projection h a.val a.property]

/-- The kernel of the period reduction is finite, via the original finite reduction. -/
theorem circleProjection_kernel_finite {m n : ℕ} (h : n ≤ m) :
    Finite (circleProjection (p := p) h).ker := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact Finite.of_injective (kernelCircleTranslationEquiv h).symm
    (kernelCircleTranslationEquiv h).symm.injective

/-- The actual covering kernel is discrete in the circle topology. -/
theorem circleProjection_kernel_isDiscrete {m n : ℕ} (h : n ≤ m) :
    IsDiscrete ((circleProjection (p := p) h).ker : Set (wielandCircle p m)) := by
  let : Finite (circleProjection (p := p) h).ker := circleProjection_kernel_finite h
  exact (Set.toFinite _).isDiscrete

/-- Period reduction is the native additive quotient covering by its discrete kernel. -/
theorem circleProjection_isAddQuotientCoveringMap {m n : ℕ} (h : n ≤ m) :
    IsAddQuotientCoveringMap (circleProjection (p := p) h)
      (circleProjection (p := p) h).ker := by
  have hq := (circleProjection_isCoveringMap (p := p) h).isOpenMap.isQuotientMap
    (continuous_circleProjection h) (circleProjection_surjective h)
  exact hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (circleProjection_kernel_isDiscrete h)

/-- The native additive quotient by the covering kernel is the target circle. -/
def circleProjectionQuotientEquiv {m n : ℕ} (h : n ≤ m) :
    wielandCircle p m ⧸ (circleProjection (p := p) h).ker ≃+ wielandCircle p n :=
  QuotientAddGroup.liftEquiv _ (circleProjection_surjective h) rfl

/-- The equivalence sends an actual quotient representative to period reduction. -/
@[simp] theorem circleProjectionQuotientEquiv_mk {m n : ℕ} (h : n ≤ m)
    (x : wielandCircle p m) :
    circleProjectionQuotientEquiv h (QuotientAddGroup.mk x) = circleProjection h x := rfl

/-- The quotient identification is a homeomorphism for the native topologies. -/
def circleProjectionQuotientHomeomorph {m n : ℕ} (h : n ≤ m) :
    (wielandCircle p m ⧸ (circleProjection (p := p) h).ker) ≃ₜ wielandCircle p n := by
  let : Fact (0 < (p : ℝ) ^ m) := ⟨wielandCircle_period_pos (p := p) m⟩
  refine Continuous.homeoOfEquivCompactToT2
    (f := (circleProjectionQuotientEquiv h).toEquiv) ?_
  rw [(QuotientAddGroup.isQuotientMap_mk (circleProjection (p := p) h).ker).continuous_iff]
  exact continuous_circleProjection h

/-- The topological quotient identification has the same representative formula. -/
@[simp] theorem circleProjectionQuotientHomeomorph_mk {m n : ℕ} (h : n ≤ m)
    (x : wielandCircle p m) :
    circleProjectionQuotientHomeomorph h (QuotientAddGroup.mk x) = circleProjection h x := rfl

end HigherToposTheory.WielandProfiniteSite
