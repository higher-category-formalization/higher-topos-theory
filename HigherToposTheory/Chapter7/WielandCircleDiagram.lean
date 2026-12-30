module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The circle covering diagram of the Wieland site

HTT Warning 7.2.2.31 (April 2017, printed p.737 / PDF p.755) uses the
diagram of circles ℝ / pⁿℤ to form the loop-space presheaf. The original
finite quotient site acts covariantly on these actual circles: a morphism
is period reduction followed by translation by its value at zero. The
canonical period reductions are genuine surjective covering maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory AddCircle

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The actual additive circle of period `p ^ n`. -/
abbrev wielandCircle (p n : ℕ) := AddCircle ((p : ℝ) ^ n)

/-- The real period is positive. -/
theorem wielandCircle_period_pos (n : ℕ) : 0 < (p : ℝ) ^ n :=
  pow_pos (Nat.cast_pos.mpr hp.out.pos) _

/-- The real period is nonzero. -/
theorem wielandCircle_period_ne_zero (n : ℕ) : (p : ℝ) ^ n ≠ 0 :=
  (wielandCircle_period_pos (p := p) n).ne'

/-- The actual additive period reduction from level `m` to level `n`.
In rescaled coordinates it is the native degree-`p^(m-n)` map. -/
def circleProjection {m n : ℕ} (_h : n ≤ m) :
    wielandCircle p m →+ wielandCircle p n :=
  (nsmulAddMonoidHom (α := wielandCircle p n) (p ^ (m - n))).comp
    ((AddCircle.equivAddCircle _ _ (wielandCircle_period_ne_zero (p := p) m)
      (wielandCircle_period_ne_zero (p := p) n)).toAddMonoidHom)

/-- On actual real representatives period reduction is the identity of
the representative, interpreted in the smaller period quotient. -/
@[simp]
theorem circleProjection_coe {m n : ℕ} (h : n ≤ m) (x : ℝ) :
    circleProjection (p := p) h (x : wielandCircle p m) = (x : wielandCircle p n) := by
  change p ^ (m - n) • AddCircle.equivAddCircle _ _ (wielandCircle_period_ne_zero (p := p) m)
    (wielandCircle_period_ne_zero (p := p) n) (x : wielandCircle p m) = _
  rw [AddCircle.equivAddCircle_apply_mk, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  have he : (p : ℝ) ^ m = (p : ℝ) ^ n * (p : ℝ) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  simp only [Nat.cast_pow]
  rw [he]
  field_simp [wielandCircle_period_ne_zero (p := p) n, wielandCircle_period_ne_zero (p := p) (m - n)]

/-- Period reduction is continuous by the native rescaling homeomorphism and
degree multiplication. -/
theorem continuous_circleProjection {m n : ℕ} (h : n ≤ m) :
    Continuous (circleProjection (p := p) h) := by
  change Continuous (fun x : wielandCircle p m => (p ^ (m - n)) •
    AddCircle.homeomorphAddCircle _ _ (wielandCircle_period_ne_zero (p := p) m) (wielandCircle_period_ne_zero (p := p) n) x)
  exact (continuous_nsmul (p ^ (m - n))).comp (Homeomorph.continuous _)

/-- The original period reduction is surjective. -/
theorem circleProjection_surjective {m n : ℕ} (h : n ≤ m) :
    Function.Surjective (circleProjection (p := p) h) := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(r : wielandCircle p m), circleProjection_coe h r⟩

/-- The canonical reduction at the same period is the identity. -/
@[simp]
theorem circleProjection_refl (n : ℕ) (x : wielandCircle p n) :
    circleProjection (p := p) (le_refl n) x = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact circleProjection_coe _ r

/-- Successive actual period reductions compose to the direct reduction. -/
theorem circleProjection_comp {l m n : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ l)
    (x : wielandCircle p l) :
    circleProjection (p := p) h₁ (circleProjection h₂ x) =
      circleProjection (h₁.trans h₂) x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp

/-- The actual finite translation group embeds additively in the circle of
period `p ^ n`, via the native embedding in the unit circle and rescaling. -/
def circleTranslation (n : ℕ) : ZMod (p ^ n) →+ wielandCircle p n := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (AddCircle.equivAddCircle 1 _ one_ne_zero (wielandCircle_period_ne_zero (p := p) n)).toAddMonoidHom.comp
    ZMod.toAddCircle

/-- The genuine translation sends any integer's residue class to the real
representative in the original period quotient. -/
@[simp]
theorem circleTranslation_natCast (n j : ℕ) :
    circleTranslation (p := p) n (j : ZMod (p ^ n)) = ((j : ℝ) : wielandCircle p n) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  change AddCircle.equivAddCircle 1 _ one_ne_zero (wielandCircle_period_ne_zero (p := p) n)
    (ZMod.toAddCircle (j : ZMod (p ^ n))) = _
  rw [ZMod.toAddCircle_natCast, AddCircle.equivAddCircle_apply_mk]
  congr 1
  simp [Nat.cast_pow, wielandCircle_period_ne_zero (p := p) n]

/-- A residue class represented by its canonical integer acts by the literal
translation by that integer. -/
theorem circleTranslation_apply (n : ℕ) (a : ZMod (p ^ n)) :
    circleTranslation (p := p) n a = ((a.val : ℝ) : wielandCircle p n) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h := circleTranslation_natCast (p := p) n a.val
  rw [ZMod.natCast_zmod_val] at h
  exact h

/-- The actual finite translation map is injective. -/
theorem circleTranslation_injective (n : ℕ) :
    Function.Injective (circleTranslation (p := p) n) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (AddCircle.equivAddCircle 1 _ one_ne_zero (wielandCircle_period_ne_zero (p := p) n)).injective.comp
    (ZMod.toAddCircle_injective (p ^ n))

/-- Reduction on circles agrees with the actual reduction of finite
quotient translation elements. -/
theorem circleProjection_translation {m n : ℕ} (h : n ≤ m) (a : ZMod (p ^ m)) :
    circleProjection (p := p) h (circleTranslation m a) =
      circleTranslation n (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a) := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have ha := ZMod.natCast_zmod_val a
  calc
    _ = circleProjection (p := p) h (circleTranslation m (a.val : ZMod (p ^ m))) := by rw [ha]
    _ = ((a.val : ℝ) : wielandCircle p n) := by rw [circleTranslation_natCast, circleProjection_coe]
    _ = circleTranslation n (a.val : ZMod (p ^ n)) := (circleTranslation_natCast n a.val).symm
    _ = _ := by
      rw [← map_natCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))), ha]

/-- Native degree multiplication identifies the period reduction as a genuine
covering map, via the actual rescaling homeomorphism. -/
theorem circleProjection_isCoveringMap {m n : ℕ} (h : n ≤ m) :
    IsCoveringMap (circleProjection (p := p) h) := by
  let : Fact (0 < (p : ℝ) ^ m) := ⟨wielandCircle_period_pos (p := p) m⟩
  let : Fact (0 < (p : ℝ) ^ n) := ⟨wielandCircle_period_pos (p := p) n⟩
  let : NeZero (p ^ (m - n)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  apply isLocalHomeomorph_iff_isCoveringMap.1
  have hf := (AddCircle.homeomorphAddCircle _ _
    (wielandCircle_period_ne_zero (p := p) m) (wielandCircle_period_ne_zero (p := p) n)).isLocalHomeomorph
  have hg := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero ((p : ℝ) ^ n)
    (p ^ (m - n))).isCoveringMap.isLocalHomeomorph
  exact hg.comp hf

/-- The actual covariant diagram of circles on the original Wieland site.
An equivariant finite quotient map acts by period reduction followed by
the genuine translation by its value at zero. -/
def wielandCircleFunctor (p : ℕ) [Fact p.Prime] : WielandObj p ⥤ TopCat where
  obj X := TopCat.of (wielandCircle p X.level)
  map {X Y} f := TopCat.ofHom
    ⟨fun x => circleProjection (le_of_hom f) x + circleTranslation Y.level (f.toFun 0),
      (continuous_circleProjection (le_of_hom f)).add continuous_const⟩
  map_id X := by
    ext x
    change circleProjection (p := p) (le_of_hom (𝟙 X)) x +
      circleTranslation X.level ((𝟙 X : X ⟶ X).toFun 0) = x
    rw [id_toFun, map_zero, circleProjection_refl, add_zero]
  map_comp {X Y Z} f g := by
    ext x
    change circleProjection (p := p) (le_of_hom (f ≫ g)) x +
        circleTranslation Z.level ((f ≫ g).toFun 0) =
      circleProjection (le_of_hom g)
        (circleProjection (le_of_hom f) x + circleTranslation Y.level (f.toFun 0)) +
          circleTranslation Z.level (g.toFun 0)
    rw [comp_toFun, hom_apply_eq_castHom_add_zero g, map_add (circleTranslation Z.level),
      map_add (circleProjection (le_of_hom g)), circleProjection_comp, circleProjection_translation]
    rw [← add_assoc]

/-- The actual circle diagram map has the literal reduction-translation formula. -/
@[simp]
theorem wielandCircleFunctor_map_apply {X Y : WielandObj p} (f : X ⟶ Y)
    (x : wielandCircle p X.level) :
    (wielandCircleFunctor p).map f x =
      circleProjection (le_of_hom f) x + circleTranslation Y.level (f.toFun 0) := rfl

/-- Every canonical projection of the original site acts by actual period reduction. -/
@[simp]
theorem wielandCircleFunctor_map_proj {m n : ℕ} (h : n ≤ m)
    (x : wielandCircle p m) :
    (wielandCircleFunctor p).map (proj (p := p) h) x = circleProjection h x := by
  rw [wielandCircleFunctor_map_apply, proj_zero, map_zero, add_zero]

/-- The actual image under the circle diagram of any finite quotient morphism
is a covering map: a covering reduction followed by a translation. -/
theorem wielandCircleFunctor_map_isCoveringMap {X Y : WielandObj p} (f : X ⟶ Y) :
    IsCoveringMap ((wielandCircleFunctor p).map f : wielandCircle p X.level → wielandCircle p Y.level) := by
  let : Fact (0 < (p : ℝ) ^ X.level) := ⟨wielandCircle_period_pos (p := p) X.level⟩
  let : Fact (0 < (p : ℝ) ^ Y.level) := ⟨wielandCircle_period_pos (p := p) Y.level⟩
  change IsCoveringMap (fun x : wielandCircle p X.level =>
    circleProjection (le_of_hom f) x + circleTranslation Y.level (f.toFun 0))
  apply isLocalHomeomorph_iff_isCoveringMap.1
  have hg := (circleProjection_isCoveringMap (p := p) (le_of_hom f)).isLocalHomeomorph
  exact (Homeomorph.addRight (circleTranslation (p := p) Y.level (f.toFun 0))).isLocalHomeomorph.comp hg

end HigherToposTheory.WielandProfiniteSite
