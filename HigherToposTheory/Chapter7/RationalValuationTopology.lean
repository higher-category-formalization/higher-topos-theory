module

public import HigherToposTheory.Chapter7.TopologicalValuationCoarsening
public import Mathlib.Topology.Inseparable
public import Mathlib.RingTheory.Ideal.Span

/-!
# Rational specialization of bundled additive valuations

Finite rational domains use denominators outside the support and weak comparisons in the
original value groups. For a family with a common unit of positive cofinal values, the
specialization order is precisely support equality and preservation of the original weak
comparisons. The actual normalized real additive valuation is constant under these
specializations, and a representative of its order is the greatest generization.

Adapted from Yonoha's released [Hub #3759 proof](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3759#issuecomment-7976678835).
-/

@[expose] public section

namespace HigherToposTheory.RationalValuationTopology

open Set Topology HigherToposTheory.NormalizedRealCoarsening

variable {A X : Type*} [CommRing A] {G : X → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)]
  [∀ x, IsOrderedAddMonoid (G x)]
  (v : (x : X) → AddValuation A (WithTop (G x)))

/-- The denominator and listed numerators generate the unit ideal. -/
def Admits (d : A) (bs : List A) : Prop := Ideal.span {a | a ∈ d :: bs} = ⊤

theorem admits_unit {d : A} {bs : List A} {e : Aˣ} (he : (e : A) ∈ d :: bs) :
    Admits d bs := by
  apply (Ideal.eq_top_iff_one _).mpr
  have h := (Ideal.span {a | a ∈ d :: bs}).mul_mem_left (↑e⁻¹ : A)
    (Ideal.subset_span (show (e : A) ∈ {a | a ∈ d :: bs} from he))
  rwa [Units.inv_mul] at h

/-- The domain of weak comparisons with nonvanishing denominator in the raw valuations. -/
def domain (d : A) (bs : List A) : Set X :=
  {x | v x d ≠ ⊤ ∧ ∀ b ∈ bs, v x d ≤ v x b}

/-- The finite rational domains generating the topology. -/
def gens : Set (Set X) := {U | ∃ d bs, Admits d bs ∧ domain v d bs = U}
@[instance_reducible] def rationalTopology : TopologicalSpace X := TopologicalSpace.generateFrom (gens v)

theorem isOpen_domain {d : A} {bs : List A} (h : Admits d bs) :
    @IsOpen X (rationalTopology v) (domain v d bs) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨d, bs, h, rfl⟩

/-- Including the denominator among the numerators changes no rational domain. -/
theorem domain_cons_denominator (d : A) (bs : List A) :
    domain v d (d :: bs) = domain v d bs := by
  ext x
  simp [domain]

/-- The generators can equivalently require the numerators alone to generate the unit ideal.
Appending the denominator as a numerator makes these two conventions define the same
family of rational opens. -/
theorem gens_eq_numerator_unit_ideal : gens v =
    {U : Set X | ∃ (d : A) (bs : List A), Ideal.span {a | a ∈ bs} = ⊤ ∧ domain v d bs = U} := by
  ext U
  constructor
  · rintro ⟨d, bs, h, rfl⟩
    exact ⟨d, d :: bs, h, domain_cons_denominator v d bs⟩
  · rintro ⟨d, bs, h, rfl⟩
    refine ⟨d, bs, ?_, rfl⟩
    have hle : Ideal.span {a | a ∈ bs} ≤ Ideal.span {a | a ∈ d :: bs} :=
      Ideal.span_mono (fun a ha ↦ List.mem_cons_of_mem _ ha)
    rw [h] at hle
    exact top_le_iff.mp hle

section OpenIdeal

open Filter
variable [TopologicalSpace A]

/-- In a ring with a topologically nilpotent unit, an ideal is open exactly when it is the
unit ideal: openness near zero forces membership of a power of the unit. -/
theorem isOpen_ideal_iff_eq_top (π : Aˣ)
    (hnil : Tendsto (fun n : ℕ ↦ (π : A) ^ n) atTop (𝓝 0)) (J : Ideal A) :
    IsOpen (J : Set A) ↔ J = ⊤ := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (hnil.eventually (h.mem_nhds J.zero_mem)).exists
    exact J.eq_top_of_isUnit_mem hn (π.isUnit.pow n)
  · rintro rfl
    exact isOpen_univ

/-- For a ring with a topologically nilpotent unit the same rational-topology generators result
from the convention requiring the numerator ideal to be open. -/
theorem gens_eq_open_numerator_ideal (π : Aˣ)
    (hnil : Tendsto (fun n : ℕ ↦ (π : A) ^ n) atTop (𝓝 0)) : gens v =
    {U : Set X | ∃ (d : A) (bs : List A),
      IsOpen (Ideal.span {a | a ∈ bs} : Set A) ∧ domain v d bs = U} := by
  rw [gens_eq_numerator_unit_ideal]
  simp only [isOpen_ideal_iff_eq_top π hnil]

end OpenIdeal

/-- A generization belongs to every finite rational domain containing the original point. -/
theorem specialize_basis (y x : X) :
    @Specializes X (rationalTopology v) y x ↔
      ∀ d bs, Admits d bs → x ∈ domain v d bs → y ∈ domain v d bs := by
  let _ : TopologicalSpace X := rationalTopology v
  constructor
  · intro h d bs hg hx
    exact h.mem_open (TopologicalSpace.GenerateOpen.basic _ ⟨d, bs, hg, rfl⟩) hx
  · intro h
    apply specializes_iff_forall_open.mpr
    intro U ho
    change TopologicalSpace.GenerateOpen (gens v) U at ho
    induction ho with
    | basic U hU =>
      obtain ⟨d, bs, ha, rfl⟩ := hU
      exact h d bs ha
    | univ => exact fun _ => Set.mem_univ y
    | inter U V _ _ hU hV => exact fun hx => ⟨hU hx.1, hV hx.2⟩
    | sUnion S _ ih =>
      rintro ⟨U, hU, hx⟩
      exact ⟨U, hU, ih U hU hx⟩

variable (π : Aˣ) (u : (x : X) → G x)
  (hπ : ∀ x, v x (π : A) = ↑(u x))
  (hu : ∀ x, 0 < u x) (cof : ∀ x, Cofinal (u x))

include hπ in
private theorem unit_pow_nat (x : X) (n : ℕ) :
    v x (↑(π ^ n) : A) = ↑(n • u x) := by
  rw [Units.val_pow_eq_pow_val, (v x).map_pow, hπ, WithTop.coe_nsmul]

include hu cof in
private theorem strict_cofinal (x : X) (g : G x) : ∃ n : ℕ, g < n • u x := by
  obtain ⟨n, hn⟩ := (cofinal_iff_exists_nat_le (hu x).le).mp (cof x) (g + u x)
  exact ⟨n, (lt_add_of_pos_right g (hu x)).trans_le hn⟩

include π u hπ hu cof in
/-- Generization is exactly preservation of the support and every raw weak comparison. -/
theorem specialize_iff_vertical (y x : X) :
    @Specializes X (rationalTopology v) y x ↔
    (∀ a, v y a = ⊤ ↔ v x a = ⊤) ∧
      ∀ a b, v x a ≤ v x b → v y a ≤ v y b := by
  rw [specialize_basis]
  constructor
  · intro trans
    have finite {a : A} (hx : v x a ≠ ⊤) (b : A) (hb : v x a ≤ v x b) :
        v y a ≠ ⊤ ∧ v y a ≤ v y b := by
      obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hx
      obtain ⟨n, hn⟩ := strict_cofinal u hu cof x g
      let e := π ^ n
      have hxe : v x a ≤ v x (e : A) := by
        rw [← hg, unit_pow_nat v π u hπ]
        exact WithTop.coe_le_coe.mpr hn.le
      have had : Admits a [b, (e : A)] := admits_unit (e := e) (by simp)
      have hmem : x ∈ domain v a [b, (e : A)] := by
        refine ⟨hx, ?_⟩
        simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using And.intro hb hxe
      have hy := trans _ _ had hmem
      exact ⟨hy.1, hy.2 b (by simp)⟩
    have infinite {a : A} (hx : v x a = ⊤) : v y a = ⊤ := by
      by_contra hy
      obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hy
      obtain ⟨n, hn⟩ := strict_cofinal u hu cof y g
      let e := π ^ n
      have had : Admits (e : A) [a] := admits_unit (e := e) (by simp)
      have hmem : x ∈ domain v (e : A) [a] := by
        constructor
        · rw [unit_pow_nat v π u hπ]
          exact WithTop.coe_ne_top
        · intro z hz
          have hza : z = a := List.mem_singleton.mp hz
          subst z
          rw [hx]
          exact le_top
      have L := (trans _ _ had hmem).2 a (by simp)
      rw [unit_pow_nat v π u hπ, ← hg, WithTop.coe_le_coe] at L
      exact hn.not_ge L
    refine ⟨fun a => ⟨fun h => by
      by_contra hn
      exact (finite hn a le_rfl).1 h, infinite⟩, ?_⟩
    intro a b hab
    by_cases ha : v x a = ⊤
    · have hb : v x b = ⊤ := top_le_iff.mp (ha ▸ hab)
      rw [infinite hb]; exact le_top
    · exact (finite ha b hab).2
  · rintro ⟨hs, hc'⟩ d bs _ ⟨hd, hm⟩
    exact ⟨fun h => hd ((hs d).mp h), fun b hb => hc' d b (hm b hb)⟩

end HigherToposTheory.RationalValuationTopology

namespace HigherToposTheory.RationalValuationTopology

open Topology HigherToposTheory.NormalizedRealCoarsening

variable {A X : Type*} [CommRing A] {G : X → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  (v : (x : X) → AddValuation A (WithTop (G x))) (π : Aˣ) (u : (x : X) → G x)
  (hπ : ∀ x, v x (π : A) = ↑(u x))
  (hu : ∀ x, 0 < u x) (cof : ∀ x, Cofinal (u x))

/-- The value of the actual bundled normalized additive valuation. -/
noncomputable def normValue (x : X) (a : A) : WithTop ℝ :=
  normalizedAddValuation (v x) (hu x) (cof x) a

include hπ in
private theorem unit_pow_int (x : X) (k : ℤ) :
    v x (↑(π ^ k) : A) = ↑(k • u x) := by
  cases k with
  | ofNat n =>
    change v x (↑(π ^ (n : ℤ)) : A) = ↑((n : ℤ) • u x)
    simpa only [zpow_natCast, natCast_zsmul] using unit_pow_nat v π u hπ x n
  | negSucc n =>
    have h : v x (↑π⁻¹ : A) + (↑(u x) : WithTop (G x)) = 0 := by
      rw [← hπ x, ← (v x).map_mul, Units.inv_mul, (v x).map_one]
    have hneg : v x (↑π⁻¹ : A) = ↑(-u x) := by
      obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (show v x (↑π⁻¹ : A) ≠ ⊤ from by
        intro heq
        rw [heq, top_add] at h
        exact WithTop.top_ne_coe h)
      rw [← hg, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h
      rw [← hg, WithTop.coe_eq_coe]
      exact eq_neg_of_add_eq_zero_left h
    change v x (↑(π ^ (-((n + 1 : ℕ) : ℤ))) : A) = ↑((-((n + 1 : ℕ) : ℤ)) • u x)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      (v x).map_pow, hneg, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, neg_zsmul, natCast_zsmul, smul_neg]

private theorem near {r s : ℝ} (h : ∀ n : ℕ, 0 < n → r * n ≤ s * n + 1) : r ≤ s := by
  by_contra! hs
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r - s))
  have hd := sub_pos.mpr hs
  have hn' : (0 : ℝ) < n := (div_pos zero_lt_one hd).trans hn
  have h1 := (div_lt_iff₀ hd).mp hn
  have h2 := h n (by exact_mod_cast hn')
  linarith

include π hπ in
/-- Support equality and preservation of raw weak comparisons force equality of the
normalized real additive valuations. -/
theorem norm_eq_of_vertical {y x : X}
    (hs : ∀ a, v y a = ⊤ ↔ v x a = ⊤)
    (hord : ∀ a b, v x a ≤ v x b → v y a ≤ v y b) (a : A) :
    normValue v u hu cof x a = normValue v u hu cof y a := by
  simp only [normValue, normalizedAddValuation_apply]
  by_cases h : v x a = ⊤
  · rw [h, (hs a).mpr h]
    rfl
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨g', hg'⟩ := WithTop.ne_top_iff_exists.mp (fun e => h ((hs a).mp e))
  rw [← hg, ← hg', liftTop_coe, liftTop_coe, WithTop.coe_inj]
  change shadow (u x) g = shadow (u y) g'
  have bounds (n : ℕ) (hn : 0 < n) :
      shadow (u x) g * n ≤ shadow (u y) g' * n + 1 ∧
      shadow (u y) g' * n ≤ shadow (u x) g * n + 1 := by
    obtain ⟨k, hl, hh⟩ := floor_bounds (hu x) (cof x) ((n : ℤ) • g)
    have lo : v x (↑(π ^ k) : A) ≤ v x (a ^ n) := by
      rw [unit_pow_int v π u hπ, (v x).map_pow, ← hg, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      simpa only [natCast_zsmul] using hl
    have hi : v x (a ^ n) ≤ v x (↑(π ^ (k + 1)) : A) := by
      rw [unit_pow_int v π u hπ, (v x).map_pow, ← hg, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      simpa only [natCast_zsmul] using hh.le
    have yl := hord _ _ lo
    have yh := hord _ _ hi
    rw [unit_pow_int v π u hπ, (v y).map_pow, ← hg', ← WithTop.coe_nsmul, WithTop.coe_le_coe, ← natCast_zsmul] at yl yh
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    have LX := lower_est (hu x) (cof x) hn' hl
    have UX := upper_est (hu x) (cof x) hn' hh.le
    have LY := lower_est (hu y) (cof y) hn' yl
    have UY := upper_est (hu y) (cof y) hn' yh
    push_cast at LX UX LY UY
    constructor <;> linarith
  exact le_antisymm (near fun n hn => (bounds n hn).1) (near fun n hn => (bounds n hn).2)

include π hπ in
/-- A point representing the order of the normalized valuation is the greatest
generization. The representative hypothesis is an equality of weak comparison relations. -/
theorem rankOne_greatest (x r : X)
    (rep : ∀ a b, v r a ≤ v r b ↔ normValue v u hu cof x a ≤ normValue v u hu cof x b) :
    @Specializes X (rationalTopology v) r x ∧
      ∀ y, @Specializes X (rationalTopology v) y x → @Specializes X (rationalTopology v) r y := by
  have char' := specialize_iff_vertical v π u hπ hu cof
  have fin (z : X) (a : A) : normValue v u hu cof z a = ⊤ ↔ v z a = ⊤ :=
    normalizedAddValuation_top_iff (v z) (hu z) (cof z) a
  have sup (a : A) : v r a = ⊤ ↔ v x a = ⊤ := by
    have q := rep 0 a
    rw [(v r).map_zero, (fin x 0).mpr ((v x).map_zero), top_le_iff, top_le_iff] at q
    exact q.trans (fin x a)
  have monot (z : X) (a b : A) (h : v z a ≤ v z b) :
      normValue v u hu cof z a ≤ normValue v u hu cof z b :=
    normalizedAddValuation_mono_value (v z) (hu z) (cof z) h
  constructor
  · exact (char' r x).mpr ⟨sup, fun a b h => (rep a b).mpr (monot x a b h)⟩
  · intro y hy
    obtain ⟨hs, ho⟩ := (char' y x).mp hy
    have eqv := norm_eq_of_vertical v π u hπ hu cof hs ho
    apply (char' r y).mpr
    refine ⟨fun a => (sup a).trans (hs a).symm, ?_⟩
    intro a b h
    exact (rep a b).mpr (by rw [eqv a, eqv b]; exact monot y a b h)

end HigherToposTheory.RationalValuationTopology
