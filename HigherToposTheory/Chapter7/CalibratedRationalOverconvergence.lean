module

public import HigherToposTheory.Chapter7.CalibratedValuativeQuotient
public import HigherToposTheory.Chapter7.WideNeighborhoodSheafReadback

import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Wide rational neighborhoods on the calibrated valuation chart

These are the actual enlargements of de Jong and van der Put
[§2.3, Lemma 2.3.1](https://ems.press/content/serial-article-files/25781#page=7),
with radius given by the positive real `n`-th root of the value of the inverse of the
calibrating unit. They are expressed on the original valuations by raising numerators
and denominator to the `n`-th power before rescaling the denominator.

Rank-one realization identifies the image of the original rational domain with its
weak real inequalities. A strict real comparison implies the enlarged raw
inequalities at every refinement. Conversely, compactness off a wide neighborhood
gives a single power excluding the whole complement.

For compact rational domains, the canonical restriction cocones detect the actual
set-valued generization maps, the adjunction counit, and the essential image of
Mathlib's inverse image along the calibrated map.
-/

public section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace Topology NNReal
open HigherToposTheory.BoundedSpectrum HigherToposTheory.RationalValuationTopology
open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.SpectralValuativeQuotient (nativeMap)

universe u

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)]
  [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative q))

/-- The chosen raw representative of the normalized rank-one point. -/
noncomputable def rankOneSection (q : Points i (fun c ↦ (rk c : ℝ)) N) : X :=
  (realize q).choose

omit [TopologicalSpace X] in
theorem point_rankOneSection (q : Points i (fun c ↦ (rk c : ℝ)) N) :
    D.point (D.rankOneSection realize q) = q := by
  apply D.point_eq_of_realized
  intro a b hab
  exact ((additive_isEquiv_iff_le _ _).1 (realize q).choose_spec b a).2
    ((D.rankOneRepresentative_le_iff q b a).2 hab)

/-- The chosen representative is the greatest generization of each original raw
point over its normalized value. -/
theorem rankOneSection_specializes (x : X) :
    D.rankOneSection realize (nativeMap (D.pointMap hTop) x) ⤳ x := by
  apply (D.greatest_of_equivalent hTop x _ ?_).1
  rw [← D.rankOneRepresentative_point x]
  exact (realize (D.point x)).choose_spec

/-- The literal open determined by an admitted rational domain. -/
@[expose] def rationalOpen (d : A) (bs : List A) (ha : Admits d bs) : Opens X :=
  ⟨domain v d bs, hTop ▸ isOpen_domain v ha⟩

section RationalBasis

open scoped Pointwise

omit [PseudoMetricSpace A] [IsTopologicalRing A] in
include hTop in
/-- The intersection of two admitted rational opens is again an admitted rational open. -/
theorem rationalDomains_inf_mem :
    ∀ U ∈ {W | ∃ d bs ha, rationalOpen (v := v) hTop d bs ha = W},
      ∀ V ∈ {W | ∃ d bs ha, rationalOpen (v := v) hTop d bs ha = W},
        U ⊓ V ∈ {W | ∃ d bs ha, rationalOpen (v := v) hTop d bs ha = W} := by
  rintro _ ⟨d, bs, hd, rfl⟩ _ ⟨e, cs, he, rfl⟩
  let ns := (d :: bs).flatMap fun a ↦ (e :: cs).map (a * ·)
  have hp : {a | a ∈ ns} = {a | a ∈ d :: bs} * {a | a ∈ e :: cs} := by
    ext a
    simp only [mem_ofPred_eq, Set.mem_mul, ns, List.mem_flatMap, List.mem_map]
  have ha : Admits (d * e) ns := by
    apply top_le_iff.mp
    calc
      (⊤ : Ideal A) = Ideal.span {a | a ∈ ns} := by rw [hp, ← Ideal.span_mul_span, hd, he, ← Ideal.one_eq_top, mul_one]
      _ ≤ _ := Ideal.span_mono fun a ha ↦ List.mem_cons_of_mem _ ha
  refine ⟨d * e, ns, ha, ?_⟩
  ext x
  change x ∈ domain v (d * e) ns ↔ x ∈ domain v d bs ∩ domain v e cs
  simp only [domain, mem_ofPred_eq, AddValuation.map_mul, mem_inter_iff]
  constructor
  · rintro ⟨hn, hb⟩
    have hd' : v x d ≠ ⊤ := fun h ↦ hn (by rw [h, WithTop.top_add])
    have he' : v x e ≠ ⊤ := fun h ↦ hn (by rw [h, WithTop.add_top])
    refine ⟨⟨hd', fun b hb' ↦ ?_⟩, ⟨he', fun c hc' ↦ ?_⟩⟩
    · apply (WithTop.add_le_add_iff_right he').1
      have h := hb (b * e) (List.mem_flatMap.2 ⟨b, List.mem_cons_of_mem _ hb',
        List.mem_map.2 ⟨e, List.mem_cons_self, rfl⟩⟩)
      simpa only [AddValuation.map_mul] using h
    · apply (WithTop.add_le_add_iff_left hd').1
      have h := hb (d * c) (List.mem_flatMap.2 ⟨d, List.mem_cons_self,
        List.mem_map.2 ⟨c, List.mem_cons_of_mem _ hc', rfl⟩⟩)
      simpa only [AddValuation.map_mul] using h
  · rintro ⟨⟨hd', hb⟩, ⟨he', hc⟩⟩
    refine ⟨WithTop.add_ne_top.2 ⟨hd', he'⟩, ?_⟩
    intro a ha'
    obtain ⟨b, hb', hm⟩ := List.mem_flatMap.1 ha'
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hm
    rw [(v x).map_mul]
    have hdb : v x d ≤ v x b := by
      rcases List.mem_cons.1 hb' with rfl | h
      · exact le_rfl
      · exact hb b h
    have hec : v x e ≤ v x c := by
      rcases List.mem_cons.1 hc' with rfl | h
      · exact le_rfl
      · exact hc c h
    exact add_le_add hdb hec

omit [PseudoMetricSpace A] [IsTopologicalRing A] in
include hTop in
/-- The admitted rational domains are a basis of the given raw chart topology. -/
theorem rationalDomains_isBasis :
    Opens.IsBasis {U | ∃ d bs ha, rationalOpen (v := v) hTop d bs ha = U} := by
  have he : ((↑) : Opens X → Set X) '' {U | ∃ d bs ha, rationalOpen (v := v) hTop d bs ha = U} =
      gens v := by
    ext U
    constructor
    · rintro ⟨_, ⟨d, bs, ha, rfl⟩, rfl⟩
      exact ⟨d, bs, ha, rfl⟩
    · rintro ⟨d, bs, ha, rfl⟩
      exact ⟨rationalOpen hTop d bs ha, ⟨d, bs, ha, rfl⟩, rfl⟩
  change IsTopologicalBasis _
  rw [he]
  refine isTopologicalBasis_of_subbasis_of_finiteInter hTop ⟨?_, ?_⟩
  · refine ⟨1, [], admits_unit (e := 1) (by simp), ?_⟩
    ext x
    simp [domain]
  · rintro _ ⟨d, bs, hd, rfl⟩ _ ⟨e, cs, he, rfl⟩
    obtain ⟨f, ns, hf, h⟩ := rationalDomains_inf_mem (v := v) hTop
      (rationalOpen hTop d bs hd) ⟨d, bs, hd, rfl⟩
      (rationalOpen hTop e cs he) ⟨e, cs, he, rfl⟩
    exact ⟨f, ns, hf, congrArg (fun W : Opens X ↦ (W : Set X)) h⟩

end RationalBasis

omit [TopologicalSpace X] in
include realize in
/-- The rank-one image of the original domain is exactly its weak comparison locus. -/
theorem image_rationalDomain (d : A) (bs : List A) :
    D.point '' domain v d bs =
      {q | q.val d ≠ 0 ∧ ∀ b ∈ bs, q.val b ≤ q.val d} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun h ↦ hx.1 ((D.point_zero_iff x d).1 h),
      fun b hb ↦ D.point_le_of_raw x (hx.2 b hb)⟩
  · rintro ⟨hd, h⟩
    let x := D.rankOneSection realize q
    have hx : D.point x = q := D.point_rankOneSection realize q
    refine ⟨x, ⟨fun hz ↦ hd (hx ▸ (D.point_zero_iff x d).2 hz), ?_⟩, hx⟩
    intro b hb
    exact ((additive_isEquiv_iff_le _ _).1 (realize q).choose_spec d b).2
      ((D.rankOneRepresentative_le_iff q d b).2 (h b hb))

omit [PseudoMetricSpace A] [IsTopologicalRing A] in
private theorem denominator_ne_zero_of_weak {d : A} {bs : List A} (ha : Admits d bs)
    (q : Points i (fun c ↦ (rk c : ℝ)) N)
    (h : ∀ b ∈ bs, q.val b ≤ q.val d) : q.val d ≠ 0 := by
  intro hd
  have hle : Ideal.span {a | a ∈ d :: bs} ≤ (asValuation q).supp := by
    apply Ideal.span_le.2
    intro a ha'
    change a ∈ (asValuation q).supp
    rw [Valuation.mem_supp_iff, ← NNReal.coe_eq_zero, asValuation_apply]
    rcases List.mem_cons.1 ha' with rfl | hb
    · exact hd
    · exact le_antisymm ((h a hb).trans_eq hd) (q.property.1.nonneg a)
  exact (inferInstance : Ideal.IsPrime (asValuation q).supp).ne_top (top_le_iff.mp (ha ▸ hle))

omit [IsTopologicalRing A] [TopologicalSpace X] in
private theorem admits_widened (d : A) (bs : List A) (ha : Admits d bs) (n : ℕ) :
    Admits (i (↑D.π⁻¹ : K) * d ^ n) (bs.map (· ^ n)) := by
  let I := Ideal.span {a | a ∈ (i (↑D.π⁻¹ : K) * d ^ n) :: bs.map (· ^ n)}
  change I = ⊤
  apply Ideal.radical_eq_top.mp
  have hle : Ideal.span {a | a ∈ d :: bs} ≤ I.radical := by
    apply Ideal.span_le.2
    intro a ha'
    apply Ideal.mem_radical_iff.mpr
    use n
    rcases List.mem_cons.1 ha' with he | hb
    · subst a
      have hm : i (↑D.π⁻¹ : K) * d ^ n ∈ I :=
        Ideal.subset_span (by simp)
      have hinv := I.mul_mem_left (i (↑D.π : K)) hm
      simpa only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] using hinv
    · exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_map_of_mem hb))
  exact top_le_iff.mp (ha ▸ hle)

/-- Actual rational enlargement by the radius `|π|⁻¹⁄ⁿ` for `n > 0`. -/
def rationalWidening (d : A) (bs : List A) (ha : Admits d bs) (n : ℕ) : Opens X :=
  rationalOpen (v := v) hTop (i (↑D.π⁻¹ : K) * d ^ n) (bs.map (· ^ n))
    (D.admits_widened d bs ha n)

omit [IsTopologicalRing A] [TopologicalSpace X] in
private theorem enlargementValue (q : Points i (fun c ↦ (rk c : ℝ)) N) (d : A) (n : ℕ) :
    q.val (i (↑D.π⁻¹ : K) * d ^ n) = (rk (↑D.π⁻¹ : K) : ℝ) * q.val d ^ n := by
  rw [q.property.1.mul, q.property.1.extBase, q.property.1.pow]

/-- Every enlargement contains the original rank-one domain together with all of
its raw refinements. -/
theorem isWideNeighborhood_rationalWidening {d : A} {bs : List A} (ha : Admits d bs) (n : ℕ) :
    IsWideNeighborhood (nativeMap (D.pointMap hTop)) (rationalOpen (v := v) hTop d bs ha)
      (D.rationalWidening hTop d bs ha n) := by
  intro x hx
  obtain ⟨z, hz, he⟩ := hx
  change z ∈ domain v d bs at hz
  change D.point z = D.point x at he
  have hd : (D.point x).val d ≠ 0 := he ▸ fun h ↦ hz.1 ((D.point_zero_iff z d).1 h)
  have h (a : A) (ha : a ∈ bs) : (D.point x).val a ≤ (D.point x).val d :=
    he ▸ D.point_le_of_raw z (hz.2 a ha)
  have hpos := lt_of_le_of_ne ((D.point x).property.1.nonneg d) (Ne.symm hd)
  let e := i (↑D.π⁻¹ : K) * d ^ n
  have hval : 0 < (D.point x).val e := by
    rw [D.enlargementValue]
    exact mul_pos (zero_lt_one.trans D.inverse_large) (pow_pos hpos _)
  change x ∈ domain v e (bs.map (· ^ n))
  refine ⟨fun he ↦ hval.ne' ((D.point_zero_iff x e).2 he), ?_⟩
  intro b hb
  obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hb
  have hlt : (D.point x).val (a ^ n) < (D.point x).val e := by
    rw [(D.point x).property.1.pow, D.enlargementValue]
    calc
      _ ≤ (D.point x).val d ^ n := pow_le_pow_left₀ ((D.point x).property.1.nonneg a) (h a ha') _
      _ < _ := lt_mul_of_one_lt_left (pow_pos hpos _) D.inverse_large
  exact le_of_not_gt (fun he ↦ hlt.not_ge (D.point_le_of_raw x he.le))

private theorem eventually_violates (c a b : ℝ) (hc : 1 < c)
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ n : ℕ, ∀ m ≥ n, c * a ^ m < b ^ m := by
  have hb := ha.trans_lt hab
  have hr : a / b < 1 := (div_lt_one hb).2 hab
  have h0 : 0 ≤ a / b := div_nonneg ha hb.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (zero_lt_one.trans hc)) hr
  refine ⟨n, fun m hm ↦ ?_⟩
  have hpow : (a / b) ^ m < c⁻¹ := (pow_le_pow_of_le_one h0 hr.le hm).trans_lt hn
  rw [div_pow, div_lt_iff₀ (pow_pos hb m)] at hpow
  calc
    c * a ^ m < c * (c⁻¹ * b ^ m) := mul_lt_mul_of_pos_left hpow (zero_lt_one.trans hc)
    _ = b ^ m := by rw [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hc).ne', one_mul]

include realize in
/-- These actual rational enlargements are cofinal among the wide neighborhoods.
Compactness is used on the complement in the original chart. -/
theorem exists_rationalWidening_le [CompactSpace X] {d : A} {bs : List A} (ha : Admits d bs)
    {V : Opens X}
    (hV : IsWideNeighborhood (nativeMap (D.pointMap hTop)) (rationalOpen (v := v) hTop d bs ha) V) :
    ∃ n : ℕ, 0 < n ∧ D.rationalWidening hTop d bs ha n ≤ V := by
  classical
  let c : ℝ := rk (↑D.π⁻¹ : K)
  let B (n : ℕ) : Set X :=
    ⋃ a : {a // a ∈ bs}, {x | c * (D.point x).val d ^ n < (D.point x).val a.val ^ n}
  have heval (a : A) : Continuous (fun x ↦ (D.point x).val a) :=
    ((continuous_apply a).comp continuous_subtype_val).comp (D.continuous_point hTop)
  have hBo (n : ℕ) : IsOpen (B n) := isOpen_iUnion fun a ↦
    isOpen_lt (continuous_const.mul ((heval d).pow n)) ((heval a.val).pow n)
  have hmono : Monotone B := by
    intro n m hnm x hx
    obtain ⟨a, hna⟩ := mem_iUnion.1 hx
    change c * (D.point x).val d ^ n < (D.point x).val a.val ^ n at hna
    have ha0 := (D.point x).property.1.nonneg a.val
    have hd0 := (D.point x).property.1.nonneg d
    have hc : 1 < c := D.inverse_large
    have hval : (D.point x).val d < (D.point x).val a.val := by
      by_contra! hle
      apply hna.not_ge
      exact (pow_le_pow_left₀ ha0 hle n).trans
        (le_mul_of_one_le_left (pow_nonneg hd0 n) hc.le)
    have hratio : (D.point x).val d / (D.point x).val a.val < 1 :=
      (div_lt_one (hd0.trans_lt hval)).2 hval
    have hb : 0 < (D.point x).val a.val := hd0.trans_lt hval
    have hn : ((D.point x).val d / (D.point x).val a.val) ^ n < c⁻¹ := by
      rw [div_pow, div_lt_iff₀ (pow_pos hb n)]
      calc
        _ = c⁻¹ * (c * (D.point x).val d ^ n) := by
          rw [← mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans hc).ne', one_mul]
        _ < _ := mul_lt_mul_of_pos_left hna (inv_pos.mpr (zero_lt_one.trans hc))
    refine mem_iUnion.2 ⟨a, ?_⟩
    have hm := (pow_le_pow_of_le_one (div_nonneg hd0 hb.le) hratio.le hnm).trans_lt hn
    rw [div_pow, div_lt_iff₀ (pow_pos hb m)] at hm
    change c * (D.point x).val d ^ m < (D.point x).val a.val ^ m
    calc
      _ < c * (c⁻¹ * (D.point x).val a.val ^ m) := mul_lt_mul_of_pos_left hm (zero_lt_one.trans hc)
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hc).ne', one_mul]
  have hcov : (V : Set X)ᶜ ⊆ ⋃ n, B n := by
    intro x hx
    have hn : ¬ ∀ a ∈ bs, (D.point x).val a ≤ (D.point x).val d := by
      intro hw
      apply hx
      apply hV
      change D.point x ∈ D.point '' domain v d bs
      rw [D.image_rationalDomain realize]
      exact ⟨denominator_ne_zero_of_weak ha _ hw, hw⟩
    push Not at hn
    obtain ⟨a, hb, hlt⟩ := hn
    obtain ⟨n, hn⟩ := eventually_violates c _ _ D.inverse_large
      ((D.point x).property.1.nonneg d) hlt
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨a, hb⟩, hn n le_rfl⟩⟩
  obtain ⟨T, hT⟩ := V.isOpen.isClosed_compl.isCompact.elim_finite_subcover B hBo hcov
  let n := T.sup id + 1
  refine ⟨n, Nat.succ_pos _, fun x hx ↦ ?_⟩
  by_contra hnV
  obtain ⟨m, hmT, hm⟩ := mem_iUnion₂.1 (hT hnV)
  have hx' : x ∈ B n := hmono ((Finset.le_sup (f := id) hmT).trans (Nat.le_succ _)) hm
  obtain ⟨a, ha'⟩ := mem_iUnion.1 hx'
  change c * (D.point x).val d ^ n < (D.point x).val a.val ^ n at ha'
  have hle := D.point_le_of_raw x (hx.2 (a.val ^ n) (List.mem_map_of_mem a.property))
  apply (not_lt_of_ge ?_) ha'
  simpa only [(D.point x).property.1.pow, D.enlargementValue] using hle

/-- The actual positive-power rational enlargements ordered by inclusion. -/
abbrev RationalWidenings (d : A) (bs : List A) (ha : Admits d bs) :=
  {V : Opens X // ∃ n : ℕ, 0 < n ∧ D.rationalWidening hTop d bs ha n = V}

/-- Inclusion of the actual rational enlargement system in the wide neighborhoods. -/
abbrev rationalWideningInclusion (d : A) (bs : List A) (ha : Admits d bs) :
    (D.RationalWidenings hTop d bs ha)ᵒᵖ ⥤
      (WideNeighborhoods (nativeMap (D.pointMap hTop)) (rationalOpen (v := v) hTop d bs ha))ᵒᵖ :=
  (Monotone.functor (f := fun V : D.RationalWidenings hTop d bs ha ↦
      ⟨V.val, by
        obtain ⟨n, _, hn⟩ := V.property
        rw [← hn]
        exact D.isWideNeighborhood_rationalWidening hTop ha n⟩)
    (fun _ _ h ↦ h)).op

/-- The restriction cocone indexed by the original rational enlargements. -/
noncomputable abbrev rationalWideningReadback (d : A) (bs : List A) (ha : Admits d bs)
    (F : (TopCat.of X).Presheaf (Type u)) :=
  (wideNeighborhoodReadback (nativeMap (D.pointMap hTop)) F
    (rationalOpen (v := v) hTop d bs ha)).whisker
    (D.rationalWideningInclusion hTop d bs ha)

include realize in
theorem rationalWideningInclusion_final [CompactSpace X] (d : A) (bs : List A)
    (ha : Admits d bs) : (D.rationalWideningInclusion hTop d bs ha).Final := by
  let p := nativeMap (D.pointMap hTop)
  let K := rationalOpen (v := v) hTop d bs ha
  have shrink (V : WideNeighborhoods p K) :
      ∃ W : D.RationalWidenings hTop d bs ha, W.val ≤ V.val := by
    obtain ⟨n, hn, hle⟩ := D.exists_rationalWidening_le hTop realize ha V.property
    exact ⟨⟨_, n, hn, rfl⟩, hle⟩
  let : IsCodirectedOrder (D.RationalWidenings hTop d bs ha) := ⟨fun V W ↦ by
    let V' := (D.rationalWideningInclusion hTop d bs ha).obj (op V)
    let W' := (D.rationalWideningInclusion hTop d bs ha).obj (op W)
    obtain ⟨J, hJ⟩ := shrink ⟨V.val ⊓ W.val, fun _ hx ↦
      ⟨V'.unop.property hx, W'.unop.property hx⟩⟩
    exact ⟨J, hJ.trans inf_le_left, hJ.trans inf_le_right⟩⟩
  let : IsCofilteredOrEmpty (D.RationalWidenings hTop d bs ha) := isCofilteredOrEmpty_of_directed_ge _
  refine Functor.final_of_exists_of_isFiltered _ (fun V ↦ ?_) (fun {_ W} f g ↦ ?_)
  · obtain ⟨W, h⟩ := shrink V.unop
    refine ⟨op W, ⟨(homOfLE ?_).op⟩⟩
    exact h
  · exact ⟨W, 𝟙 W, congrArg (fun k ↦ k ≫ _) (Subsingleton.elim f g)⟩

include realize in
/-- The classical rational enlargement restrictions and wide-neighborhood restrictions
give equivalent colimit conditions on the very same rational domain. -/
noncomputable def rationalWideningReadbackEquiv [CompactSpace X] (d : A) (bs : List A)
    (ha : Admits d bs) (F : (TopCat.of X).Presheaf (Type u)) :
    IsColimit (D.rationalWideningReadback hTop d bs ha F) ≃
      IsColimit (wideNeighborhoodReadback (nativeMap (D.pointMap hTop)) F
        (rationalOpen (v := v) hTop d bs ha)) :=
  haveI := D.rationalWideningInclusion_final hTop realize d bs ha
  Functor.Final.isColimitWhiskerEquiv _ _

set_option backward.isDefEq.respectTransparency false in
/-- On the calibrated rational chart, the classical rational readback condition
implies the mounted generization-stalk condition. -/
theorem overconvergent_of_rationalWideningReadback [CompactSpace X]
    (F : (TopCat.of X).Sheaf (Type u))
    (hF : ∀ d bs ha,
      Nonempty (IsColimit (D.rationalWideningReadback hTop d bs ha F.presheaf))) :
    Overconvergent (nativeMap (D.pointMap hTop)) (D.rankOneSection realize)
      (D.rankOneSection_specializes hTop realize) F := by
  let p := nativeMap (D.pointMap hTop)
  apply overconvergent_of_wideNeighborhoodReadback p _ _ (D.point_rankOneSection realize)
    (D.continuous_point hTop).isClosedMap (rationalDomains_isBasis (v := v) hTop) F
  rintro _ ⟨d, bs, ha, rfl⟩
  exact (hF d bs ha).map (D.rationalWideningReadbackEquiv hTop realize d bs ha F.presheaf)

/-- The original rational readback and generization-stalk definitions agree
on a calibrated chart presented by compact rational domains. -/
theorem overconvergent_iff_rationalWideningReadback
    [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    (hCompact : ∀ d bs, Admits d bs → IsCompact (domain v d bs))
    (F : (TopCat.of X).Sheaf (Type u)) :
    Overconvergent (nativeMap (D.pointMap hTop)) (D.rankOneSection realize)
        (D.rankOneSection_specializes hTop realize) F ↔
      ∀ d bs ha,
        Nonempty (IsColimit (D.rationalWideningReadback hTop d bs ha F.presheaf)) := by
  refine ⟨fun h d bs ha ↦ ?_, D.overconvergent_of_rationalWideningReadback hTop realize F⟩
  have hc := (D.continuous_point hTop).isClosedMap
  have hWide := wideNeighborhoodReadback_of_overconvergent (nativeMap (D.pointMap hTop))
    (D.rankOneSection realize) (D.rankOneSection_specializes hTop realize)
    (D.point_rankOneSection realize) F hc h (rationalOpen (v := v) hTop d bs ha) (hCompact d bs ha)
  exact hWide.map (D.rationalWideningReadbackEquiv hTop realize d bs ha F.presheaf).symm

include realize in
/-- The classical readback condition detects invertibility of the actual set-valued
counit along the calibrated map. -/
theorem isIso_pointMap_setCounit_iff_rationalWideningReadback
    [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    (hCompact : ∀ d bs, Admits d bs → IsCompact (domain v d bs))
    (F : (TopCat.of X).Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
        (nativeMap (D.pointMap hTop))).counit.app F) ↔
      ∀ d bs ha,
        Nonempty (IsColimit (D.rationalWideningReadback hTop d bs ha F.presheaf)) :=
  (counit_isIso_iff _ _ (D.rankOneSection_specializes hTop realize)
    (D.point_rankOneSection realize) (D.continuous_point hTop).isClosedMap F).trans
    (D.overconvergent_iff_rationalWideningReadback hTop realize hCompact F)

include realize in
/-- The classical rational readback condition describes the essential image of the
actual inverse image on sheaves of sets. -/
theorem pointMap_setPullback_mem_essImage_iff_rationalWideningReadback
    [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    (hCompact : ∀ d bs, Admits d bs → IsCompact (domain v d bs))
    (F : (TopCat.of X).Sheaf (Type u)) :
    (TopCat.Sheaf.pullback (Type u) (nativeMap (D.pointMap hTop))).essImage F ↔
      ∀ d bs ha,
        Nonempty (IsColimit (D.rationalWideningReadback hTop d bs ha F.presheaf)) :=
  (mem_essImage_pullback_iff _ _ (D.rankOneSection_specializes hTop realize)
    (D.point_rankOneSection realize) (D.continuous_point hTop).isClosedMap F).trans
    (D.overconvergent_iff_rationalWideningReadback hTop realize hCompact F)

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
