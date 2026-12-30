module

public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

import HigherToposTheory.Chapter1.Quasicategories
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Small `κ`-filtered colimits of quasicategories with `κ`-small colimits (HTT Proposition 5.5.7.11)

Formalizes the filtered-colimit core of
[HTT Proposition 5.5.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(April 9, 2017, printed pp. 504–505) for a regular cardinal `κ : Cardinal.{u}` (Hub `#3990`,
tracking `#3945`):

Let `J` be an essentially `u`-small `κ`-filtered category (`IsCardinalFiltered J κ`),
`F : J ⥤ SSet.{u}` a diagram of quasicategories admitting `κ`-small colimits whose transition maps
preserve `κ`-small colimits, and `c : Cocone F` a colimit cocone in `SSet.{u}` (`hc : IsColimit c`):

1. **Filtered colimit is a quasicategory** (`quasicategory_of_isColimit_filtered`,
   `quasicategory_of_isColimit_cardinalFiltered`): `c.pt` is a quasicategory.
2. **Cocone legs preserve `κ`-small colimits — Lurie's (ii)** (`preservesKappaSmallColimits_cocone_app`):
   for every `i : J`, the leg `c.ι.app i : F.obj i ⟶ c.pt` preserves all `κ`-small colimits
   (`PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i)`), proved by lifting boundary
   lifting squares for `coneRestriction` through a `κ`-filtered stage via `κ`-presentability of
   the `κ`-small simplicial joins `K ⋆ Δ⁰`, `K ⋆ ∂Δᵐ`, `(K ⋆ Δ⁰) ⋆ ∂Δᵐ`, and `K ⋆ Δᵐ`.
3. **Colimit admits `κ`-small colimits — Lurie's (i)** (`admitsKappaSmallColimits_of_isColimit`):
   `c.pt` admits all `κ`-small colimits (`AdmitsColimitsIndexedBy (kappaSmallShapes κ) c.pt`).
4. **Universal detection of `κ`-small colimit preservation — Lurie's (iii)**
   (`preservesKappaSmallColimits_from_colimit_iff`, `mem_functorsPreservingColimits_from_colimit_iff`):
   a functor `f : c.pt ⟶ D` into a quasicategory preserves `κ`-small colimits if and only if
   every composite `c.ι.app i ≫ f` preserves `κ`-small colimits.
5. **Categorical-equivalence invariance**: `admitsKappaSmallColimits_of_categoricalEquivalence`,
   `preservesKappaSmallColimits_cocone_app_comp_categoricalEquivalence`, and
   `preservesKappaSmallColimits_from_categoricalEquivalence_iff` transport (i)–(iii) along any
   categorical equivalence `e : c.pt ⟶ C'` between quasicategories.
6. **Subcategory packaging (`KappaRightExactCat κ`)**: the category of quasicategories admitting
   `κ`-small colimits and functors preserving them admits all small `κ`-filtered colimits
   (`hasColimitsOfShape_kappaRightExactCat`), and the forgetful inclusion to `SSet.{u}` preserves
   them (`preservesColimitsOfShape_kappaRightExactForget`).

Scope boundary: this module proves assertions (i)–(iii) and the resulting existence and
preservation of small `κ`-filtered colimits for strict `κ`-filtered diagrams (and their
categorical replacements) in `KappaRightExactCat κ`; reducing arbitrary coherent `κ`-filtered
diagrams `I ⟶ Cat_∞^{Rex(κ)}` to strict poset diagrams via homotopy colimits (`HTT 4.2.4.1`,
`4.2.4.4`) is tracked separately.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.KappaRightExactFilteredColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The class of `κ`-small simplicial sets in universe `u`. -/
abbrev kappaSmallShapes (κ : Cardinal.{v}) : ObjectProperty SSet.{u} :=
  fun K ↦ IsKappaSmall K κ

/-- The join of two `κ`-small simplicial sets is `κ`-presentable at a regular cardinal `κ`. -/
theorem isCardinalPresentable_of_isKappaSmall_join {K L : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hK : IsKappaSmall K κ) (hL : IsKappaSmall L κ) :
    IsCardinalPresentable (simplicialJoin K L) κ :=
  isCardinalPresentable_of_isKappaSmall
    (IsKappaSmall.join (Fact.out : κ.IsRegular).aleph0_le hK hL)

/-! ### Section 1: Filtered colimits of quasicategories -/

/-- A filtered colimit of quasicategories in `SSet.{u}` is a quasicategory. -/
theorem quasicategory_of_isColimit_filtered
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ SSet.{u}} (hQ : ∀ j : J, (F.obj j).Quasicategory)
    {c : Cocone F} (hc : IsColimit c) : c.pt.Quasicategory := by
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  apply (quasicategory_iff_innerHornFilling c.pt).2
  intro n i h₀ hₙ f
  have hHorn : IsKappaSmall (Λ[n, i] : SSet.{u}) Cardinal.aleph0.{u} :=
    (isKappaSmall_aleph0_iff _).2 inferInstance
  obtain ⟨j, fⱼ, hfⱼ⟩ := exists_factor_of_isKappaSmall hc hHorn f
  let := hQ j
  obtain ⟨gⱼ, hgⱼ⟩ := (quasicategory_iff_innerHornFilling (F.obj j)).1 (hQ j) n i h₀ hₙ fⱼ
  exact ⟨gⱼ ≫ c.ι.app j, by rw [← Category.assoc, hgⱼ, hfⱼ]⟩

/-- A `κ`-filtered colimit of quasicategories in `SSet.{u}` is a quasicategory. -/
theorem quasicategory_of_isColimit_cardinalFiltered
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}} (hQ : ∀ j : J, (F.obj j).Quasicategory)
    {c : Cocone F} (hc : IsColimit c) : c.pt.Quasicategory := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  exact quasicategory_of_isColimit_filtered hQ hc

/-! ### Section 2: Lurie's assertions (ii), (i), and (iii) for `κ`-filtered colimits -/

private abbrev coneInclusion (K : SSet.{u}) : K ⟶ simplicialRightCone K :=
  simplicialJoinInl K (Δ[0] : SSet.{u})

private abbrev coneRestriction {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) :=
  simplicialUndercategoryChange (r := coneInclusion K ≫ q) q (coneInclusion K) (𝟙 C)
    (by rw [Category.comp_id])

private theorem hasLiftingProperty_coneRestriction_of_joinLift {K C A B : SSet.{u}}
    (q : simplicialRightCone K ⟶ C) (j : A ⟶ B)
    (h : ∀ (a : simplicialJoin (simplicialRightCone K) A ⟶ C) (b : simplicialJoin K B ⟶ C),
      simplicialJoinInl _ _ ≫ a = q →
      simplicialJoinInl _ _ ≫ b = coneInclusion K ≫ q →
      simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 A) ≫ a =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b →
      ∃ l : simplicialJoin (simplicialRightCone K) B ⟶ C,
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ l = a ∧
        simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ l = b) :
    HasLiftingProperty j (coneRestriction q) where
  sq_hasLift {a' b'} sq := by
    let a := simplicialUndercategoryHomEquiv q A a'
    let b := simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) B b'
    have hab := congrArg
      (fun z ↦ (simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) A z).val) sq.w
    rw [coneRestriction, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_naturality, Category.comp_id] at hab
    obtain ⟨l, hlA, hlB⟩ := h a.val b.val a.property b.property hab
    have hl : simplicialJoinInl _ B ≫ l = q := by
      have hn := simplicialJoinInl_naturality (𝟙 (simplicialRightCone K)) j
      rw [Category.id_comp] at hn
      rw [← hn, Category.assoc, hlA]
      exact a.property
    let l' := (simplicialUndercategoryHomEquiv q B).symm ⟨l, hl⟩
    refine ⟨⟨l', ?_, ?_⟩⟩
    · apply (simplicialUndercategoryHomEquiv q A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      simpa only [l', a, Equiv.apply_symm_apply] using hlA
    · apply (simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) B).injective
      apply Subtype.ext
      rw [coneRestriction, simplicialUndercategoryHomEquiv_change, Category.comp_id]
      simpa only [l', b, Equiv.apply_symm_apply] using hlB

private theorem joinLift_of_isColimitDiagram {K C A B : SSet.{u}}
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) (j : A ⟶ B) [Mono j]
    (a : simplicialJoin (simplicialRightCone K) A ⟶ C) (b : simplicialJoin K B ⟶ C)
    (ha : simplicialJoinInl _ _ ≫ a = q)
    (hb : simplicialJoinInl _ _ ≫ b = coneInclusion K ≫ q)
    (hab : simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 A) ≫ a =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b) :
    ∃ l : simplicialJoin (simplicialRightCone K) B ⟶ C,
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ l = a ∧
      simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ l = b := by
  have hr : (monomorphisms SSet.{u}).rlp (coneRestriction q) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isColimitDiagram_iff_trivialKanFibrations_coneRestriction q).1 hq
  let a' := (simplicialUndercategoryHomEquiv q A).symm ⟨a, ha⟩
  let b' := (simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) B).symm ⟨b, hb⟩
  have hw₀ : a' ≫ coneRestriction q = j ≫ b' := by
    apply (simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) A).injective
    apply Subtype.ext
    rw [coneRestriction, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
    simpa only [a', b', Equiv.apply_symm_apply] using hab
  let sq : CommSq a' j (coneRestriction q) b' := ⟨hw₀⟩
  let : HasLiftingProperty j (coneRestriction q) := hr j (inferInstanceAs (Mono j))
  let l := (simplicialUndercategoryHomEquiv q B sq.lift).val
  refine ⟨l, ?_, ?_⟩
  · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv q A z).val) sq.fac_left
    simpa only [l, a', simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using eqn
  · have eqn := congrArg
      (fun z ↦ (simplicialUndercategoryHomEquiv (coneInclusion K ≫ q) B z).val) sq.fac_right
    simpa only [l, b', coneRestriction, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Equiv.apply_symm_apply] using eqn

/-- **Lurie's assertion (ii) (HTT Proposition 5.5.7.11)**: for a `κ`-filtered diagram
`F : J ⥤ SSet.{u}` whose transition maps preserve `κ`-small colimits, every colimit cocone leg
`c.ι.app i : F.obj i ⟶ c.pt` preserves `κ`-small colimits. -/
theorem preservesKappaSmallColimits_cocone_app
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) (i : J) :
    PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i) := by
  intro K hK q hq
  have hκ : Cardinal.aleph0.{u} ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction]
  change SSet.modelCategoryQuillen.I.rlp (coneRestriction (q ≫ c.ι.app i))
  rintro _ _ _ ⟨m⟩
  apply hasLiftingProperty_coneRestriction_of_joinLift
  intro a b ha hb hab
  have hΔ0 : IsKappaSmall (Δ[0] : SSet.{u}) κ := hasCardinalLT_of_finite _ κ hκ
  have hBd : IsKappaSmall (∂Δ[m] : SSet.{u}) κ := hasCardinalLT_of_finite _ κ hκ
  have hStd : IsKappaSmall (Δ[m] : SSet.{u}) κ := hasCardinalLT_of_finite _ κ hκ
  have hCone : IsKappaSmall (simplicialRightCone K) κ := IsKappaSmall.join hκ hK hΔ0
  let : IsCardinalPresentable K κ := isCardinalPresentable_of_isKappaSmall hK
  let : IsCardinalPresentable (simplicialRightCone K) κ :=
    isCardinalPresentable_of_isKappaSmall hCone
  let : IsCardinalPresentable (simplicialJoin K (∂Δ[m] : SSet.{u})) κ :=
    isCardinalPresentable_of_isKappaSmall_join hK hBd
  -- Factor `a` and `b` through stages `j₁` and `j₂`.
  obtain ⟨j₁, a₁, ha₁⟩ := exists_factor_of_isKappaSmall hc (IsKappaSmall.join hκ hCone hBd) a
  obtain ⟨j₂, b₂, hb₂⟩ := exists_factor_of_isKappaSmall hc (IsKappaSmall.join hκ hK hStd) b
  -- Move `i`, `j₁`, `j₂` to a common stage `j₃`.
  let j₁₂ := CategoryTheory.IsFiltered.max j₁ j₂
  let j₃ := CategoryTheory.IsFiltered.max i j₁₂
  let u₀ : i ⟶ j₃ := CategoryTheory.IsFiltered.leftToMax i j₁₂
  let u₁ : j₁ ⟶ j₃ :=
    CategoryTheory.IsFiltered.leftToMax j₁ j₂ ≫ CategoryTheory.IsFiltered.rightToMax i j₁₂
  let u₂ : j₂ ⟶ j₃ :=
    CategoryTheory.IsFiltered.rightToMax j₁ j₂ ≫ CategoryTheory.IsFiltered.rightToMax i j₁₂
  let a₃ := a₁ ≫ F.map u₁
  let b₃ := b₂ ≫ F.map u₂
  let q₃ := q ≫ F.map u₀
  have ha₃_colim : a₃ ≫ c.ι.app j₃ = a := by
    rw [Category.assoc, c.w, ha₁]
  have hb₃_colim : b₃ ≫ c.ι.app j₃ = b := by
    rw [Category.assoc, c.w, hb₂]
  have hq₃_colim : q₃ ≫ c.ι.app j₃ = q ≫ c.ι.app i := by
    rw [Category.assoc, c.w]
  -- Equalize equation 1 (`simplicialJoinInl ≫ a = q`) at stage `j₄`.
  have hEq1_colim : (simplicialJoinInl _ _ ≫ a₃) ≫ c.ι.app j₃ = q₃ ≫ c.ι.app j₃ := by
    rw [Category.assoc, ha₃_colim, hq₃_colim, ha]
  obtain ⟨j₄, v₁, hv₁⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ hEq1_colim
  -- Equalize equation 2 (`simplicialJoinInl ≫ b = coneInclusion K ≫ q`) at stage `j₅`.
  have hEq2_colim : (simplicialJoinInl _ _ ≫ b₃ ≫ F.map v₁) ≫ c.ι.app j₄ =
      (coneInclusion K ≫ q₃ ≫ F.map v₁) ≫ c.ι.app j₄ := by
    rw [Category.assoc, Category.assoc, c.w, hb₃_colim, Category.assoc, Category.assoc, c.w,
      hq₃_colim, ← Category.assoc, hb, Category.assoc]
  obtain ⟨j₅, v₂, hv₂⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ hEq2_colim
  -- Equalize equation 3 (compatibility on `K ⋆ ∂Δᵐ`) at stage `j₆`.
  have hEq3_colim :
      (simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫
          a₃ ≫ F.map (v₁ ≫ v₂)) ≫ c.ι.app j₅ =
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ ∂Δ[m].ι) ≫
          b₃ ≫ F.map (v₁ ≫ v₂)) ≫ c.ι.app j₅ := by
    rw [Category.assoc, Category.assoc, c.w, ha₃_colim,
      Category.assoc, Category.assoc, c.w, hb₃_colim, hab]
  obtain ⟨j₆, v₃, hv₃⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ hEq3_colim
  -- Solve the lifting problem inside `F.obj j₆` and push forward along `c.ι.app j₆`.
  let v := v₁ ≫ v₂ ≫ v₃
  let u := u₀ ≫ v
  have hq₆ : IsColimitDiagram (q ≫ F.map u) := hF u hK q hq
  have ha₆ : simplicialJoinInl _ _ ≫ (a₃ ≫ F.map v) = q ≫ F.map u := by
    have hv₁' : (simplicialJoinInl _ _ ≫ a₃ ≫ F.map v₁) ≫ F.map (v₂ ≫ v₃) =
        (q₃ ≫ F.map v₁) ≫ F.map (v₂ ≫ v₃) :=
      congrArg (· ≫ F.map (v₂ ≫ v₃)) (by simpa [Category.assoc] using hv₁)
    simpa [q₃, u, v, Category.assoc, F.map_comp] using hv₁'
  have hb₆ : simplicialJoinInl _ _ ≫ (b₃ ≫ F.map v) = coneInclusion K ≫ (q ≫ F.map u) := by
    have hv₂' : (simplicialJoinInl _ _ ≫ b₃ ≫ F.map v₁ ≫ F.map v₂) ≫ F.map v₃ =
        (coneInclusion K ≫ q₃ ≫ F.map v₁ ≫ F.map v₂) ≫ F.map v₃ :=
      congrArg (· ≫ F.map v₃) (by simpa [Category.assoc] using hv₂)
    simpa [q₃, u, v, Category.assoc, F.map_comp] using hv₂'
  have hab₆ :
      simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ (a₃ ≫ F.map v) =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ ∂Δ[m].ι) ≫ (b₃ ≫ F.map v) := by
    simpa [v, Category.assoc, F.map_comp] using hv₃
  obtain ⟨l₆, hlA, hlB⟩ :=
    joinLift_of_isColimitDiagram (q ≫ F.map u) hq₆ ∂Δ[m].ι
      (a₃ ≫ F.map v) (b₃ ≫ F.map v) ha₆ hb₆ hab₆
  refine ⟨l₆ ≫ c.ι.app j₆, ?_, ?_⟩
  · rw [← Category.assoc, hlA, Category.assoc, c.w, ha₃_colim]
  · rw [← Category.assoc, hlB, Category.assoc, c.w, hb₃_colim]

/-- **Lurie's assertion (i) (HTT Proposition 5.5.7.11)**: the colimit `c.pt` of a `κ`-filtered
diagram of simplicial sets admitting `κ`-small colimits with `κ`-small-colimit-preserving
transition maps itself admits `κ`-small colimits. -/
theorem admitsKappaSmallColimits_of_isColimit
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) :
    AdmitsColimitsIndexedBy (kappaSmallShapes κ) c.pt := by
  intro K hK d
  obtain ⟨i, dᵢ, hdᵢ⟩ := exists_factor_of_isKappaSmall hc hK d
  obtain ⟨qᵢ, hqᵢ, hcolim⟩ := hAdmit i hK dᵢ
  refine ⟨qᵢ ≫ c.ι.app i, by rw [← Category.assoc, hqᵢ, hdᵢ],
    preservesKappaSmallColimits_cocone_app hF hc i hK qᵢ hcolim⟩

private theorem exists_joinInterval_of_colimitCones {K C : SSet.{u}} {d : K ⟶ C}
    (q₀ q₁ : simplicialRightCone K ⟶ C)
    (h₀ : simplicialJoinInl K Δ[0] ≫ q₀ = d) (h₁ : simplicialJoinInl K Δ[0] ≫ q₁ = d)
    (hq₀ : IsColimitDiagram q₀) :
    ∃ H : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C,
      joinIntervalConeInclusion K 0 ≫ H = q₀ ∧ joinIntervalConeInclusion K 1 ≫ H = q₁ := by
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q₀, h₀⟩
  let y := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, h₁⟩
  have hx := (isInfinityColimit_iff_isColimitDiagram d x).2 (by simpa [x] using hq₀)
  obtain ⟨e, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hx y
  let z : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory d := SSet.yonedaEquiv.symm e
  have hCone (i : Fin 2) :
      (simplicialUndercategoryVertexEquiv d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z))).val =
        joinIntervalConeInclusion K i ≫ (simplicialUndercategoryHomEquiv d Δ[1] z).val := by
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
    exact simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ i.rev) z
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] z).val, ?_, ?_⟩
  · rw [← hCone 0]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₀, x]
  · rw [← hCone 1]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₁, y]

/-- **Lurie's assertion (iii) (HTT Proposition 5.5.7.11)**: a functor `f : c.pt ⟶ D` into a
quasicategory preserves `κ`-small colimits if and only if every leg composite `c.ι.app i ≫ f`
preserves `κ`-small colimits. -/
theorem preservesKappaSmallColimits_from_colimit_iff
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {D : SSet.{u}} [D.Quasicategory] (f : c.pt ⟶ D) :
    PreservesColimitsIndexedBy (kappaSmallShapes κ) f ↔
      ∀ i : J, PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i ≫ f) := by
  let : c.pt.Quasicategory := quasicategory_of_isColimit_cardinalFiltered κ hQ hc
  refine ⟨fun hf i ↦ (preservesKappaSmallColimits_cocone_app hF hc i).comp hf,
    fun hLegs K hK q hq ↦ ?_⟩
  let d : K ⟶ c.pt := simplicialJoinInl K Δ[0] ≫ q
  obtain ⟨i, dᵢ, hdᵢ⟩ := exists_factor_of_isKappaSmall hc hK d
  obtain ⟨qᵢ, hqᵢ, hcolᵢ⟩ := hAdmit i hK dᵢ
  let q' : simplicialRightCone K ⟶ c.pt := qᵢ ≫ c.ι.app i
  have hq' : IsColimitDiagram q' :=
    preservesKappaSmallColimits_cocone_app hF hc i hK qᵢ hcolᵢ
  have hq'_base : simplicialJoinInl K Δ[0] ≫ q' = d := by
    change (simplicialRightConeDiagram.app K ≫ qᵢ) ≫ c.ι.app i = d
    rw [hqᵢ, hdᵢ]
  obtain ⟨H, hH₀, hH₁⟩ := exists_joinInterval_of_colimitCones q' q hq'_base rfl hq'
  have hApexIso :
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ H)))) :=
    apexEquivalence_of_colimitCones H (hH₀.symm ▸ hq') (hH₁.symm ▸ hq)
  have hApexIsoD :
      IsIso (HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ (H ≫ f))))) := by
    let e := Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ H))
    have hMap : (e.map f).edge = SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ (H ≫ f)) := by
      change f.app _ (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ H)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hApexIso
    exact ⟨(inv.map f).ofEq hMap⟩
  have hIff := colimitCones_iff_of_apexEquivalence (H ≫ f) hApexIsoD
  rw [← Category.assoc, hH₀, ← Category.assoc, hH₁] at hIff
  exact hIff.1 (by simpa [q', Category.assoc] using hLegs i hK qᵢ hcolᵢ)

/-- Functor-space vertex form of Lurie's assertion (iii) on `functorsPreservingColimits`. -/
theorem mem_functorsPreservingColimits_from_colimit_iff
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {D : SSet.{u}} [D.Quasicategory] (f : c.pt ⟶ D) :
    functionSpaceVertexEquiv c.pt D f ∈
        (functorsPreservingColimits (kappaSmallShapes κ) c.pt D).obj (op ⦋0⦌) ↔
      ∀ i : J, functionSpaceVertexEquiv (F.obj i) D (c.ι.app i ≫ f) ∈
        (functorsPreservingColimits (kappaSmallShapes κ) (F.obj i) D).obj (op ⦋0⦌) := by
  simp only [functionSpaceVertexEquiv_mem_functorsPreservingColimits]
  exact preservesKappaSmallColimits_from_colimit_iff hQ hAdmit hF hc f

/-! ### Section 3: Invariance under categorical equivalence (homotopy colimit models) -/

/-- Any quasicategory categorically equivalent to a `κ`-filtered colimit of quasicategories with
`κ`-small colimits admits `κ`-small colimits. -/
theorem admitsKappaSmallColimits_of_categoricalEquivalence
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {C' : SSet.{u}} [C'.Quasicategory]
    {e : c.pt ⟶ C'} (he : categoricalEquivalences e) :
    AdmitsColimitsIndexedBy (kappaSmallShapes κ) C' := by
  let : c.pt.Quasicategory := quasicategory_of_isColimit_cardinalFiltered κ hQ hc
  exact AdmitsColimitsIndexedBy.of_categoricalEquivalences he
    (admitsKappaSmallColimits_of_isColimit hAdmit hF hc)

/-- Composing a `κ`-filtered colimit leg with a categorical equivalence preserves `κ`-small
colimits. -/
theorem preservesKappaSmallColimits_cocone_app_comp_categoricalEquivalence
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {C' : SSet.{u}} [C'.Quasicategory]
    {e : c.pt ⟶ C'} (he : categoricalEquivalences e) (i : J) :
    PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i ≫ e) := by
  let : c.pt.Quasicategory := quasicategory_of_isColimit_cardinalFiltered κ hQ hc
  have hLeg : PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i : F.obj i ⟶ c.pt) :=
    preservesKappaSmallColimits_cocone_app hF hc i
  exact PreservesColimitsIndexedBy.comp hLeg
    (PreservesColimitsIndexedBy.of_categoricalEquivalences (P := c.pt) _ he)

/-- Assertion (iii) transported along any categorical equivalence `e : c.pt ⟶ C'`. -/
theorem preservesKappaSmallColimits_from_categoricalEquivalence_iff
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {C' D : SSet.{u}} [C'.Quasicategory] [D.Quasicategory]
    {e : c.pt ⟶ C'} (he : categoricalEquivalences e) (f : C' ⟶ D) :
    PreservesColimitsIndexedBy (kappaSmallShapes κ) f ↔
      ∀ i : J, PreservesColimitsIndexedBy (kappaSmallShapes κ) ((c.ι.app i ≫ e) ≫ f) := by
  let : c.pt.Quasicategory := quasicategory_of_isColimit_cardinalFiltered κ hQ hc
  rw [← preservesColimitsIndexedBy_comp_iff he f,
    preservesKappaSmallColimits_from_colimit_iff hQ hAdmit hF hc (e ≫ f)]
  simp only [Category.assoc]

/-! ### Section 4: Packaging the subcategory `KappaRightExactCat κ` -/

/-- A small quasicategory admitting all `κ`-small colimits (objects of `Cat_∞^{Rex(κ)}`). -/
structure KappaRightExactCat (κ : Cardinal.{u}) where
  obj : SSet.{u}
  quasicategory : obj.Quasicategory
  admits : AdmitsColimitsIndexedBy (kappaSmallShapes κ) obj

/-- A functor between objects of `KappaRightExactCat κ` preserving all `κ`-small colimits. -/
@[ext]
structure KappaRightExactHom {κ : Cardinal.{u}} (X Y : KappaRightExactCat.{u} κ) where
  hom : X.obj ⟶ Y.obj
  preserves : PreservesColimitsIndexedBy (kappaSmallShapes κ) hom

scoped instance categoryKappaRightExactCat (κ : Cardinal.{u}) :
    Category (KappaRightExactCat.{u} κ) where
  Hom X Y := KappaRightExactHom X Y
  id X := ⟨𝟙 X.obj, PreservesColimitsIndexedBy.id _ _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.preserves.comp g.preserves⟩

/-- The faithful forgetful inclusion `KappaRightExactCat κ ⥤ SSet.{u}`. -/
@[expose]
def kappaRightExactForget (κ : Cardinal.{u}) : KappaRightExactCat.{u} κ ⥤ SSet.{u} where
  obj X := X.obj
  map f := f.hom

/-- Lifting a colimit cocone of `P ⋙ kappaRightExactForget κ` in `SSet.{u}` to a cocone in
`KappaRightExactCat κ` for any small `κ`-filtered diagram `P`. -/
@[expose]
def kappaRightExactColimitCocone
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (P : J ⥤ KappaRightExactCat.{u} κ)
    {c : Cocone (P ⋙ kappaRightExactForget κ)} (hc : IsColimit c) :
    Cocone P where
  pt :=
    { obj := c.pt
      quasicategory :=
        quasicategory_of_isColimit_cardinalFiltered κ (fun j ↦ (P.obj j).quasicategory) hc
      admits := admitsKappaSmallColimits_of_isColimit (fun j ↦ (P.obj j).admits)
        (fun _ _ u ↦ (P.map u).preserves) hc }
  ι :=
    { app j := ⟨c.ι.app j,
        preservesKappaSmallColimits_cocone_app (fun _ _ u ↦ (P.map u).preserves) hc j⟩
      naturality _ _ u := KappaRightExactHom.ext (c.w u) }

/-- The lifted cocone `kappaRightExactColimitCocone` is a colimit cocone in
`KappaRightExactCat κ`. -/
def isColimit_kappaRightExactColimitCocone
    {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (P : J ⥤ KappaRightExactCat.{u} κ)
    {c : Cocone (P ⋙ kappaRightExactForget κ)} (hc : IsColimit c) :
    IsColimit (kappaRightExactColimitCocone P hc) where
  desc s :=
    let : s.pt.obj.Quasicategory := s.pt.quasicategory
    ⟨hc.desc ((kappaRightExactForget κ).mapCocone s),
      (preservesKappaSmallColimits_from_colimit_iff
        (fun j ↦ (P.obj j).quasicategory) (fun j ↦ (P.obj j).admits)
        (fun _ _ u ↦ (P.map u).preserves) hc
        (D := s.pt.obj) (hc.desc ((kappaRightExactForget κ).mapCocone s))).2 fun i ↦ by
          have hfac : c.ι.app i ≫ hc.desc ((kappaRightExactForget κ).mapCocone s) =
              (s.ι.app i).hom := hc.fac ((kappaRightExactForget κ).mapCocone s) i
          rw [hfac]
          exact (s.ι.app i).preserves⟩
  fac s i := KappaRightExactHom.ext (hc.fac ((kappaRightExactForget κ).mapCocone s) i)
  uniq s m hm := KappaRightExactHom.ext <|
    hc.uniq ((kappaRightExactForget κ).mapCocone s) m.hom fun i ↦ congrArg KappaRightExactHom.hom (hm i)

/-- `KappaRightExactCat κ` admits all small `κ`-filtered colimits. -/
theorem hasColimitsOfShape_kappaRightExactCat
    (J : Type v) [Category.{w} J] [EssentiallySmall.{u} J]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalFiltered J κ] :
    HasColimitsOfShape J (KappaRightExactCat.{u} κ) := by
  let : HasColimitsOfShape J SSet.{u} :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{u} J).symm
  refine ⟨fun P ↦ ?_⟩
  let hc := colimit.isColimit (P ⋙ kappaRightExactForget κ)
  exact ⟨⟨kappaRightExactColimitCocone P hc, isColimit_kappaRightExactColimitCocone P hc⟩⟩

/-- The forgetful inclusion `KappaRightExactCat κ ⥤ SSet.{u}` preserves all small `κ`-filtered
colimits. -/
theorem preservesColimitsOfShape_kappaRightExactForget
    (J : Type v) [Category.{w} J] [EssentiallySmall.{u} J]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (kappaRightExactForget.{u} κ) := by
  let : HasColimitsOfShape J SSet.{u} :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{u} J).symm
  refine ⟨fun {P} ↦ ?_⟩
  let hc := colimit.isColimit (P ⋙ kappaRightExactForget κ)
  exact preservesColimit_of_preserves_colimit_cocone
    (isColimit_kappaRightExactColimitCocone P hc) hc

end

end HigherToposTheory.KappaRightExactFilteredColimits
