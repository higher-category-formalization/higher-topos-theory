module

public import HigherToposTheory.Chapter4.CofinalPushouts
public import HigherToposTheory.Chapter4.RightAnodyneContravariantCofibration

/-!
# Pushout gluing of right anodyne maps and contravariant equivalences (HTT Corollary 4.1.2.3)

This module complements `HigherToposTheory.Chapter4.CofinalPushouts` for
**HTT Corollary 4.1.2.3** (April 9, 2017, printed p. 229,
[PDF p. 247](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=247)).

Given a commutative diagram of pushout spans in `SSet.{u}`:
```
A' <--u-- A --a--> A''
| f'      | f      | f''
v         v        v
B' <--v-- B --b--> B''
```
with pushouts `P_A = A' ⨿_A A''`, `P_B = B' ⨿_B B''`, comparison map `φ : P_A ⟶ P_B`,
monomorphisms `u` and `v`, and right anodyne maps `f`, `f'`, `f''`:

1. **Contravariant equivalence conclusion (the valid step of HTT's proof):**
   `φ` is always a contravariant equivalence over `P_B` and over every subsequent base
   `j : P_B ⟶ C` (`contravariantHEquivalences_of_isPushout_of_isRightAnodyne`,
   `contravariantHEquivalences_of_isPushout_of_isRightAnodyne_over`), matching the first part
   of HTT's proof via Proposition 4.1.2.5.
2. **Pullback-square criterion for `Mono φ`:**
   When `f'` and `f''` are monomorphisms and the left square is a pullback
   (`IsPullback u f f' v`), the induced comparison map `φ : P_A ⟶ P_B` is automatically a
   monomorphism (`mono_of_isPushout_of_isPullback`), even without assuming `a` or `b` is a
   monomorphism. Consequently `φ` is right anodyne
   (`isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback`, with dual
   `isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_isPullback`) and a contravariant trivial
   cofibration over every base
   (`contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_isPullback`).
   This is the form applied in HTT Proposition 4.1.2.13.
3. **Dual left-cofinal pushout gluing:**
   `isLeftCofinal_of_isPushout_of_isLeftCofinal` and
   `isLeftCofinal_of_isPushout_of_isLeftAnodyne`.
4. **Strengthened erratum witness:**
   `exists_isPushout_mono_allLegs_isRightAnodyne_not_isRightAnodyne` records that even when all
   four span legs `u`, `a`, `v`, `b` are monomorphisms, the printed right-anodyne conclusion still
   fails without `Mono φ` (and the left square fails to be a pullback), while `φ` remains a
   contravariant equivalence over `P_B`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

noncomputable section

/-! ### Pointwise monomorphism criterion for pushout comparison maps -/

private def monoPushoutType {X X' : Type u} (u : X ⟶ X') (X'' : Type u) : Type u :=
  {x' : X' // x' ∉ Set.range u} ⊕ X''

private def monoPushoutInl {X X' X'' : Type u} (u : X ⟶ X') (a : X ⟶ X'') :
    X' ⟶ monoPushoutType u X'' :=
  open Classical in
  TypeCat.ofHom fun x' ↦
    if h : x' ∈ Set.range u then Sum.inr (a h.choose) else Sum.inl ⟨x', h⟩

private def monoPushoutInr {X X' : Type u} (u : X ⟶ X') (X'' : Type u) :
    X'' ⟶ monoPushoutType u X'' :=
  TypeCat.ofHom Sum.inr

private lemma monoPushoutInl_apply_of_mem {X X' X'' : Type u} (u : X ⟶ X') (a : X ⟶ X'')
    {x' : X'} (h : x' ∈ Set.range u) :
    monoPushoutInl u a x' = Sum.inr (a h.choose) := by
  classical
  simp only [monoPushoutInl, TypeCat.ofHom_apply, h, ↓reduceDIte]
  rfl

private lemma monoPushoutInl_apply_of_not_mem {X X' X'' : Type u} (u : X ⟶ X') (a : X ⟶ X'')
    {x' : X'} (h : x' ∉ Set.range u) :
    monoPushoutInl u a x' = Sum.inl ⟨x', h⟩ := by
  classical
  simp only [monoPushoutInl, TypeCat.ofHom_apply, h, ↓reduceDIte]
  rfl

private theorem isPushout_monoPushoutType {X X' X'' : Type u}
    (u : X ⟶ X') (a : X ⟶ X'') (hu : Function.Injective u) :
    IsPushout u a (monoPushoutInl u a) (monoPushoutInr u X'') := by
  have hw : u ≫ monoPushoutInl u a = a ≫ monoPushoutInr u X'' := by
    ext x
    have hx : u x ∈ Set.range u := ⟨x, rfl⟩
    change monoPushoutInl u a (u x) = Sum.inr (a x)
    rw [monoPushoutInl_apply_of_mem u a hx]
    exact congrArg (fun t ↦ Sum.inr (a t)) (hu hx.choose_spec)
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ TypeCat.ofHom fun q ↦
      match q with
      | Sum.inl y => s.inl y.1
      | Sum.inr x'' => s.inr x'')
    (fun s ↦ by
      ext x'
      by_cases h : x' ∈ Set.range u
      · change (match monoPushoutInl u a x' with
          | Sum.inl y => s.inl y.1
          | Sum.inr y => s.inr y) = s.inl x'
        rw [monoPushoutInl_apply_of_mem u a h]
        have hcond := ConcreteCategory.congr_hom s.condition h.choose
        exact hcond.symm.trans (congrArg s.inl h.choose_spec)
      · change (match monoPushoutInl u a x' with
          | Sum.inl y => s.inl y.1
          | Sum.inr y => s.inr y) = s.inl x'
        rw [monoPushoutInl_apply_of_not_mem u a h])
    (fun s ↦ by ext x''; rfl)
    (fun s m hm1 hm2 ↦ by
      ext q
      rcases q with ⟨x', hx'⟩ | x''
      · have h1 := ConcreteCategory.congr_hom hm1 x'
        have hlx : monoPushoutInl u a x' = Sum.inl ⟨x', hx'⟩ :=
          monoPushoutInl_apply_of_not_mem u a hx'
        change m (Sum.inl ⟨x', hx'⟩) = s.inl x'
        rw [← hlx]
        exact h1
      · exact ConcreteCategory.congr_hom hm2 x'')⟩⟩

private theorem mono_of_isPushout_of_isPullback_type
    {A A' A'' PA B B' B'' PB : Type u}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA)
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB)
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    [Mono u] [Mono v] [Mono f'] [Mono f'']
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB) :
    Mono φ := by
  have hu_inj : Function.Injective u := (mono_iff_injective u).1 inferInstance
  have hv_inj : Function.Injective v := (mono_iff_injective v).1 inferInstance
  have hf'_inj : Function.Injective f' := (mono_iff_injective f').1 inferInstance
  have hf''_inj : Function.Injective f'' := (mono_iff_injective f'').1 inferInstance
  have hQA := isPushout_monoPushoutType u a hu_inj
  have hQB := isPushout_monoPushoutType v b hv_inj
  let eA : PA ≅ monoPushoutType u A'' := hA.isColimit.coconePointUniqueUpToIso hQA.isColimit
  let eB : PB ≅ monoPushoutType v B'' := hB.isColimit.coconePointUniqueUpToIso hQB.isColimit
  have heA_l : lA ≫ eA.hom = monoPushoutInl u a :=
    hA.isColimit.comp_coconePointUniqueUpToIso_hom hQA.isColimit WalkingSpan.left
  have heA_r : rA ≫ eA.hom = monoPushoutInr u A'' :=
    hA.isColimit.comp_coconePointUniqueUpToIso_hom hQA.isColimit WalkingSpan.right
  have heB_l : lB ≫ eB.hom = monoPushoutInl v b :=
    hB.isColimit.comp_coconePointUniqueUpToIso_hom hQB.isColimit WalkingSpan.left
  have heB_r : rB ≫ eB.hom = monoPushoutInr v B'' :=
    hB.isColimit.comp_coconePointUniqueUpToIso_hom hQB.isColimit WalkingSpan.right
  have hf'_not_mem : ∀ {x' : A'}, x' ∉ Set.range u → f' x' ∉ Set.range v := by
    intro x' hx' ⟨y, hy⟩
    let c : PullbackCone f' v :=
      PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit.{u + 1}) ↦ x')
        (TypeCat.ofHom fun (_ : PUnit.{u + 1}) ↦ y) (by ext _; exact hy.symm)
    let liftMap : PUnit.{u + 1} ⟶ A := hpb.isLimit.lift c
    have hfst := ConcreteCategory.congr_hom (hpb.isLimit.fac c WalkingCospan.left) PUnit.unit
    exact hx' ⟨liftMap PUnit.unit, hfst⟩
  let ψ : monoPushoutType u A'' ⟶ monoPushoutType v B'' :=
    TypeCat.ofHom fun q ↦
      match q with
      | Sum.inl y => Sum.inl ⟨f' y.1, hf'_not_mem y.2⟩
      | Sum.inr x'' => Sum.inr (f'' x'')
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    rcases q₁ with ⟨x₁, hx₁⟩ | x₁ <;> rcases q₂ with ⟨x₂, hx₂⟩ | x₂
    · have hq' : (Sum.inl ⟨f' x₁, hf'_not_mem hx₁⟩ : monoPushoutType v B'') =
          Sum.inl ⟨f' x₂, hf'_not_mem hx₂⟩ := hq
      have h1 : f' x₁ = f' x₂ := congrArg Subtype.val (Sum.inl.inj hq')
      exact congrArg Sum.inl (Subtype.ext (hf'_inj h1))
    · have hq' : (Sum.inl ⟨f' x₁, hf'_not_mem hx₁⟩ : monoPushoutType v B'') =
          Sum.inr (f'' x₂) := hq
      exact nomatch hq'
    · have hq' : (Sum.inr (f'' x₁) : monoPushoutType v B'') =
          Sum.inl ⟨f' x₂, hf'_not_mem hx₂⟩ := hq
      exact nomatch hq'
    · have hq' : (Sum.inr (f'' x₁) : monoPushoutType v B'') = Sum.inr (f'' x₂) := hq
      exact congrArg Sum.inr (hf''_inj (Sum.inr.inj hq'))
  have hψ_mono : Mono ψ := (mono_iff_injective ψ).2 hψ_inj
  have hψ_l : monoPushoutInl u a ≫ ψ = f' ≫ monoPushoutInl v b := by
    ext x'
    by_cases h : x' ∈ Set.range u
    · obtain ⟨x, rfl⟩ := h
      have hx : u x ∈ Set.range u := ⟨x, rfl⟩
      have hvx : f' (u x) ∈ Set.range v :=
        ⟨f x, (ConcreteCategory.congr_hom hpb.w x).symm⟩
      change ψ (monoPushoutInl u a (u x)) = monoPushoutInl v b (f' (u x))
      rw [monoPushoutInl_apply_of_mem u a hx, monoPushoutInl_apply_of_mem v b hvx]
      change Sum.inr (f'' (a hx.choose)) = Sum.inr (b hvx.choose)
      congr 1
      have h1 : hx.choose = x := hu_inj hx.choose_spec
      have h2 : hvx.choose = f x :=
        hv_inj (hvx.choose_spec.trans (ConcreteCategory.congr_hom hpb.w x))
      rw [h1, h2]
      exact ConcreteCategory.congr_hom ha x
    · have hvx : f' x' ∉ Set.range v := hf'_not_mem h
      change ψ (monoPushoutInl u a x') = monoPushoutInl v b (f' x')
      rw [monoPushoutInl_apply_of_not_mem u a h, monoPushoutInl_apply_of_not_mem v b hvx]
      rfl
  have hψ_r : monoPushoutInr u A'' ≫ ψ = f'' ≫ monoPushoutInr v B'' := by
    ext x''; rfl
  have hconj : φ ≫ eB.hom = eA.hom ≫ ψ := by
    apply hA.hom_ext
    · rw [← Category.assoc, hl, Category.assoc, heB_l, ← Category.assoc, heA_l, hψ_l]
    · rw [← Category.assoc, hr, Category.assoc, heB_r, ← Category.assoc, heA_r, hψ_r]
  have hφ_eq : φ = eA.hom ≫ ψ ≫ eB.inv := by
    rw [← Category.assoc, ← hconj, Category.assoc, eB.hom_inv_id, Category.comp_id]
  rw [hφ_eq]
  exact mono_comp _ _

/-- **Pullback-square monomorphism criterion for pushouts of simplicial sets.**
Given pushouts `P_A = A' ⨿_A A''` and `P_B = B' ⨿_B B''` in `SSet.{u}` with monomorphisms
`u : A ⟶ A'`, `v : B ⟶ B'`, `f' : A' ⟶ B'`, and `f'' : A'' ⟶ B''`, if the left square
`IsPullback u f f' v` is a pullback, then the induced map `φ : P_A ⟶ P_B` on pushouts is a
monomorphism (without requiring `a` or `b` to be monomorphisms). -/
theorem mono_of_isPushout_of_isPullback
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    [Mono f'] [Mono f'']
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB) :
    Mono φ := by
  have h_app : ∀ n : SimplexCategoryᵒᵖ, Mono (φ.app n) := by
    intro n
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    have : Mono (u.app n) := inferInstance
    have : Mono (v.app n) := inferInstance
    have : Mono (f'.app n) := inferInstance
    have : Mono (f''.app n) := inferInstance
    exact mono_of_isPushout_of_isPullback_type
      (hA.map ev) (hB.map ev) (φ.app n) (hpb.map ev)
      (by simpa [ev] using congrArg (fun m ↦ m.app n) ha)
      (by simpa [ev] using congrArg (fun m ↦ m.app n) hl)
      (by simpa [ev] using congrArg (fun m ↦ m.app n) hr)
  exact NatTrans.mono_of_mono_app φ

/-! ### Pullback-square form of corrected HTT Corollary 4.1.2.3 -/

/-- **Corrected HTT Corollary 4.1.2.3 (pullback-square form).**
Given pushouts `P_A = A' ⨿_A A''` and `P_B = B' ⨿_B B''` with monomorphisms `u`, `v`, compatible
right anodyne maps `f`, `f'`, `f''`, and a left pullback square `IsPullback u f f' v`, the induced
pushout comparison map `φ : P_A ⟶ P_B` is automatically a monomorphism and hence right anodyne. -/
theorem isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    IsRightAnodyne φ := by
  have : Mono f' := mono_of_isRightAnodyne hf'
  have : Mono f'' := mono_of_isRightAnodyne hf''
  have : Mono φ := mono_of_isPushout_of_isPullback hA hB φ hpb ha hl hr
  exact isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono hA hB φ hpb.w ha hl hr hf hf' hf''

/-- **Dual of corrected HTT Corollary 4.1.2.3 (pullback-square form) for left anodyne maps.**
Given pushouts `P_A = A' ⨿_A A''` and `P_B = B' ⨿_B B''` with monomorphisms `u`, `v`, compatible
left anodyne maps `f`, `f'`, `f''`, and a left pullback square `IsPullback u f f' v`, the induced
pushout comparison map `φ : P_A ⟶ P_B` is left anodyne. -/
theorem isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_isPullback
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftAnodyne f) (hf' : IsLeftAnodyne f') (hf'' : IsLeftAnodyne f'') :
    IsLeftAnodyne φ := by
  have : Mono f' := mono_of_isLeftAnodyne hf'
  have : Mono f'' := mono_of_isLeftAnodyne hf''
  have : Mono φ := mono_of_isPushout_of_isPullback hA hB φ hpb ha hl hr
  exact isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_mono hA hB φ hpb.w ha hl hr hf hf' hf''

/-! ### Dual pushout gluing of left cofinal and left anodyne maps -/

/-- Dual of `isCofinal_of_isPushout_of_isCofinal`: left cofinal maps glue along pushouts of spans
whose left leg is a monomorphism. -/
theorem isLeftCofinal_of_isPushout_of_isLeftCofinal
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftCofinal f) (hf' : IsLeftCofinal f') (hf'' : IsLeftCofinal f'') :
    IsLeftCofinal φ := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftCofinal_iff_isCofinal_opFunctor] at hf hf' hf'' ⊢
  have : Mono (SSet.opFunctor.map u) := inferInstance
  have : Mono (SSet.opFunctor.map v) := inferInstance
  exact isCofinal_of_isPushout_of_isCofinal
    (hA.map SSet.opFunctor) (hB.map SSet.opFunctor) (SSet.opFunctor.map φ)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hu])
    (by rw [← Functor.map_comp, ← Functor.map_comp, ha])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hl])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hr])
    hf hf' hf''

/-- Dual of `isCofinal_of_isPushout_of_isRightAnodyne`: compatible left anodyne maps between
pushout spans with monomorphic left legs induce a left cofinal map on pushouts (even without
assuming `Mono φ`). -/
theorem isLeftCofinal_of_isPushout_of_isLeftAnodyne
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftAnodyne f) (hf' : IsLeftAnodyne f') (hf'' : IsLeftAnodyne f'') :
    IsLeftCofinal φ := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftCofinal_iff_isCofinal_opFunctor]
  have : Mono (SSet.opFunctor.map u) := inferInstance
  have : Mono (SSet.opFunctor.map v) := inferInstance
  exact isCofinal_of_isPushout_of_isRightAnodyne
    (hA.map SSet.opFunctor) (hB.map SSet.opFunctor) (SSet.opFunctor.map φ)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hu])
    (by rw [← Functor.map_comp, ← Functor.map_comp, ha])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hl])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hr])
    ((isLeftAnodyne_iff_op_isRightAnodyne f).1 hf)
    ((isLeftAnodyne_iff_op_isRightAnodyne f').1 hf')
    ((isLeftAnodyne_iff_op_isRightAnodyne f'').1 hf'')

/-! ### Contravariant equivalence and trivial cofibration formulations of HTT Corollary 4.1.2.3 -/

/-- **Contravariant equivalence conclusion of HTT Corollary 4.1.2.3 over `P_B`.**
Under the printed hypotheses of Corollary 4.1.2.3 (without `Mono φ`), the induced pushout
comparison map `φ : P_A ⟶ P_B` is always a contravariant equivalence in `Over P_B`, matching
the valid contravariant-equivalence step of HTT's proof. -/
theorem contravariantHEquivalences_of_isPushout_of_isRightAnodyne
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    contravariantHEquivalences PB
      (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 PB)) :=
  (isCofinal_iff_contravariantHEquivalence_over_target φ).1
    (isCofinal_of_isPushout_of_isRightAnodyne hA hB φ hu ha hl hr hf hf' hf'')

/-- **Contravariant equivalence conclusion of HTT Corollary 4.1.2.3 over every base `C`.**
Under the printed hypotheses of Corollary 4.1.2.3 (without `Mono φ`), for every map `j : P_B ⟶ C`
the induced pushout comparison map `φ` is a contravariant equivalence in `Over C`. -/
theorem contravariantHEquivalences_of_isPushout_of_isRightAnodyne_over
    {A A' A'' PA B B' B'' PB C : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) (j : PB ⟶ C)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    contravariantHEquivalences C
      (Over.homMk φ rfl : Over.mk (φ ≫ j) ⟶ Over.mk j) :=
  (isCofinal_iff_contravariantHEquivalence_over_every_base φ).1
    (isCofinal_of_isPushout_of_isRightAnodyne hA hB φ hu ha hl hr hf hf' hf'') C j

/-- **Contravariant trivial cofibration conclusion of corrected HTT Corollary 4.1.2.3.**
When `φ` is a monomorphism, `φ` is a contravariant trivial cofibration over every base `j : P_B ⟶ C`
(equivalently, right anodyne by HTT Proposition 4.1.2.1). -/
theorem contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_mono
    {A A' A'' PA B B' B'' PB C : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) [Mono φ] (j : PB ⟶ C)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    (contravariantCofibrations C ⊓ contravariantHEquivalences C)
      (Over.homMk φ rfl : Over.mk (φ ≫ j) ⟶ Over.mk j) :=
  (isRightAnodyne_iff_contravariantTrivialCofibration_over_every_base φ).1
    (isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono hA hB φ hu ha hl hr hf hf' hf'') C j

/-- **Contravariant trivial cofibration conclusion under the left pullback-square hypothesis.** -/
theorem contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_isPullback
    {A A' A'' PA B B' B'' PB C : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) (j : PB ⟶ C)
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    (contravariantCofibrations C ⊓ contravariantHEquivalences C)
      (Over.homMk φ rfl : Over.mk (φ ≫ j) ⟶ Over.mk j) :=
  (isRightAnodyne_iff_contravariantTrivialCofibration_over_every_base φ).1
    (isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback hA hB φ hpb ha hl hr hf hf' hf'') C j

/-! ### Strengthened source erratum witness (all four span legs monomorphisms) -/

/-- **Strengthened counterexample to the printed statement of HTT Corollary 4.1.2.3.**
Even when all four span legs `u`, `a`, `v`, `b` are monomorphisms and `f`, `f'`, `f''` are right
anodyne, the induced map `φ : P_A ⟶ P_B` is a contravariant equivalence in `Over P_B` (and
cofinal), yet the left square is not a pullback and `φ` is neither a monomorphism nor right
anodyne. -/
theorem exists_isPushout_mono_allLegs_isRightAnodyne_not_isRightAnodyne :
    ∃ (A A' A'' PA B B' B'' PB : SSet.{u})
      (u : A ⟶ A') (a : A ⟶ A'') (lA : A' ⟶ PA) (rA : A'' ⟶ PA)
      (v : B ⟶ B') (b : B ⟶ B'') (lB : B' ⟶ PB) (rB : B'' ⟶ PB)
      (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'') (φ : PA ⟶ PB),
      IsPushout u a lA rA ∧ IsPushout v b lB rB ∧
      Mono u ∧ Mono a ∧ Mono v ∧ Mono b ∧
      u ≫ f' = f ≫ v ∧ a ≫ f'' = f ≫ b ∧
      lA ≫ φ = f' ≫ lB ∧ rA ≫ φ = f'' ≫ rB ∧
      IsRightAnodyne f ∧ IsRightAnodyne f' ∧ IsRightAnodyne f'' ∧
      contravariantHEquivalences PB
        (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 PB)) ∧
      ¬ IsPullback u f f' v ∧ ¬ Mono φ ∧ ¬ IsRightAnodyne φ := by
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  have hd0_ra : IsRightAnodyne d0 :=
    (isCofinal_iff_isRightAnodyne_of_mono d0).1 isCofinal_terminalEndpoint
  have hid_ra : IsRightAnodyne (𝟙 (Δ[1] : SSet.{u})) :=
    (isCofinal_iff_isRightAnodyne_of_mono (𝟙 _)).1 (isCofinal_of_isIso _)
  let PA : SSet.{u} := pushout d0 d0
  let φ : PA ⟶ (Δ[1] : SSet.{u}) := pushout.desc (𝟙 Δ[1]) (𝟙 Δ[1]) rfl
  have hPO_A : IsPushout d0 d0 (pushout.inl d0 d0) (pushout.inr d0 d0) :=
    IsPushout.of_hasPushout d0 d0
  have hPO_B : IsPushout (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) (𝟙 Δ[1]) (𝟙 Δ[1]) :=
    IsPushout.of_horiz_isIso ⟨rfl⟩
  have hNotMono : ¬ Mono φ := by
    intro hMono
    let mL : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
    let mR : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
    have hcomm : d0 ≫ mL = d0 ≫ mR := by
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    let sep : PA ⟶ (Δ[2] : SSet.{u}) := pushout.desc mL mR hcomm
    let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
    have heq_φ : (v0 ≫ pushout.inl d0 d0) ≫ φ = (v0 ≫ pushout.inr d0 d0) ≫ φ := by
      simp only [Category.assoc, φ, pushout.inl_desc, pushout.inr_desc]
    have heq_PA : v0 ≫ pushout.inl d0 d0 = v0 ≫ pushout.inr d0 d0 :=
      (cancel_mono φ).1 heq_φ
    have heq_sep : (v0 ≫ pushout.inl d0 d0) ≫ sep = (v0 ≫ pushout.inr d0 d0) ≫ sep :=
      congrArg (· ≫ sep) heq_PA
    simp only [Category.assoc, sep, pushout.inl_desc, pushout.inr_desc] at heq_sep
    have hval := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦
      (SSet.yonedaEquiv g).down.toOrderHom 0) heq_sep
    change (0 : Fin 3) = (1 : Fin 3) at hval
    exact absurd hval (by decide)
  have hNotPb : ¬ IsPullback d0 d0 (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) := by
    intro hpb
    exact hNotMono
      (mono_of_isPushout_of_isPullback (f'' := 𝟙 Δ[1]) hPO_A hPO_B φ hpb
        (by simp) (by simp [φ]) (by simp [φ]))
  have hContra :
      contravariantHEquivalences (Δ[1] : SSet.{u})
        (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 Δ[1])) :=
    contravariantHEquivalences_of_isPushout_of_isRightAnodyne
      hPO_A hPO_B φ (by simp) (by simp) (by simp [φ]) (by simp [φ]) hd0_ra hid_ra hid_ra
  exact ⟨Δ[0], Δ[1], Δ[1], PA, Δ[1], Δ[1], Δ[1], Δ[1],
    d0, d0, pushout.inl d0 d0, pushout.inr d0 d0,
    𝟙 Δ[1], 𝟙 Δ[1], 𝟙 Δ[1], 𝟙 Δ[1],
    d0, 𝟙 Δ[1], 𝟙 Δ[1], φ,
    hPO_A, hPO_B,
    inferInstance, inferInstance, inferInstance, inferInstance,
    by simp, by simp,
    by simp [φ], by simp [φ],
    hd0_ra, hid_ra, hid_ra, hContra, hNotPb, hNotMono,
    fun hRA ↦ hNotMono (mono_of_isRightAnodyne hRA)⟩

end

end HigherToposTheory
