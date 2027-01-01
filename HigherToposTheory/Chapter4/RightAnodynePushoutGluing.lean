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

private theorem mono_of_isPushout_of_isPullback_type
    {A A' A'' PA B B' B'' PB : Type u}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA)
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB)
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    [Mono u] [Mono v] [Mono f'] [Mono f'']
    (hpb : IsPullback u f f' v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB) :
    Mono φ := by
  -- Paste the left square with the target pushout, then cancel the mono f''.
  have h := hpb.paste_vert (Types.isPullback_of_isPushout hB
    ((mono_iff_injective v).1 inferInstance))
  have outer : IsPullback a u (f'' ≫ rB) (f' ≫ lB) := by
    rw [Types.isPullback_iff]
    refine ⟨by rw [← Category.assoc, ha, ← h.w], ?_, ?_⟩
    · exact fun _ _ hc ↦ (mono_iff_injective u).1 inferInstance hc.2
    · intro x y e
      obtain ⟨z, hzy, hzx⟩ := Types.exists_of_isPullback h y (f'' x) e.symm
      exact ⟨z, (mono_iff_injective f'').1 inferInstance
        ((ConcreteCategory.congr_hom ha z).trans hzx), hzy⟩
  have : Mono rB := Types.pushoutCocone_inr_mono_of_isColimit hB.isColimit
  refine Types.mono_of_isPushout_of_isPullback hA.flip outer hr hl ?_
  intro x y hx _ eq
  -- Outside the attaching locus, lB cannot identify f' x with a distinct point.
  have hnot : f' x ∉ Set.range v := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback hpb x z hz.symm
    exact hx ⟨w, hw⟩
  let d := hB.desc (Types.Pushout.inl v b) (Types.Pushout.inr v b) (Types.Pushout.condition v b)
  have he := congrArg (fun z ↦ d z) eq
  change (lB ≫ d) (f' x) = (lB ≫ d) (f' y) at he
  rw [show lB ≫ d = Types.Pushout.inl v b from hB.inl_desc _ _ _] at he
  have rel := (Types.Pushout.quot_mk_eq_iff v b (Sum.inl (f' x)) (Sum.inl (f' y))).1 he
  rw [Types.Pushout.inl_rel'_inl_iff] at rel
  rcases rel with heq | ⟨z, _, _, hz, _⟩
  · exact (mono_iff_injective f').1 inferInstance heq
  · exact (hnot ⟨z, hz.symm⟩).elim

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
