/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter5.AccessibleSectionCategories
public import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
public import HigherToposTheory.Chapter5.HomotopyPullbackColimits
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Presentability under Joyal homotopy pullbacks (HTT Proposition 5.5.3.12)

Unconditional formalization of
[HTT Proposition 5.5.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed pp. 469–470, PDF pp. 487–488):

Given a diagram of ∞-categories

```
X' ──q'──▶ X
│          │
p'         p
▼          ▼
Y' ──q───▶ Y
```

which is homotopy Cartesian with respect to the Joyal model structure, suppose that `X`, `Y`, and
`Y'` are presentable and that `p` and `q` preserve small colimits. Then:
1. `X'` is presentable;
2. for any presentable ∞-category `C` and any functor `f : C ⟶ X'`, `f` preserves small colimits
   if and only if `f ≫ p'` and `f ≫ q'` preserve small colimits;
3. in particular (taking `f = 𝟙 X'`), `p'` and `q'` preserve small colimits.

## Source erratum Hub #3053

In the printed statements of HTT Propositions 5.4.6.6 and 5.5.3.12 (April 9, 2017, printed pp. 447
and 469), the tested functor is misprinted as `f : C → X` and its specialization as `f = id_X`.
Since the projections `p' : X' → Y'` and `q' : X' → X` have domain `X'`, the composites
`p' ∘ f` and `q' ∘ f` require `f : C → X'`, and the specialization is `f = id_{X'}`. Every
statement in this module honors this Hub #3053 correction.

## Main results

* **HTT Proposition 5.4.6.6 bridged to the Book accessibility interfaces:**
  Using the unconditional proof `IsJoyalHomotopyCartesian.accessibility` in
  `Chapter5/AccessibleJoyalHomotopyPullbacks` together with the Ind-presentation comparison
  `isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory` and one-step universe lift
  invariance, we discharge:
  - `accessibleJoyalPullbackStatement_inAmbient` (`AccessibleJoyalPullbackStatement.{u, max (u + 1) w}`),
  - `accessibleJoyalPullbackStatement` (`AccessibleJoyalPullbackStatement.{u, max u v}`), and
  - `literalAccessibleJoyalPullbackStatement` (`LiteralAccessibleJoyalPullbackStatement.{u}`).
* **Colimit creation, joint detection, and projection test (arbitrary ambient universe `v`):**
  - `IsJoyalHomotopyCartesian.isColimitDiagram_iff_of_preservesSmallColimits`
  - `IsJoyalHomotopyCartesian.admitsSmallColimits`
  - `IsJoyalHomotopyCartesian.preservesSmallColimits_iff`
  - `IsJoyalHomotopyCartesian.preservesSmallColimits_projections`
* **Unconditional HTT Proposition 5.5.3.12 (honoring Hub #3053):**
  - `presentableJoyalPullbackStatement` and `IsJoyalHomotopyCartesian.presentable`
    (for `IsPresentableQuasicategory.{u, max u v}` in any ambient universe `max u v`),
  - `IsJoyalHomotopyCartesian.indPresentable`
    (for `IsIndPresentableQuasicategory.{u, w}` in `SSet.{max (u + 1) w}`),
  - `literalPresentableJoyalPullbackStatement`
    (for literal HTT Definitions 5.4.2.1 and 5.5.0.1 in `SSet.{u + 1}`),
  - `IsJoyalHomotopyPullback.presentable` (Joyal model-category form), and
  - strict pullback specializations along a categorical fibration
    (`*_of_isPullback_categoricalFibration`).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories
  (fullyFaithfulSSetULift quasicategory_ulift_iff uliftHornIso uliftHornIso_ι uliftStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Small-colimit-preserving functors are accessible -/

/-- A quasicategory admitting all `u`-small colimits admits all `u`-small `κ`-filtered colimits
for every `u`-small regular cardinal `κ`. -/
theorem hasSmallKappaFilteredColimits_of_admitsSmallColimits {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{u, v} C) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{v, u, u} C κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit _ d := hC d

/-- A functor between quasicategories that preserves all `u`-small colimits is accessible (in fact
`ℵ₀`-continuous), provided its domain admits all `u`-small colimits. -/
theorem isAccessibleFunctor_of_preservesSmallColimits {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsSmallColimits.{u, v} C) {f : C ⟶ D} (hf : PreservesSmallColimits.{u, v} f) :
    IsAccessibleFunctor.{u} f :=
  ⟨Cardinal.aleph0.{u},
    isSmallKappaContinuous_of_preservesSmallColimits hC hf Cardinal.isRegular_aleph0⟩

/-- In ambient universe `max (u + 1) w`, any functor preserving all `u`-small colimits is
accessible in the sense of `IsAccessibleFunctorInAmbient`. -/
theorem isAccessibleFunctorInAmbient_of_preservesSmallColimits
    {C D : SSet.{max (u + 1) w}} {f : C ⟶ D}
    (hf : PreservesSmallColimits.{u, max (u + 1) w} f) :
    IsAccessibleFunctorInAmbient.{u, w} f :=
  ⟨Cardinal.aleph0.{u}, Cardinal.isRegular_aleph0, fun _ c hc ↦ hf c hc⟩

/-- Literal HTT Definition 5.4.2.5 form: a functor out of an accessible quasicategory admitting
all `u`-small colimits that preserves all `u`-small colimits is accessible in the sense of
`AccessibleFunctorsDefinition.IsAccessibleFunctor`. -/
theorem AccessibleFunctorsDefinition.isAccessibleFunctor_of_preservesSmallColimits
    {C D : SSet.{u + 1}} [D.Quasicategory]
    (hCacc : AccessibleFunctorsDefinition.IsAccessible.{u} C)
    (hCcol : AdmitsSmallColimits.{u, u + 1} C)
    {f : C ⟶ D} (hf : PreservesSmallColimits.{u, u + 1} f) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f := by
  let : C.Quasicategory := hCacc.quasicategory
  exact ⟨hCacc, HigherToposTheory.isAccessibleFunctor_of_preservesSmallColimits hCcol hf⟩

/-! ### Section 2: Unconditional HTT Proposition 5.4.6.6 for all Book accessibility interfaces -/

/-- Any `IsAccessibleFunctor` in `SSet.{max (u + 1) w}` satisfies `IsAccessibleFunctorInAmbient`. -/
theorem IsAccessibleFunctor.isAccessibleFunctorInAmbient
    {C D : SSet.{max (u + 1) w}} {f : C ⟶ D}
    (hf : IsAccessibleFunctor.{u, max (u + 1) w} f) :
    IsAccessibleFunctorInAmbient.{u, w} f := by
  obtain ⟨κ, hκ⟩ := hf
  exact ⟨κ, hκ.domain.isRegular, hκ.preserves_colimit⟩

/-- For a functor out of an accessible quasicategory into a quasicategory in `SSet.{max (u + 1) w}`,
`IsAccessibleFunctor` agrees with `IsAccessibleFunctorInAmbient`. -/
theorem isAccessibleFunctor_iff_isAccessibleFunctorInAmbient
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, max (u + 1) w} C) (f : C ⟶ D) :
    IsAccessibleFunctor.{u, max (u + 1) w} f ↔ IsAccessibleFunctorInAmbient.{u, w} f := by
  refine ⟨IsAccessibleFunctor.isAccessibleFunctorInAmbient, fun ⟨κ₁, hκ₁, hf⟩ ↦ ?_⟩
  obtain ⟨_, κ₀, hκ₀⟩ := hC
  let τ : Cardinal.{u} := max κ₀ κ₁
  have hτ : τ.IsRegular := by
    dsimp only [τ]
    rcases le_total κ₀ κ₁ with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]; exact hκ₀.1.isRegular
  refine ⟨τ, ⟨⟨inferInstance, hτ, fun {K} _ hK d ↦
    hκ₀.1.exists_colimit (hK.of_le hκ₀.1.isRegular (le_max_left _ _)) d⟩,
    inferInstance, fun {K} _ hK c hc ↦ hf (hK.of_le hκ₁ (le_max_right _ _)) c hc⟩⟩

private theorem accessible_iff_literal {C : SSet.{u + 1}} [C.Quasicategory] :
    IsAccessibleQuasicategory.{u, u + 1} C ↔ AccessibleFunctorsDefinition.IsAccessible.{u} C :=
  isIndAccessible_iff.symm.trans AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.symm

/-- At ambient universe `v = u + 1`, the compact-generation form of HTT Proposition 5.4.6.6
(`AccessibleJoyalPullbackStatement.{u, u + 1}`) is logically equivalent to the literal
`Ind_κ`-presentation form (`LiteralAccessibleJoyalPullbackStatement.{u}`). -/
theorem accessibleJoyalPullbackStatement_iff_literal :
    AccessibleJoyalPullbackStatement.{u, u + 1} ↔ LiteralAccessibleJoyalPullbackStatement.{u} := by
  constructor
  · intro h P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
    obtain ⟨hP, hdet⟩ := h sq (accessible_iff_literal.2 hX) (accessible_iff_literal.2 hB)
      (accessible_iff_literal.2 hY) hp.2 hq.2
    refine ⟨accessible_iff_literal.1 hP, fun {C} hC f ↦ ?_⟩
    let : C.Quasicategory := hC.quasicategory
    have hf := hdet C (accessible_iff_literal.2 hC) f
    exact ⟨fun hfa ↦ ⟨⟨hC, (hf.1 hfa.2).1⟩, ⟨hC, (hf.1 hfa.2).2⟩⟩,
      fun ⟨ha, hb⟩ ↦ ⟨hC, hf.2 ⟨ha.2, hb.2⟩⟩⟩
  · intro h P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
    have hX' := accessible_iff_literal.1 hX
    have hB' := accessible_iff_literal.1 hB
    have hY' := accessible_iff_literal.1 hY
    obtain ⟨hP, hdet⟩ := h sq hX' hB' hY' ⟨hX', hp⟩ ⟨hB', hq⟩
    refine ⟨accessible_iff_literal.2 hP, fun C hC f ↦ ?_⟩
    let : C.Quasicategory := hC.2.choose_spec.1.quasicategory
    have hC' := accessible_iff_literal.1 hC
    have hf := hdet hC' f
    exact ⟨fun hfa ↦ ⟨(hf.1 ⟨hC', hfa⟩).1.2, (hf.1 ⟨hC', hfa⟩).2.2⟩,
      fun ⟨ha, hb⟩ ↦ (hf.2 ⟨⟨hC', ha⟩, ⟨hC', hb⟩⟩).2⟩

/-- **HTT Proposition 5.4.6.6** (`AccessibleJoyalPullbackStatement`) in every ambient universe
`max (u + 1) w`, discharged unconditionally from `IsJoyalHomotopyCartesian.accessibility`. -/
theorem accessibleJoyalPullbackStatement_inAmbient :
    AccessibleJoyalPullbackStatement.{u, max (u + 1) w} := by
  intro P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
  obtain ⟨hP, hdet, -, -⟩ := sq.accessibility
    ((isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory X).1 hX)
    ((isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory B).1 hB)
    ((isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory Y).1 hY)
    hp.isAccessibleFunctorInAmbient hq.isAccessibleFunctorInAmbient
  have hP' : IsAccessibleQuasicategory.{u, max (u + 1) w} P :=
    (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory P).2 hP
  refine ⟨hP', fun C hC f ↦ ?_⟩
  let : C.Quasicategory := hC.2.choose_spec.1.quasicategory
  rw [isAccessibleFunctor_iff_isAccessibleFunctorInAmbient hC f,
    isAccessibleFunctor_iff_isAccessibleFunctorInAmbient hC (f ≫ a),
    isAccessibleFunctor_iff_isAccessibleFunctorInAmbient hC (f ≫ b)]
  exact hdet ((isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory C).1 hC) f

/-- **HTT Proposition 5.4.6.6** in the literal `Ind_κ`-presentation form of HTT Definitions 5.4.2.1
and 5.4.2.5 (`LiteralAccessibleJoyalPullbackStatement.{u}`), discharged unconditionally. -/
theorem literalAccessibleJoyalPullbackStatement : LiteralAccessibleJoyalPullbackStatement.{u} :=
  accessibleJoyalPullbackStatement_iff_literal.1 accessibleJoyalPullbackStatement_inAmbient.{u, 0}

section UniverseLift

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

private theorem innerFibration_uliftFunctor_map_local {E S : SSet.{v}} (p : E ⟶ S)
    [InnerFibration p] : InnerFibration ((SSet.uliftFunctor.{v + 1, v}).map p) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  apply (innerFibration_iff (L.map p)).2
  intro A B i hi
  simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  constructor
  intro f g sq
  let eH := uliftHornIso.{v, v + 1} (n + 2) k
  let eS := uliftStdIso.{v, v + 1} ⦋n + 2⦌
  let f₀ : (Λ[n + 2, k] : SSet.{v}) ⟶ E := ff.preimage (eH.hom ≫ f)
  let g₀ : (Δ[n + 2] : SSet.{v}) ⟶ S := ff.preimage (eS.hom ≫ g)
  have hsq₀ : CommSq f₀ (horn.{v} (n + 2) k).ι p g₀ := ⟨by
    apply ff.map_injective
    change L.map (f₀ ≫ p) = L.map ((horn.{v} (n + 2) k).ι ≫ g₀)
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, sq.w,
      ← Category.assoc, uliftHornIso_ι (n + 2) k, Category.assoc]⟩
  have hLift₀ : HasLiftingProperty (horn.{v} (n + 2) k).ι p :=
    ((innerFibration_iff p).1 inferInstance) _ (SSet.horn_ι_mem_innerHornInclusions hk0 hkn)
  obtain ⟨l₀⟩ := (hLift₀.sq_hasLift hsq₀).exists_lift
  refine CommSq.HasLift.mk' ⟨eS.inv ≫ L.map l₀.l, ?_, ?_⟩
  · apply (cancel_epi eH.hom).1
    rw [← Category.assoc, uliftHornIso_ι (n + 2) k, Category.assoc, Iso.hom_inv_id_assoc,
      ← L.map_comp, l₀.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← L.map_comp, l₀.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]

private theorem uliftStdIso_natural {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.map f) ≫ (uliftStdIso.{v, v + 1} e).hom =
      (uliftStdIso.{v, v + 1} d).hom ≫ stdSimplex.map f := rfl

private theorem uliftStdIso_inv_natural {d e : SimplexCategory} (f : d ⟶ e) :
    stdSimplex.map f ≫ (uliftStdIso.{v, v + 1} e).inv =
      (uliftStdIso.{v, v + 1} d).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.map f) := rfl

/-- Categorical fibrations over a quasicategory are preserved by the one-step simplicial universe
lift. -/
theorem categoricalFibrations_uliftFunctor_map {X Y : SSet.{v}} [Y.Quasicategory] {p : X ⟶ Y}
    (hp : SSet.categoricalFibrations p) :
    SSet.categoricalFibrations ((SSet.uliftFunctor.{v + 1, v}).map p) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  let : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  obtain ⟨hInner, hLift⟩ :=
    (SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 hp
  let : InnerFibration p := hInner
  refine (SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges (L.map p)).2
    ⟨innerFibration_uliftFunctor_map_local p, fun a e ha ⟨I⟩ ↦ ?_⟩
  let a₀ : (Δ[0] : SSet.{v}) ⟶ X := ff.preimage ((uliftStdIso.{v, v + 1} ⦋0⦌).hom ≫ a)
  let e₀ : (Δ[1] : SSet.{v}) ⟶ Y := ff.preimage ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e)
  have ha₀ : a₀ ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e₀ := by
    apply ff.map_injective
    change L.map (a₀ ≫ p) = L.map (stdSimplex.δ (1 : Fin 2) ≫ e₀)
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, ha,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ e) (uliftStdIso_natural.{v} (SimplexCategory.δ (1 : Fin 2))).symm
  have heDown : SSet.yonedaEquiv e₀ = (SSet.yonedaEquiv e).down := by
    have hApp := congrArg (fun m : (L.obj (Δ[1] : SSet.{v})) ⟶ L.obj Y ↦
      (m.app (op ⦋1⦌) (ULift.up (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).down)
      (ff.map_preimage ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e))
    exact hApp
  have he₀Inv : Nonempty (Edge.mk' (SSet.yonedaEquiv e₀)).InvStruct := by
    rw [heDown]
    exact ⟨⟨Edge.mk I.inv.edge.down (congrArg ULift.down I.inv.src_eq)
        (congrArg ULift.down I.inv.tgt_eq),
      Edge.CompStruct.mk I.homInvId.simplex.down (congrArg ULift.down I.homInvId.d₂)
        (congrArg ULift.down I.homInvId.d₀) (congrArg ULift.down I.homInvId.d₁),
      Edge.CompStruct.mk I.invHomId.simplex.down (congrArg ULift.down I.invHomId.d₂)
        (congrArg ULift.down I.invHomId.d₀) (congrArg ULift.down I.invHomId.d₁)⟩⟩
  obtain ⟨l₀, hl₀0, hl₀p, ⟨Il₀⟩⟩ := hLift a₀ e₀ ha₀ he₀Inv
  let l : (Δ[1] : SSet.{v + 1}) ⟶ L.obj X := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map l₀
  have hlUp : SSet.yonedaEquiv l = ULift.up (SSet.yonedaEquiv l₀) := rfl
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    change (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
      L.map l₀ = a
    rw [uliftStdIso_inv_natural.{v} (SimplexCategory.δ (1 : Fin 2)), Category.assoc, ← L.map_comp]
    change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (1 : Fin 2) ≫ l₀) = a
    rw [hl₀0, ff.map_preimage, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, ← L.map_comp, hl₀p, ff.map_preimage, Iso.inv_hom_id_assoc]
  · rw [hlUp]
    exact ⟨⟨Edge.mk (ULift.up Il₀.inv.edge) (congrArg ULift.up Il₀.inv.src_eq)
        (congrArg ULift.up Il₀.inv.tgt_eq),
      Edge.CompStruct.mk (ULift.up Il₀.homInvId.simplex) (congrArg ULift.up Il₀.homInvId.d₂)
        (congrArg ULift.up Il₀.homInvId.d₀) (congrArg ULift.up Il₀.homInvId.d₁),
      Edge.CompStruct.mk (ULift.up Il₀.invHomId.simplex) (congrArg ULift.up Il₀.invHomId.d₂)
        (congrArg ULift.up Il₀.invHomId.d₀) (congrArg ULift.up Il₀.invHomId.d₁)⟩⟩

/-- Joyal homotopy Cartesian squares of quasicategories are preserved by the one-step simplicial
universe lift. -/
theorem IsJoyalHomotopyCartesian.uliftFunctor_map
    {P X B Y : SSet.{v}} [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian
      ((SSet.uliftFunctor.{v + 1, v}).map a) ((SSet.uliftFunctor.{v + 1, v}).map b)
      ((SSet.uliftFunctor.{v + 1, v}).map p) ((SSet.uliftFunctor.{v + 1, v}).map q) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  obtain ⟨X', B', hB'q, p', q', i, j, hi, hj, hp', hiEq, hjEq, hGap⟩ := sq.exists_replacement
  have hw : L.map a ≫ L.map p = L.map b ≫ L.map q := by
    rw [← L.map_comp, ← L.map_comp, sq.w]
  refine ⟨⟨hw⟩, L.obj X', L.obj B', (quasicategory_ulift_iff B').2 hB'q, L.map p', L.map q',
    L.map i, L.map j, by rw [← L.map_comp, hi], by rw [← L.map_comp, hj],
    categoricalFibrations_uliftFunctor_map hp',
    categoricalEquivalences_uliftFunctor_map hiEq,
    categoricalEquivalences_uliftFunctor_map hjEq, ?_⟩
  let e : L.obj (pullback p' q') ≅ pullback (L.map p') (L.map q') := PreservesPullback.iso L p' q'
  have hGapEq : joyalPullbackGap ⟨hw⟩ (L.map i) (L.map j)
      (by rw [← L.map_comp, hi]) (by rw [← L.map_comp, hj]) =
      L.map (joyalPullbackGap ⟨sq.w⟩ i j hi hj) ≫ e.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, PreservesPullback.iso_hom_fst,
        ← L.map_comp, ← L.map_comp, joyalPullbackGap_fst]
    · rw [joyalPullbackGap_snd, Category.assoc, PreservesPullback.iso_hom_snd,
        ← L.map_comp, ← L.map_comp, joyalPullbackGap_snd]
  rw [hGapEq]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hGap) (SSet.categoricalEquivalences.of_isIso e.hom)

private def shrinkToAmbientIsoLocal (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{max u v + 1, max u v}).obj
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ (equivShrink.{u} (K.obj d)).symm x.down.down
      invFun := fun x ↦ ULift.up (ULift.up (equivShrink.{u} (K.obj d) x))
      left_inv := fun x ↦ by
        rcases x with ⟨⟨y⟩⟩
        exact congrArg (fun z ↦ ULift.up (ULift.up z)) (Equiv.apply_symm_apply _ y)
      right_inv := fun x ↦ Equiv.symm_apply_apply _ x })
    (fun {d e} f ↦ by
      ext x
      change (equivShrink (K.obj e)).symm ((FunctorToTypes.shrink K).map f x.down.down) =
        K.map f ((equivShrink (K.obj d)).symm x.down.down)
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

private theorem small_shrinkAmbientLocal (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u}
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) :=
  fun _ ↦ Small.mk' (Equiv.ulift : ULift _ ≃ _)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_precomp_iso_local {K L C : SSet.{v}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialJoin L (Δ[0] : SSet.{v}) ⟶ C) (h : IsColimitDiagram g) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) := by
  let p := simplicialJoinInl L Δ[0] ≫ g
  let t := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let c := SSet.yonedaEquiv t
  let f := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
  have hc0 : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hVal : (simplicialUndercategoryVertexEquiv p c).val = g := by
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [c, t]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rwa [hVal]
  have hc := ((isCofinal_of_isIso e.hom).isInitial_simplicialUndercategoryRestrict_iff p c).1 hc0
  change IsInfinityColimit (e.hom ≫ p) (f.app (op ⦋0⦌) c) at hc
  have h' := (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  have hEq : (simplicialUndercategoryVertexEquiv (e.hom ≫ p) (f.app (op ⦋0⦌) c)).val =
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have h1 := simplicialUndercategoryHomEquiv_change (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp) t
    have ht : (simplicialUndercategoryHomEquiv p Δ[0] t).val = g := by
      dsimp only [t]; rw [Equiv.apply_symm_apply]
    have hcEq : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) c) = t ≫ f := by
      dsimp only [c]
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rw [hcEq, h1, ht, Category.comp_id]
  rwa [hEq] at h'

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_precomp_iso_iff_local {K L C : SSet.{v}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialRightCone L ⟶ C) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) ↔
      IsColimitDiagram g := by
  refine ⟨fun h ↦ ?_, isColimitDiagram_precomp_iso_local e g⟩
  have h' := isColimitDiagram_precomp_iso_local e.symm _ h
  have hComp : simplicialJoinBifunctor.map (e.symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) = g := by
    rw [← Category.assoc, ← Functor.map_comp]
    have hid : (e.symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) = 𝟙 _ := by
      rw [prod_comp, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]; rfl
    rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
  rwa [hComp] at h'

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallKappaFilteredColimits_ulift_iff_local (C : SSet.{max u v})
    [C.Quasicategory] (κ : Cardinal.{u}) :
    HasSmallKappaFilteredColimits.{max u v + 1, u, u}
        ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) κ ↔
      HasSmallKappaFilteredColimits.{max u v, u, u} C κ := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := fullyFaithfulSSetULift.{max u v, max u v + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro hL
    refine ⟨inferInstance, hL.isRegular, fun {K} hKs hK d ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    have hKL : IsKappaFiltered (L.obj K) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK))
    obtain ⟨c', hc'Base, hc'Col⟩ := hL.exists_colimit hKL (L.map d)
    refine ⟨IndAmbient.descendCone.{max u v, max u v + 1} c', ?_, ?_⟩
    · apply ff.map_injective
      change L.map (simplicialRightConeDiagram.app K ≫ IndAmbient.descendCone c') = L.map d
      rw [← IndAmbient.liftCone_diagram, IndAmbient.liftCone_descendCone]
      exact hc'Base
    · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact hc'Col
  · intro hC
    refine ⟨inferInstance, hC.isRegular, fun {K} hKs hK d ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbientLocal.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIsoLocal.{u, v} K
    have hK₀ : IsKappaFiltered K₀ κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
          ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK)))
    let d₀ : K₀ ⟶ C := ff.preimage (e.hom ≫ d)
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hC.exists_colimit hK₀ d₀
    refine ⟨simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀, ?_, ?_⟩
    · change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change e.inv ≫ simplicialRightConeDiagram.app (L.obj K₀) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [IndAmbient.liftCone_diagram, hc₀Base, ff.map_preimage, Iso.inv_hom_id_assoc]
    · exact (isColimitDiagram_precomp_iso_iff_local e.symm _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} c₀).2 hc₀Col)

set_option backward.isDefEq.respectTransparency false in
/-- `κ`-continuity is invariant under the one-step simplicial universe lift. -/
theorem isSmallKappaContinuous_uliftFunctor_map_iff {C D : SSet.{max u v}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (κ : Cardinal.{u}) :
    IsSmallKappaContinuous.{max u v + 1, u, u}
        ((SSet.uliftFunctor.{max u v + 1, max u v}).map f) κ ↔
      IsSmallKappaContinuous.{max u v, u, u} f κ := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  constructor
  · intro hfL
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v} C κ).1 hfL.domain,
      inferInstance, fun {K} hKs hK c hc ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    have hKL : IsKappaFiltered (L.obj K) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK))
    have hCol : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} c ≫ L.map f) :=
      hfL.preserves_colimit hKL _
        ((IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} c).2 hc)
    have hEq : IndAmbient.liftCone.{max u v, max u v + 1} (c ≫ f) =
        IndAmbient.liftCone.{max u v, max u v + 1} c ≫ L.map f := by
      simp [IndAmbient.liftCone, L, Category.assoc]
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} (c ≫ f)).1
      (hEq ▸ hCol)
  · intro hf
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v} C κ).2 hf.domain,
      inferInstance, fun {K} hKs hK c hc ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbientLocal.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIsoLocal.{u, v} K
    have hK₀ : IsKappaFiltered K₀ κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
          ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK)))
    let c' : simplicialRightCone (L.obj K₀) ⟶ L.obj C :=
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c
    let c₀ : simplicialRightCone K₀ ⟶ C := IndAmbient.descendCone.{max u v, max u v + 1} c'
    have hc₀ : IsColimitDiagram c₀ := by
      rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact (isColimitDiagram_precomp_iso_iff_local e c).2 hc
    have hCol₀ : IsColimitDiagram (c₀ ≫ f) := hf.preserves_colimit hK₀ c₀ hc₀
    have hCol' : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} (c₀ ≫ f)) :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} (c₀ ≫ f)).2 hCol₀
    have hEq : IndAmbient.liftCone.{max u v, max u v + 1} (c₀ ≫ f) =
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ (c ≫ L.map f) := by
      calc IndAmbient.liftCone.{max u v, max u v + 1} (c₀ ≫ f)
          = IndAmbient.liftCone.{max u v, max u v + 1} c₀ ≫ L.map f := by
              simp [IndAmbient.liftCone, L, Category.assoc]
        _ = c' ≫ L.map f := by rw [IndAmbient.liftCone_descendCone]
        _ = simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ (c ≫ L.map f) := Category.assoc _ _ _
    exact (isColimitDiagram_precomp_iso_iff_local e (c ≫ L.map f)).1 (hEq ▸ hCol')

/-- Functor accessibility is invariant under the one-step simplicial universe lift. -/
theorem isAccessibleFunctor_uliftFunctor_map_iff {C D : SSet.{max u v}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    IsAccessibleFunctor.{u, max u v + 1}
        ((SSet.uliftFunctor.{max u v + 1, max u v}).map f) ↔
      IsAccessibleFunctor.{u, max u v} f :=
  exists_congr fun κ ↦ isSmallKappaContinuous_uliftFunctor_map_iff.{u, v} f κ

/-- **HTT Proposition 5.4.6.6** (`AccessibleJoyalPullbackStatement.{u, max u v}`) in every
ambient universe `max u v` (including both `v = u` and `v = u + 1`), discharged unconditionally
from `IsJoyalHomotopyCartesian.accessibility` via one-step universe lift invariance. -/
theorem accessibleJoyalPullbackStatement : AccessibleJoyalPullbackStatement.{u, max u v} := by
  intro P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  let : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  obtain ⟨hPL, hdetL⟩ := accessibleJoyalPullbackStatement_inAmbient.{u, v + 1}
    sq.uliftFunctor_map
    ((IsAccessibleQuasicategory.ulift_iff.{u, v} X).2 hX)
    ((IsAccessibleQuasicategory.ulift_iff.{u, v} B).2 hB)
    ((IsAccessibleQuasicategory.ulift_iff.{u, v} Y).2 hY)
    ((isAccessibleFunctor_uliftFunctor_map_iff.{u, v} p).2 hp)
    ((isAccessibleFunctor_uliftFunctor_map_iff.{u, v} q).2 hq)
  refine ⟨(IsAccessibleQuasicategory.ulift_iff.{u, v} P).1 hPL, fun C hC f ↦ ?_⟩
  let : C.Quasicategory := hC.2.choose_spec.1.quasicategory
  rw [← isAccessibleFunctor_uliftFunctor_map_iff.{u, v} f,
    ← isAccessibleFunctor_uliftFunctor_map_iff.{u, v} (f ≫ a),
    ← isAccessibleFunctor_uliftFunctor_map_iff.{u, v} (f ≫ b),
    L.map_comp, L.map_comp]
  exact hdetL (L.obj C) ((IsAccessibleQuasicategory.ulift_iff.{u, v} C).2 hC) (L.map f)

end UniverseLift

/-! ### Section 3: Unconditional colimit creation, detection, and Hub #3053 projection test -/

/-- **Unconditional colimit detection in Joyal homotopy pullbacks (from HTT Lemma 5.4.5.5).**
In a Joyal homotopy Cartesian square of quasicategories where `X` and `Y'` admit `u`-small
colimits and `p`, `q` preserve `u`-small colimits, a cocone over a `u`-small diagram in `X'` is a
colimit diagram if and only if its images under `q'` and `p'` are colimit diagrams. -/
theorem IsJoyalHomotopyCartesian.isColimitDiagram_iff_of_preservesSmallColimits
    {X' X Y' Y : SSet.{v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q)
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ X') :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ q') ∧ IsColimitDiagram (c ≫ p') :=
  (sq.colimits K (fun d ↦ hX d) (fun d ↦ hY' d) (fun c' hc' ↦ hp c' hc')
    (fun c' hc' ↦ hq c' hc')).1 c

/-- **Unconditional colimit existence in Joyal homotopy pullbacks (colimit part of HTT Proposition
5.5.3.12).** If `X` and `Y'` admit `u`-small colimits and `p`, `q` preserve `u`-small colimits,
then the Joyal homotopy pullback `X'` admits `u`-small colimits. -/
theorem IsJoyalHomotopyCartesian.admitsSmallColimits
    {X' X Y' Y : SSet.{v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q) :
    AdmitsSmallColimits.{u, v} X' :=
  fun {K} _ d ↦ (sq.colimits K (fun d' ↦ hX d') (fun d' ↦ hY' d') (fun c hc ↦ hp c hc)
    (fun c hc ↦ hq c hc)).2 d

/-- **Unconditional colimit-preservation criterion in Joyal homotopy pullbacks (second assertion
of HTT Proposition 5.5.3.12, corrected per Hub #3053).** For any simplicial set `C` and any
functor `f : C ⟶ X'` (erratum Hub #3053: codomain `X'`, not `X`), `f` preserves `u`-small
colimits if and only if `f ≫ p'` and `f ≫ q'` preserve `u`-small colimits. -/
theorem IsJoyalHomotopyCartesian.preservesSmallColimits_iff
    {X' X Y' Y : SSet.{v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q)
    {C : SSet.{v}} (f : C ⟶ X') :
    PreservesSmallColimits.{u, v} f ↔
      PreservesSmallColimits.{u, v} (f ≫ p') ∧ PreservesSmallColimits.{u, v} (f ≫ q') := by
  constructor
  · intro hf
    refine ⟨fun {K} _ c hc ↦ ?_, fun {K} _ c hc ↦ ?_⟩
    · have h := (sq.isColimitDiagram_iff_of_preservesSmallColimits hX hY' hp hq (c ≫ f)).1
        (hf c hc)
      exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f p')).mp h.2
    · have h := (sq.isColimitDiagram_iff_of_preservesSmallColimits hX hY' hp hq (c ≫ f)).1
        (hf c hc)
      exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f q')).mp h.1
  · rintro ⟨hfp', hfq'⟩
    intro K _ c hc
    refine (sq.isColimitDiagram_iff_of_preservesSmallColimits hX hY' hp hq (c ≫ f)).2 ⟨?_, ?_⟩
    · exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f q')).mpr (hfq' c hc)
    · exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f p')).mpr (hfp' c hc)

/-- **Unconditional preservation of small colimits by the pullback projections (final assertion of
HTT Proposition 5.5.3.12, corrected per Hub #3053).** Specializing
`IsJoyalHomotopyCartesian.preservesSmallColimits_iff` to `f = 𝟙 X'` (erratum Hub #3053: `𝟙 X'`,
not `𝟙 X`), both `p' : X' ⟶ Y'` and `q' : X' ⟶ X` preserve `u`-small colimits. -/
theorem IsJoyalHomotopyCartesian.preservesSmallColimits_projections
    {X' X Y' Y : SSet.{v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q) :
    PreservesSmallColimits.{u, v} p' ∧ PreservesSmallColimits.{u, v} q' := by
  have h := (sq.preservesSmallColimits_iff hX hY' hp hq (𝟙 X')).1 (preservesSmallColimits_id X')
  rwa [Category.id_comp, Category.id_comp] at h

/-! ### Section 4: Unconditional HTT Proposition 5.5.3.12 -/

/-- The statement of [HTT Proposition 5.5.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed pp. 469–470), honoring source erratum Hub #3053 (`f : C ⟶ X'` and
`f = 𝟙 X'`), in the vocabulary of `IsPresentableQuasicategory.{u, v}`. -/
def PresentableJoyalPullbackStatement : Prop :=
  ∀ {X' X Y' Y : SSet.{v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y},
    IsJoyalHomotopyCartesian q' p' p q →
    IsPresentableQuasicategory.{u, v} X →
    IsPresentableQuasicategory.{u, v} Y' →
    IsPresentableQuasicategory.{u, v} Y →
    PreservesSmallColimits.{u, v} p →
    PreservesSmallColimits.{u, v} q →
    IsPresentableQuasicategory.{u, v} X' ∧
      (∀ (C : SSet.{v}), IsPresentableQuasicategory.{u, v} C → ∀ f : C ⟶ X',
        PreservesSmallColimits.{u, v} f ↔
          PreservesSmallColimits.{u, v} (f ≫ p') ∧ PreservesSmallColimits.{u, v} (f ≫ q')) ∧
      PreservesSmallColimits.{u, v} p' ∧
      PreservesSmallColimits.{u, v} q'

/-- The statement of [HTT Proposition 5.5.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed pp. 469–470), honoring source erratum Hub #3053 (`f : C ⟶ X'` and
`f = 𝟙 X'`), with presentability read literally as in HTT Definitions 5.4.2.1 and 5.5.0.1
(`IsIndAccessible.{u} ∧ AdmitsSmallColimits.{u, u + 1}`). -/
def LiteralPresentableJoyalPullbackStatement : Prop :=
  ∀ {X' X Y' Y : SSet.{u + 1}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y},
    IsJoyalHomotopyCartesian q' p' p q →
    (IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) →
    (IsIndAccessible.{u} Y' ∧ AdmitsSmallColimits.{u, u + 1} Y') →
    (IsIndAccessible.{u} Y ∧ AdmitsSmallColimits.{u, u + 1} Y) →
    PreservesSmallColimits.{u, u + 1} p →
    PreservesSmallColimits.{u, u + 1} q →
    (IsIndAccessible.{u} X' ∧ AdmitsSmallColimits.{u, u + 1} X') ∧
      (∀ (C : SSet.{u + 1}) [C.Quasicategory],
        (IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C) → ∀ f : C ⟶ X',
        PreservesSmallColimits.{u, u + 1} f ↔
          PreservesSmallColimits.{u, u + 1} (f ≫ p') ∧ PreservesSmallColimits.{u, u + 1} (f ≫ q')) ∧
      PreservesSmallColimits.{u, u + 1} p' ∧
      PreservesSmallColimits.{u, u + 1} q'

/-- At ambient universe `v = u + 1`, the two formulations of HTT Proposition 5.5.3.12
(`PresentableJoyalPullbackStatement.{u, u + 1}` and `LiteralPresentableJoyalPullbackStatement.{u}`)
are equivalent via `isPresentableQuasicategory_iff_isIndAccessible`. -/
theorem presentableJoyalPullbackStatement_iff_literal :
    PresentableJoyalPullbackStatement.{u, u + 1} ↔ LiteralPresentableJoyalPullbackStatement.{u} := by
  constructor
  · intro h X' X Y' Y _ _ _ _ q' p' p q sq hX hY' hY hp hq
    obtain ⟨hX', hiff, hp', hq'⟩ := h sq
      (isPresentableQuasicategory_iff_isIndAccessible.2 hX)
      (isPresentableQuasicategory_iff_isIndAccessible.2 hY')
      (isPresentableQuasicategory_iff_isIndAccessible.2 hY) hp hq
    exact ⟨isPresentableQuasicategory_iff_isIndAccessible.1 hX',
      fun C _ hC f ↦ hiff C (isPresentableQuasicategory_iff_isIndAccessible.2 hC) f, hp', hq'⟩
  · intro h X' X Y' Y _ _ _ _ q' p' p q sq hX hY' hY hp hq
    obtain ⟨hX', hiff, hp', hq'⟩ := h sq
      (isPresentableQuasicategory_iff_isIndAccessible.1 hX)
      (isPresentableQuasicategory_iff_isIndAccessible.1 hY')
      (isPresentableQuasicategory_iff_isIndAccessible.1 hY) hp hq
    refine ⟨isPresentableQuasicategory_iff_isIndAccessible.2 hX', fun C hC f ↦ ?_, hp', hq'⟩
    let : C.Quasicategory := hC.1.2.choose_spec.1.quasicategory
    exact hiff C (isPresentableQuasicategory_iff_isIndAccessible.1 hC) f

/-- General implication from HTT Proposition 5.4.6.6 (`AccessibleJoyalPullbackStatement.{u, v}`) to
HTT Proposition 5.5.3.12 (`PresentableJoyalPullbackStatement.{u, v}`) in arbitrary ambient
universe `v`, honoring source erratum Hub #3053. -/
theorem presentableJoyalPullbackStatement_of_accessible
    (hAcc : AccessibleJoyalPullbackStatement.{u, v}) :
    PresentableJoyalPullbackStatement.{u, v} := by
  intro X' X Y' Y _ _ _ _ q' p' p q sq hX hY' hY hp hq
  have hpAcc : IsAccessibleFunctor.{u} p := isAccessibleFunctor_of_preservesSmallColimits hX.2 hp
  have hqAcc : IsAccessibleFunctor.{u} q := isAccessibleFunctor_of_preservesSmallColimits hY'.2 hq
  have hX'Acc : IsAccessibleQuasicategory.{u, v} X' :=
    (hAcc sq hX.1 hY'.1 hY.1 hpAcc hqAcc).1
  have hX'Col : AdmitsSmallColimits.{u, v} X' := sq.admitsSmallColimits hX.2 hY'.2 hp hq
  obtain ⟨hp', hq'⟩ := sq.preservesSmallColimits_projections hX.2 hY'.2 hp hq
  exact ⟨⟨hX'Acc, hX'Col⟩,
    fun _ _ f ↦ sq.preservesSmallColimits_iff hX.2 hY'.2 hp hq f, hp', hq'⟩

/-- General implication from `LiteralAccessibleJoyalPullbackStatement.{u}` to
`LiteralPresentableJoyalPullbackStatement.{u}`. -/
theorem literalPresentableJoyalPullbackStatement_of_literalAccessible
    (hAcc : LiteralAccessibleJoyalPullbackStatement.{u}) :
    LiteralPresentableJoyalPullbackStatement.{u} :=
  presentableJoyalPullbackStatement_iff_literal.1
    (presentableJoyalPullbackStatement_of_accessible
      (accessibleJoyalPullbackStatement_iff_literal.2 hAcc))

/-- **HTT Proposition 5.5.3.12.** (Unconditional, honoring source erratum Hub #3053.)

In a Joyal homotopy Cartesian square `q' ≫ p = p' ≫ q` of ∞-categories in `SSet.{max u v}` where
`X`, `Y'`, and `Y` are presentable and `p`, `q` preserve `u`-small colimits:
1. `X'` is presentable;
2. for any presentable ∞-category `C` and any functor `f : C ⟶ X'`, `f` preserves `u`-small
   colimits if and only if `f ≫ p'` and `f ≫ q'` preserve `u`-small colimits;
3. `p'` and `q'` preserve `u`-small colimits.

The proof follows HTT directly: since `p` and `q` preserve small colimits out of presentable
∞-categories, they are accessible (`isAccessibleFunctor_of_preservesSmallColimits`), so HTT
Proposition 5.4.6.6 (`accessibleJoyalPullbackStatement`) yields accessibility of `X'`; small
colimits in `X'`, the projection test for `f : C ⟶ X'`, and colimit preservation for `p'` and
`q'` follow from HTT Lemma 5.4.5.5. -/
theorem presentableJoyalPullbackStatement : PresentableJoyalPullbackStatement.{u, max u v} :=
  presentableJoyalPullbackStatement_of_accessible accessibleJoyalPullbackStatement.{u, v}

/-- **HTT Proposition 5.5.3.12** in the literal `Ind_κ`-presentation form of HTT Definitions
5.4.2.1 and 5.5.0.1 (`IsIndAccessible.{u} ∧ AdmitsSmallColimits.{u, u + 1}`), honoring source
erratum Hub #3053. -/
theorem literalPresentableJoyalPullbackStatement :
    LiteralPresentableJoyalPullbackStatement.{u} :=
  literalPresentableJoyalPullbackStatement_of_literalAccessible
    literalAccessibleJoyalPullbackStatement.{u}

/-- **HTT Proposition 5.5.3.12** in direct dot-notation form on a Joyal homotopy Cartesian square
in `SSet.{max u v}`, honoring source erratum Hub #3053. -/
theorem IsJoyalHomotopyCartesian.presentable
    {X' X Y' Y : SSet.{max u v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : IsPresentableQuasicategory.{u, max u v} X)
    (hY' : IsPresentableQuasicategory.{u, max u v} Y')
    (hY : IsPresentableQuasicategory.{u, max u v} Y)
    (hp : PreservesSmallColimits.{u, max u v} p) (hq : PreservesSmallColimits.{u, max u v} q) :
    IsPresentableQuasicategory.{u, max u v} X' ∧
      (∀ (C : SSet.{max u v}), IsPresentableQuasicategory.{u, max u v} C → ∀ f : C ⟶ X',
        PreservesSmallColimits.{u, max u v} f ↔
          PreservesSmallColimits.{u, max u v} (f ≫ p') ∧
            PreservesSmallColimits.{u, max u v} (f ≫ q')) ∧
      PreservesSmallColimits.{u, max u v} p' ∧
      PreservesSmallColimits.{u, max u v} q' :=
  presentableJoyalPullbackStatement.{u, v} sq hX hY' hY hp hq

/-- **HTT Proposition 5.5.3.12** in the `IsIndPresentableQuasicategory.{u, w}` vocabulary of
`SSet.{max (u + 1) w}`, directly matching `IsJoyalHomotopyCartesian.accessibility` and honoring
source erratum Hub #3053. -/
theorem IsJoyalHomotopyCartesian.indPresentable
    {X' X Y' Y : SSet.{max (u + 1) w}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : IsIndPresentableQuasicategory.{u, w} X)
    (hY' : IsIndPresentableQuasicategory.{u, w} Y')
    (hY : IsIndPresentableQuasicategory.{u, w} Y)
    (hp : PreservesSmallColimits.{u, max (u + 1) w} p)
    (hq : PreservesSmallColimits.{u, max (u + 1) w} q) :
    IsIndPresentableQuasicategory.{u, w} X' ∧
      (∀ (C : SSet.{max (u + 1) w}), IsIndPresentableQuasicategory.{u, w} C → ∀ f : C ⟶ X',
        PreservesSmallColimits.{u, max (u + 1) w} f ↔
          PreservesSmallColimits.{u, max (u + 1) w} (f ≫ p') ∧
            PreservesSmallColimits.{u, max (u + 1) w} (f ≫ q')) ∧
      PreservesSmallColimits.{u, max (u + 1) w} p' ∧
      PreservesSmallColimits.{u, max (u + 1) w} q' := by
  have hX'Acc : IsIndAccessibleQuasicategory.{u, w} X' :=
    (sq.accessibility hX.1 hY'.1 hY.1
      (isAccessibleFunctorInAmbient_of_preservesSmallColimits hp)
      (isAccessibleFunctorInAmbient_of_preservesSmallColimits hq)).1
  have hX'Col : AdmitsSmallColimits.{u, max (u + 1) w} X' :=
    sq.admitsSmallColimits hX.2 hY'.2 hp hq
  obtain ⟨hp', hq'⟩ := sq.preservesSmallColimits_projections hX.2 hY'.2 hp hq
  exact ⟨⟨hX'Acc, hX'Col⟩,
    fun _ _ f ↦ sq.preservesSmallColimits_iff hX.2 hY'.2 hp hq f, hp', hq'⟩

/-- Presentability of the Joyal homotopy pullback `X'` (first assertion of HTT Proposition
5.5.3.12). -/
theorem IsJoyalHomotopyCartesian.isPresentableQuasicategory
    {X' X Y' Y : SSet.{max u v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : IsPresentableQuasicategory.{u, max u v} X)
    (hY' : IsPresentableQuasicategory.{u, max u v} Y')
    (hY : IsPresentableQuasicategory.{u, max u v} Y)
    (hp : PreservesSmallColimits.{u, max u v} p) (hq : PreservesSmallColimits.{u, max u v} q) :
    IsPresentableQuasicategory.{u, max u v} X' :=
  (sq.presentable hX hY' hY hp hq).1

/-- Literal `Ind_κ`-presentation presentability of the Joyal homotopy pullback `X'` (first
assertion of HTT Proposition 5.5.3.12). -/
theorem IsJoyalHomotopyCartesian.isIndAccessible_and_admitsSmallColimits
    {X' X Y' Y : SSet.{u + 1}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsJoyalHomotopyCartesian q' p' p q)
    (hX : IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X)
    (hY' : IsIndAccessible.{u} Y' ∧ AdmitsSmallColimits.{u, u + 1} Y')
    (hY : IsIndAccessible.{u} Y ∧ AdmitsSmallColimits.{u, u + 1} Y)
    (hp : PreservesSmallColimits.{u, u + 1} p) (hq : PreservesSmallColimits.{u, u + 1} q) :
    IsIndAccessible.{u} X' ∧ AdmitsSmallColimits.{u, u + 1} X' :=
  (literalPresentableJoyalPullbackStatement.{u} sq hX hY' hY hp hq).1

/-- Model-category formulation of HTT Proposition 5.5.3.12 (with Hub #3053 correction) for a square
that is homotopy Cartesian in the chosen Joyal model structure (`IsJoyalHomotopyPullback`). -/
theorem IsJoyalHomotopyPullback.presentable
    {X' X Y' Y : SSet.{max u v}} [X'.Quasicategory] [X.Quasicategory] [Y'.Quasicategory]
    [Y.Quasicategory] {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    {sq : CommSq q' p' p q} (hsq : IsJoyalHomotopyPullback sq)
    (hX : IsPresentableQuasicategory.{u, max u v} X)
    (hY' : IsPresentableQuasicategory.{u, max u v} Y')
    (hY : IsPresentableQuasicategory.{u, max u v} Y)
    (hp : PreservesSmallColimits.{u, max u v} p) (hq : PreservesSmallColimits.{u, max u v} q) :
    IsPresentableQuasicategory.{u, max u v} X' ∧
      (∀ (C : SSet.{max u v}), IsPresentableQuasicategory.{u, max u v} C → ∀ f : C ⟶ X',
        PreservesSmallColimits.{u, max u v} f ↔
          PreservesSmallColimits.{u, max u v} (f ≫ p') ∧
            PreservesSmallColimits.{u, max u v} (f ≫ q')) ∧
      PreservesSmallColimits.{u, max u v} p' ∧
      PreservesSmallColimits.{u, max u v} q' :=
  presentableJoyalPullbackStatement.{u, v}
    ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 hsq) hX hY' hY hp hq

/-! ### Section 5: Strict pullbacks along a categorical fibration -/

/-- The pullback of a quasicategory along a categorical fibration is a quasicategory. -/
theorem quasicategory_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{v}} [Y'.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hp : SSet.categoricalFibrations p) :
    X'.Quasicategory := by
  have hp' : SSet.categoricalFibrations p' := MorphismProperty.of_isPullback sq hp
  refine (SSet.quasicategory_iff_categoricalFibrations_terminal_from X').2 ?_
  rw [show terminal.from X' = p' ≫ terminal.from Y' from Subsingleton.elim _ _]
  exact SSet.categoricalFibrations.comp_mem _ _ hp'
    ((SSet.quasicategory_iff_categoricalFibrations_terminal_from Y').1 inferInstance)

/-- Unconditional colimit existence for a strict pullback along a categorical fibration. -/
theorem admitsSmallColimits_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{v}} [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hpFib : SSet.categoricalFibrations p)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q) :
    AdmitsSmallColimits.{u, v} X' := by
  let : X'.Quasicategory := quasicategory_of_isPullback_categoricalFibration sq hpFib
  exact fun {K} _ d ↦
    (IsJoyalHomotopyCartesian.of_isPullback sq hpFib).admitsSmallColimits hX hY' hp hq d

/-- Unconditional Hub #3053 colimit-preservation criterion for a strict pullback along a
categorical fibration. -/
theorem preservesSmallColimits_iff_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{v}} [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hpFib : SSet.categoricalFibrations p)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q)
    {C : SSet.{v}} (f : C ⟶ X') :
    PreservesSmallColimits.{u, v} f ↔
      PreservesSmallColimits.{u, v} (f ≫ p') ∧ PreservesSmallColimits.{u, v} (f ≫ q') := by
  let : X'.Quasicategory := quasicategory_of_isPullback_categoricalFibration sq hpFib
  exact (IsJoyalHomotopyCartesian.of_isPullback sq hpFib).preservesSmallColimits_iff
    hX hY' hp hq f

/-- Unconditional colimit preservation by both projections of a strict pullback along a
categorical fibration. -/
theorem preservesSmallColimits_projections_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{v}} [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hpFib : SSet.categoricalFibrations p)
    (hX : AdmitsSmallColimits.{u, v} X) (hY' : AdmitsSmallColimits.{u, v} Y')
    (hp : PreservesSmallColimits.{u, v} p) (hq : PreservesSmallColimits.{u, v} q) :
    PreservesSmallColimits.{u, v} p' ∧ PreservesSmallColimits.{u, v} q' := by
  let : X'.Quasicategory := quasicategory_of_isPullback_categoricalFibration sq hpFib
  exact (IsJoyalHomotopyCartesian.of_isPullback sq hpFib).preservesSmallColimits_projections
    hX hY' hp hq

/-- Unconditional presentability of a strict pullback along a categorical fibration. -/
theorem isPresentableQuasicategory_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{max u v}} [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hpFib : SSet.categoricalFibrations p)
    (hX : IsPresentableQuasicategory.{u, max u v} X)
    (hY' : IsPresentableQuasicategory.{u, max u v} Y')
    (hY : IsPresentableQuasicategory.{u, max u v} Y)
    (hp : PreservesSmallColimits.{u, max u v} p) (hq : PreservesSmallColimits.{u, max u v} q) :
    IsPresentableQuasicategory.{u, max u v} X' := by
  let : X'.Quasicategory := quasicategory_of_isPullback_categoricalFibration sq hpFib
  exact (IsJoyalHomotopyCartesian.of_isPullback sq hpFib).isPresentableQuasicategory
    hX hY' hY hp hq

/-- Unconditional literal `Ind_κ`-presentation presentability of a strict pullback along a
categorical fibration. -/
theorem isIndAccessible_and_admitsSmallColimits_of_isPullback_categoricalFibration
    {X' X Y' Y : SSet.{u + 1}} [X.Quasicategory] [Y'.Quasicategory] [Y.Quasicategory]
    {q' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q : Y' ⟶ Y}
    (sq : IsPullback q' p' p q) (hpFib : SSet.categoricalFibrations p)
    (hX : IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X)
    (hY' : IsIndAccessible.{u} Y' ∧ AdmitsSmallColimits.{u, u + 1} Y')
    (hY : IsIndAccessible.{u} Y ∧ AdmitsSmallColimits.{u, u + 1} Y)
    (hp : PreservesSmallColimits.{u, u + 1} p) (hq : PreservesSmallColimits.{u, u + 1} q) :
    IsIndAccessible.{u} X' ∧ AdmitsSmallColimits.{u, u + 1} X' := by
  let : X'.Quasicategory := quasicategory_of_isPullback_categoricalFibration sq hpFib
  exact (IsJoyalHomotopyCartesian.of_isPullback sq hpFib).isIndAccessible_and_admitsSmallColimits
    hX hY' hY hp hq

end

end HigherToposTheory
