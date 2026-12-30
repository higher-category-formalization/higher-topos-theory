module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import Mathlib.Topology.Sheaves.Points

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-!
# Deligne's completeness theorem for coherent sites and HTT Remark 6.5.4.7

[HTT Remark 6.5.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=703)
(April 9, 2017, printed p. 685) states that every `∞`-topos with enough points is hypercomplete
(already formalized in `HigherToposTheory.HasEnoughPoints.hypercompletion_eq_top`), recalls
Deligne's completeness theorem from classical topos theory asserting that every coherent
`1`-topos has enough points, and observes via Counterexample 6.5.4.5 that Deligne's theorem fails
in the `∞`-categorical context (already witnessed for `Shv(X)` on the coherent space
`ThreePointSpace.Sequences` by `HigherToposTheory.not_hasEnoughPoints_sheavesOfSpace_sequences`
and `HigherToposTheory.hypercompletion_sheavesOfSpace_sequences_ne_top`).

This module supplies the classical **Deligne completeness theorem** for small sites with pullbacks
and finite covering families (SGA 4 VI, Deligne's appendix;
[Stacks Project §7.39, Proposition 7.39.3](https://stacks.math.columbia.edu/tag/00YQ)), and
packages the classical-vs-`∞` enough-points contrast of HTT Remark 6.5.4.7.

## Mathematical route & attribution

The finite-cover sieve-separation proof follows the direct Mathlib-native blueprint outlined by
`Yonoha` in
[Hub #3557 comment 8038543834](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3557#issuecomment-8038543834)
(mathematical reference; fresh Lean implementation here), using pinned Mathlib's
`GrothendieckTopology.Point.ofIsCofiltered`,
`ObjectProperty.IsConservativeFamilyOfPoints.mk'`, and
`coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily`.

## Scope boundary

- Proves Deligne's completeness theorem (`GrothendieckTopology.HasEnoughPoints`) for every
  category `C : Type u` `[Category.{v} C]` `[HasPullbacks C]` equipped with a Grothendieck
  topology `J` satisfying `HasFiniteCovers J` (including `coherentTopology C` on every
  `[Precoherent C]` `[HasPullbacks C]` and `compactOpenTopology X` on the compact open subsets
  of every `[QuasiSeparatedSpace X]`).
- Packages the classical-vs-`∞` contrast on the coherent topological space
  `ULift.{u + 1} ThreePointSpace.Sequences.{u}` from HTT Counterexample 6.5.4.5 / Remark 6.5.4.7.
- Does **not** prove HTT Proposition 6.3.4.1 (that `𝒮` is final in `ℛ𝒯op`, tracked separately),
  nor site presentations of abstract coherent `1`-topoi.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology Opposite
open TopologicalSpace

namespace HigherToposTheory.EnoughPointsHypercompleteness

universe u v

/-! ### Finite-cover Grothendieck topologies -/

/-- A Grothendieck topology `J` has finite covers if every covering sieve contains a finite
covering family of morphisms. -/
@[expose] def HasFiniteCovers {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : Prop :=
  ∀ ⦃X : C⦄ (R : Sieve X), R ∈ J X →
    ∃ (n : ℕ) (Y : Fin n → C) (f : ∀ k : Fin n, Y k ⟶ X),
      Sieve.ofArrows Y f ∈ J X ∧ ∀ k : Fin n, R (f k)

private lemma eqToHom_comp_family {C : Type u} [Category.{v} C] {β : Type*}
    {F : β → C} {Z : C} (φ : ∀ b, F b ⟶ Z) {a b : β} (h : b = a) :
    eqToHom (congrArg F h).symm ≫ φ b = φ a := by
  subst h
  simp

/-- Every covering sieve of the coherent topology on a precoherent category contains a finite
covering family. -/
theorem hasFiniteCovers_coherentTopology {C : Type u} [Category.{v} C] [Precoherent C] :
    HasFiniteCovers (coherentTopology C) := by
  intro X R hR
  obtain ⟨α, hfin, Y, π, hπ, hsub⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily R).1 hR
  have : Finite α := hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨n, Y ∘ e.symm, fun k ↦ π (e.symm k), ?_, fun k ↦ hsub (e.symm k)⟩
  apply coherentTopology.mem_sieves_of_hasEffectiveEpiFamily
  refine ⟨Fin n, inferInstance, Y ∘ e.symm, fun k ↦ π (e.symm k), ?_,
    fun k ↦ Sieve.ofArrows_mk _ _ k⟩
  have : EffectiveEpiFamily Y π := hπ
  have hcomp_eq : ∀ a : α, eqToHom (congrArg Y (e.symm_apply_apply a)).symm ≫ π (e.symm (e a)) =
      π a := fun a ↦ eqToHom_comp_family π (e.symm_apply_apply a)
  have hdesc_compat : ∀ {Z : C} (g : ∀ k : Fin n, (Y ∘ e.symm) k ⟶ Z)
      (_ : ∀ {W : C} (k₁ k₂ : Fin n) (f₁ : W ⟶ (Y ∘ e.symm) k₁) (f₂ : W ⟶ (Y ∘ e.symm) k₂),
        f₁ ≫ π (e.symm k₁) = f₂ ≫ π (e.symm k₂) → f₁ ≫ g k₁ = f₂ ≫ g k₂)
      {W : C} (a₁ a₂ : α) (f₁ : W ⟶ Y a₁) (f₂ : W ⟶ Y a₂),
      f₁ ≫ π a₁ = f₂ ≫ π a₂ →
      f₁ ≫ eqToHom (congrArg Y (e.symm_apply_apply a₁)).symm ≫ g (e a₁) =
        f₂ ≫ eqToHom (congrArg Y (e.symm_apply_apply a₂)).symm ≫ g (e a₂) := by
    intro Z g hg W a₁ a₂ f₁ f₂ h
    have h' := hg (e a₁) (e a₂)
      (f₁ ≫ eqToHom (congrArg Y (e.symm_apply_apply a₁)).symm)
      (f₂ ≫ eqToHom (congrArg Y (e.symm_apply_apply a₂)).symm)
      (by rw [Category.assoc, Category.assoc, hcomp_eq, hcomp_eq]; exact h)
    simpa [Category.assoc] using h'
  refine ⟨⟨fun {Z} g hg ↦
      EffectiveEpiFamily.desc Y π
        (fun a ↦ eqToHom (congrArg Y (e.symm_apply_apply a)).symm ≫ g (e a))
        (hdesc_compat g hg),
    fun {Z} g hg k ↦ ?_,
    fun {Z} g hg m hm ↦ ?_⟩⟩
  · have hfac := EffectiveEpiFamily.fac Y π
      (fun a ↦ eqToHom (congrArg Y (e.symm_apply_apply a)).symm ≫ g (e a))
      (hdesc_compat g hg) (e.symm k)
    exact hfac.trans (eqToHom_comp_family g (e.apply_symm_apply k))
  · apply EffectiveEpiFamily.uniq Y π
      (fun a ↦ eqToHom (congrArg Y (e.symm_apply_apply a)).symm ≫ g (e a))
      (hdesc_compat g hg)
    intro a
    rw [← hcomp_eq a, Category.assoc, hm (e a)]

/-! ### Directed inverse systems with a non-covering root invariant -/

section DeligneConstruction

open scoped Classical

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

private structure InvSystem (J : GrothendieckTopology C) (X : C) (S : Sieve X) where
  Idx : Type (max u v)
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  nonempty : Nonempty Idx
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  obj : Idx → C
  map : ∀ {i j}, le i j → (obj j ⟶ obj i)
  map_id : ∀ i, map (le_refl i) = 𝟙 (obj i)
  map_comp : ∀ {i j k} (hij : le i j) (hjk : le j k),
    map hjk ≫ map hij = map (le_trans hij hjk)
  root : ∀ i, obj i ⟶ X
  map_root : ∀ {i j} (hij : le i j), map hij ≫ root i = root j
  noncov : ∀ i, S.pullback (root i) ∉ J (obj i)

omit [HasPullbacks C] in
private theorem invSystem_map_congr {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i i' j j' : Sys.Idx} (hi : i = i') (hj : j = j')
    (h : Sys.le i j) (h' : Sys.le i' j') :
    Sys.map h' = eqToHom (congrArg Sys.obj hj).symm ≫ Sys.map h ≫ eqToHom (congrArg Sys.obj hi) := by
  subst hi; subst hj
  simp

omit [HasPullbacks C] in
private theorem invSystem_root_congr {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i i' : Sys.Idx} (hi : i = i') :
    Sys.root i' = eqToHom (congrArg Sys.obj hi).symm ≫ Sys.root i := by
  subst hi
  simp

private structure Demand {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) : Type (max u v) where
  idx : Sys.Idx
  target : C
  mor : Sys.obj idx ⟶ target
  n : ℕ
  coverObj : Fin n → C
  coverMor : ∀ k : Fin n, coverObj k ⟶ target
  isCover : Sieve.ofArrows coverObj coverMor ∈ J target

private abbrev DemandStep {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) : Type (max u v) :=
  Σ d : Demand Sys, Fin d.n

/-- Simultaneously construct the iterated pullback object `stepObj` and its canonical projection
`stepProj` back to `Sys.obj i`. -/
private def stepObjProj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) (i : Sys.Idx) :
    (l : List (DemandStep Sys)) → (∀ a ∈ l, Sys.le a.1.idx i) →
    Σ' (Z : C), Z ⟶ Sys.obj i
  | [], _ => ⟨Sys.obj i, 𝟙 (Sys.obj i)⟩
  | a :: t, h =>
    let ht : ∀ b ∈ t, Sys.le b.1.idx i := fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    let ha : Sys.le a.1.idx i := h a List.mem_cons_self
    let prev := stepObjProj Sys i t ht
    ⟨pullback (prev.2 ≫ Sys.map ha ≫ a.1.mor) (a.1.coverMor a.2), pullback.fst _ _ ≫ prev.2⟩

private abbrev stepObj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) (i : Sys.Idx)
    (l : List (DemandStep Sys)) (h : ∀ a ∈ l, Sys.le a.1.idx i) : C :=
  (stepObjProj Sys i l h).1

private abbrev stepProj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) (i : Sys.Idx)
    (l : List (DemandStep Sys)) (h : ∀ a ∈ l, Sys.le a.1.idx i) :
    stepObj Sys i l h ⟶ Sys.obj i :=
  (stepObjProj Sys i l h).2

/-- Transition maps induced by `Sys.le i j` and `List.Sublist l₁ l₂` for a nodup list `l₂`,
bundled together with their compatibility with `stepProj`. Defined by recursion on the lists
`l₁, l₂` so it is proof-irrelevant in the `List.Sublist` witness. -/
private def stepMapWithProj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j) :
    ∀ (l₁ l₂ : List (DemandStep Sys)) (_ : l₂.Nodup) (_ : List.Sublist l₁ l₂)
      (h₁ : ∀ a ∈ l₁, Sys.le a.1.idx i) (h₂ : ∀ a ∈ l₂, Sys.le a.1.idx j),
      { f : stepObj Sys j l₂ h₂ ⟶ stepObj Sys i l₁ h₁ //
        f ≫ stepProj Sys i l₁ h₁ = stepProj Sys j l₂ h₂ ≫ Sys.map hij }
  | [], [], _, _, _, _ => ⟨Sys.map hij, by change Sys.map hij ≫ 𝟙 _ = 𝟙 _ ≫ Sys.map hij; simp⟩
  | a :: _, [], _, hsub, _, _ => (List.not_mem_nil (hsub.subset List.mem_cons_self)).elim
  | [], a :: t₂, hnd, _, h₁, h₂ =>
    let ht₂ : ∀ b ∈ t₂, Sys.le b.1.idx j := fun b hb ↦ h₂ b (List.mem_cons_of_mem a hb)
    let prev := stepMapWithProj Sys hij [] t₂ (List.nodup_cons.1 hnd).2 (List.nil_sublist _) h₁ ht₂
    ⟨pullback.fst _ _ ≫ prev.1, by
      change (pullback.fst _ _ ≫ prev.1) ≫ stepProj Sys i [] h₁ =
        (pullback.fst _ _ ≫ stepProj Sys j t₂ ht₂) ≫ Sys.map hij
      rw [Category.assoc, Category.assoc, prev.2]⟩
  | b :: t₁, a :: t₂, hnd, hsub, h₁, h₂ =>
    let ht₂ : ∀ c ∈ t₂, Sys.le c.1.idx j := fun c hc ↦ h₂ c (List.mem_cons_of_mem a hc)
    if hba : b = a then by
      subst hba
      have ht₁ : ∀ c ∈ t₁, Sys.le c.1.idx i := fun c hc ↦ h₁ c (List.mem_cons_of_mem b hc)
      have hsub' : List.Sublist t₁ t₂ := by
        cases hsub with
        | cons _ h =>
          exact ((List.nodup_cons.1 hnd).1 (h.subset List.mem_cons_self)).elim
        | cons_cons _ h => exact h
      let prev := stepMapWithProj Sys hij t₁ t₂ (List.nodup_cons.1 hnd).2 hsub' ht₁ ht₂
      refine ⟨pullback.map _ _ _ _ prev.1 (𝟙 (b.1.coverObj b.2)) (𝟙 b.1.target) ?_ ?_, ?_⟩
      · rw [Category.comp_id]
        change stepProj Sys j t₂ ht₂ ≫ Sys.map (h₂ b List.mem_cons_self) ≫ b.1.mor =
          prev.1 ≫ stepProj Sys i t₁ ht₁ ≫ Sys.map (h₁ b List.mem_cons_self) ≫ b.1.mor
        rw [← Category.assoc prev.1, prev.2, Category.assoc, ← Category.assoc (Sys.map hij),
          Sys.map_comp]
      · rw [Category.comp_id, Category.id_comp]
      · change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ ≫ stepProj Sys i t₁ ht₁ =
          (pullback.fst _ _ ≫ stepProj Sys j t₂ ht₂) ≫ Sys.map hij
        rw [pullback.lift_fst_assoc, Category.assoc, prev.2, Category.assoc]
    else by
      have hsub' : List.Sublist (b :: t₁) t₂ := by
        cases hsub with
        | cons _ h => exact h
        | cons_cons _ _ => exact (hba rfl).elim
      let prev := stepMapWithProj Sys hij (b :: t₁) t₂ (List.nodup_cons.1 hnd).2 hsub' h₁ ht₂
      exact ⟨pullback.fst _ _ ≫ prev.1, by
        change (pullback.fst _ _ ≫ prev.1) ≫ stepProj Sys i (b :: t₁) h₁ =
          (pullback.fst _ _ ≫ stepProj Sys j t₂ ht₂) ≫ Sys.map hij
        rw [Category.assoc, Category.assoc, prev.2]⟩

private abbrev stepMap {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j)
    {l₁ l₂ : List (DemandStep Sys)} (hnd : l₂.Nodup) (hsub : List.Sublist l₁ l₂)
    (h₁ : ∀ a ∈ l₁, Sys.le a.1.idx i) (h₂ : ∀ a ∈ l₂, Sys.le a.1.idx j) :
    stepObj Sys j l₂ h₂ ⟶ stepObj Sys i l₁ h₁ :=
  (stepMapWithProj Sys hij l₁ l₂ hnd hsub h₁ h₂).1

private theorem stepMap_proj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j)
    {l₁ l₂ : List (DemandStep Sys)} (hnd : l₂.Nodup) (hsub : List.Sublist l₁ l₂)
    (h₁ : ∀ a ∈ l₁, Sys.le a.1.idx i) (h₂ : ∀ a ∈ l₂, Sys.le a.1.idx j) :
    stepMap Sys hij hnd hsub h₁ h₂ ≫ stepProj Sys i l₁ h₁ =
      stepProj Sys j l₂ h₂ ≫ Sys.map hij :=
  (stepMapWithProj Sys hij l₁ l₂ hnd hsub h₁ h₂).2

private theorem stepMap_refl {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i : Sys.Idx}
    {l : List (DemandStep Sys)} (hnd : l.Nodup)
    (hsub : List.Sublist l l) (h : ∀ a ∈ l, Sys.le a.1.idx i) :
    stepMap Sys (Sys.le_refl i) hnd hsub h h = 𝟙 (stepObj Sys i l h) := by
  induction l with
  | nil =>
    exact Sys.map_id i
  | cons a t ih =>
    simp only [stepMap, stepMapWithProj, ↓reduceDIte]
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]
      change pullback.fst _ _ ≫ stepMap Sys (Sys.le_refl i) (List.nodup_cons.1 hnd).2
          (List.Sublist.refl t) (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
          (fun b hb ↦ h b (List.mem_cons_of_mem a hb)) =
        𝟙 _ ≫ pullback.fst _ _
      rw [ih (List.nodup_cons.1 hnd).2 (List.Sublist.refl t)
        (fun b hb ↦ h b (List.mem_cons_of_mem a hb)), Category.comp_id, Category.id_comp]
    · simp only [pullback.lift_snd, Category.comp_id]
      exact (Category.id_comp _).symm

private theorem stepMap_cons_ne {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j)
    {a b : DemandStep Sys} {t₁ t₂ : List (DemandStep Sys)} (hab : a ≠ b)
    (hnd : (b :: t₂).Nodup) (hsub : List.Sublist (a :: t₁) (b :: t₂))
    (hsub' : List.Sublist (a :: t₁) t₂)
    (h₁ : ∀ x ∈ a :: t₁, Sys.le x.1.idx i) (h₂ : ∀ x ∈ b :: t₂, Sys.le x.1.idx j) :
    stepMap Sys hij hnd hsub h₁ h₂ =
      pullback.fst _ _ ≫
        stepMap Sys hij (List.nodup_cons.1 hnd).2 hsub' h₁
          (fun x hx ↦ h₂ x (List.mem_cons_of_mem b hx)) := by
  simp only [stepMap, stepMapWithProj, hab, ↓reduceDIte]
  rfl

private theorem stepMap_cons_eq {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j)
    {a : DemandStep Sys} {t₁ t₂ : List (DemandStep Sys)}
    (hnd : (a :: t₂).Nodup) (hsub : List.Sublist (a :: t₁) (a :: t₂))
    (hsub' : List.Sublist t₁ t₂)
    (h₁ : ∀ x ∈ a :: t₁, Sys.le x.1.idx i) (h₂ : ∀ x ∈ a :: t₂, Sys.le x.1.idx j) :
    stepMap Sys hij hnd hsub h₁ h₂ =
      pullback.map _ _ _ _
        (stepMap Sys hij (List.nodup_cons.1 hnd).2 hsub'
          (fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx))
          (fun x hx ↦ h₂ x (List.mem_cons_of_mem a hx)))
        (𝟙 (a.1.coverObj a.2)) (𝟙 a.1.target)
        (by
          rw [Category.comp_id]
          change stepProj Sys j t₂ (fun x hx ↦ h₂ x (List.mem_cons_of_mem a hx)) ≫
              Sys.map (h₂ a List.mem_cons_self) ≫ a.1.mor =
            stepMap Sys hij (List.nodup_cons.1 hnd).2 hsub'
                (fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx))
                (fun x hx ↦ h₂ x (List.mem_cons_of_mem a hx)) ≫
              stepProj Sys i t₁ (fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx)) ≫
              Sys.map (h₁ a List.mem_cons_self) ≫ a.1.mor
          rw [← Category.assoc (stepMap ..), stepMap_proj, Category.assoc,
            ← Category.assoc (Sys.map hij), Sys.map_comp])
        (by rw [Category.comp_id, Category.id_comp]) := by
  simp only [stepMap, stepMapWithProj, ↓reduceDIte]
  rfl

private theorem stepMap_comp {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j k : Sys.Idx} (hij : Sys.le i j) (hjk : Sys.le j k)
    {l₁ l₂ l₃ : List (DemandStep Sys)} (hnd₂ : l₂.Nodup) (hnd₃ : l₃.Nodup)
    (h₁₂ : List.Sublist l₁ l₂) (h₂₃ : List.Sublist l₂ l₃)
    (h₁ : ∀ a ∈ l₁, Sys.le a.1.idx i)
    (h₂ : ∀ a ∈ l₂, Sys.le a.1.idx j)
    (h₃ : ∀ a ∈ l₃, Sys.le a.1.idx k) :
    stepMap Sys hjk hnd₃ h₂₃ h₂ h₃ ≫ stepMap Sys hij hnd₂ h₁₂ h₁ h₂ =
      stepMap Sys (Sys.le_trans hij hjk) hnd₃ (h₁₂.trans h₂₃) h₁ h₃ := by
  induction l₃ generalizing l₁ l₂ with
  | nil =>
    cases h₂₃
    cases h₁₂
    exact Sys.map_comp hij hjk
  | cons c t₃ ih =>
    have hnd₃' : t₃.Nodup := (List.nodup_cons.1 hnd₃).2
    have h₃' : ∀ x ∈ t₃, Sys.le x.1.idx k := fun x hx ↦ h₃ x (List.mem_cons_of_mem c hx)
    cases l₂ with
    | nil =>
      cases h₁₂
      change (pullback.fst _ _ ≫ stepMap Sys hjk hnd₃' (List.nil_sublist _) h₂ h₃') ≫
          stepMap Sys hij List.nodup_nil .slnil h₁ h₂ =
        pullback.fst _ _ ≫ stepMap Sys (Sys.le_trans hij hjk) hnd₃' (List.nil_sublist _) h₁ h₃'
      rw [Category.assoc, ih List.nodup_nil hnd₃' .slnil (List.nil_sublist _) h₁ h₂ h₃']
    | cons b t₂ =>
      by_cases hbc : b = c
      · subst hbc
        have hnd₂' : t₂.Nodup := (List.nodup_cons.1 hnd₂).2
        have h₂' : ∀ x ∈ t₂, Sys.le x.1.idx j := fun x hx ↦ h₂ x (List.mem_cons_of_mem b hx)
        have h₂₃' : List.Sublist t₂ t₃ := by
          cases h₂₃ with
          | cons _ h => exact ((List.nodup_cons.1 hnd₃).1 (h.subset List.mem_cons_self)).elim
          | cons_cons _ h => exact h
        cases l₁ with
        | nil =>
          rw [stepMap_cons_eq Sys hjk hnd₃ h₂₃ h₂₃' h₂ h₃]
          change pullback.map _ _ _ _ (stepMap Sys hjk hnd₃' h₂₃' h₂' h₃') _ _ _ _ ≫
              (pullback.fst _ _ ≫ stepMap Sys hij hnd₂' (List.nil_sublist _) h₁ h₂') =
            pullback.fst _ _ ≫ stepMap Sys (Sys.le_trans hij hjk) hnd₃' (List.nil_sublist _) h₁ h₃'
          dsimp only [pullback.map]
          rw [pullback.lift_fst_assoc, Category.assoc,
            ih hnd₂' hnd₃' (List.nil_sublist _) h₂₃' h₁ h₂' h₃']
        | cons a t₁ =>
          by_cases hab : a = b
          · subst hab
            have h₁' : ∀ x ∈ t₁, Sys.le x.1.idx i := fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx)
            have h₁₂' : List.Sublist t₁ t₂ := by
              cases h₁₂ with
              | cons _ h => exact ((List.nodup_cons.1 hnd₂).1 (h.subset List.mem_cons_self)).elim
              | cons_cons _ h => exact h
            rw [stepMap_cons_eq Sys hjk hnd₃ h₂₃ h₂₃' h₂ h₃,
              stepMap_cons_eq Sys hij hnd₂ h₁₂ h₁₂' h₁ h₂,
              stepMap_cons_eq Sys (Sys.le_trans hij hjk) hnd₃ (h₁₂.trans h₂₃)
                (h₁₂'.trans h₂₃') h₁ h₃]
            dsimp only [pullback.map]
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
              refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
              exact (Category.assoc _ _ _).trans
                ((congrArg (pullback.fst _ _ ≫ ·) (ih hnd₂' hnd₃' h₁₂' h₂₃' h₁' h₂' h₃')).trans
                  (pullback.lift_fst _ _ _).symm)
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
              refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
              exact (Category.comp_id _).trans (pullback.lift_snd _ _ _).symm
          · have h₁₂' : List.Sublist (a :: t₁) t₂ := by
              cases h₁₂ with
              | cons _ h => exact h
              | cons_cons _ _ => exact (hab rfl).elim
            rw [stepMap_cons_eq Sys hjk hnd₃ h₂₃ h₂₃' h₂ h₃,
              stepMap_cons_ne Sys hij hab hnd₂ h₁₂ h₁₂' h₁ h₂,
              stepMap_cons_ne Sys (Sys.le_trans hij hjk) hab hnd₃ (h₁₂.trans h₂₃)
                (h₁₂'.trans h₂₃') h₁ h₃]
            dsimp only [pullback.map]
            exact (pullback.lift_fst_assoc _ _ _ _).trans
              ((Category.assoc _ _ _).trans
                (congrArg (pullback.fst _ _ ≫ ·) (ih hnd₂' hnd₃' h₁₂' h₂₃' h₁ h₂' h₃')))
      · have h₂₃' : List.Sublist (b :: t₂) t₃ := by
          cases h₂₃ with
          | cons _ h => exact h
          | cons_cons _ _ => exact (hbc rfl).elim
        rw [stepMap_cons_ne Sys hjk hbc hnd₃ h₂₃ h₂₃' h₂ h₃]
        cases l₁ with
        | nil =>
          change (pullback.fst _ _ ≫ stepMap Sys hjk hnd₃' h₂₃' h₂ h₃') ≫
              stepMap Sys hij hnd₂ h₁₂ h₁ h₂ =
            pullback.fst _ _ ≫
              stepMap Sys (Sys.le_trans hij hjk) hnd₃' (h₁₂.trans h₂₃') h₁ h₃'
          exact (Category.assoc _ _ _).trans
            (congrArg (pullback.fst _ _ ≫ ·) (ih hnd₂ hnd₃' h₁₂ h₂₃' h₁ h₂ h₃'))
        | cons a t₁ =>
          have hac : a ≠ c := fun h => by
            subst h
            exact (List.nodup_cons.1 hnd₃).1
              ((h₁₂.trans h₂₃').subset List.mem_cons_self)
          rw [stepMap_cons_ne Sys (Sys.le_trans hij hjk) hac hnd₃ (h₁₂.trans h₂₃)
              (h₁₂.trans h₂₃') h₁ h₃]
          exact (Category.assoc _ _ _).trans
            (congrArg (pullback.fst _ _ ≫ ·) (ih hnd₂ hnd₃' h₁₂ h₂₃' h₁ h₂ h₃'))

private def stepRoot {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) (i : Sys.Idx)
    (l : List (DemandStep Sys)) (h : ∀ a ∈ l, Sys.le a.1.idx i) :
    stepObj Sys i l h ⟶ X :=
  stepProj Sys i l h ≫ Sys.root i

private theorem stepMap_root {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) {i j : Sys.Idx} (hij : Sys.le i j)
    {l₁ l₂ : List (DemandStep Sys)} (hnd : l₂.Nodup) (hsub : List.Sublist l₁ l₂)
    (h₁ : ∀ a ∈ l₁, Sys.le a.1.idx i) (h₂ : ∀ a ∈ l₂, Sys.le a.1.idx j) :
    stepMap Sys hij hnd hsub h₁ h₂ ≫ stepRoot Sys i l₁ h₁ = stepRoot Sys j l₂ h₂ := by
  dsimp only [stepRoot]
  rw [← Category.assoc, stepMap_proj, Category.assoc, Sys.map_root]

/-! ### Well-ordered transfinite choice of pullback branches -/

@[instance_reducible]
private def wellLinearOrder (α : Type*) : LinearOrder α :=
  linearOrderOfSTO WellOrderingRel

private lemma wellFounded_wellLinearOrder (α : Type*) :
    WellFounded (wellLinearOrder α).lt :=
  WellOrderingRel.isWellOrder.wf

/-- Sublist characterization for strictly decreasing lists of `DemandStep`s. -/
private lemma sublist_of_subset_pairwise_gt {α : Type*} [LinearOrder α]
    {P : α → Type*} {l₁ l₂ : List (Σ a : α, P a)}
    (hp₁ : l₁.Pairwise (fun x y ↦ y.1 < x.1))
    (hp₂ : l₂.Pairwise (fun x y ↦ y.1 < x.1))
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : List.Sublist l₁ l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact .slnil
    | cons x _ => exact (List.not_mem_nil (hsub x List.mem_cons_self)).elim
  | cons b t₂ ih =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a t₁ =>
      have ha_mem : a ∈ b :: t₂ := hsub a List.mem_cons_self
      rcases List.mem_cons.1 ha_mem with hab | ha_t₂
      · subst hab
        refine .cons_cons a (ih (List.pairwise_cons.1 hp₁).2 (List.pairwise_cons.1 hp₂).2 ?_)
        intro x hx
        rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_t₂
        · exact ((lt_irrefl x.1) ((List.pairwise_cons.1 hp₁).1 x hx)).elim
        · exact hx_t₂
      · refine .cons b (ih hp₁ (List.pairwise_cons.1 hp₂).2 ?_)
        intro x hx
        rcases List.mem_cons.1 (hsub x hx) with hxb | hx_t₂
        · subst hxb
          rcases List.mem_cons.1 hx with hxa | hx_t₁
          · subst hxa
            exact ha_t₂
          · exfalso
            have h1 : x.1 < a.1 := (List.pairwise_cons.1 hp₁).1 x hx_t₁
            have h2 : a.1 < x.1 := (List.pairwise_cons.1 hp₂).1 a ha_t₂
            exact lt_asymm h1 h2
        · exact hx_t₂

/-- Given a finite subset `s : Finset D` and a choice function on `s`, form the strictly decreasing
list of `DemandStep`s. -/
private def sortedSteps {D : Type*} [LinearOrder D] {P : D → Type*}
    (s : Finset D) (f : ∀ d ∈ s, P d) : List (Σ d : D, P d) :=
  (s.sort (· ≥ ·)).attach.map fun ⟨d, hd⟩ ↦ ⟨d, f d ((Finset.mem_sort (· ≥ ·)).1 hd)⟩

private lemma mem_sortedSteps_iff {D : Type*} [LinearOrder D] {P : D → Type*}
    (s : Finset D) (f : ∀ d ∈ s, P d) (x : Σ d : D, P d) :
    x ∈ sortedSteps s f ↔ ∃ (hd : x.1 ∈ s), x = ⟨x.1, f x.1 hd⟩ := by
  simp only [sortedSteps, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨d, hd, hxeq⟩
    have hds : d ∈ s := (Finset.mem_sort (· ≥ ·)).1 hd
    cases hxeq
    exact ⟨hds, rfl⟩
  · rintro ⟨hds, hxeq⟩
    exact ⟨x.1, (Finset.mem_sort (· ≥ ·)).2 hds, hxeq.symm⟩

private lemma pairwise_sortedSteps {D : Type*} [LinearOrder D] {P : D → Type*}
    (s : Finset D) (f : ∀ d ∈ s, P d) :
    (sortedSteps s f).Pairwise (fun x y ↦ y.1 < x.1) := by
  have hsort : (s.sort (· ≥ ·)).Pairwise (· ≥ ·) := s.pairwise_sort (· ≥ ·)
  have hnd : (s.sort (· ≥ ·)).Nodup := s.sort_nodup (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hsort ⊢
  rw [List.nodup_iff_injective_getElem] at hnd
  intro i j hi hj hij
  have hi' : i < (s.sort (· ≥ ·)).length := by simpa [sortedSteps] using hi
  have hj' : j < (s.sort (· ≥ ·)).length := by simpa [sortedSteps] using hj
  have hge : (s.sort (· ≥ ·))[j] ≤ (s.sort (· ≥ ·))[i] := hsort i j hi' hj' hij
  have hne : (s.sort (· ≥ ·))[i] ≠ (s.sort (· ≥ ·))[j] := fun heq ↦
    Nat.ne_of_lt hij (Fin.val_eq_of_eq (hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq))
  simpa [sortedSteps] using lt_of_le_of_ne hge hne.symm

private lemma nodup_of_pairwise_gt {α : Type*} [LinearOrder α] {P : α → Type*}
    {l : List (Σ a : α, P a)} (hp : l.Pairwise (fun x y ↦ y.1 < x.1)) : l.Nodup := by
  refine List.nodup_iff_pairwise_ne.2 (hp.imp ?_)
  intro x y hlt hxy
  rw [hxy] at hlt
  exact lt_irrefl _ hlt

omit [HasPullbacks C] in
private lemma exists_upper_bound_fin {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) (i₀ : Sys.Idx) {n : ℕ} (f : Fin n → Sys.Idx) :
    ∃ u : Sys.Idx, Sys.le i₀ u ∧ ∀ k : Fin n, Sys.le (f k) u := by
  induction n with
  | zero =>
    exact ⟨i₀, Sys.le_refl i₀, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨u₁, hu₁0, hu₁⟩ := ih (fun k ↦ f k.castSucc)
    obtain ⟨u₂, hu₂1, hu₂2⟩ := Sys.directed u₁ (f (Fin.last m))
    refine ⟨u₂, Sys.le_trans hu₁0 hu₂1, fun k ↦ ?_⟩
    refine Fin.lastCases hu₂2 (fun j ↦ Sys.le_trans (hu₁ j) hu₂1) k

/-- Core finite-cover branch selection: given a demand `d` and a partial branch assignment `prev`
on `< d` satisfying the non-covering invariant, there is a branch `k : Fin d.n` preserving the
invariant across the entire tail above `d.idx`. -/
private theorem exists_branch_preserving_noncov {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) [LinearOrder (Demand Sys)]
    (d : Demand Sys) (prev : ∀ e : Demand Sys, e < d → Option (Fin e.n))
    (hprev : ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
      (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
      (hlt : ∀ a ∈ l, a.1 < d)
      (_ : ∀ a (ha : a ∈ l), prev a.1 (hlt a ha) = some a.2)
      (hle : ∀ a ∈ l, Sys.le a.1.idx i),
      S.pullback (stepRoot Sys i l hle) ∉ J (stepObj Sys i l hle)) :
    ∃ k : Fin d.n,
      ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
        (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
        (hlt : ∀ a ∈ l, a.1 < d)
        (_ : ∀ a (ha : a ∈ l), prev a.1 (hlt a ha) = some a.2)
        (hle : ∀ a ∈ ⟨d, k⟩ :: l, Sys.le a.1.idx i),
        S.pullback (stepRoot Sys i (⟨d, k⟩ :: l) hle) ∉
          J (stepObj Sys i (⟨d, k⟩ :: l) hle) := by
  by_contra hnone
  push Not at hnone
  choose i_k l_k hp_k hlt_k hm_k hle_k hcov_k using hnone
  obtain ⟨iStar, hi0, hi_k⟩ := exists_upper_bound_fin Sys d.idx i_k
  let s : Finset (Demand Sys) :=
    Finset.univ.biUnion fun k : Fin d.n ↦ ((l_k k).map Sigma.fst).toFinset
  have hs_lt : ∀ e ∈ s, e < d := by
    intro e he
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_map] at he
    obtain ⟨k, a, ha, rfl⟩ := he
    exact hlt_k k a ha
  have hs_some : ∀ e (he : e ∈ s), (prev e (hs_lt e he)).isSome := by
    intro e he
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_map] at he
    obtain ⟨k, a, ha, rfl⟩ := he
    rw [hm_k k a ha]
    rfl
  let lStar : List (DemandStep Sys) :=
    sortedSteps s (fun e he ↦ (prev e (hs_lt e he)).get (hs_some e he))
  have hpStar : lStar.Pairwise (fun x y ↦ y.1 < x.1) := pairwise_sortedSteps s _
  have hltStar : ∀ a ∈ lStar, a.1 < d := by
    intro a ha
    obtain ⟨he, _⟩ := (mem_sortedSteps_iff s _ a).1 ha
    exact hs_lt a.1 he
  have hmStar : ∀ a (ha : a ∈ lStar), prev a.1 (hltStar a ha) = some a.2 := by
    intro a ha
    obtain ⟨he, hEq⟩ := (mem_sortedSteps_iff s _ a).1 ha
    rcases a with ⟨d₁, k₁⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
    have hlt' : d₁ < d := hs_lt d₁ he
    change prev d₁ hlt' = some k₁
    rw [hEq, Option.some_get]
  have hleStar : ∀ a ∈ lStar, Sys.le a.1.idx iStar := by
    intro a ha
    obtain ⟨he, _⟩ := (mem_sortedSteps_iff s _ a).1 ha
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_map] at he
    obtain ⟨k, b, hb, hba⟩ := he
    have hb_le : Sys.le b.1.idx (i_k k) := hle_k k b (List.mem_cons_of_mem _ hb)
    rw [← hba]
    exact Sys.le_trans hb_le (hi_k k)
  have hleStar_cons : ∀ k : Fin d.n, ∀ a ∈ (⟨d, k⟩ :: lStar), Sys.le a.1.idx iStar := by
    intro k a ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact hi0
    · exact hleStar a ha'
  have hcovStar : ∀ k : Fin d.n,
      S.pullback (stepRoot Sys iStar (⟨d, k⟩ :: lStar) (hleStar_cons k)) ∈
        J (stepObj Sys iStar (⟨d, k⟩ :: lStar) (hleStar_cons k)) := by
    intro k
    have hsub : List.Sublist (l_k k) lStar := by
      refine sublist_of_subset_pairwise_gt (hp_k k) hpStar ?_
      intro a ha
      have hes : a.1 ∈ s := by
        simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_map]
        exact ⟨k, a, ha, rfl⟩
      refine (mem_sortedSteps_iff s _ a).2 ⟨hes, ?_⟩
      have hget : some ((prev a.1 (hs_lt a.1 hes)).get (hs_some a.1 hes)) = some a.2 := by
        rw [Option.some_get, hm_k k a ha]
      have h2 : (prev a.1 (hs_lt a.1 hes)).get (hs_some a.1 hes) = a.2 := Option.some.inj hget
      cases a
      exact congrArg (Sigma.mk _) h2.symm
    have hnd_cons : (⟨d, k⟩ :: lStar).Nodup :=
      nodup_of_pairwise_gt (List.pairwise_cons.2 ⟨fun a ha ↦ hltStar a ha, hpStar⟩)
    have hroot : stepMap Sys (hi_k k) hnd_cons (.cons_cons ⟨d, k⟩ hsub) (hle_k k) (hleStar_cons k) ≫
        stepRoot Sys (i_k k) (⟨d, k⟩ :: l_k k) (hle_k k) =
        stepRoot Sys iStar (⟨d, k⟩ :: lStar) (hleStar_cons k) :=
      stepMap_root Sys (hi_k k) hnd_cons (.cons_cons ⟨d, k⟩ hsub) (hle_k k) (hleStar_cons k)
    rw [← hroot, Sieve.pullback_comp]
    exact J.pullback_stable _ (hcov_k k)
  let φ : stepObj Sys iStar lStar hleStar ⟶ d.target :=
    stepProj Sys iStar lStar hleStar ≫ Sys.map hi0 ≫ d.mor
  let T : Sieve (stepObj Sys iStar lStar hleStar) :=
    Sieve.ofArrows (fun k : Fin d.n ↦ pullback φ (d.coverMor k))
      (fun k : Fin d.n ↦ pullback.fst φ (d.coverMor k))
  have hT_cov : T ∈ J (stepObj Sys iStar lStar hleStar) := by
    refine J.superset_covering ?_ (J.pullback_stable φ d.isCover)
    intro Z h hh
    obtain ⟨k, u, hu⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
    refine (Sieve.mem_ofArrows_iff _ _ _).2 ⟨k, pullback.lift h u hu, ?_⟩
    exact (pullback.lift_fst h u hu).symm
  have hStar_cov : S.pullback (stepRoot Sys iStar lStar hleStar) ∈
      J (stepObj Sys iStar lStar hleStar) := by
    refine J.transitive hT_cov _ ?_
    intro Z h hh
    obtain ⟨k, v, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
    have h1 : Sieve.pullback (pullback.fst φ (d.coverMor k))
          (Sieve.pullback (stepRoot Sys iStar lStar hleStar) S) =
        Sieve.pullback (stepRoot Sys iStar (⟨d, k⟩ :: lStar) (hleStar_cons k)) S := by
      rw [← Sieve.pullback_comp]
      congr 1
      exact (Category.assoc _ _ _).symm
    change Sieve.pullback (v ≫ pullback.fst φ (d.coverMor k))
      (Sieve.pullback (stepRoot Sys iStar lStar hleStar) S) ∈ J Z
    rw [Sieve.pullback_comp, h1]
    exact J.pullback_stable v (hcovStar k)
  exact hprev iStar lStar hpStar hltStar hmStar hleStar hStar_cov

/-- One-round refinement of `Sys` meeting every demand of `Sys` via well-founded choice on
`Demand Sys`. -/
private def refineAll {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (Sys : InvSystem J X S) :
    Σ' (Sys' : InvSystem J X S) (emb : Sys.Idx → Sys'.Idx)
      (hobj : ∀ i, Sys'.obj (emb i) = Sys.obj i)
      (hle : ∀ i j, Sys'.le (emb i) (emb j) ↔ Sys.le i j),
      (∀ {i j} (hij : Sys.le i j),
        Sys'.map ((hle i j).2 hij) =
          eqToHom (hobj j) ≫ Sys.map hij ≫ eqToHom (hobj i).symm) ∧
      (∀ i, Sys'.root (emb i) = eqToHom (hobj i) ≫ Sys.root i) ∧
      (∀ (d : Demand Sys), ∃ (v : Sys'.Idx) (h : Sys'.le (emb d.idx) v) (k : Fin d.n)
        (a : Sys'.obj v ⟶ d.coverObj k),
        a ≫ d.coverMor k = Sys'.map h ≫ eqToHom (hobj d.idx) ≫ d.mor) := by
  letI : LinearOrder (Demand Sys) := wellLinearOrder (Demand Sys)
  have hwf : WellFounded ((· < ·) : Demand Sys → Demand Sys → Prop) :=
    wellFounded_wellLinearOrder (Demand Sys)
  let choiceOpt : ∀ d : Demand Sys, Option (Fin d.n) :=
    hwf.fix fun d prev ↦
      let P : Fin d.n → Prop := fun k ↦
        ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
          (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
          (hlt : ∀ a ∈ l, a.1 < d)
          (_ : ∀ a (ha : a ∈ l), prev a.1 (hlt a ha) = some a.2)
          (hle : ∀ a ∈ ⟨d, k⟩ :: l, Sys.le a.1.idx i),
          S.pullback (stepRoot Sys i (⟨d, k⟩ :: l) hle) ∉
            J (stepObj Sys i (⟨d, k⟩ :: l) hle)
      if h : ∃ k : Fin d.n, P k then some (Classical.choose h) else none
  have hchoice_spec : ∀ d : Demand Sys,
      ∃ (k : Fin d.n), choiceOpt d = some k ∧
        ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
          (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
          (hlt : ∀ a ∈ l, a.1 < d)
          (_ : ∀ a (ha : a ∈ l), choiceOpt a.1 = some a.2)
          (hle : ∀ a ∈ ⟨d, k⟩ :: l, Sys.le a.1.idx i),
          S.pullback (stepRoot Sys i (⟨d, k⟩ :: l) hle) ∉
            J (stepObj Sys i (⟨d, k⟩ :: l) hle) := by
    intro d
    refine hwf.induction (C := fun d ↦
      ∃ (k : Fin d.n), choiceOpt d = some k ∧
        ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
          (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
          (hlt : ∀ a ∈ l, a.1 < d)
          (_ : ∀ a (ha : a ∈ l), choiceOpt a.1 = some a.2)
          (hle : ∀ a ∈ ⟨d, k⟩ :: l, Sys.le a.1.idx i),
          S.pullback (stepRoot Sys i (⟨d, k⟩ :: l) hle) ∉
            J (stepObj Sys i (⟨d, k⟩ :: l) hle)) d ?_
    intro d ih
    have hprev : ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
        (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
        (hlt : ∀ a ∈ l, a.1 < d)
        (_ : ∀ a (ha : a ∈ l), choiceOpt a.1 = some a.2)
        (hle : ∀ a ∈ l, Sys.le a.1.idx i),
        S.pullback (stepRoot Sys i l hle) ∉ J (stepObj Sys i l hle) := by
      intro i l hp hlt hm hle
      cases l with
      | nil =>
        have hr : stepRoot Sys i [] hle = Sys.root i := by
          dsimp only [stepRoot, stepProj, stepObjProj]
          exact Category.id_comp _
        rw [hr]
        exact Sys.noncov i
      | cons a t =>
        have ha_lt : a.1 < d := hlt a List.mem_cons_self
        obtain ⟨k, hk_eq, hk_spec⟩ := ih a.1 ha_lt
        have ha_eq : a.2 = k := Option.some.inj ((hm a List.mem_cons_self).symm.trans hk_eq)
        cases a with
        | mk d₁ k₁ =>
          dsimp at ha_eq
          subst ha_eq
          exact hk_spec i t (List.pairwise_cons.1 hp).2
            (fun b hb ↦ (List.pairwise_cons.1 hp).1 b hb)
            (fun b hb ↦ hm b (List.mem_cons_of_mem _ hb)) hle
    have hex := exists_branch_preserving_noncov Sys d (fun e _ ↦ choiceOpt e) hprev
    have hfix : choiceOpt d = some (Classical.choose hex) := by
      dsimp only [choiceOpt]
      rw [WellFounded.fix_eq]
      change (if h : _ then some (Classical.choose h) else none) = some (Classical.choose hex)
      split_ifs with h
      · rfl
      · exact (h hex).elim
    exact ⟨Classical.choose hex, hfix, Classical.choose_spec hex⟩
  let choice : ∀ d : Demand Sys, Fin d.n := fun d ↦ (hchoice_spec d).choose
  have hchoice_eq : ∀ d : Demand Sys, choiceOpt d = some (choice d) :=
    fun d ↦ (hchoice_spec d).choose_spec.1
  have hchoice_noncov : ∀ (i : Sys.Idx) (l : List (DemandStep Sys))
      (_ : l.Pairwise (fun x y ↦ y.1 < x.1))
      (_ : ∀ a ∈ l, a.2 = choice a.1)
      (hle : ∀ a ∈ l, Sys.le a.1.idx i),
      S.pullback (stepRoot Sys i l hle) ∉ J (stepObj Sys i l hle) := by
    intro i l hp hm hle
    cases l with
    | nil =>
      have hr : stepRoot Sys i [] hle = Sys.root i := by
        dsimp only [stepRoot, stepProj, stepObjProj]
        exact Category.id_comp _
      rw [hr]
      exact Sys.noncov i
    | cons a t =>
      have ha_eq : a.2 = choice a.1 := hm a List.mem_cons_self
      cases a with
      | mk d₁ k₁ =>
        dsimp at ha_eq
        subst ha_eq
        exact (hchoice_spec d₁).choose_spec.2 i t (List.pairwise_cons.1 hp).2
          (fun b hb ↦ (List.pairwise_cons.1 hp).1 b hb)
          (fun b hb ↦ by rw [hm b (List.mem_cons_of_mem _ hb), hchoice_eq]) hle
  let Idx' : Type (max u v) :=
    { p : Sys.Idx × List (DemandStep Sys) //
      p.2.Pairwise (fun x y ↦ y.1 < x.1) ∧
      (∀ a ∈ p.2, a.2 = choice a.1) ∧
      (∀ a ∈ p.2, Sys.le a.1.idx p.1) }
  let le' : Idx' → Idx' → Prop := fun p q ↦ Sys.le p.1.1 q.1.1 ∧ List.Sublist p.1.2 q.1.2
  have hle'_refl : ∀ p : Idx', le' p p := fun p ↦ ⟨Sys.le_refl p.1.1, List.Sublist.refl p.1.2⟩
  have hle'_trans : ∀ {p q r : Idx'}, le' p q → le' q r → le' p r :=
    fun hpq hqr ↦ ⟨Sys.le_trans hpq.1 hqr.1, hpq.2.trans hqr.2⟩
  let emb : Sys.Idx → Idx' := fun i ↦
    ⟨(i, []), List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  have hnonempty' : Nonempty Idx' := ⟨emb (Classical.choice Sys.nonempty)⟩
  have hdirected' : ∀ p q : Idx', ∃ r : Idx', le' p r ∧ le' q r := by
    intro p q
    obtain ⟨k, hpk, hqk⟩ := Sys.directed p.1.1 q.1.1
    let s : Finset (Demand Sys) :=
      (p.1.2.map Sigma.fst).toFinset ∪ (q.1.2.map Sigma.fst).toFinset
    let l : List (DemandStep Sys) := sortedSteps s (fun d _ ↦ choice d)
    have hpl : l.Pairwise (fun x y ↦ y.1 < x.1) := pairwise_sortedSteps s _
    have hml : ∀ a ∈ l, a.2 = choice a.1 := by
      intro a ha
      obtain ⟨_, hEq⟩ := (mem_sortedSteps_iff s _ a).1 ha
      rcases a with ⟨d₁, k₁⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
      exact hEq
    have hlel : ∀ a ∈ l, Sys.le a.1.idx k := by
      intro a ha
      obtain ⟨hs, _⟩ := (mem_sortedSteps_iff s _ a).1 ha
      rcases Finset.mem_union.1 hs with hp' | hq'
      · simp only [List.mem_toFinset, List.mem_map] at hp'
        obtain ⟨b, hb, hba⟩ := hp'
        rw [← hba]
        exact Sys.le_trans (p.2.2.2 b hb) hpk
      · simp only [List.mem_toFinset, List.mem_map] at hq'
        obtain ⟨b, hb, hba⟩ := hq'
        rw [← hba]
        exact Sys.le_trans (q.2.2.2 b hb) hqk
    let r : Idx' := ⟨(k, l), hpl, hml, hlel⟩
    refine ⟨r, ⟨hpk, sublist_of_subset_pairwise_gt p.2.1 hpl ?_⟩,
      ⟨hqk, sublist_of_subset_pairwise_gt q.2.1 hpl ?_⟩⟩
    · intro a ha
      show a ∈ sortedSteps s (fun d _ ↦ choice d)
      refine (mem_sortedSteps_iff s _ a).2
        ⟨Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)), ?_⟩
      cases a with
      | mk d₁ k₁ =>
        exact congrArg (Sigma.mk d₁) (p.2.2.1 ⟨d₁, k₁⟩ ha)
    · intro a ha
      show a ∈ sortedSteps s (fun d _ ↦ choice d)
      refine (mem_sortedSteps_iff s _ a).2
        ⟨Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)), ?_⟩
      cases a with
      | mk d₁ k₁ =>
        exact congrArg (Sigma.mk d₁) (q.2.2.1 ⟨d₁, k₁⟩ ha)
  let Sys' : InvSystem J X S :=
    { Idx := Idx'
      le := le'
      le_refl := hle'_refl
      le_trans := hle'_trans
      nonempty := hnonempty'
      directed := hdirected'
      obj := fun p ↦ stepObj Sys p.1.1 p.1.2 p.2.2.2
      map := fun {p q} hpq ↦ stepMap Sys hpq.1 (nodup_of_pairwise_gt q.2.1) hpq.2 _ _
      map_id := fun p ↦ stepMap_refl Sys (nodup_of_pairwise_gt p.2.1) _ _
      map_comp := fun {p q r} hpq hqr ↦
        stepMap_comp Sys hpq.1 hqr.1 (nodup_of_pairwise_gt q.2.1) (nodup_of_pairwise_gt r.2.1)
          hpq.2 hqr.2 _ _ _
      root := fun p ↦ stepRoot Sys p.1.1 p.1.2 p.2.2.2
      map_root := fun {p q} hpq ↦ stepMap_root Sys hpq.1 (nodup_of_pairwise_gt q.2.1) hpq.2 _ _
      noncov := fun p ↦ hchoice_noncov p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 }
  refine ⟨Sys', emb, fun _ ↦ rfl, fun i j ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, .slnil⟩⟩,
    fun hij ↦ by
      change Sys.map hij = 𝟙 _ ≫ Sys.map hij ≫ 𝟙 _
      simp,
    fun i ↦ by
      change 𝟙 _ ≫ Sys.root i = 𝟙 _ ≫ Sys.root i
      rfl,
    fun d ↦ ?_⟩
  let v : Idx' :=
    ⟨(d.idx, [⟨d, choice d⟩]), List.pairwise_singleton _ _,
      fun a ha ↦ by
        cases List.mem_singleton.1 ha
        rfl,
      fun a ha ↦ by
        cases List.mem_singleton.1 ha
        exact Sys.le_refl d.idx⟩
  have hv : Sys'.le (emb d.idx) v := ⟨Sys.le_refl d.idx, List.nil_sublist _⟩
  refine ⟨v, hv, choice d, pullback.snd _ _, ?_⟩
  have hcond := (pullback.condition (f := stepProj Sys d.idx []
      (fun _ h ↦ (List.not_mem_nil h).elim) ≫ Sys.map (Sys.le_refl d.idx) ≫ d.mor)
    (g := d.coverMor (choice d))).symm
  change pullback.snd _ _ ≫ d.coverMor (choice d) =
    (pullback.fst _ _ ≫ Sys.map (Sys.le_refl d.idx)) ≫ 𝟙 _ ≫ d.mor
  rw [Category.id_comp, Category.assoc]
  exact hcond.trans (by
    change pullback.fst _ _ ≫ 𝟙 _ ≫ Sys.map (Sys.le_refl d.idx) ≫ d.mor = _
    rw [Category.id_comp])

/-! ### Countable iteration (`ω` rounds) and `Point.ofIsCofiltered` -/

private def iterStage {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : ℕ → InvSystem J X S
  | 0 =>
    { Idx := PUnit.{max u v + 1}
      le := fun _ _ ↦ True
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ ↦ trivial
      nonempty := ⟨PUnit.unit⟩
      directed := fun _ _ ↦ ⟨PUnit.unit, trivial, trivial⟩
      obj := fun _ ↦ X
      map := fun _ ↦ 𝟙 X
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ Category.id_comp (𝟙 X)
      root := fun _ ↦ 𝟙 X
      map_root := fun _ ↦ Category.id_comp (𝟙 X)
      noncov := fun _ ↦ by simpa using hS }
  | n + 1 => (refineAll (iterStage hS n)).1

private def iterEmb {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (n : ℕ) : (iterStage hS n).Idx → (iterStage hS (n + 1)).Idx :=
  (refineAll (iterStage hS n)).2.1

private theorem iterEmb_obj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (n : ℕ) (i : (iterStage hS n).Idx) :
    (iterStage hS (n + 1)).obj (iterEmb hS n i) = (iterStage hS n).obj i :=
  (refineAll (iterStage hS n)).2.2.1 i

private theorem iterEmb_le_iff {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (n : ℕ) (i j : (iterStage hS n).Idx) :
    (iterStage hS (n + 1)).le (iterEmb hS n i) (iterEmb hS n j) ↔
      (iterStage hS n).le i j :=
  (refineAll (iterStage hS n)).2.2.2.1 i j

private theorem iterEmb_map {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (n : ℕ) {i j : (iterStage hS n).Idx}
    (hij : (iterStage hS n).le i j) :
    (iterStage hS (n + 1)).map ((iterEmb_le_iff hS n i j).2 hij) =
      eqToHom (iterEmb_obj hS n j) ≫ (iterStage hS n).map hij ≫
        eqToHom (iterEmb_obj hS n i).symm :=
  (refineAll (iterStage hS n)).2.2.2.2.1 hij

private theorem iterEmb_root {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (n : ℕ) (i : (iterStage hS n).Idx) :
    (iterStage hS (n + 1)).root (iterEmb hS n i) =
      eqToHom (iterEmb_obj hS n i) ≫ (iterStage hS n).root i :=
  (refineAll (iterStage hS n)).2.2.2.2.2.1 i

private def iterLift {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) (i : (iterStage hS m).Idx) :
    (iterStage hS n).Idx :=
  Nat.leRec (motive := fun k _ ↦ (iterStage hS k).Idx) i
    (fun {_} _ x ↦ iterEmb hS _ x) hmn

private theorem iterLift_refl {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (m : ℕ) (i : (iterStage hS m).Idx) :
    iterLift hS (le_refl m) i = i := by
  simp [iterLift]

private theorem iterLift_succ {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) (i : (iterStage hS m).Idx) :
    iterLift hS (Nat.le_succ_of_le hmn) i = iterEmb hS n (iterLift hS hmn i) :=
  Nat.leRec_succ (motive := fun k _ ↦ (iterStage hS k).Idx) i
    (fun {_} _ x ↦ iterEmb hS _ x) hmn

private theorem iterLift_trans {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (i : (iterStage hS m).Idx) :
    iterLift hS hnk (iterLift hS hmn i) = iterLift hS (le_trans hmn hnk) i := by
  induction hnk with
  | refl => rw [iterLift_refl]
  | @step r hnr ih =>
    rw [iterLift_succ hS hnr, iterLift_succ hS (le_trans hmn hnr), ih]

private theorem iterLift_obj {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) (i : (iterStage hS m).Idx) :
    (iterStage hS n).obj (iterLift hS hmn i) = (iterStage hS m).obj i := by
  induction hmn with
  | refl => rw [iterLift_refl]
  | @step r hmr ih =>
    rw [iterLift_succ hS hmr, iterEmb_obj, ih]

private theorem iterLift_le_iff {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) (i j : (iterStage hS m).Idx) :
    (iterStage hS n).le (iterLift hS hmn i) (iterLift hS hmn j) ↔
      (iterStage hS m).le i j := by
  induction hmn with
  | refl => simp [iterLift_refl]
  | @step r hmr ih =>
    rw [iterLift_succ hS hmr, iterLift_succ hS hmr, iterEmb_le_iff, ih]

private theorem iterLift_map {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) {i j : (iterStage hS m).Idx}
    (hij : (iterStage hS m).le i j) :
    (iterStage hS n).map ((iterLift_le_iff hS hmn i j).2 hij) =
      eqToHom (iterLift_obj hS hmn j) ≫ (iterStage hS m).map hij ≫
        eqToHom (iterLift_obj hS hmn i).symm := by
  induction hmn with
  | refl =>
    have htr := invSystem_map_congr (iterStage hS m)
      (iterLift_refl hS m i).symm (iterLift_refl hS m j).symm hij
      ((iterLift_le_iff hS (le_refl m) i j).2 hij)
    simpa using htr
  | @step r hmr ih =>
    have hr := iterEmb_map hS r ((iterLift_le_iff hS hmr i j).2 hij)
    rw [ih] at hr
    have htr := invSystem_map_congr (iterStage hS (r + 1))
      (iterLift_succ hS hmr i).symm (iterLift_succ hS hmr j).symm
      ((iterEmb_le_iff hS r _ _).2 ((iterLift_le_iff hS hmr i j).2 hij))
      ((iterLift_le_iff hS (Nat.le_succ_of_le hmr) i j).2 hij)
    rw [htr, hr]
    simp

private theorem iterLift_root {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {m n : ℕ} (hmn : m ≤ n) (i : (iterStage hS m).Idx) :
    (iterStage hS n).root (iterLift hS hmn i) =
      eqToHom (iterLift_obj hS hmn i) ≫ (iterStage hS m).root i := by
  induction hmn with
  | refl =>
    have htr := invSystem_root_congr (iterStage hS m) (iterLift_refl hS m i).symm
    simpa using htr
  | @step r hmr ih =>
    have hr := iterEmb_root hS r (iterLift hS hmr i)
    rw [ih] at hr
    have htr := invSystem_root_congr (iterStage hS (r + 1)) (iterLift_succ hS hmr i).symm
    rw [htr, hr]
    simp

/-- The directed preorder obtained as the union of all `ω` refinement stages. -/
private abbrev OmegaIdx {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : Type (max u v) :=
  Σ n : ℕ, (iterStage hS n).Idx

private def omegaLe {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) (p q : OmegaIdx hS) : Prop :=
  (iterStage hS (max p.1 q.1)).le
    (iterLift hS (le_max_left p.1 q.1) p.2)
    (iterLift hS (le_max_right p.1 q.1) q.2)

private theorem omegaLe_iff_at {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {p q : OmegaIdx hS} {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    omegaLe hS p q ↔
      (iterStage hS k).le (iterLift hS hp p.2) (iterLift hS hq q.2) := by
  have hm : max p.1 q.1 ≤ k := max_le hp hq
  rw [omegaLe, ← iterLift_le_iff hS hm, iterLift_trans, iterLift_trans]

private local instance omegaPreorder {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : Preorder (OmegaIdx hS) where
  le := omegaLe hS
  le_refl p := (omegaLe_iff_at hS (le_refl p.1) (le_refl p.1)).2 ((iterStage hS p.1).le_refl _)
  le_trans p q r hpq hqr := by
    let k := max p.1 (max q.1 r.1)
    have hp : p.1 ≤ k := le_max_left _ _
    have hq : q.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr : r.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [omegaLe_iff_at hS hp hr]
    exact (iterStage hS k).le_trans ((omegaLe_iff_at hS hp hq).1 hpq)
      ((omegaLe_iff_at hS hq hr).1 hqr)

private local instance omegaIsDirected {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : IsDirected (OmegaIdx hS) (· ≤ ·) where
  directed p q := by
    let k := max p.1 q.1
    obtain ⟨u, hpu, hqu⟩ := (iterStage hS k).directed
      (iterLift hS (le_max_left p.1 q.1) p.2) (iterLift hS (le_max_right p.1 q.1) q.2)
    refine ⟨⟨k, u⟩, ?_, ?_⟩
    · rw [show (p ≤ ⟨k, u⟩) ↔ omegaLe hS p ⟨k, u⟩ from Iff.rfl,
        omegaLe_iff_at hS (le_max_left p.1 q.1) (le_refl k), iterLift_refl]
      exact hpu
    · rw [show (q ≤ ⟨k, u⟩) ↔ omegaLe hS q ⟨k, u⟩ from Iff.rfl,
        omegaLe_iff_at hS (le_max_right p.1 q.1) (le_refl k), iterLift_refl]
      exact hqu

private local instance omegaNonempty {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : Nonempty (OmegaIdx hS) :=
  ⟨⟨0, PUnit.unit⟩⟩

private local instance omegaIsFiltered {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : CategoryTheory.IsFiltered (OmegaIdx hS) where
  cocone_objs p q :=
    let ⟨r, hp, hq⟩ := (omegaIsDirected hS).directed p q
    ⟨r, homOfLE hp, homOfLE hq, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := omegaNonempty hS

private local instance omegaOpInitiallySmall {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : InitiallySmall.{max u v} (OmegaIdx hS)ᵒᵖ :=
  initiallySmall_of_essentiallySmall _

private def omegaMap {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {p q : OmegaIdx hS} (h : omegaLe hS p q) :
    (iterStage hS q.1).obj q.2 ⟶ (iterStage hS p.1).obj p.2 :=
  eqToHom (iterLift_obj hS (le_max_right p.1 q.1) q.2).symm ≫
    (iterStage hS (max p.1 q.1)).map h ≫
    eqToHom (iterLift_obj hS (le_max_left p.1 q.1) p.2)

private theorem omegaMap_eq_at {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {p q : OmegaIdx hS} (h : omegaLe hS p q)
    {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    omegaMap hS h =
      eqToHom (iterLift_obj hS hq q.2).symm ≫
        (iterStage hS k).map ((omegaLe_iff_at hS hp hq).1 h) ≫
        eqToHom (iterLift_obj hS hp p.2) := by
  have hm : max p.1 q.1 ≤ k := max_le hp hq
  have hlm := iterLift_map hS hm h
  have htr := invSystem_map_congr (iterStage hS k)
    (iterLift_trans hS (le_max_left p.1 q.1) hm p.2)
    (iterLift_trans hS (le_max_right p.1 q.1) hm q.2)
    ((iterLift_le_iff hS hm _ _).2 h)
    ((omegaLe_iff_at hS hp hq).1 h)
  rw [htr, hlm]
  simp [omegaMap]

private def omegaFunctor {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) : (OmegaIdx hS)ᵒᵖ ⥤ C where
  obj p := (iterStage hS p.unop.1).obj p.unop.2
  map {q p} f := omegaMap hS (leOfHom f.unop)
  map_id p := by
    rw [omegaMap_eq_at hS (le_refl p.unop) (le_refl p.unop.1) (le_refl p.unop.1)]
    have hmap : (iterStage hS p.unop.1).map
        ((omegaLe_iff_at hS (le_refl p.unop.1) (le_refl p.unop.1)).1 (le_refl p.unop)) =
        𝟙 _ := (iterStage hS p.unop.1).map_id _
    rw [hmap]
    simp
  map_comp {r q p} g f := by
    let k := max p.unop.1 (max q.unop.1 r.unop.1)
    have hp : p.unop.1 ≤ k := le_max_left _ _
    have hq : q.unop.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr : r.unop.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [omegaMap_eq_at hS (leOfHom g.unop) hq hr,
      omegaMap_eq_at hS (leOfHom f.unop) hp hq,
      omegaMap_eq_at hS (leOfHom (g ≫ f).unop) hp hr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((iterStage hS k).map _), (iterStage hS k).map_comp]

private theorem omegaMap_root {J : GrothendieckTopology C} {X : C} {S : Sieve X}
    (hS : S ∉ J X) {p q : OmegaIdx hS} (h : omegaLe hS p q) :
    omegaMap hS h ≫ (iterStage hS p.1).root p.2 = (iterStage hS q.1).root q.2 := by
  dsimp only [omegaMap]
  have hle : (iterStage hS (max p.1 q.1)).le
      (iterLift hS (le_max_left p.1 q.1) p.2) (iterLift hS (le_max_right p.1 q.1) q.2) := h
  have hrp : eqToHom (iterLift_obj hS (le_max_left p.1 q.1) p.2) ≫
      (iterStage hS p.1).root p.2 =
      (iterStage hS (max p.1 q.1)).root (iterLift hS (le_max_left p.1 q.1) p.2) :=
    (iterLift_root hS (le_max_left p.1 q.1) p.2).symm
  rw [Category.assoc, Category.assoc, hrp]
  change eqToHom _ ≫ (iterStage hS (max p.1 q.1)).map hle ≫
      (iterStage hS (max p.1 q.1)).root (iterLift hS (le_max_left p.1 q.1) p.2) = _
  rw [(iterStage hS (max p.1 q.1)).map_root, iterLift_root hS (le_max_right p.1 q.1) q.2]
  simp

private theorem omegaFunctor_covers {J : GrothendieckTopology C} (hJ : HasFiniteCovers J)
    {X : C} {S : Sieve X} (hS : S ∉ J X) :
    ∀ ⦃W : C⦄ (R : Sieve W) (_ : R ∈ J W) ⦃u : (OmegaIdx hS)ᵒᵖ⦄
      (f : (omegaFunctor hS).obj u ⟶ W),
      ∃ (Y : C) (g : Y ⟶ W) (_ : R g) (v : (OmegaIdx hS)ᵒᵖ) (q : v ⟶ u)
        (a : (omegaFunctor hS).obj v ⟶ Y),
        a ≫ g = (omegaFunctor hS).map q ≫ f := by
  intro W R hR u f
  obtain ⟨n, Y, cov, hcov, hsub⟩ := hJ R hR
  let d : Demand (iterStage hS u.unop.1) :=
    { idx := u.unop.2
      target := W
      mor := f
      n := n
      coverObj := Y
      coverMor := cov
      isCover := hcov }
  obtain ⟨v₁, hv₁, k, a, ha⟩ := (refineAll (iterStage hS u.unop.1)).2.2.2.2.2.2 d
  let v₁' : (iterStage hS (u.unop.1 + 1)).Idx := v₁
  have hv₁' : (iterStage hS (u.unop.1 + 1)).le (iterEmb hS u.unop.1 u.unop.2) v₁' := hv₁
  let v : OmegaIdx hS := ⟨u.unop.1 + 1, v₁'⟩
  have hlift_u : iterLift hS (Nat.le_succ u.unop.1) u.unop.2 = iterEmb hS u.unop.1 u.unop.2 := by
    rw [iterLift_succ hS (le_refl _), iterLift_refl]
  have huv : u.unop ≤ v := by
    rw [show (u.unop ≤ v) ↔ omegaLe hS u.unop v from Iff.rfl,
      omegaLe_iff_at hS (Nat.le_succ u.unop.1) (le_refl _), hlift_u, iterLift_refl]
    exact hv₁'
  refine ⟨Y k, cov k, hsub k, op v, (homOfLE huv).op, a, ?_⟩
  change a ≫ cov k = omegaMap hS huv ≫ f
  rw [omegaMap_eq_at hS huv (Nat.le_succ u.unop.1) (le_refl (u.unop.1 + 1))]
  have htr' := invSystem_map_congr (iterStage hS (u.unop.1 + 1))
    hlift_u.symm (iterLift_refl hS (u.unop.1 + 1) v₁').symm hv₁'
    ((omegaLe_iff_at hS (Nat.le_succ u.unop.1) (le_refl _)).1 huv)
  rw [htr']
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ha.trans (Category.assoc _ _ _).symm

/-! ### Deligne's separating point and completeness theorem -/

/-- Given a finite-cover Grothendieck topology `J` on a category `C` with pullbacks and a
non-covering sieve `S ∉ J X`, this is the point of `(C, J)` constructed from the `ω`-iterated
directed pullback system separating `S` from `⊤`. -/
def deligneSeparatingPoint {J : GrothendieckTopology C} (hJ : HasFiniteCovers J)
    {X : C} (S : Sieve X) (hS : S ∉ J X) : Point.{max u v} J :=
  Point.ofIsCofiltered.{max u v} (omegaFunctor hS) (omegaFunctor_covers hJ hS)

/-- The canonical element `[𝟙 X]` in the fiber of `deligneSeparatingPoint hJ S hS` at `X`. -/
def deligneSeparatingElement {J : GrothendieckTopology C} (hJ : HasFiniteCovers J)
    {X : C} (S : Sieve X) (hS : S ∉ J X) :
    (deligneSeparatingPoint hJ S hS).fiber.obj X :=
  Point.ofIsCofiltered.fiberMk.{max u v} (p := omegaFunctor hS)
    (U := op ⟨0, PUnit.unit⟩) (𝟙 X)

/-- The canonical element `deligneSeparatingElement hJ S hS` does not lie in the image of any
morphism belonging to the non-covering sieve `S`. -/
theorem deligneSeparatingElement_notMem_image {J : GrothendieckTopology C}
    (hJ : HasFiniteCovers J) {X : C} (S : Sieve X) (hS : S ∉ J X)
    ⦃Y : C⦄ (g : Y ⟶ X) (hg : S g) (y : (deligneSeparatingPoint hJ S hS).fiber.obj Y) :
    (deligneSeparatingPoint hJ S hS).fiber.map g y ≠ deligneSeparatingElement hJ S hS := by
  intro heq
  change (Point.ofIsCofiltered.fiber.{max u v} (omegaFunctor hS)).obj Y at y
  obtain ⟨u, h, rfl⟩ :=
    Point.ofIsCofiltered.fiberMk_jointly_surjective.{max u v} (p := omegaFunctor hS) y
  let u0 : OmegaIdx hS := ⟨0, (PUnit.unit : (iterStage hS 0).Idx)⟩
  let id0 : (omegaFunctor hS).obj (op u0) ⟶ X := 𝟙 X
  change (Point.ofIsCofiltered.fiber.{max u v} (omegaFunctor hS)).map g
      (Point.ofIsCofiltered.fiberMk.{max u v} h) =
    Point.ofIsCofiltered.fiberMk.{max u v} (p := omegaFunctor hS) (U := op u0) id0 at heq
  rw [Point.ofIsCofiltered.fiber_map_fiberMk] at heq
  obtain ⟨v, huv, h0v⟩ := (omegaIsDirected hS).directed u.unop u0
  have heq' : Point.ofIsCofiltered.fiberMk.{max u v} (p := omegaFunctor hS) (U := op v)
        ((omegaFunctor hS).map (homOfLE huv).op ≫ (h ≫ g)) =
      Point.ofIsCofiltered.fiberMk.{max u v} (p := omegaFunctor hS) (U := op v)
        ((omegaFunctor hS).map (homOfLE h0v).op ≫ id0) := by
    rw [Point.ofIsCofiltered.fiberMk_map_comp, Point.ofIsCofiltered.fiberMk_map_comp]
    exact heq
  obtain ⟨w, q, hq⟩ :=
    Point.ofIsCofiltered.exists_of_fiberMk_eq_fiberMk.{max u v} (p := omegaFunctor hS) heq'
  have h0w : u0 ≤ w.unop := le_trans h0v (leOfHom q.unop)
  have hroot : (omegaFunctor hS).map q ≫ (omegaFunctor hS).map (homOfLE h0v).op ≫ id0 =
      (iterStage hS w.unop.1).root w.unop.2 := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact omegaMap_root hS h0w
  rw [hroot] at hq
  have hmem : S ((iterStage hS w.unop.1).root w.unop.2) := by
    rw [← hq, ← Category.assoc, ← Category.assoc]
    exact S.downward_closed hg _
  have htop : S.pullback ((iterStage hS w.unop.1).root w.unop.2) = ⊤ := by
    ext Z f
    simp only [Sieve.pullback_apply, Sieve.top_apply, iff_true]
    exact S.downward_closed hmem f
  exact (iterStage hS w.unop.1).noncov w.unop.2 (htop ▸ J.top_mem _)

/-- The `(max u v)`-small conservative family of Deligne separating points indexed by all pairs
`(X, S)` of an object `X : C` and a non-covering sieve `S ∉ J X`. -/
def deligneConservativeFamily {J : GrothendieckTopology C} (hJ : HasFiniteCovers J) :
    ObjectProperty (Point.{max u v} J) :=
  ObjectProperty.ofObj (fun s : (Σ X : C, { S : Sieve X // S ∉ J X }) ↦
    deligneSeparatingPoint hJ s.2.1 s.2.2)

instance small_deligneConservativeFamily {J : GrothendieckTopology C} (hJ : HasFiniteCovers J) :
    ObjectProperty.Small.{max u v} (deligneConservativeFamily hJ) := by
  dsimp only [deligneConservativeFamily]
  infer_instance

/-- The family `deligneConservativeFamily hJ` is conservative (SGA 4 IV 6.5 (a) via
`ObjectProperty.IsConservativeFamilyOfPoints.mk'`). -/
theorem isConservativeFamilyOfPoints_deligneConservativeFamily
    {J : GrothendieckTopology C} (hJ : HasFiniteCovers J) :
    (deligneConservativeFamily hJ).IsConservativeFamilyOfPoints := by
  refine ObjectProperty.IsConservativeFamilyOfPoints.mk' fun X S hsurj ↦ ?_
  by_contra hS
  let idx : Σ X : C, { S : Sieve X // S ∉ J X } := ⟨X, ⟨S, hS⟩⟩
  let Φ : (deligneConservativeFamily hJ).FullSubcategory :=
    ⟨deligneSeparatingPoint hJ S hS, ObjectProperty.ofObj_apply _ idx⟩
  obtain ⟨Y, g, hg, y, hy⟩ := hsurj Φ (deligneSeparatingElement hJ S hS)
  exact deligneSeparatingElement_notMem_image hJ S hS g hg y hy

/-- **Deligne's completeness theorem for finite-cover sites** (SGA 4 VI, Deligne's appendix;
Stacks Project Tag `00YQ`; cited in HTT Remark 6.5.4.7): every category with pullbacks equipped
with a finite-cover Grothendieck topology has enough points. -/
theorem hasEnoughPoints_of_hasFiniteCovers {J : GrothendieckTopology C}
    (hJ : HasFiniteCovers J) :
    GrothendieckTopology.HasEnoughPoints.{max u v} J where
  exists_objectProperty :=
    ⟨deligneConservativeFamily hJ, inferInstance,
      isConservativeFamilyOfPoints_deligneConservativeFamily hJ⟩

/-- **Deligne's completeness theorem for coherent sites**: every precoherent category with
pullbacks equipped with its coherent Grothendieck topology has enough points. -/
theorem hasEnoughPoints_coherentTopology [Precoherent C] :
    GrothendieckTopology.HasEnoughPoints.{max u v} (coherentTopology C) :=
  hasEnoughPoints_of_hasFiniteCovers hasFiniteCovers_coherentTopology

end DeligneConstruction

/-! ### Finite-cover topology on compact opens of a quasi-separated / coherent space -/

section CompactOpenSite

variable (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]

private local instance hasPullbacks_compactOpen : HasPullbacks (CompactOpen X) := by
  refine @hasPullbacks_of_hasLimit_cospan (CompactOpen X) _ fun {U V W} f g ↦ ?_
  refine HasLimit.mk ⟨PullbackCone.mk (W := U ⊓ V) (homOfLE inf_le_left) (homOfLE inf_le_right)
    (Subsingleton.elim _ _), PullbackCone.IsLimit.mk _ (fun s ↦ homOfLE
      (le_inf (leOfHom s.fst) (leOfHom s.snd))) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩

/-- The Grothendieck topology on the poset `CompactOpen X` of compact open subsets of a
quasi-separated topological space `X`: a sieve `S` on `U` is covering iff its arrows jointly cover
every point of `U`. -/
@[expose] def compactOpenTopology : GrothendieckTopology (CompactOpen X) where
  sieves U := { S : Sieve U |
    ∀ x ∈ (U.1 : Set X), ∃ (V : CompactOpen X) (f : V ⟶ U), S f ∧ x ∈ (V.1 : Set X) }
  top_mem' U x hx := ⟨U, 𝟙 U, trivial, hx⟩
  pullback_stable' U V S f hS x hx := by
    obtain ⟨W, g, hg, hxW⟩ := hS x (leOfHom f hx)
    refine ⟨V ⊓ W, homOfLE inf_le_left, ?_, ⟨hx, hxW⟩⟩
    change S (homOfLE inf_le_left ≫ f)
    have hle : V ⊓ W ≤ W := inf_le_right
    have hcomp : homOfLE inf_le_left ≫ f = homOfLE hle ≫ g := Subsingleton.elim _ _
    rw [hcomp]
    exact S.downward_closed hg _
  transitive' U S hS R hR x hx := by
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    obtain ⟨W, g, hg, hxW⟩ := hR hf x hxV
    exact ⟨W, g ≫ f, hg, hxW⟩

/-- Because every object of `CompactOpen X` is compact, every covering sieve of
`compactOpenTopology X` contains a finite covering family. -/
theorem hasFiniteCovers_compactOpenTopology :
    HasFiniteCovers (compactOpenTopology X) := by
  intro U R hR
  let ι := { p : Σ V : CompactOpen X, V ⟶ U // R p.2 }
  have hcover : (U.1 : Set X) ⊆ ⋃ i : ι, (i.1.1.1 : Set X) := by
    intro x hx
    obtain ⟨V, f, hf, hxV⟩ := hR x hx
    exact Set.mem_iUnion.2 ⟨⟨⟨V, f⟩, hf⟩, hxV⟩
  obtain ⟨t, ht⟩ := U.2.elim_finite_subcover (fun i : ι ↦ (i.1.1.1 : Set X))
    (fun i ↦ i.1.1.1.isOpen) hcover
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨t.card, fun k ↦ (e k).1.1.1, fun k ↦ (e k).1.1.2, ?_, fun k ↦ (e k).1.2⟩
  intro x hx
  have hx' := ht hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨i, hi, hxi⟩ := hx'
  refine ⟨i.1.1, i.1.2, ?_, hxi⟩
  refine (Sieve.mem_ofArrows_iff _ _ _).2 ⟨e.symm ⟨i, hi⟩, eqToHom (by simp), Subsingleton.elim _ _⟩

/-- Applying Deligne's completeness theorem to the finite-cover site `CompactOpen X` of any
quasi-separated topological space `X`. -/
theorem hasEnoughPoints_compactOpenTopology :
    GrothendieckTopology.HasEnoughPoints.{u} (compactOpenTopology X) :=
  hasEnoughPoints_of_hasFiniteCovers (hasFiniteCovers_compactOpenTopology X)

end CompactOpenSite

/-! ### Classical vs `∞`-categorical enough-points dichotomy (HTT Remark 6.5.4.7) -/

section Remark6547Contrast

/-- Universe-lifting preserves `QuasiSeparatedSpace`. -/
theorem quasiSeparatedSpace_ulift {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] : QuasiSeparatedSpace (ULift.{v} X) := by
  let e : ULift.{v} X ≃ₜ X := Homeomorph.ulift
  refine ⟨fun U V hUo hUc hVo hVc ↦ ?_⟩
  have h1 : IsCompact (e '' U ∩ e '' V) :=
    QuasiSeparatedSpace.inter_isCompact _ _ (e.isOpenMap U hUo) (hUc.image e.continuous)
      (e.isOpenMap V hVo) (hVc.image e.continuous)
  have h2 : U ∩ V = e.symm '' (e '' U ∩ e '' V) := by
    ext ⟨x⟩
    simp [e]
  rw [h2]
  exact h1.image e.symm.continuous

/-- Universe-lifting preserves `PrespectralSpace`. -/
theorem prespectralSpace_ulift {X : Type u} [TopologicalSpace X]
    [PrespectralSpace X] : PrespectralSpace (ULift.{v} X) := by
  let e : ULift.{v} X ≃ₜ X := Homeomorph.ulift
  refine ⟨TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ hU.1) (fun x U hx hUo ↦ ?_)⟩
  have hbasis := PrespectralSpace.isTopologicalBasis (X := X)
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
    hbasis.exists_subset_of_mem_open (Set.mem_image_of_mem e hx) (e.isOpenMap U hUo)
  refine ⟨e.symm '' V, ⟨e.symm.isOpenMap V hVo, hVc.image e.symm.continuous⟩, ?_, ?_⟩
  · exact ⟨e x, hxV, e.symm_apply_apply x⟩
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hzw⟩ := hVU hz
    have hwy : e.symm z = w := by rw [← hzw, e.symm_apply_apply]
    rwa [hwy]

/-- **HTT Remark 6.5.4.7 (classical vs `∞`-categorical Deligne dichotomy).**
Let `X = ULift (ThreePointSpace.Sequences.{u})` be the coherent topological space of
HTT Counterexample 6.5.4.5. Then:
1. `X` is a coherent topological space (`CompactSpace`, `QuasiSeparatedSpace`, `PrespectralSpace`);
2. Its ordinary compact-open site `(CompactOpen X, compactOpenTopology X)` has enough points by
   Deligne's completeness theorem (`hasEnoughPoints_compactOpenTopology`), and its full open-set
   site `(Opens X, Opens.grothendieckTopology X)` has enough points;
3. Every `∞`-topos with enough points is hypercomplete (`HasEnoughPoints.hypercompletion_eq_top`);
4. Yet the `∞`-topos `Shv(X)` of space-valued sheaves on `X` is **not** hypercomplete and does
   **not** have enough points, witnessing the failure of Deligne's completeness theorem in the
   `∞`-categorical context. -/
theorem deligneFailure_coherentSpace_sequences :
    let X : Type (u + 1) := ULift.{u + 1} ThreePointSpace.Sequences.{u}
    CompactSpace X ∧ QuasiSeparatedSpace X ∧ PrespectralSpace X ∧
    (letI : QuasiSeparatedSpace X := quasiSeparatedSpace_ulift;
      GrothendieckTopology.HasEnoughPoints.{u + 1} (compactOpenTopology X)) ∧
    GrothendieckTopology.HasEnoughPoints.{u + 1} (Opens.grothendieckTopology X) ∧
    (∀ (Y : SSet.{u + 1}) [Y.Quasicategory],
      HigherToposTheory.HasEnoughPoints Y → hypercompletion Y = ⊤) ∧
    hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≠ ⊤ ∧
    ¬ HigherToposTheory.HasEnoughPoints (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  letI : QuasiSeparatedSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    quasiSeparatedSpace_ulift
  letI : PrespectralSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    prespectralSpace_ulift
  ⟨inferInstance, inferInstance, inferInstance,
    hasEnoughPoints_compactOpenTopology _,
    inferInstance,
    fun _ _ h ↦ h.hypercompletion_eq_top,
    hypercompletion_sheavesOfSpace_sequences_ne_top,
    not_hasEnoughPoints_sheavesOfSpace_sequences⟩

end Remark6547Contrast

end HigherToposTheory.EnoughPointsHypercompleteness
