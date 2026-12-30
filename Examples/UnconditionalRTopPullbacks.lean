module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.RTopPullbacks.UnconditionalRTopPullbacks
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.Order.Hom.CompleteLattice

/-!
# Moving example for unconditional HTT Proposition 6.3.4.6 (`RTop` admits pullbacks)

Let `C = nerve (Set Bool)` (the 4-element Boolean lattice) and `D = nerve (Set Unit)` (the
2-element lattice). For each `b : Bool`, the membership map `memAt b : Set Bool →o Set Unit`
sending `s ↦ { _ : Unit | b ∈ s }` preserves all greatest lower bounds, so `nerveMap` yields a
left exact functor `evalSiteMap b : C ⟶ D` and hence a geometric morphism
`evalGeometricMorphism b : GeometricMorphism.{0, 1} (printedPresheaves D) (printedPresheaves C)`.

This produces a concrete, asymmetric, non-trivial cospan
`(evalTrue, evalFalse)` in `rTop.{0}`:

1. `not_areHomotopic_evalTrue_evalFalse`: `evalTrue.pushforward` and `evalFalse.pushforward` are
   **not homotopic** (witnessed by a presheaf on `Set Unit` that is nonempty at `∅` and empty at
   `Set.univ`, evaluated at `{false} : Set Bool`).
2. `not_isIso_rTopSide_evalTrue` and `not_isIso_rTopSide_evalFalse`: **neither** leg is an
   equivalence in `RTop` (witnessed by a presheaf on `Set Bool` taking distinct values on `∅` and
   `{!b}`, which cannot lie in the essential image of `evalGeometricMorphism b`).
3. `exists_unconditional_pullbackSquare_rTop`: applies unconditional
   `HigherToposTheory.exists_isPullbackSquare_rTop` to `(evalTrue, evalFalse)` to produce a
   pullback square in `rTop.{0}`.
4. `exists_unconditional_pullbackCone_rTop`: assembles the explicit cospan diagram
   `evalCospan : (Λ[2, 2] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2})` from `(rTopSide evalTrue,
   rTopSide evalFalse)` and applies unconditional `HigherToposTheory.admitsPullbacks_rTop` directly
   to obtain a pullback limit cone extending `evalCospan`.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.RTopPullbacks
open scoped Simplicial

namespace HigherToposTheory.Examples.UnconditionalRTopPullbacks

noncomputable section

/-- The 4-element Boolean lattice site `C = nerve (Set Bool)`. -/
abbrev C : SSet.{0} := nerve (Set Bool)

/-- The 2-element lattice site `D = nerve (Set Unit)`. -/
abbrev D : SSet.{0} := nerve (Set Unit)

/-- The presheaf topos `printedPresheaves C`. -/
abbrev PC : SSet.{1} := printedPresheaves C

/-- The presheaf topos `printedPresheaves D`. -/
abbrev PD : SSet.{1} := printedPresheaves D

instance : C.Quasicategory := inferInstanceAs (nerve (Set Bool)).Quasicategory
instance : D.Quasicategory := inferInstanceAs (nerve (Set Unit)).Quasicategory
instance : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
instance : PD.Quasicategory := functorSimplicialSet_quasicategory _ _

private theorem admitsFiniteColimits_op_nerve_completeLattice (U : Type 0) [CompleteLattice U] :
    AdmitsFiniteColimits (nerve U).op := by
  let : (nerve U).Quasicategory := inferInstance
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
  let a : U := sInf (Set.range (posetNerveEval d))
  let point : (Δ[0] : SSet.{0}) ⟶ nerve U := SSet.const (ComposableArrows.mk₀ a)
  have h : IsGLB (Set.range (posetNerveEval d)) a := isGLB_sInf _
  let q := (nervePosetJoinHomEquiv Δ[0] K U).symm
    ⟨(point, d), fun _ k ↦ h.1 ⟨k, rfl⟩⟩
  have hq : simplicialJoinInr Δ[0] K ≫ q = d := nervePosetJoinHomEquiv_symm_inr _
  have hLeft : simplicialJoinInl Δ[0] K ≫ q = point := nervePosetJoinHomEquiv_symm_inl _
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply, isLimitDiagram_nerve_iff, hq]
  have hApex : leftConeApex q = a := by
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0) = a
    rw [hLeft]
    rfl
  rwa [hApex]

/-- `C = nerve (Set Bool)` admits finite limits (`AdmitsFiniteColimits C.op`). -/
theorem admitsFiniteColimits_op_C : AdmitsFiniteColimits C.op :=
  admitsFiniteColimits_op_nerve_completeLattice (Set Bool)

/-- Monotone membership map `Set Bool →o Set Unit` recording whether `b ∈ s`. -/
def memAt (b : Bool) : Set Bool →o Set Unit where
  toFun s := Set.ofPred fun (_ : Unit) ↦ b ∈ s
  monotone' _ _ h _ hb := h hb

@[simp]
private theorem mem_memAt (b : Bool) (s : Set Bool) (u : Unit) :
    u ∈ memAt b s ↔ b ∈ s :=
  Iff.rfl

/-- Induced simplicial functor `C = nerve (Set Bool) ⟶ D = nerve (Set Unit)`. -/
def evalSiteMap (b : Bool) : C ⟶ D :=
  nerveMap (memAt b).monotone.functor

private theorem posetNerveEval_comp_evalSiteMap (b : Bool) {K : SSet.{0}} (d : K ⟶ C)
    (k : K _⦋0⦌) :
    posetNerveEval (d ≫ evalSiteMap b) k = memAt b (posetNerveEval d k) :=
  rfl

/-- `evalSiteMap b : C ⟶ D` preserves all finite limits (`IsLeftExact`). -/
theorem isLeftExact_evalSiteMap (b : Bool) : IsLeftExact (evalSiteMap b) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_C
    (evalSiteMap b)).2 fun K _ q hq ↦ ?_
  rw [isLimitDiagram_nerve_iff] at hq ⊢
  have hApex : leftConeApex (q ≫ evalSiteMap b) = memAt b (leftConeApex q) := by
    change posetNerveEval ((simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ q) ≫ evalSiteMap b)
      (stdSimplex.obj₀Equiv.symm 0) = _
    exact posetNerveEval_comp_evalSiteMap b _ _
  rw [hApex]
  constructor
  · rintro _ ⟨k, rfl⟩
    rw [← Category.assoc, posetNerveEval_comp_evalSiteMap]
    exact (memAt b).monotone (hq.1 ⟨k, rfl⟩)
  · intro u hu x hx
    have hSing : ({b} : Set Bool) ≤ leftConeApex q := by
      refine hq.2 ?_
      rintro _ ⟨k, rfl⟩
      have hk : u ≤ posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ q ≫ evalSiteMap b) k :=
        hu ⟨k, rfl⟩
      rw [← Category.assoc, posetNerveEval_comp_evalSiteMap] at hk
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact hk hx
    exact hSing (Set.mem_singleton b)

/-- The geometric morphism `printedPresheaves D ⟶ printedPresheaves C` given by presheaf
restriction along `evalSiteMap b`. -/
def evalGeometricMorphism (b : Bool) : GeometricMorphism.{0, 1} PD PC :=
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let hOp : IsRightExact (SSet.opFunctor.map (evalSiteMap b)) :=
    (isKappaLeftExact_iff_op (evalSiteMap b) Cardinal.aleph0).1 (isLeftExact_evalSiteMap b)
  covPresheafRestrictionGeometricMorphism admitsFiniteColimits_op_C hOp

/-- Left leg of our moving cospan: `evalTrue : P(Set Unit) ⟶ P(Set Bool)`. -/
abbrev evalTrue : GeometricMorphism.{0, 1} PD PC := evalGeometricMorphism true

/-- Right leg of our moving cospan: `evalFalse : P(Set Unit) ⟶ P(Set Bool)`. -/
abbrev evalFalse : GeometricMorphism.{0, 1} PD PC := evalGeometricMorphism false

private def siteVertex {U : Type 0} [PartialOrder U] (s : U) :
    ((SSet.uliftFunctor.{1, 0}).obj (nerve U).op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (ComposableArrows.mk₀ s))

private def evalAt {A B : SSet.{1}} (a : A _⦋0⦌) : (ihom A).obj B ⟶ B :=
  CartesianMonoidalCategory.lift (SSet.const a) (𝟙 ((ihom A).obj B)) ≫
    MonoidalClosed.uncurry (𝟙 ((ihom A).obj B))

private theorem evalAt_app_vertex {A B : SSet.{1}} (a : A _⦋0⦌) (f : A ⟶ B) :
    (evalAt a).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) = f.app (op ⦋0⦌) a := by
  have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f) ≫ evalAt a =
      SSet.const (X := (Δ[0] : SSet.{1})) a ≫ f := by
    rw [evalAt, ← Category.assoc]
    have hLift : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f) ≫
        CartesianMonoidalCategory.lift (SSet.const a) (𝟙 ((ihom A).obj B)) =
        CartesianMonoidalCategory.lift (SSet.const a)
          (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) := by
      ext <;> simp
    rw [hLift]
    have hFac : CartesianMonoidalCategory.lift (SSet.const (X := (Δ[0] : SSet.{1})) a)
        (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{1})) (𝟙 (Δ[0] : SSet.{1})) ≫
          (SSet.const a ⊗ₘ SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) := by
      ext <;> simp
    rw [hFac, Category.assoc]
    have hNat := MonoidalClosed.uncurry_natural_left
      (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) (𝟙 ((ihom A).obj B))
    rw [Category.comp_id] at hNat
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hNat]
    have hUnc : MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
        CartesianMonoidalCategory.fst A (Δ[0] : SSet.{1}) ≫ f := by
      have hc : MonoidalClosed.uncurry (MonoidalClosed.curry' f) = (ρ_ A).hom ≫ f := by
        unfold MonoidalClosed.curry'
        exact MonoidalClosed.uncurry_curry _
      unfold functionSpaceVertexEquiv
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.refl_hom,
        Category.comp_id, curryHomEquiv'_apply, Limits.IsTerminal.uniqueUpToIso_inv,
        MonoidalClosed.uncurry_natural_left, hc, ← Category.assoc]
      congr 1
    rw [hUnc, ← Category.assoc, ← Category.assoc]
    have hFst : (CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{1})) (𝟙 (Δ[0] : SSet.{1})) ≫
        SSet.const a ▷ (Δ[0] : SSet.{1})) ≫ CartesianMonoidalCategory.fst A (Δ[0] : SSet.{1}) =
        SSet.const a := by
      simp
    rw [hFst]
  have h1 := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hY : (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = functionSpaceVertexEquiv A B f := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = _
    exact Equiv.apply_symm_apply _ _
  simpa [hY] using h1

private theorem evalSiteMap_siteVertex (b : Bool) (s : Set Bool) :
    ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
        (siteVertex s) =
      siteVertex (memAt b s) := by
  change ULift.up (opObjEquiv.symm
    ((evalSiteMap b).app (op ⦋0⦌) (ComposableArrows.mk₀ s))) = _
  dsimp only [evalSiteMap]
  rw [nerveMap_app_mk₀]
  rfl

private def discretePresheafValues {α : Type 0} (a : α) : (Set α)ᵒᵖ ⥤ Type where
  obj s := Subtype (fun _ : Unit ↦ a ∉ s.unop)
  map f := ↾fun t ↦ ⟨t.val, fun ha ↦ t.property ((leOfHom f.unop) ha)⟩

private def discretePresheafOnSimplices {α : Type 0} (a : α) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (Set α)ᵒᵖ) ⟶ nerve (Type 0) where
  app _ := ↾fun σ ↦ σ.down ⋙ discretePresheafValues a
  naturality _ _ _ := rfl

private def discretePresheafDiagram {α : Type 0} (a : α) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (Set α)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (Set α)).inv ≫
    discretePresheafOnSimplices a ≫ discreteSpaces

private def discretePresheaf {α : Type 0} (a : α) : printedPresheaves (nerve (Set α)) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (discretePresheafDiagram a)

private theorem discretePresheafDiagram_siteVertex {α : Type 0} (a : α) (s : Set α) :
    (discretePresheafDiagram a).app (op ⦋0⦌) (siteVertex s) =
      spaces.ofKan (discreteKan ((discretePresheafValues a).obj (op s))) := by
  have hEval : (discretePresheafDiagram a).app (op ⦋0⦌) (siteVertex s) =
      discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm ((discretePresheafValues a).obj (op s))) := by
    change discreteSpaces.app (op ⦋0⦌)
      (((nerveOpIso (Set α)).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (ComposableArrows.mk₀ s))) ⋙ discretePresheafValues a) = _
    rw [nerveOpIso_inv_app]
    exact congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [hEval, discreteSpaces_vertex]

/-- The two legs `evalTrue` and `evalFalse` of our cospan are **not homotopic**: evaluating at the
nonconstant presheaf `discretePresheaf ()` on `Set Unit` and `{false} : Set Bool` yields a
singleton discrete space under `evalTrue` and an empty discrete space under `evalFalse`. -/
theorem not_areHomotopic_evalTrue_evalFalse :
    ¬ AreHomotopic evalTrue.pushforward evalFalse.pushforward := by
  intro h
  obtain ⟨e⟩ := h
  let ev : functorSimplicialSet PD PC ⟶ spaces.{0} :=
    evalAt (discretePresheaf ()) ≫ evalAt (siteVertex ({false} : Set Bool))
  let ePi0 := spacesπ₀.mapIso ((mapHomotopyCategory ev).mapIso e)
  have hEval (b : Bool) :
      ev.app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv PD PC).symm (evalGeometricMorphism b).pushforward) =
        spaces.ofKan (discreteKan ((discretePresheafValues ()).obj (op (memAt b {false})))) := by
    change (evalAt (siteVertex ({false} : Set Bool))).app (op ⦋0⦌)
        ((evalAt (discretePresheaf ())).app (op ⦋0⦌)
          (functionSpaceVertexEquiv PD PC (evalGeometricMorphism b).pushforward)) = _
    rw [evalAt_app_vertex]
    change (evalAt (siteVertex ({false} : Set Bool))).app (op ⦋0⦌)
        ((covPresheafRestriction (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ (discretePresheafDiagram ()))) = _
    rw [covPresheafRestriction, functionSpaceVertexEquiv_pre, evalAt_app_vertex]
    change (discretePresheafDiagram ()).app (op ⦋0⦌)
        (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (siteVertex ({false} : Set Bool))) = _
    rw [evalSiteMap_siteVertex, discretePresheafDiagram_siteVertex]
  have hMap : π₀ (spaces.vertexEquiv (ev.app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv PD PC).symm evalTrue.pushforward))).obj →
    π₀ (spaces.vertexEquiv (ev.app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv PD PC).symm evalFalse.pushforward))).obj :=
    fun z ↦ ePi0.hom z
  rw [hEval true, hEval false, spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hMap
  let x : (discreteKan ((discretePresheafValues ()).obj (op (memAt true {false})))).obj _⦋0⦌ :=
    ⟨(), by simp⟩
  exact (π₀DiscreteKanEquiv _ (hMap (π₀.mk x))).property (by simp)

/-- Helper: neither leg `evalGeometricMorphism b` is an equivalence in `RTop`, because every
presheaf in the essential image of `(evalGeometricMorphism b).pushforward` takes identical values
at `∅` and `{!b}`, whereas `discretePresheaf (!b)` is nonempty at `∅` and empty at `{!b}`. -/
private theorem not_isIso_rTopSide_evalGeometricMorphism (b : Bool) :
    ¬ IsIso (homMk (rTopSide (evalGeometricMorphism b))) := by
  let : (rTop.{0} : SSet.{2}).Quasicategory := quasicategory_rTop
  intro hIso
  have hCat : categoricalEquivalences (evalGeometricMorphism b).pushforward := by
    have hIso' : IsIso (homMk (Edge.mk' (rTopSide (evalGeometricMorphism b)).edge)) := by
      have aux : ∀ {x y : (rTop.{0} : SSet.{2}) _⦋0⦌} (e : Edge x y),
          IsIso (homMk e) → IsIso (homMk (Edge.mk' e.edge)) := by
        rintro x y ⟨e, rfl, rfl⟩ h; exact h
      exact aux _ hIso
    have h1 := (isIso_homMk_rTop_iff (rTopSide (evalGeometricMorphism b)).edge).1 hIso'
    have hy : (SSet.yonedaEquiv (geometricMorphismEdge (evalGeometricMorphism b))).1 =
        SSet.yonedaEquiv (geometricMorphismEdge (evalGeometricMorphism b) ≫ rTop.{0}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv
      (geometricMorphismEdge (evalGeometricMorphism b))).1) at h1
    rw [hy] at h1
    obtain ⟨hSrc, hTgt, heq⟩ := edgeFunctor_geometricMorphismEdge (evalGeometricMorphism b)
    rw [heq] at h1
    have hComp := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hSrc).symm))
      (categoricalEquivalences.comp_mem _ _ h1
        (categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hTgt))))
    have hCancel : ∀ {X₁ X₂ Y₁ Y₂ : SSet.{1}} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₂ ⟶ Y₂),
        eqToHom hX.symm ≫ (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY = f := by
      rintro _ _ _ _ rfl rfl f; simp
    exact hCancel (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt)
      (evalGeometricMorphism b).pushforward ▸ hComp
  have : (mapHomotopyCategory (evalGeometricMorphism b).pushforward).EssSurj :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hCat).isEquivalence_mapHomotopyCategory.essSurj
  let H : PC _⦋0⦌ := discretePresheaf (!b)
  let F : PD _⦋0⦌ :=
    SSet.HomotopyCategory.objEquiv
      ((mapHomotopyCategory (evalGeometricMorphism b).pushforward).objPreimage
        (HomotopyCategory.mk H))
  let iso : HomotopyCategory.mk ((evalGeometricMorphism b).pushforward.app (op ⦋0⦌) F) ≅
      HomotopyCategory.mk H :=
    (mapHomotopyCategory (evalGeometricMorphism b).pushforward).objObjPreimageIso
      (HomotopyCategory.mk H)
  let ev0 : PC ⟶ spaces.{0} := evalAt (siteVertex (∅ : Set Bool))
  let ev1 : PC ⟶ spaces.{0} := evalAt (siteVertex ({!b} : Set Bool))
  have hSame : ev0.app (op ⦋0⦌) ((evalGeometricMorphism b).pushforward.app (op ⦋0⦌) F) =
      ev1.app (op ⦋0⦌) ((evalGeometricMorphism b).pushforward.app (op ⦋0⦌) F) := by
    let fDiag := (functionSpaceVertexEquiv _ _).symm F
    have hF : F = functionSpaceVertexEquiv _ _ fDiag := (Equiv.apply_symm_apply _ _).symm
    rw [hF]
    change (evalAt (siteVertex (∅ : Set Bool))).app (op ⦋0⦌)
        ((covPresheafRestriction (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ fDiag)) =
      (evalAt (siteVertex ({!b} : Set Bool))).app (op ⦋0⦌)
        ((covPresheafRestriction (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ fDiag))
    rw [covPresheafRestriction, functionSpaceVertexEquiv_pre, evalAt_app_vertex, evalAt_app_vertex]
    change fDiag.app (op ⦋0⦌)
        (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (siteVertex (∅ : Set Bool))) =
      fDiag.app (op ⦋0⦌)
        (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (evalSiteMap b))).app (op ⦋0⦌)
          (siteVertex ({!b} : Set Bool)))
    rw [evalSiteMap_siteVertex, evalSiteMap_siteVertex]
    have hMem : memAt b (∅ : Set Bool) = memAt b ({!b} : Set Bool) := by
      ext u
      cases b <;> simp
    rw [hMem]
  let e0 := spacesπ₀.mapIso ((mapHomotopyCategory ev0).mapIso iso)
  let e1 := spacesπ₀.mapIso ((mapHomotopyCategory ev1).mapIso iso)
  have hH0 : ev0.app (op ⦋0⦌) H =
      spaces.ofKan (discreteKan ((discretePresheafValues (!b)).obj (op (∅ : Set Bool)))) := by
    change (evalAt (siteVertex (∅ : Set Bool))).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (discretePresheafDiagram (!b))) = _
    rw [evalAt_app_vertex, discretePresheafDiagram_siteVertex]
  have hH1 : ev1.app (op ⦋0⦌) H =
      spaces.ofKan (discreteKan ((discretePresheafValues (!b)).obj (op ({!b} : Set Bool)))) := by
    change (evalAt (siteVertex ({!b} : Set Bool))).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (discretePresheafDiagram (!b))) = _
    rw [evalAt_app_vertex, discretePresheafDiagram_siteVertex]
  have hToF : π₀ (spaces.vertexEquiv (ev0.app (op ⦋0⦌) H)).obj →
      π₀ (spaces.vertexEquiv (ev0.app (op ⦋0⦌) ((evalGeometricMorphism b).pushforward.app (op ⦋0⦌) F))).obj :=
    fun z ↦ e0.inv z
  have hFromF : π₀ (spaces.vertexEquiv (ev1.app (op ⦋0⦌) ((evalGeometricMorphism b).pushforward.app (op ⦋0⦌) F))).obj →
      π₀ (spaces.vertexEquiv (ev1.app (op ⦋0⦌) H)).obj :=
    fun z ↦ e1.hom z
  rw [hH0, spaces.vertexEquiv_ofKan] at hToF
  rw [← hSame, hH1, spaces.vertexEquiv_ofKan] at hFromF
  let x : (discreteKan ((discretePresheafValues (!b)).obj (op (∅ : Set Bool)))).obj _⦋0⦌ :=
    ⟨(), by simp⟩
  exact (π₀DiscreteKanEquiv _ (hFromF (hToF (π₀.mk x)))).property (by simp)

/-- The left leg `evalTrue` is **not** an equivalence in `RTop`. -/
theorem not_isIso_rTopSide_evalTrue : ¬ IsIso (homMk (rTopSide evalTrue)) :=
  not_isIso_rTopSide_evalGeometricMorphism true

/-- The right leg `evalFalse` is **not** an equivalence in `RTop`. -/
theorem not_isIso_rTopSide_evalFalse : ¬ IsIso (homMk (rTopSide evalFalse)) :=
  not_isIso_rTopSide_evalGeometricMorphism false

/-- **Unconditional moving pullback square in `RTop`:** applying unconditional
`HigherToposTheory.exists_isPullbackSquare_rTop` to the asymmetric non-equivalence cospan
`(evalTrue, evalFalse)` in `rTop.{0}`. -/
theorem exists_unconditional_pullbackSquare_rTop :
    ∃ (w : (rTop.{0} : SSet.{2}) _⦋0⦌)
      (wx : Edge w (toposVertex evalTrue.sourceTopos))
      (wy : Edge w (toposVertex evalFalse.sourceTopos))
      (s : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ (rTop.{0} : SSet.{2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide evalTrue) (rTopSide evalFalse) :=
  HigherToposTheory.exists_isPullbackSquare_rTop evalTrue evalFalse

/-- Explicit cospan diagram `Λ²₂ ⟶ rTop.{0}` formed from the distinct non-equivalence legs
`(evalTrue, evalFalse)`. -/
def evalCospan : (Λ[2, 2] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}) :=
  SSet.horn₂₂.isPushout.desc
    (SSet.yonedaEquiv.symm (rTopSide evalTrue).edge)
    (SSet.yonedaEquiv.symm (rTopSide evalFalse).edge)
    (by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (rTopSide evalTrue).tgt_eq.trans (rTopSide evalFalse).tgt_eq.symm)

/-- **Unconditional moving pullback cone in `RTop`:** applying unconditional
`HigherToposTheory.admitsPullbacks_rTop` (HTT Proposition 6.3.4.6) directly to the concrete cospan
`evalCospan : Λ²₂ ⟶ rTop.{0}`. -/
theorem exists_unconditional_pullbackCone_rTop :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}),
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{2}) ≫ q = evalCospan ∧
        IsLimitDiagram q :=
  HigherToposTheory.admitsPullbacks_rTop evalCospan

end

end HigherToposTheory.Examples.UnconditionalRTopPullbacks
