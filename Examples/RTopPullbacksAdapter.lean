module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFactorizationAdapter
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.Hom.CompleteLattice

/-!
# Moving example for the HTT 6.3.4.5 → 6.3.4.6 presheaf factorization adapter

Let `C = nerve (Set Bool)` be the nerve of the 4-element Boolean lattice, and let
`swapAtoms : C ≅ C` be the involution swapping the two atoms `{false}` and `{true}`.
Covariant presheaf restriction along `swapAtoms.hom.op` defines a geometric automorphism
`swapGeometricMorphism : GeometricMorphism.{0, 1} (printedPresheaves C) (printedPresheaves C)`.

1. `admitsFiniteColimits_op_C` shows `AdmitsFiniteColimits C.op`, exercising Bridge 2
   (`exists_isInfinityLimit_of_admitsFiniteColimits_op`).
2. `not_areHomotopic_swapGeometricMorphism_id` proves that `swapGeometricMorphism.pushforward` is
   **not homotopic** to `𝟙 (printedPresheaves C)`, witnessed by a concrete presheaf `movingPresheaf`
   whose value at `{false}` is nonempty (`Unit`) and at `{true}` is empty.
3. `restrict_swapAtoms_conjugates` verifies Bridges 1 and 4 on `swapAtoms.hom`: under
   `presheavesSelfIso C`, PR #1752's `restrict.{0, 1} swapAtoms.hom` agrees strictly with
   `swapGeometricMorphism.pushforward`.
4. `exists_nontrivial_presheafFactorization` applies `geometricPresheafFactorizationHypothesis_of_pr1752`
   to `swapGeometricMorphism`, obtaining a finite-limit site `D`, a left exact map `g : C ⟶ D`,
   and a fully faithful geometric morphism `i : printedPresheaves C ⟶ printedPresheaves D` whose
   composite `i.pushforward ≫ covPresheafRestriction (SSet.opFunctor.map g)` is homotopic to
   `swapGeometricMorphism.pushforward` and **not** homotopic to `𝟙 (printedPresheaves C)`.
5. `exists_pullbackSquare_swap_rTop` applies
   `exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits` to the nontrivial cospan
   `(swapGeometricMorphism, swapGeometricMorphism)` in `RTop`.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.GeometricPresheafFactorization
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.NecklaceCubes (nerveIsoOfOrderIso)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.RTopPullbacks
open scoped Simplicial

namespace HigherToposTheory.Examples.RTopPullbacksAdapter

noncomputable section

/-- The small site `C = nerve (Set Bool)`. -/
abbrev C : SSet.{0} := nerve (Set Bool)

/-- The printed presheaf topos `printedPresheaves C`. -/
abbrev P : SSet.{1} := printedPresheaves C

instance : C.Quasicategory := inferInstanceAs (nerve (Set Bool)).Quasicategory
instance : P.Quasicategory := functorSimplicialSet_quasicategory _ _

/-- `C = nerve (Set Bool)` admits all finite limits (`AdmitsFiniteColimits C.op`). -/
theorem admitsFiniteColimits_op_C : AdmitsFiniteColimits C.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
  let U := Set Bool
  let a : U := sInf (Set.range (posetNerveEval d))
  let point : (Δ[0] : SSet.{0}) ⟶ C := SSet.const (ComposableArrows.mk₀ a)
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

/-- Involution of `C = nerve (Set Bool)` exchanging the two atoms `{false}` and `{true}`. -/
def swapAtoms : C ≅ C :=
  nerveIsoOfOrderIso (Equiv.swap false true).toOrderIsoSet

/-- Induced automorphism of `printedPresheaves C` whose `hom` is
`covPresheafRestriction (SSet.opFunctor.map swapAtoms.hom)`. -/
def swapPresheavesIso : P ≅ P :=
  covPresheavesIso (SSet.opFunctor.mapIso swapAtoms.symm)

/-- The concrete moving geometric automorphism on `printedPresheaves C`. -/
def swapGeometricMorphism : GeometricMorphism.{0, 1} P P where
  sourceTopos := isInfinityTopos_printedPresheaves C
  targetTopos := isInfinityTopos_printedPresheaves C
  pushforward := swapPresheavesIso.hom
  inverseImage := swapPresheavesIso.inv
  adjunction := isQuasicategoryLeftAdjoint_of_iso swapPresheavesIso.symm
  leftExact := isLeftExact_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso swapPresheavesIso.inv)

/-- Bridges 1 and 4 verified unconditionally on `swapAtoms.hom`: conjugating PR #1752's
`restrict.{0, 1} swapAtoms.hom` by `presheavesSelfIso C` recovers
`swapGeometricMorphism.pushforward` strictly. -/
theorem restrict_swapAtoms_conjugates :
    (presheavesSelfIso C).inv ≫
        GeometricPresheafFactorization.restrict.{0, 1} swapAtoms.hom ≫
        (presheavesSelfIso C).hom =
      swapGeometricMorphism.pushforward := by
  rw [restrict_comp_presheavesSelfIso_hom, Iso.inv_hom_id_assoc]
  rfl

private def values : (Set Bool)ᵒᵖ ⥤ Type where
  obj s := Subtype (fun _ : Unit ↦ true ∉ s.unop)
  map f := ↾fun t ↦ ⟨t.val, fun ha ↦ t.property ((leOfHom f.unop) ha)⟩

private def valuesOnSimplices :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (Set Bool)ᵒᵖ) ⟶ nerve (Type 0) where
  app _ := ↾fun σ ↦ σ.down ⋙ values
  naturality _ _ _ := rfl

private def movingPresheafDiagram : (SSet.uliftFunctor.{1, 0}).obj C.op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (Set Bool)).inv ≫ valuesOnSimplices ≫ discreteSpaces

private def movingPresheaf : P _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ movingPresheafDiagram

private def siteVertex (s : Set Bool) : ((SSet.uliftFunctor.{1, 0}).obj C.op) _⦋0⦌ :=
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

private theorem movingPresheafDiagram_siteVertex (s : Set Bool) :
    movingPresheafDiagram.app (op ⦋0⦌) (siteVertex s) =
      spaces.ofKan (discreteKan (values.obj (op s))) := by
  have hEval : movingPresheafDiagram.app (op ⦋0⦌) (siteVertex s) =
      discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (values.obj (op s))) := by
    change discreteSpaces.app (op ⦋0⦌)
      (((nerveOpIso (Set Bool)).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (ComposableArrows.mk₀ s))) ⋙ values) = _
    rw [nerveOpIso_inv_app]
    exact congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [hEval, discreteSpaces_vertex]

private theorem swapAtoms_siteVertex_false :
    ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map swapAtoms.hom)).app (op ⦋0⦌)
        (siteVertex {false}) =
      siteVertex {true} := by
  have hSwap : (Equiv.swap false true).toOrderIsoSet ({false} : Set Bool) = {true} := by
    simp [Equiv.toOrderIsoSet]
  change ULift.up (opObjEquiv.symm
    (swapAtoms.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ ({false} : Set Bool)))) = _
  rw [swapAtoms, NecklaceCubes.nerveIsoOfOrderIso_hom, nerveMap_app_mk₀]
  exact congrArg siteVertex hSwap

/-- `swapGeometricMorphism.pushforward` is **not homotopic** to `𝟙 (printedPresheaves C)`:
evaluating at `movingPresheaf` and `{false}` compares an empty discrete space to a singleton
discrete space in `ho(spaces)`. -/
theorem not_areHomotopic_swapGeometricMorphism_id :
    ¬ AreHomotopic swapGeometricMorphism.pushforward (𝟙 P) := by
  intro h
  obtain ⟨e⟩ := h
  let ev : functorSimplicialSet P P ⟶ spaces.{0} :=
    evalAt movingPresheaf ≫ evalAt (siteVertex {false})
  let eSpaces := (mapHomotopyCategory ev).mapIso e
  let ePi0 := spacesπ₀.mapIso eSpaces
  have hSrc :
      ev.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv P P).symm swapGeometricMorphism.pushforward) =
        spaces.ofKan (discreteKan (values.obj (op ({true} : Set Bool)))) := by
    change (evalAt (siteVertex {false})).app (op ⦋0⦌)
        ((evalAt movingPresheaf).app (op ⦋0⦌)
          (functionSpaceVertexEquiv P P swapGeometricMorphism.pushforward)) = _
    rw [evalAt_app_vertex]
    change (evalAt (siteVertex {false})).app (op ⦋0⦌)
        ((covPresheafRestriction (SSet.opFunctor.map swapAtoms.hom)).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ movingPresheafDiagram)) = _
    rw [covPresheafRestriction, functionSpaceVertexEquiv_pre, evalAt_app_vertex]
    change movingPresheafDiagram.app (op ⦋0⦌)
        (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map swapAtoms.hom)).app (op ⦋0⦌)
          (siteVertex {false})) = _
    rw [swapAtoms_siteVertex_false, movingPresheafDiagram_siteVertex]
  have hTgt :
      ev.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv P P).symm (𝟙 P)) =
        spaces.ofKan (discreteKan (values.obj (op ({false} : Set Bool)))) := by
    change (evalAt (siteVertex {false})).app (op ⦋0⦌)
        ((evalAt movingPresheaf).app (op ⦋0⦌)
          (functionSpaceVertexEquiv P P (𝟙 P))) = _
    rw [evalAt_app_vertex]
    change (evalAt (siteVertex {false})).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ movingPresheafDiagram) = _
    rw [evalAt_app_vertex, movingPresheafDiagram_siteVertex]
  have hBi : π₀ (spaces.vertexEquiv (ev.app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv P P).symm (𝟙 P)))).obj →
    π₀ (spaces.vertexEquiv (ev.app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv P P).symm swapGeometricMorphism.pushforward))).obj :=
    fun z ↦ ePi0.inv z
  rw [hSrc, hTgt, spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hBi
  let x : (discreteKan (values.obj (op ({false} : Set Bool)))).obj _⦋0⦌ := ⟨(), by simp⟩
  exact (π₀DiscreteKanEquiv _ (hBi (π₀.mk x))).property (by simp)

/-- **Unconditional moving factorization example:** applying
`geometricPresheafFactorizationHypothesis_of_pr1752` to `swapGeometricMorphism` produces a
finite-limit site `D`, a left exact map `g : C ⟶ D`, and a fully faithful geometric morphism
`i : printedPresheaves C ⟶ printedPresheaves D` whose factored pushforward is homotopic to
`swapGeometricMorphism.pushforward` and **not** homotopic to `𝟙 P`. -/
theorem exists_nontrivial_presheafFactorization :
    ∃ (D : SSet.{0}) (_ : D.Quasicategory), AdmitsFiniteColimits D.op ∧
      ∃ (g : C ⟶ D), IsLeftExact g ∧
        ∃ (i : GeometricMorphism.{0, 1} P (printedPresheaves D)),
          SimplicialMap.IsFullyFaithful i.pushforward ∧
          AreHomotopic (i.pushforward ≫ covPresheafRestriction (SSet.opFunctor.map g))
            swapGeometricMorphism.pushforward ∧
          ¬ AreHomotopic (i.pushforward ≫ covPresheafRestriction (SSet.opFunctor.map g)) (𝟙 P) := by
  obtain ⟨D, hDq, hD, g, hg, i, hiFF, hHom⟩ :=
    geometricPresheafFactorizationHypothesis_of_pr1752 admitsFiniteColimits_op_C
      swapGeometricMorphism
  exact ⟨D, hDq, hD, g, hg, i, hiFF, hHom, fun hId ↦
    not_areHomotopic_swapGeometricMorphism_id (hHom.symm.trans hId)⟩

/-- **Moving pullback example:** applying
`exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits` to the nontrivial cospan
`(swapGeometricMorphism, swapGeometricMorphism)` in `RTop` (conditional only on HTT 6.3.4.4). -/
theorem exists_pullbackSquare_swap_rTop
    (h6344 : CatInfinityLexAdmitsSmallColimitsHypothesis.{0}) :
    ∃ (w : (rTop.{0} : SSet.{2}) _⦋0⦌)
      (wx : Edge w (toposVertex swapGeometricMorphism.sourceTopos))
      (wy : Edge w (toposVertex swapGeometricMorphism.sourceTopos))
      (s : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ (rTop.{0} : SSet.{2})),
      IsPullbackSquare s ∧
        IsSquareWithSides s wx wy (rTopSide swapGeometricMorphism)
          (rTopSide swapGeometricMorphism) :=
  exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits h6344
    swapGeometricMorphism swapGeometricMorphism

end

end HigherToposTheory.Examples.RTopPullbacksAdapter
