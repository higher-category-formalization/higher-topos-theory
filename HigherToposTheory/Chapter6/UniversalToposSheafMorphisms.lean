module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter7.DirectImageSheaves

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.SquareShapeComparison

/-!
# Sheaves on `LTop^op` and universal morphisms

This module formalizes the sheaf condition, full subcategory of sheaves, universal morphisms, and
closure properties of:

- [HTT Notation 6.3.5.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646)
  (April 9, 2017, printed p. 628): `PreservesSmallLimits`, `limitPreservingFunctors`,
  `restrictToTopos`, `IsToposPresheafSheaf`, `sheavesOnLTop`, and `sheafRestriction`.
- [HTT Definition 6.3.5.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
  (April 9, 2017, printed p. 630): `UniversalMorphismSystem`, `UniversalMorphismSystem.inducedSquare`,
  and `IsUniversalMorphism`.
- [HTT Remark 6.3.5.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
  (April 9, 2017, printed p. 630): universal morphisms contain every equivalence
  (`isUniversalMorphism_of_isEquivalence`, `isUniversalMorphism_const`), are closed under
  composition (`isUniversalMorphism_comp`, `isUniversalMorphism_left_iff_outer_of_right`), and are
  stable under pullbacks (`isUniversalMorphism_of_pullback`,
  `isUniversalMorphism_of_pullback_vertical`, `isPullbackStableArrowClass_universalMorphisms`).

## Architecture and independence from `LTop`

Because the ∞-category `LTop` and the universe-enlarged geometric morphism `f̂^*` of HTT Remark
6.3.5.18 are not yet mounted on `main`, the definitions and theorems are formulated cleanly inside
`HigherToposTheory.UniversalToposSheafMorphisms` for an abstract ambient quasicategory `LTop` with
étale slice functors `etaleSlice i : (X i).op ⟶ LTop` and a system `UniversalMorphismSystem` of
left-exact pullback functors `pullbackFunctor j` with natural comparison transformations
`comparison j : sheaves ⊗ Δ[1] ⟶ targetSheaves j`. When the target quasicategory `Shat` admits
finite limits, finite limits in `sheavesOnLTop` are computed pointwise and the restriction functors
`sheafRestriction` are unconditionally left exact (`isLeftExact_sheafRestriction`), so
`UniversalMorphismSystem.ofSheavesOnLTop` builds a `UniversalMorphismSystem` directly from
`sheavesOnLTop` once left-exact pullback functors and comparison maps are supplied.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso isIso_arrowHom
    sourceMap targetMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.UniversalToposSheafMorphisms

noncomputable section

/-! ### Pullback squares, equivalences, and 3-cube pasting -/

section PullbackHelpers

private theorem isIso_homMk_of_edge_eq {C : SSet.{v}} {a b a' b' : C _⦋0⦌}
    {e : SSet.Edge a b} {e' : SSet.Edge a' b'} (h : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  subst ha; subst hb
  rw [SSet.Edge.ext h]

private theorem ι₀_comp_tensorHom_id {A B : SSet.{v}} (f : A ⟶ B) :
    SSet.ι₀ ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀_fst]
  · simp [SSet.ι₀_snd, SSet.comp_const]

private theorem ι₁_comp_tensorHom_id {A B : SSet.{v}} (f : A ⟶ B) :
    SSet.ι₁ ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁_fst]
  · simp [SSet.ι₁_snd, SSet.comp_const]

/-- An edge `e : Δ[1] ⟶ C` in a quasicategory `C` is an equivalence if its homotopy class is an
isomorphism in `C.HomotopyCategory`. -/
def IsEquivalenceEdge {C : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ C) : Prop :=
  IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv e)))

/-- A constant (identity) edge at any vertex is an equivalence. -/
theorem isEquivalenceEdge_const {C : SSet.{v}} (x : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C) := by
  have h : (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C))).edge =
      (SSet.Edge.id x).edge := by
    have hconst : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
    rw [hconst]
  rw [IsEquivalenceEdge, isIso_homMk_of_edge_eq h, HomotopyCategory.homMk_id]
  infer_instance

/-- Functors of simplicial sets preserve equivalence edges. -/
theorem IsEquivalenceEdge.comp_functor {C D : SSet.{v}} {e : (Δ[1] : SSet.{v}) ⟶ C}
    (he : IsEquivalenceEdge e) (F : C ⟶ D) :
    IsEquivalenceEdge (e ≫ F) := by
  let edge := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ F))).edge = (edge.map F).edge :=
    SSet.yonedaEquiv_comp e F
  rw [IsEquivalenceEdge, isIso_homMk_of_edge_eq hmap]
  have : IsIso (homMk edge) := he
  exact (SSet.mapHomotopyCategory F).map_isIso (homMk edge)

/-- A left-exact functor between quasicategories preserves pullback squares. -/
theorem isPullbackSquare_postcomp_of_isLeftExact {C D : SSet.{v}} {F : C ⟶ D}
    (hF : IsLeftExact F) {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ F) := by
  have hfin : (Λ[2, 2] : SSet.{v}).Finite := inferInstance
  rw [IsPullbackSquare, ← Category.assoc]
  exact hF.isLimitDiagram_postcomp (K := (Λ[2, 2] : SSet.{v})) hfin hs

/-- In any quasicategory `C`, a square `s : Δ[1] ⊗ Δ[1] ⟶ C` whose top edge (`SSet.ι₀ ≫ s`)
and bottom edge (`SSet.ι₁ ≫ s`) are equivalences is a pullback square. -/
theorem isPullbackSquare_of_isIso_horizontal {C : SSet.{v}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ s))
    (h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ s)) :
    IsPullbackSquare s := by
  let : ((ihom (Δ[1] : SSet.{v})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C := horizontalArrowDiagram s
  let edge := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hsrc : (edge.map (arrowEndpoint C 0)).edge =
      (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ s))).edge := by
    change (arrowEndpoint C 0).app (op ⦋1⦌) (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, horizontalArrowDiagram_endpoint_zero]
    rfl
  have htgt : (edge.map (arrowEndpoint C 1)).edge =
      (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ s))).edge := by
    change (arrowEndpoint C 1).app (op ⦋1⦌) (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, horizontalArrowDiagram_endpoint_one]
    rfl
  have hsrcIso : IsIso (sourceMap (homMk edge)) :=
    (isIso_homMk_of_edge_eq hsrc).2 h₀
  have htgtIso : IsIso (targetMap (homMk edge)) :=
    (isIso_homMk_of_edge_eq htgt).2 h₁
  have hiso : IsIso (homMk edge) := isIso_arrowHom (homMk edge) hsrcIso htgtIso
  have hcart : IsCartesianEdge (arrowEndpoint C 1) e := by
    have h := (isCartesianHom_homMk_iff (p := arrowEndpoint C 1) edge).1
      (isCartesianHom_of_isIso (p := arrowEndpoint C 1) hiso)
    have heq : SSet.yonedaEquiv.symm edge.edge = e := Equiv.symm_apply_apply SSet.yonedaEquiv e
    rwa [heq] at h
  exact (isCartesianEdge_horizontalArrowDiagram_iff s).1 hcart

/-- Transposed version of `isPullbackSquare_of_isIso_horizontal`: a square whose left and right
vertical edges are equivalences is a pullback square. -/
theorem isPullbackSquare_of_isIso_vertical {C : SSet.{v}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ s))
    (h₁ : IsEquivalenceEdge (leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ s)) :
    IsPullbackSquare s := by
  refine (isPullbackSquare_swap s).1 (isPullbackSquare_of_isIso_horizontal _ ?_ ?_)
  · rwa [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  · rwa [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]

/-- The upper 2-simplex `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`. -/
def cubeUpperTriangle : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
  lift
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))

/-- The lower 2-simplex `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 1)`. -/
def cubeLowerTriangle : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
  lift
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))

private theorem stdSimplex_hom_eq_const {n m : ℕ} (f : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (k : Fin (m + 1))
    (h : ∀ i, f.toOrderHom i = k) :
    stdSimplex.{v}.map f = SSet.const (stdSimplex.obj₀Equiv.symm k) := by
  have hf : f = SimplexCategory.const ⦋n⦌ ⦋m⦌ k := by
    ext i
    exact congrArg Fin.val (h i)
  subst hf
  ext d x
  apply SSet.stdSimplex.ext
  intro i
  rfl

private theorem stdSimplex_hom_eq_id {n : ℕ} (f : (⦋n⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (h : ∀ i, f.toOrderHom i = i) :
    stdSimplex.{v}.map f = 𝟙 (Δ[n] : SSet.{v}) := by
  have hf : f = 𝟙 ⦋n⦌ := by
    ext i
    exact congrArg Fin.val (h i)
  subst hf
  exact CategoryTheory.Functor.map_id stdSimplex.{v} ⦋n⦌

@[reassoc]
private theorem cubeUpperTriangle_δ₂ :
    stdSimplex.δ (2 : Fin 3) ≫ cubeUpperTriangle.{v} = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [cubeUpperTriangle, Category.assoc, lift_fst, SSet.ι₀_fst]
    exact (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_id _ (by decide))
  · rw [cubeUpperTriangle, Category.assoc, lift_snd, SSet.ι₀_snd]
    exact (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_const _ 0 (by decide))

@[reassoc]
private theorem cubeUpperTriangle_δ₀ :
    stdSimplex.δ (0 : Fin 3) ≫ cubeUpperTriangle.{v} = leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [cubeUpperTriangle, Category.assoc, lift_fst]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_const _ 1 (by decide))).trans (lift_fst _ _).symm
  · rw [cubeUpperTriangle, Category.assoc, lift_snd]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_id _ (by decide))).trans (lift_snd _ _).symm

@[reassoc]
private theorem cubeLowerTriangle_δ₂ :
    stdSimplex.δ (2 : Fin 3) ≫ cubeLowerTriangle.{v} = leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [cubeLowerTriangle, Category.assoc, lift_fst]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_const _ 0 (by decide))).trans (lift_fst _ _).symm
  · rw [cubeLowerTriangle, Category.assoc, lift_snd]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_id _ (by decide))).trans (lift_snd _ _).symm

@[reassoc]
private theorem cubeLowerTriangle_δ₀ :
    stdSimplex.δ (0 : Fin 3) ≫ cubeLowerTriangle.{v} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [cubeLowerTriangle, Category.assoc, lift_fst, SSet.ι₁_fst]
    exact (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_id _ (by decide))
  · rw [cubeLowerTriangle, Category.assoc, lift_snd, SSet.ι₁_snd]
    exact (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans
      (stdSimplex_hom_eq_const _ 1 (by decide))

@[reassoc]
private theorem cubeUpperTriangle_δ₁_eq_lower :
    stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle.{v} =
      stdSimplex.δ (1 : Fin 3) ≫ cubeLowerTriangle.{v} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [cubeUpperTriangle, cubeLowerTriangle, Category.assoc, Category.assoc, lift_fst, lift_fst]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans ?_).trans
      (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _)
    congr 1; ext i; fin_cases i <;> rfl
  · rw [cubeUpperTriangle, cubeLowerTriangle, Category.assoc, Category.assoc, lift_snd, lift_snd]
    refine ((CategoryTheory.Functor.map_comp stdSimplex.{v} _ _).symm.trans ?_).trans
      (CategoryTheory.Functor.map_comp stdSimplex.{v} _ _)
    congr 1; ext i; fin_cases i <;> rfl

/-- Embed a prism `Δ[2] ⊗ Δ[1]` into the 3-cube `(Δ[1] ⊗ Δ[1]) ⊗ Δ[1]` by mapping the `Δ[2]`
coordinate along `t : Δ[2] ⟶ Δ[1] ⊗ Δ[1]` into the `(y, z)` face while keeping `x` in the first
factor of the inner square. -/
private def cubePrism (t : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1]) :
    (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift
    (lift (snd _ _) (fst _ _ ≫ t ≫ fst _ _))
    (fst _ _ ≫ t ≫ snd _ _)

/-- **3-cube pullback pasting.** Let `C : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ D` be a 3-cube in a quasicategory
`D` with coordinates `((x, y), z)`. If the front face (`z = 0`), the back face (`z = 1`), and the
bottom face (`y = 1`) are pullback squares, then the top face (`y = 0`) is a pullback square. -/
theorem isPullbackSquare_cube_top_of_faces {D : SSet.{v}} [D.Quasicategory]
    (C : ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D)
    (hfront : IsPullbackSquare (SSet.ι₀ ≫ C))
    (hback : IsPullbackSquare (SSet.ι₁ ≫ C))
    (hbottom : IsPullbackSquare ((SSet.ι₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C)) :
    IsPullbackSquare ((SSet.ι₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C) := by
  let P₁ : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ D := cubePrism cubeUpperTriangle ≫ C
  let P₂ : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ D := cubePrism cubeLowerTriangle ≫ C
  have hP₁_left : leftSquareInclusion ≫ P₁ =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ SSet.ι₀ ≫ C := by
    dsimp only [P₁, leftSquareInclusion, cubePrism]
    rw [← Category.assoc, ← Category.assoc ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom)]
    refine congrArg (· ≫ C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀_fst]
      · simp [cubeUpperTriangle_δ₂_assoc, SSet.ι₀_fst]
    · simp only [comp_lift, lift_snd, Category.assoc, tensorHom_fst_assoc,
        cubeUpperTriangle_δ₂_assoc, SSet.ι₀_snd, SSet.comp_const]
  have hP₁_right : rightSquareInclusion ≫ P₁ =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (SSet.ι₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C := by
    dsimp only [P₁, rightSquareInclusion, cubePrism]
    rw [← Category.assoc, ← Category.assoc ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom)]
    refine congrArg (· ≫ C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁_fst]
      · simp only [comp_lift, lift_fst, lift_snd, Category.assoc, tensorHom_fst_assoc,
          cubeUpperTriangle_δ₀_assoc, leftCylinderEndpoint, SSet.ι₁_snd, SSet.comp_const,
          braiding_hom_fst_assoc, tensorHom_fst]
    · simp [cubeUpperTriangle_δ₀_assoc, leftCylinderEndpoint]
  have hP₂_left : leftSquareInclusion ≫ P₂ =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (SSet.ι₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C := by
    dsimp only [P₂, leftSquareInclusion, cubePrism]
    rw [← Category.assoc, ← Category.assoc ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom)]
    refine congrArg (· ≫ C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀_fst]
      · simp only [comp_lift, lift_fst, lift_snd, Category.assoc, tensorHom_fst_assoc,
          cubeLowerTriangle_δ₂_assoc, leftCylinderEndpoint, SSet.ι₀_snd, SSet.comp_const,
          braiding_hom_fst_assoc, tensorHom_fst]
    · simp [cubeLowerTriangle_δ₂_assoc, leftCylinderEndpoint]
  have hP₂_right : rightSquareInclusion ≫ P₂ =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ SSet.ι₁ ≫ C := by
    dsimp only [P₂, rightSquareInclusion, cubePrism]
    rw [← Category.assoc, ← Category.assoc ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom)]
    refine congrArg (· ≫ C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁_fst]
      · simp [cubeLowerTriangle_δ₀_assoc, SSet.ι₁_fst]
    · simp only [comp_lift, lift_snd, Category.assoc, tensorHom_fst_assoc,
        cubeLowerTriangle_δ₀_assoc, SSet.ι₁_snd, SSet.comp_const]
  have hOuter_eq : outerSquareInclusion ≫ P₁ = outerSquareInclusion ≫ P₂ := by
    dsimp only [P₁, P₂, outerSquareInclusion, cubePrism]
    rw [← Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{v}))]
    refine congrArg (· ≫ C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [comp_lift, lift_fst, lift_snd, tensorHom_fst_assoc,
          cubeUpperTriangle_δ₁_eq_lower_assoc]
    · simp only [comp_lift, lift_snd, tensorHom_fst_assoc,
        cubeUpperTriangle_δ₁_eq_lower_assoc]
  have hdiag : IsPullbackSquare (outerSquareInclusion ≫ P₁) :=
    (isPullbackSquare_left_iff_outer_of_right P₁
      (by rw [hP₁_right]; exact (isPullbackSquare_swap _).2 hbottom)).1
      (by rw [hP₁_left]; exact (isPullbackSquare_swap _).2 hfront)
  have htop_swap : IsPullbackSquare (leftSquareInclusion ≫ P₂) :=
    (isPullbackSquare_left_iff_outer_of_right P₂
      (by rw [hP₂_right]; exact (isPullbackSquare_swap _).2 hback)).2
      (hOuter_eq ▸ hdiag)
  rw [hP₂_left] at htop_swap
  exact (isPullbackSquare_swap _).1 htop_swap

end PullbackHelpers

/-! ### Small-limit preservation and sheaves on `LTop^op` (HTT Notation 6.3.5.19) -/

section SheavesOnLTop

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_pre_local {A B C : SSet.{v}} (i : A ⟶ B) (a : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex a C = evalAtVertex (i.app (op ⦋0⦌) a) C := by
  let F := (ihom B).obj C
  have h : uncurry ((pre i).app C) = (i ▷ F) ≫ (ihom.ev B).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) a) C),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app C) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
  · simp

/-- Preservation of all `u`-small limit diagrams (dual of `PresheafAmbient.PreservesSmallColimits`). -/
def PreservesSmallLimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ ⦃K : SSet.{v}⦄ [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

theorem PreservesSmallLimits.id (B : SSet.{v}) : PreservesSmallLimits.{u} (𝟙 B) :=
  fun _ _ q hq ↦ (Category.comp_id q).symm ▸ hq

theorem PreservesSmallLimits.comp {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesSmallLimits.{u} f) (hg : PreservesSmallLimits.{u} g) :
    PreservesSmallLimits.{u} (f ≫ g) :=
  fun _ _ q hq ↦ (Category.assoc q f g) ▸ hg _ (hf _ hq)

theorem PreservesSmallLimits.isPullbackSquare {B C : SSet.{v}} {f : B ⟶ C}
    (hf : PreservesSmallLimits.{u} f) {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ B}
    (hs : IsPullbackSquare s) : IsPullbackSquare (s ≫ f) := by
  have : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{v}) := fun _ ↦ inferInstance
  rw [IsPullbackSquare]
  exact (Category.assoc horn22LeftConeIsoSquare.hom s f) ▸ hf (horn22LeftConeIsoSquare.hom ≫ s) hs

/-- The full subcategory of `Fun(X.op, C)` spanned by functors preserving `u`-small limits
(local model of `Shv_C(X)` for HTT Notation 6.3.5.16 / 6.3.5.19). -/
def limitPreservingFunctors (X C : SSet.{v}) :
    ((ihom X.op).obj C).Subcomplex :=
  fullSubcategory _ (fun x ↦ PreservesSmallLimits.{u}
    ((functionSpaceVertexEquiv X.op C).symm (SSet.HomotopyCategory.objEquiv x)))

theorem mem_limitPreservingFunctors_obj_zero (X C : SSet.{v})
    (x : ((ihom X.op).obj C) _⦋0⦌) :
    x ∈ (limitPreservingFunctors.{u} X C).obj (op ⦋0⦌) ↔
      PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm x) :=
  mem_fullSubcategory_obj_zero _ x

instance quasicategory_limitPreservingFunctors (X C : SSet.{v}) [C.Quasicategory] :
    (limitPreservingFunctors.{u} X C : SSet.{v}).Quasicategory := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

/-- For a functor `F : LTop ⟶ Shat` and an étale slice map `e : X.op ⟶ LTop`, the restricted
functor `F_X = e ≫ F : X.op ⟶ Shat` of HTT Notation 6.3.5.19. -/
def restrictToTopos {X LTop Shat : SSet.{v}} (e : X.op ⟶ LTop) (F : LTop ⟶ Shat) :
    X.op ⟶ Shat :=
  e ≫ F

/-- **HTT Notation 6.3.5.19.** Given an ambient quasicategory `LTop` and a family of étale slice
functors `etaleSlice i : (X i).op ⟶ LTop`, a functor `F : LTop ⟶ Shat` is a *sheaf* if for every
`i`, the composite `F_{X i} = etaleSlice i ≫ F` preserves `u`-small limits. -/
def IsToposPresheafSheaf {ι : Type w} {X : ι → SSet.{v}} {LTop Shat : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (F : LTop ⟶ Shat) : Prop :=
  ∀ i : ι, PreservesSmallLimits.{u} (restrictToTopos (etaleSlice i) F)

/-- **HTT Notation 6.3.5.19.** The full subcategory `Shv̂(LTop^op)` of `Fun(LTop, Shat)` spanned
by those functors which are sheaves (`IsToposPresheafSheaf`). -/
def sheavesOnLTop {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v}) :
    ((ihom LTop).obj Shat).Subcomplex :=
  fullSubcategory _ (fun v ↦ IsToposPresheafSheaf.{u} etaleSlice
    ((functionSpaceVertexEquiv LTop Shat).symm (SSet.HomotopyCategory.objEquiv v)))

theorem mem_sheavesOnLTop_obj_zero {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v})
    (v : ((ihom LTop).obj Shat) _⦋0⦌) :
    v ∈ (sheavesOnLTop.{u} etaleSlice Shat).obj (op ⦋0⦌) ↔
      IsToposPresheafSheaf.{u} etaleSlice ((functionSpaceVertexEquiv LTop Shat).symm v) :=
  mem_fullSubcategory_obj_zero _ v

instance quasicategory_sheavesOnLTop {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v}) [Shat.Quasicategory] :
    (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}).Quasicategory := by
  let : ((ihom LTop).obj Shat).Quasicategory := functorSimplicialSet_quasicategory LTop Shat
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

/-- The restriction functor `F ↦ F_{X i}` from `sheavesOnLTop` to
`limitPreservingFunctors (X i) Shat` (HTT Notation 6.3.5.19 / Lemma 6.3.5.21). -/
def sheafRestriction {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v}) (i : ι) :
    (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}) ⟶
      (limitPreservingFunctors.{u} (X i) Shat : SSet.{v}) :=
  fullSubcategoryPre (etaleSlice i) fun F hF ↦ by
    change functionSpaceVertexEquiv (X i).op Shat (etaleSlice i ≫ F) ∈
      (limitPreservingFunctors.{u} (X i) Shat).obj (op ⦋0⦌)
    rw [mem_limitPreservingFunctors_obj_zero, Equiv.symm_apply_apply]
    change functionSpaceVertexEquiv LTop Shat F ∈
      (sheavesOnLTop.{u} etaleSlice Shat).obj (op ⦋0⦌) at hF
    rw [mem_sheavesOnLTop_obj_zero, Equiv.symm_apply_apply] at hF
    exact hF i

@[reassoc]
theorem sheafRestriction_ι {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v}) (i : ι) :
    sheafRestriction.{u} etaleSlice Shat i ≫ (limitPreservingFunctors.{u} (X i) Shat).ι =
      (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ (pre (etaleSlice i)).app Shat :=
  fullSubcategoryPre_ι _ _

theorem sheafRestriction_vertex {ι : Type w} {X : ι → SSet.{v}} {LTop : SSet.{v}}
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (Shat : SSet.{v}) (i : ι)
    (F : (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}) _⦋0⦌) :
    (functionSpaceVertexEquiv (X i).op Shat).symm
        ((sheafRestriction.{u} etaleSlice Shat i).app (op ⦋0⦌) F).val =
      restrictToTopos (etaleSlice i) ((functionSpaceVertexEquiv LTop Shat).symm F.val) :=
  fullSubcategoryPre_vertex _ _ F

/-! ### Pointwise limits in `limitPreservingFunctors` and `sheavesOnLTop` -/

section PointwiseLimits

variable {A C : SSet.{v}}

/-- A pointwise limit of small-limit-preserving functors again preserves small limits. -/
theorem preservesSmallLimits_of_pointwise_limitDiagram {K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (ihom A).obj C)
    (hq : ∀ a : A _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex a C))
    (hs : ∀ k : K _⦋0⦌, PreservesSmallLimits.{u} ((functionSpaceVertexEquiv A C).symm
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    PreservesSmallLimits.{u} ((functionSpaceVertexEquiv A C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro L _ c hc
  exact isLimitDiagram_comp_of_pointwise c q (fun x ↦ hq (c.app (op ⦋0⦌) x)) (fun k ↦ hs k c hc)

/-- A pointwise limit of sheaves on `LTop` is again a sheaf on `LTop`. -/
theorem isToposPresheafSheaf_of_pointwise_limitDiagram {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat K : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop)
    (q : simplicialLeftCone K ⟶ (ihom LTop).obj Shat)
    (hq : ∀ a : LTop _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex a Shat))
    (hs : ∀ k : K _⦋0⦌, IsToposPresheafSheaf.{u} etaleSlice
      ((functionSpaceVertexEquiv LTop Shat).symm
        ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsToposPresheafSheaf.{u} etaleSlice
      ((functionSpaceVertexEquiv LTop Shat).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro i L _ c hc
  have hlim := isLimitDiagram_comp_of_pointwise (c ≫ etaleSlice i) q
    (fun x ↦ hq ((c ≫ etaleSlice i).app (op ⦋0⦌) x))
    (fun k ↦ (Category.assoc c (etaleSlice i) _).symm ▸ hs k i c hc)
  exact (Category.assoc c (etaleSlice i) _) ▸ hlim

private theorem exists_limitDiagram_of_finite {D K : SSet.{v}} (hD : AdmitsFiniteColimits D.op)
    [K.Finite] (p : K ⟶ D) :
    ∃ c : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hD K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

/-- Limits in `limitPreservingFunctors X C` exist and are computed pointwise whenever the diagrams
of values have limits in `C`. -/
theorem exists_limitDiagram_limitPreservingFunctors {X C K : SSet.{v}} [C.Quasicategory]
    (p : K ⟶ (limitPreservingFunctors.{u} X C : SSet.{v}))
    (h : ∀ a : X.op _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c =
        p ≫ (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C ∧ IsLimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ (limitPreservingFunctors.{u} X C : SSet.{v}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ a : X.op _⦋0⦌, IsLimitDiagram
          (q ≫ (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C) := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  obtain ⟨c, hc, -, hval⟩ :=
    exists_pointwiseLimitDiagram (p ≫ (limitPreservingFunctors.{u} X C).ι) (fun a ↦ by
      simpa only [Category.assoc] using h a)
  have hbase (k : K _⦋0⦌) : PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_limitPreservingFunctors_obj_zero.{u} X C _).1 (p.app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range c ≤ limitPreservingFunctors.{u} X C := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact preservesSmallLimits_of_pointwise_limitDiagram.{u} c hval hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  have hq (a : X.op _⦋0⦌) :
      Subcomplex.lift c hrange ≫ (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C =
        c ≫ evalAtVertex a C := by
    rw [← Category.assoc, Subcomplex.lift_ι]
  have hval' (a : X.op _⦋0⦌) :
      IsLimitDiagram (Subcomplex.lift c hrange ≫ (limitPreservingFunctors.{u} X C).ι ≫
        evalAtVertex a C) :=
    (hq a).symm ▸ hval a
  have hlim : IsLimitDiagram (Subcomplex.lift c hrange) :=
    isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) _
      (isLimitDiagram_functor_of_pointwise _ fun a ↦
        (show (Subcomplex.lift c hrange ≫ (limitPreservingFunctors.{u} X C).ι) ≫ evalAtVertex a C =
          c ≫ evalAtVertex a C by rw [Subcomplex.lift_ι]) ▸ hval a)
  refine ⟨Subcomplex.lift c hrange, ?_, hlim, hval'⟩
  apply (cancel_mono (limitPreservingFunctors.{u} X C).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- A cone in `limitPreservingFunctors X C` is a limit cone iff its values are limit cones
(whenever those diagrams of values admit limits in `C`). -/
theorem isLimitDiagram_limitPreservingFunctors_iff {X C K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (limitPreservingFunctors.{u} X C : SSet.{v}))
    (h : ∀ a : X.op _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c =
        (simplicialLeftConeDiagram.app K ≫ q) ≫
          (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C ∧ IsLimitDiagram c) :
    IsLimitDiagram q ↔
      ∀ a : X.op _⦋0⦌, IsLimitDiagram
        (q ≫ (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C) := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  refine ⟨fun hq a ↦ ?_, fun hval ↦ ?_⟩
  · obtain ⟨r, hr, hlim, hrval⟩ := exists_limitDiagram_limitPreservingFunctors.{u} _ h
    exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim (hrval a)
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q
      (isLimitDiagram_functor_of_pointwise _ fun a ↦
        (Category.assoc q (limitPreservingFunctors.{u} X C).ι (evalAtVertex a C)).symm ▸ hval a)

/-- `limitPreservingFunctors X C` admits finite limits whenever `C` admits finite limits. -/
theorem admitsFiniteColimits_op_limitPreservingFunctors {X C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits (limitPreservingFunctors.{u} X C : SSet.{v}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_limitPreservingFunctors.{u} p fun _ ↦ exists_limitDiagram_of_finite hC _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- A square in `limitPreservingFunctors X C` is a pullback square iff it is pointwise a pullback
square in `C` (when `C` admits finite limits). -/
theorem isPullbackSquare_limitPreservingFunctors_iff {X C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op)
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (limitPreservingFunctors.{u} X C : SSet.{v})) :
    IsPullbackSquare s ↔
      ∀ a : X.op _⦋0⦌, IsPullbackSquare
        (s ≫ (limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C) := by
  refine (isLimitDiagram_limitPreservingFunctors_iff.{u} (K := (Λ[2, 2] : SSet.{v}))
    (horn22LeftConeIsoSquare.hom ≫ s) fun _ ↦ exists_limitDiagram_of_finite hC _).trans ?_
  refine forall_congr' fun a ↦ ?_
  exact Iff.of_eq (congrArg (fun f ↦ IsLimitDiagram (K := (Λ[2, 2] : SSet.{v})) f)
    (Category.assoc horn22LeftConeIsoSquare.hom s _))

/-- Limits in `sheavesOnLTop` exist and are computed pointwise whenever the diagrams of values have
limits in `Shat`. -/
theorem exists_limitDiagram_sheavesOnLTop {ι : Type w} {X : ι → SSet.{v}} {LTop Shat K : SSet.{v}}
    [Shat.Quasicategory] (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop)
    (p : K ⟶ (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}))
    (h : ∀ a : LTop _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ Shat,
      simplicialLeftConeDiagram.app K ≫ c =
        p ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat ∧ IsLimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ a : LTop _⦋0⦌, IsLimitDiagram
          (q ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat) := by
  let : ((ihom LTop).obj Shat).Quasicategory := functorSimplicialSet_quasicategory LTop Shat
  obtain ⟨c, hc, -, hval⟩ :=
    exists_pointwiseLimitDiagram (p ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι) (fun a ↦ by
      simpa only [Category.assoc] using h a)
  have hbase (k : K _⦋0⦌) : IsToposPresheafSheaf.{u} etaleSlice
      ((functionSpaceVertexEquiv LTop Shat).symm
        ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_sheavesOnLTop_obj_zero.{u} etaleSlice Shat _).1 (p.app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range c ≤ sheavesOnLTop.{u} etaleSlice Shat := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact isToposPresheafSheaf_of_pointwise_limitDiagram.{u} etaleSlice c hval hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  have hq (a : LTop _⦋0⦌) :
      Subcomplex.lift c hrange ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat =
        c ≫ evalAtVertex a Shat := by
    rw [← Category.assoc, Subcomplex.lift_ι]
  have hval' (a : LTop _⦋0⦌) :
      IsLimitDiagram (Subcomplex.lift c hrange ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫
        evalAtVertex a Shat) :=
    (hq a).symm ▸ hval a
  have hlim : IsLimitDiagram (Subcomplex.lift c hrange) :=
    isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) _
      (isLimitDiagram_functor_of_pointwise _ fun a ↦
        (show (Subcomplex.lift c hrange ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι) ≫
          evalAtVertex a Shat = c ≫ evalAtVertex a Shat by rw [Subcomplex.lift_ι]) ▸ hval a)
  refine ⟨Subcomplex.lift c hrange, ?_, hlim, hval'⟩
  apply (cancel_mono (sheavesOnLTop.{u} etaleSlice Shat).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- A cone in `sheavesOnLTop` is a limit cone iff its values at every object of `LTop` are limit
cones (whenever those diagrams of values admit limits in `Shat`). -/
theorem isLimitDiagram_sheavesOnLTop_iff {ι : Type w} {X : ι → SSet.{v}} {LTop Shat K : SSet.{v}}
    [Shat.Quasicategory] (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop)
    (q : simplicialLeftCone K ⟶ (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}))
    (h : ∀ a : LTop _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ Shat,
      simplicialLeftConeDiagram.app K ≫ c =
        (simplicialLeftConeDiagram.app K ≫ q) ≫
          (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat ∧ IsLimitDiagram c) :
    IsLimitDiagram q ↔
      ∀ a : LTop _⦋0⦌, IsLimitDiagram
        (q ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat) := by
  let : ((ihom LTop).obj Shat).Quasicategory := functorSimplicialSet_quasicategory LTop Shat
  refine ⟨fun hq a ↦ ?_, fun hval ↦ ?_⟩
  · obtain ⟨r, hr, hlim, hrval⟩ := exists_limitDiagram_sheavesOnLTop.{u} etaleSlice _ h
    exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim (hrval a)
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q
      (isLimitDiagram_functor_of_pointwise _ fun a ↦
        (Category.assoc q (sheavesOnLTop.{u} etaleSlice Shat).ι (evalAtVertex a Shat)).symm ▸
          hval a)

/-- `sheavesOnLTop` admits finite limits whenever `Shat` admits finite limits. -/
theorem admitsFiniteColimits_op_sheavesOnLTop {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op) :
    AdmitsFiniteColimits (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOnLTop.{u} etaleSlice p fun _ ↦
      exists_limitDiagram_of_finite hShat _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- The inclusion `sheavesOnLTop ↪ Fun(LTop, Shat)` is left exact when `Shat` admits finite limits. -/
theorem isLeftExact_sheavesOnLTop_ι {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op) :
    IsLeftExact (sheavesOnLTop.{u} etaleSlice Shat).ι := by
  let : ((ihom LTop).obj Shat).Quasicategory := functorSimplicialSet_quasicategory LTop Shat
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOnLTop.{u} etaleSlice hShat) _).2 fun K _ q hq ↦ ?_
  exact isLimitDiagram_functor_of_pointwise _ fun a ↦ by
    have h := (isLimitDiagram_sheavesOnLTop_iff.{u} etaleSlice q fun _ ↦
      exists_limitDiagram_of_finite hShat _).1 hq a
    exact (Category.assoc q (sheavesOnLTop.{u} etaleSlice Shat).ι (evalAtVertex a Shat)).symm ▸ h

/-- **Part of HTT Lemma 6.3.5.21.** The restriction functor `F ↦ F_{X i}` from `sheavesOnLTop` to
`limitPreservingFunctors (X i) Shat` is left exact whenever `Shat` admits finite limits. -/
theorem isLeftExact_sheafRestriction {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op) (i : ι) :
    IsLeftExact (sheafRestriction.{u} etaleSlice Shat i) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOnLTop.{u} etaleSlice hShat) _).2 fun K _ q hq ↦ ?_
  refine (isLimitDiagram_limitPreservingFunctors_iff.{u} _ fun _ ↦
    exists_limitDiagram_of_finite hShat _).2 fun a ↦ ?_
  have hev : (q ≫ sheafRestriction.{u} etaleSlice Shat i) ≫
      (limitPreservingFunctors.{u} (X i) Shat).ι ≫ evalAtVertex a Shat =
      q ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫
        evalAtVertex ((etaleSlice i).app (op ⦋0⦌) a) Shat := by
    rw [Category.assoc, sheafRestriction_ι_assoc, evalAtVertex_pre_local]
  rw [hev]
  exact (isLimitDiagram_sheavesOnLTop_iff.{u} etaleSlice q fun _ ↦
    exists_limitDiagram_of_finite hShat _).1 hq ((etaleSlice i).app (op ⦋0⦌) a)

/-- A square in `sheavesOnLTop` is a pullback square iff it is pointwise a pullback square in
`Shat` (when `Shat` admits finite limits). -/
theorem isPullbackSquare_sheavesOnLTop_iff {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op)
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v})) :
    IsPullbackSquare s ↔
      ∀ a : LTop _⦋0⦌, IsPullbackSquare
        (s ≫ (sheavesOnLTop.{u} etaleSlice Shat).ι ≫ evalAtVertex a Shat) := by
  refine (isLimitDiagram_sheavesOnLTop_iff.{u} etaleSlice (K := (Λ[2, 2] : SSet.{v}))
    (horn22LeftConeIsoSquare.hom ≫ s) fun _ ↦ exists_limitDiagram_of_finite hShat _).trans ?_
  refine forall_congr' fun a ↦ ?_
  exact Iff.of_eq (congrArg (fun f ↦ IsLimitDiagram (K := (Λ[2, 2] : SSet.{v})) f)
    (Category.assoc horn22LeftConeIsoSquare.hom s _))

/-- The restriction functor `sheafRestriction` preserves pullback squares when `Shat` admits finite
limits. -/
theorem isPullbackSquare_sheafRestriction {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op) (i : ι)
    {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v})}
    (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ sheafRestriction.{u} etaleSlice Shat i) :=
  isPullbackSquare_postcomp_of_isLeftExact
    (isLeftExact_sheafRestriction.{u} etaleSlice hShat i) hs

end PointwiseLimits

end SheavesOnLTop

/-! ### Universal morphisms and closure properties (HTT Definition 6.3.5.22 & Remark 6.3.5.23) -/

section UniversalMorphisms

/-- Abstract data specifying a family of restriction functors `F ↦ F_X` and left-exact pullback
functors `f̂^* : Shv(X) ⟶ Shv(Y)` with natural comparison maps `f̂^* F_X ⟶ F_Y`, as in
HTT Definition 6.3.5.22 and Remark 6.3.5.23. -/
structure UniversalMorphismSystem where
  /-- The ambient quasicategory of sheaves (playing `Shv̂(LTop^op)`). -/
  sheaves : SSet.{v}
  /-- The sheaf simplicial set is a quasicategory. -/
  sheavesQuasicategory : sheaves.Quasicategory
  /-- Index type for geometric morphisms `f^* : X ⟶ Y`. -/
  Index : Type w
  /-- For each geometric morphism `j`, the sheaf quasicategory `Shv_{Ŝ}(X)`. -/
  sourceSheaves : Index → SSet.{v}
  /-- For each geometric morphism `j`, the sheaf quasicategory `Shv_{Ŝ}(Y)`. -/
  targetSheaves : Index → SSet.{v}
  /-- Each `sourceSheaves j` is a quasicategory. -/
  sourceQuasicategory : ∀ j, (sourceSheaves j).Quasicategory
  /-- Each `targetSheaves j` is a quasicategory. -/
  targetQuasicategory : ∀ j, (targetSheaves j).Quasicategory
  /-- Restriction `F ↦ F_X` to the source topos of `j`. -/
  sourceRestriction : ∀ j, sheaves ⟶ sourceSheaves j
  /-- Restriction `F ↦ F_Y` to the target topos of `j`. -/
  targetRestriction : ∀ j, sheaves ⟶ targetSheaves j
  /-- Left-exact pullback functor `f̂^* : Shv_{Ŝ}(X) ⟶ Shv_{Ŝ}(Y)` (HTT Remark 6.3.5.18). -/
  pullbackFunctor : ∀ j, sourceSheaves j ⟶ targetSheaves j
  /-- Natural comparison transformation `θ_j : f̂^* (-)_X ⟹ (-)_Y`. -/
  comparison : ∀ j, sheaves ⊗ (Δ[1] : SSet.{v}) ⟶ targetSheaves j
  /-- At `0 ∈ Δ[1]`, `comparison j` is `F ↦ f̂^* F_X`. -/
  comparison_zero : ∀ j, SSet.ι₀ ≫ comparison j = sourceRestriction j ≫ pullbackFunctor j
  /-- At `1 ∈ Δ[1]`, `comparison j` is `F ↦ F_Y`. -/
  comparison_one : ∀ j, SSet.ι₁ ≫ comparison j = targetRestriction j
  /-- Source restriction is left exact (HTT Lemma 6.3.5.21). -/
  sourceRestriction_leftExact : ∀ j, IsLeftExact (sourceRestriction j)
  /-- Target restriction is left exact (HTT Lemma 6.3.5.21). -/
  targetRestriction_leftExact : ∀ j, IsLeftExact (targetRestriction j)
  /-- The pullback functor `f̂^*` is left exact (HTT Remark 6.3.5.18). -/
  pullbackFunctor_leftExact : ∀ j, IsLeftExact (pullbackFunctor j)

attribute [instance] UniversalMorphismSystem.sheavesQuasicategory
  UniversalMorphismSystem.sourceQuasicategory UniversalMorphismSystem.targetQuasicategory

/-- Specialize `UniversalMorphismSystem` directly to `sheavesOnLTop etaleSlice Shat` when `Shat`
admits finite limits: all quasicategory and restriction left-exactness obligations are discharged
automatically by `isLeftExact_sheafRestriction`. -/
def UniversalMorphismSystem.ofSheavesOnLTop {ι : Type w} {X : ι → SSet.{v}}
    {LTop Shat : SSet.{v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op)
    {J : Type w} (dom cod : J → ι)
    (pullbackFunctor : ∀ j : J,
      (limitPreservingFunctors.{u} (X (dom j)) Shat : SSet.{v}) ⟶
        (limitPreservingFunctors.{u} (X (cod j)) Shat : SSet.{v}))
    (pullbackFunctor_leftExact : ∀ j : J, IsLeftExact (pullbackFunctor j))
    (comparison : ∀ j : J,
      (sheavesOnLTop.{u} etaleSlice Shat : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶
        (limitPreservingFunctors.{u} (X (cod j)) Shat : SSet.{v}))
    (comparison_zero : ∀ j : J,
      SSet.ι₀ ≫ comparison j = sheafRestriction.{u} etaleSlice Shat (dom j) ≫ pullbackFunctor j)
    (comparison_one : ∀ j : J,
      SSet.ι₁ ≫ comparison j = sheafRestriction.{u} etaleSlice Shat (cod j)) :
    UniversalMorphismSystem.{v, w} where
  sheaves := sheavesOnLTop.{u} etaleSlice Shat
  sheavesQuasicategory := quasicategory_sheavesOnLTop.{u} etaleSlice Shat
  Index := J
  sourceSheaves j := limitPreservingFunctors.{u} (X (dom j)) Shat
  targetSheaves j := limitPreservingFunctors.{u} (X (cod j)) Shat
  sourceQuasicategory j := quasicategory_limitPreservingFunctors.{u} (X (dom j)) Shat
  targetQuasicategory j := quasicategory_limitPreservingFunctors.{u} (X (cod j)) Shat
  sourceRestriction j := sheafRestriction.{u} etaleSlice Shat (dom j)
  targetRestriction j := sheafRestriction.{u} etaleSlice Shat (cod j)
  pullbackFunctor := pullbackFunctor
  comparison := comparison
  comparison_zero := comparison_zero
  comparison_one := comparison_one
  sourceRestriction_leftExact j := isLeftExact_sheafRestriction.{u} etaleSlice hShat (dom j)
  targetRestriction_leftExact j := isLeftExact_sheafRestriction.{u} etaleSlice hShat (cod j)
  pullbackFunctor_leftExact := pullbackFunctor_leftExact

set_option linter.checkUnivs false in
/-- Bundle a family of ∞-topoi (`HigherToposTheory.IsInfinityTopos`) and geometric morphisms
(`HigherToposTheory.GeometricMorphism`) together with étale slice functors into `LTop`, producing a
`UniversalMorphismSystem` on `sheavesOnLTop`. -/
def UniversalMorphismSystem.ofInfinityTopoi {ι : Type w}
    {X : ι → SSet.{max (u + 1) v}}
    (_hTopos : ∀ i : ι, IsInfinityTopos.{u, v} (X i))
    {LTop Shat : SSet.{max (u + 1) v}} [Shat.Quasicategory]
    (etaleSlice : ∀ i : ι, (X i).op ⟶ LTop) (hShat : AdmitsFiniteColimits Shat.op)
    {J : Type w} (dom cod : J → ι)
    (_geom : ∀ j : J, GeometricMorphism.{u, v} (X (cod j)) (X (dom j)))
    (pullbackFunctor : ∀ j : J,
      (limitPreservingFunctors.{u} (X (dom j)) Shat : SSet.{max (u + 1) v}) ⟶
        (limitPreservingFunctors.{u} (X (cod j)) Shat : SSet.{max (u + 1) v}))
    (pullbackFunctor_leftExact : ∀ j : J, IsLeftExact (pullbackFunctor j))
    (comparison : ∀ j : J,
      (sheavesOnLTop.{u} etaleSlice Shat : SSet.{max (u + 1) v}) ⊗ (Δ[1] : SSet.{max (u + 1) v}) ⟶
        (limitPreservingFunctors.{u} (X (cod j)) Shat : SSet.{max (u + 1) v}))
    (comparison_zero : ∀ j : J,
      SSet.ι₀ ≫ comparison j = sheafRestriction.{u} etaleSlice Shat (dom j) ≫ pullbackFunctor j)
    (comparison_one : ∀ j : J,
      SSet.ι₁ ≫ comparison j = sheafRestriction.{u} etaleSlice Shat (cod j)) :
    UniversalMorphismSystem.{max (u + 1) v, w} :=
  UniversalMorphismSystem.ofSheavesOnLTop.{u} etaleSlice hShat dom cod
    pullbackFunctor pullbackFunctor_leftExact comparison comparison_zero comparison_one

/-- For a morphism `α : Δ[1] ⟶ S.sheaves` (from `F` to `G`) and a geometric morphism index `j`,
the induced commutative square in `S.targetSheaves j`:
```
  f̂^* F_X ──f̂^*(α_X)──▶ f̂^* G_X
     │                      │
  θ_j(F)                 θ_j(G)
     ▼                      ▼
    F_Y   ────α_Y─────▶    G_Y
```
from HTT Definition 6.3.5.22. -/
def UniversalMorphismSystem.inducedSquare (S : UniversalMorphismSystem.{v, w}) (j : S.Index)
    (α : (Δ[1] : SSet.{v}) ⟶ S.sheaves) :
    (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ S.targetSheaves j :=
  (α ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ S.comparison j

/-- The top horizontal edge of `S.inducedSquare j α` is `α ≫ S.sourceRestriction j ≫ S.pullbackFunctor j`. -/
theorem UniversalMorphismSystem.inducedSquare_top (S : UniversalMorphismSystem.{v, w}) (j : S.Index)
    (α : (Δ[1] : SSet.{v}) ⟶ S.sheaves) :
    SSet.ι₀ ≫ S.inducedSquare j α = α ≫ S.sourceRestriction j ≫ S.pullbackFunctor j := by
  dsimp only [UniversalMorphismSystem.inducedSquare]
  rw [← Category.assoc, ι₀_comp_tensorHom_id, Category.assoc, S.comparison_zero]

/-- The bottom horizontal edge of `S.inducedSquare j α` is `α ≫ S.targetRestriction j`. -/
theorem UniversalMorphismSystem.inducedSquare_bottom (S : UniversalMorphismSystem.{v, w}) (j : S.Index)
    (α : (Δ[1] : SSet.{v}) ⟶ S.sheaves) :
    SSet.ι₁ ≫ S.inducedSquare j α = α ≫ S.targetRestriction j := by
  dsimp only [UniversalMorphismSystem.inducedSquare]
  rw [← Category.assoc, ι₁_comp_tensorHom_id, Category.assoc, S.comparison_one]

/-- **HTT Definition 6.3.5.22.** A morphism `α : Δ[1] ⟶ S.sheaves` is *universal* if for every
geometric morphism index `j : S.Index`, the induced square `S.inducedSquare j α` is a pullback
square in `S.targetSheaves j`. -/
def IsUniversalMorphism (S : UniversalMorphismSystem.{v, w})
    (α : (Δ[1] : SSet.{v}) ⟶ S.sheaves) : Prop :=
  ∀ j : S.Index, IsPullbackSquare (S.inducedSquare j α)

/-! #### HTT Remark 6.3.5.23(1): Every equivalence is universal -/

/-- **HTT Remark 6.3.5.23 (equivalences).** Every equivalence in `S.sheaves` is universal. -/
theorem isUniversalMorphism_of_isEquivalence (S : UniversalMorphismSystem.{v, w})
    {α : (Δ[1] : SSet.{v}) ⟶ S.sheaves} (hα : IsEquivalenceEdge α) :
    IsUniversalMorphism S α := by
  intro j
  refine isPullbackSquare_of_isIso_horizontal (S.inducedSquare j α) ?_ ?_
  · rw [S.inducedSquare_top j α]
    exact hα.comp_functor (S.sourceRestriction j ≫ S.pullbackFunctor j)
  · rw [S.inducedSquare_bottom j α]
    exact hα.comp_functor (S.targetRestriction j)

/-- Every identity edge in `S.sheaves` is universal. -/
theorem isUniversalMorphism_const (S : UniversalMorphismSystem.{v, w})
    (F : S.sheaves _⦋0⦌) :
    IsUniversalMorphism S (SSet.const F) :=
  isUniversalMorphism_of_isEquivalence S (isEquivalenceEdge_const F)

/-! #### HTT Remark 6.3.5.23(2): Closure under composition (and left cancellation) -/

/-- **HTT Remark 6.3.5.23 (composition & left cancellation).** Given a 2-simplex
`σ : Δ[2] ⟶ S.sheaves` exhibiting `stdSimplex.δ 1 ≫ σ` as a composite of `stdSimplex.δ 2 ≫ σ`
followed by `stdSimplex.δ 0 ≫ σ`, if the second edge `stdSimplex.δ 0 ≫ σ` is universal, then the
first edge `stdSimplex.δ 2 ≫ σ` is universal if and only if the composite `stdSimplex.δ 1 ≫ σ` is
universal. -/
theorem isUniversalMorphism_left_iff_outer_of_right (S : UniversalMorphismSystem.{v, w})
    (σ : (Δ[2] : SSet.{v}) ⟶ S.sheaves)
    (hright : IsUniversalMorphism S (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversalMorphism S (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsUniversalMorphism S (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  refine forall_congr' fun j ↦ ?_
  let P : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ S.targetSheaves j :=
    (σ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ S.comparison j
  have hface (k : Fin 3) :
      (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ P = S.inducedSquare j (stdSimplex.δ k ≫ σ) := by
    dsimp only [P, UniversalMorphismSystem.inducedSquare]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hR : IsPullbackSquare (rightSquareInclusion ≫ P) := by
    change IsPullbackSquare ((stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ P)
    rw [hface 0]
    exact hright j
  have hiff := isPullbackSquare_left_iff_outer_of_right P hR
  change IsPullbackSquare ((stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ P) ↔
    IsPullbackSquare ((stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ P) at hiff
  rwa [hface 2, hface 1] at hiff

/-- **HTT Remark 6.3.5.23 (composition).** Universal morphisms are closed under composition:
for any 2-simplex `σ : Δ[2] ⟶ S.sheaves`, if `stdSimplex.δ 2 ≫ σ` and `stdSimplex.δ 0 ≫ σ` are
universal, then `stdSimplex.δ 1 ≫ σ` is universal. -/
theorem isUniversalMorphism_comp (S : UniversalMorphismSystem.{v, w})
    (σ : (Δ[2] : SSet.{v}) ⟶ S.sheaves)
    (hfirst : IsUniversalMorphism S (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hsecond : IsUniversalMorphism S (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversalMorphism S (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  (isUniversalMorphism_left_iff_outer_of_right S σ hsecond).1 hfirst

/-- **Left cancellation for universal morphisms.** If `stdSimplex.δ 0 ≫ σ` and
`stdSimplex.δ 1 ≫ σ` are universal, then `stdSimplex.δ 2 ≫ σ` is universal. -/
theorem isUniversalMorphism_of_comp_right (S : UniversalMorphismSystem.{v, w})
    (σ : (Δ[2] : SSet.{v}) ⟶ S.sheaves)
    (hsecond : IsUniversalMorphism S (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (hcomp : IsUniversalMorphism S (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    IsUniversalMorphism S (stdSimplex.δ (2 : Fin 3) ≫ σ) :=
  (isUniversalMorphism_left_iff_outer_of_right S σ hsecond).2 hcomp

/-! #### HTT Remark 6.3.5.23(3): Stability under pullbacks -/

/-- **HTT Remark 6.3.5.23 (pullback stability, horizontal orientation).** Let
`sq : Δ[1] ⊗ Δ[1] ⟶ S.sheaves` be a pullback square. If its bottom edge `SSet.ι₁ ≫ sq` is
universal, then its top edge `SSet.ι₀ ≫ sq` is universal. -/
theorem isUniversalMorphism_of_pullback (S : UniversalMorphismSystem.{v, w})
    {sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ S.sheaves}
    (hsq : IsPullbackSquare sq)
    (hbottom : IsUniversalMorphism S (SSet.ι₁ ≫ sq)) :
    IsUniversalMorphism S (SSet.ι₀ ≫ sq) := by
  intro j
  let C : ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ S.targetSheaves j :=
    (sq ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ S.comparison j
  have hfront : IsPullbackSquare (SSet.ι₀ ≫ C) := by
    have heq : SSet.ι₀ ≫ C = sq ≫ S.sourceRestriction j ≫ S.pullbackFunctor j := by
      dsimp only [C]
      rw [← Category.assoc, ι₀_comp_tensorHom_id, Category.assoc, S.comparison_zero]
    rw [heq, ← Category.assoc]
    exact isPullbackSquare_postcomp_of_isLeftExact (S.pullbackFunctor_leftExact j)
      (isPullbackSquare_postcomp_of_isLeftExact (S.sourceRestriction_leftExact j) hsq)
  have hback : IsPullbackSquare (SSet.ι₁ ≫ C) := by
    have heq : SSet.ι₁ ≫ C = sq ≫ S.targetRestriction j := by
      dsimp only [C]
      rw [← Category.assoc, ι₁_comp_tensorHom_id, Category.assoc, S.comparison_one]
    rw [heq]
    exact isPullbackSquare_postcomp_of_isLeftExact (S.targetRestriction_leftExact j) hsq
  have hbot : IsPullbackSquare ((SSet.ι₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C) := by
    have heq : (SSet.ι₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C = S.inducedSquare j (SSet.ι₁ ≫ sq) := by
      dsimp only [C, UniversalMorphismSystem.inducedSquare]
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rw [heq]
    exact hbottom j
  have htop := isPullbackSquare_cube_top_of_faces C hfront hback hbot
  have heq : (SSet.ι₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ C = S.inducedSquare j (SSet.ι₀ ≫ sq) := by
    dsimp only [C, UniversalMorphismSystem.inducedSquare]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rwa [heq] at htop

/-- **HTT Remark 6.3.5.23 (pullback stability, vertical orientation).** Let
`sq : Δ[1] ⊗ Δ[1] ⟶ S.sheaves` be a pullback square. If its right vertical edge
`leftCylinderEndpoint 1 Δ[1] ≫ sq` is universal, then its left vertical edge
`leftCylinderEndpoint 0 Δ[1] ≫ sq` is universal. -/
theorem isUniversalMorphism_of_pullback_vertical (S : UniversalMorphismSystem.{v, w})
    {sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ S.sheaves}
    (hsq : IsPullbackSquare sq)
    (hright : IsUniversalMorphism S (leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ sq)) :
    IsUniversalMorphism S (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ sq) := by
  have h := isUniversalMorphism_of_pullback S ((isPullbackSquare_swap sq).2 hsq)
    (by
      rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
      exact hright)
  rwa [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint] at h

private theorem arrowVertexEquiv_δ_local {X : SSet.{v}}
    (F : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj X) (i : Fin 2) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{v}))
        (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ uncurry F := by
  let point : (𝟙_ SSet.{v}) ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from _
  have hp : point.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
  have h :
      (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) =
        point ≫ stdSimplex.δ i ≫ F := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (stdSimplex.δ i ≫ F).app (op ⦋0⦌) (point.app (op ⦋0⦌) PUnit.unit)
    rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  change uncurry' ((SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ F))) = _
  rw [h, uncurry', uncurry_natural_left, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry F) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd]
    have hi : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact SSet.stdSimplex.δ_zero_eq_const
      · exact SSet.stdSimplex.δ_one_eq_const
    rw [hi, SSet.comp_const, SSet.comp_const, SSet.comp_const]

/-- **Bridge to HTT Notation 6.1.3.4 (`IsPullbackStableArrowClass`).** The collection of universal
morphisms in `S.sheaves` is a pullback-stable arrow class in the sense of
`HigherToposTheory.IsPullbackStableArrowClass`. -/
theorem isPullbackStableArrowClass_universalMorphisms (S : UniversalMorphismSystem.{v, w}) :
    IsPullbackStableArrowClass
      (show Set ((Δ[1] : SSet.{v}) ⟶ S.sheaves) from {α | IsUniversalMorphism S α}) := by
  intro F hlim htarget
  have hpb : IsPullbackSquare (uncurry F) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hlim)
  have h0 : arrowVertexEquiv S.sheaves (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.ι₁ ≫ uncurry F :=
    arrowVertexEquiv_δ_local F 0
  have h1 : arrowVertexEquiv S.sheaves (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
      SSet.ι₀ ≫ uncurry F :=
    arrowVertexEquiv_δ_local F 1
  rw [Set.mem_ofPred_eq, h1]
  rw [Set.mem_ofPred_eq, h0] at htarget
  exact isUniversalMorphism_of_pullback S hpb htarget

end UniversalMorphisms

end

end HigherToposTheory.UniversalToposSheafMorphisms
