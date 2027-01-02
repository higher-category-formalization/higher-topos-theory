module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.ArrowPullbacks

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.Quasicategories
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.CartesianInitialObjects
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import LeanFormalizations.Quasicategories.TriangleLongEdgeAnodyne

/-!
# Factorization systems in ∞-categories

[HTT §5.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=387) (April 9, 2017 edition,
printed pp. 369–373, PDF pp. 387–391): Definition 5.2.8.1, Remark 5.2.8.3, Notation 5.2.8.4,
Remark 5.2.8.5, Proposition 5.2.8.6, Definition 5.2.8.8, Example 5.2.8.9, Remark 5.2.8.10,
Proposition 5.2.8.11, Remark 5.2.8.12, Corollary 5.2.8.13, Remark 5.2.8.14, and Example 5.2.8.15.

The edge endpoints `edgeSource` and `edgeTarget`, the predicate `IsEquivalenceEdge` and the
helper `isIso_homMk_of_edge_eq` live in `Chapter5/FactorizationHelpers`, which this module
re-exports.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rlp_monomorphisms_of_fibration_of_homotopyInverse)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Edges, orthogonality (Definition 5.2.8.1), Remark 5.2.8.3, Notation 5.2.8.4 -/

private theorem delta_one_comp_eq_const_edgeSource {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (edgeSource f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]

private theorem delta_zero_comp_eq_const_edgeTarget {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const (edgeTarget f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]

private theorem simplicialJoinInl_joinStdIso00 :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl 0 0]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem simplicialJoinInr_joinStdIso00 :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr 0 0]
  congr 1
  ext i
  fin_cases i
  rfl

/-- View an edge `f : Δ[1] ⟶ C` as a vertex of the undercategory `C_{f(0)/}`. -/
def edgeToUndercategoryVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource f))).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ f, by
      rw [← Category.assoc, simplicialJoinInl_joinStdIso00, delta_one_comp_eq_const_edgeSource]⟩

/-- View a vertex of an overcategory `U_{/y}` as an edge `Δ[1] ⟶ U` ending at `y`. -/
def overcategoryVertexToEdge {U : SSet.{u}} (y : U _⦋0⦌)
    (x : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ U :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.const y) x).val

/-- View an edge `g : Δ[1] ⟶ U` as a vertex of `U_{/g(1)}`. -/
def edgeToOvercategoryVertex {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U) :
    (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g))).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ g, by
      rw [← Category.assoc, simplicialJoinInr_joinStdIso00, delta_zero_comp_eq_const_edgeTarget]⟩

private theorem overcategoryVertexToEdge_target {U : SSet.{u}} (y : U _⦋0⦌)
    (x : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    edgeTarget (overcategoryVertexToEdge y x) = y := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ overcategoryVertexToEdge y x = SSet.const y := by
    rw [overcategoryVertexToEdge, ← simplicialJoinInr_joinStdIso00,
      Category.assoc, Iso.hom_inv_id_assoc]
    exact (simplicialOvercategoryVertexEquiv (SSet.const y) x).property
  have h' := delta_zero_comp_eq_const_edgeTarget (overcategoryVertexToEdge y x)
  have hEq := congrArg SSet.yonedaEquiv (h'.symm.trans h)
  simpa [SSet.yonedaEquiv_const] using hEq

private theorem overcategoryVertexToEdge_source {U : SSet.{u}} (y : U _⦋0⦌)
    (x : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    edgeSource (overcategoryVertexToEdge y x) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) x := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ overcategoryVertexToEdge y x =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) x) := by
    rw [overcategoryVertexToEdge, ← simplicialJoinInl_joinStdIso00,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [simplicialOvercategoryVertexEquiv_apply_val,
      ← simplicialOvercategoryProjection_homEquiv (SSet.const y) (SSet.yonedaEquiv.symm x),
      SSet.yonedaEquiv_symm_comp]
  have h' := delta_one_comp_eq_const_edgeSource (overcategoryVertexToEdge y x)
  have hEq := congrArg SSet.yonedaEquiv (h'.symm.trans h)
  simpa [SSet.yonedaEquiv_const] using hEq

private theorem overcategoryVertexToEdge_edgeToOvercategoryVertex {U : SSet.{u}}
    (g : (Δ[1] : SSet.{u}) ⟶ U) :
    overcategoryVertexToEdge (edgeTarget g) (edgeToOvercategoryVertex g) = g := by
  unfold overcategoryVertexToEdge edgeToOvercategoryVertex
  rw [Equiv.apply_symm_apply]
  simp only [Iso.inv_hom_id_assoc]

private theorem edgeToOvercategoryVertex_eq_of_overcategoryVertexToEdge {U : SSet.{u}}
    {y : U _⦋0⦌}
    (x : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    {g : (Δ[1] : SSet.{u}) ⟶ U} (hg : overcategoryVertexToEdge y x = g) :
    ∀ (h : edgeTarget g = y),
      h ▸ (edgeToOvercategoryVertex g) = x := by
  intro h
  subst h
  apply (simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g))).injective
  apply Subtype.ext
  unfold edgeToOvercategoryVertex
  rw [Equiv.apply_symm_apply]
  exact (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) hg.symm).trans (Iso.hom_inv_id_assoc _ _)

/-- The opposite edge `fᵒᵖ : Δ[1] ⟶ Cᵒᵖ` of `f : Δ[1] ⟶ C`. -/
@[expose]
def edgeOp {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : (Δ[1] : SSet.{u}) ⟶ C.op :=
  (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f

/-- **HTT Definition 5.2.8.1.** Let `f : A → B` and `g : X → Y` be morphisms in an ∞-category `C`.
We say that `f` is *left orthogonal* to `g` (or `g` is *right orthogonal* to `f`), written
`IsOrthogonal f g`, if for every commutative square
```
A → X
f↓   ↓g
B → Y
```
in `C` — given by a diagonal `yU ∈ C_{A/}` together with lifts `bO, xO ∈ C_{A//Y} = (C_{A/})_{/yU}`
of `f` and `g` — the mapping space `Hom^R_{C_{A//Y}}(bO, xO)` is weakly contractible. -/
@[expose]
def IsOrthogonal {C : SSet.{u}} (f g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection (SSet.const (edgeSource f))
  ∀ (yU : U _⦋0⦌)
    (bO xO : (simplicialOvercategory (SSet.const yU : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌),
    (simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO =
      edgeToUndercategoryVertex f →
    overcategoryVertexToEdge yU xO ≫ πU = g →
    HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (rightMappingSpace bO xO))

/-- **HTT Notation 5.2.8.4.** The collection `S^⊥` of morphisms in `C` right orthogonal to every
morphism in `S`. -/
@[expose]
def rightOrthogonal {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  { g | ∀ f ∈ S, IsOrthogonal f g }

/-- **HTT Notation 5.2.8.4.** The collection `^⊥ S` of morphisms in `C` left orthogonal to every
morphism in `S`. -/
@[expose]
def leftOrthogonal {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  { f | ∀ g ∈ S, IsOrthogonal f g }

/-! #### Remark 5.2.8.3: Reformulation via postcomposition in `C_{A/}` -/

private abbrev joinAssoc3 (A B D : SSet.{u}) :
    simplicialJoin (simplicialJoin A B) D ≅ simplicialJoin A (simplicialJoin B D) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator A B D

private abbrev joinPtPtRightIso (T : SSet.{u}) :
    simplicialJoin (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
      simplicialJoin T (Δ[1] : SSet.{u}) :=
  joinAssoc3 T (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl T).prod (simplicialJoinStdIso 0 0))

set_option backward.isDefEq.respectTransparency false in
private theorem inl_joinPtPtRightIso (T : SSet.{u}) :
    simplicialJoinInl (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
        (joinPtPtRightIso T).hom =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  have h1 : simplicialJoinInl (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      (joinAssoc3 T (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator T Δ[0] Δ[0]
  simp only [joinPtPtRightIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    ← Category.assoc]
  rw [h1, ← Functor.map_comp, prod_comp, Category.id_comp]
  exact congrArg (fun k ↦ simplicialJoinBifunctor.map (𝟙 T ×ₘ k)) simplicialJoinInl_joinStdIso00

set_option backward.isDefEq.respectTransparency false in
private theorem map_inl_joinPtPtRightIso (T : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl T (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinPtPtRightIso T).hom =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2)) := by
  have h1 : simplicialJoinBifunctor.map (simplicialJoinInl T (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 T (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator T Δ[0] Δ[0]
  simp only [joinPtPtRightIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    ← Category.assoc]
  rw [h1, ← Functor.map_comp, prod_comp, Category.id_comp]
  exact congrArg (fun k ↦ simplicialJoinBifunctor.map (𝟙 T ×ₘ k)) simplicialJoinInr_joinStdIso00

set_option backward.isDefEq.respectTransparency false in
private theorem map_inr_joinPtPtRightIso (T : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinPtPtRightIso T).hom =
      (simplicialJoinStdIso 0 0).hom ≫ simplicialJoinInr T (Δ[1] : SSet.{u}) := by
  have h1 : simplicialJoinBifunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 T (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
      simplicialJoinInr T (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator T Δ[0] Δ[0]
  simp only [joinPtPtRightIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    ← Category.assoc]
  rw [h1]
  exact simplicialJoinInr_naturality (𝟙 T) (simplicialJoinStdIso 0 0).hom

set_option backward.isDefEq.respectTransparency false in
private theorem inl_inl_joinPtPtRightIso (T : SSet.{u}) :
    simplicialJoinInl T (Δ[0] : SSet.{u}) ≫
        simplicialJoinInl (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
        (joinPtPtRightIso T).hom =
      simplicialJoinInl T (Δ[1] : SSet.{u}) := by
  rw [inl_joinPtPtRightIso]
  exact (simplicialJoinInl_naturality (𝟙 T) (stdSimplex.δ (1 : Fin 2))).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem joinPtPtRightIso_naturality {T S : SSet.{u}} (k : T ⟶ S) :
    simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinPtPtRightIso S).hom =
      (joinPtPtRightIso T).hom ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  have h1 : simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 S (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
      (joinAssoc3 T (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality k
      (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
    rw [← prod_id, CategoryTheory.Functor.map_id] at h
    exact h
  simp only [joinPtPtRightIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    ← Category.assoc]
  rw [h1]
  simp only [Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]

private theorem const_app_zero {X C : SSet.{u}} (x : C _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const x : X ⟶ C).app (op ⦋0⦌) v = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

/-- Convert a vertex `bO` of `U_{/y}` over `bU` into a vertex of the target fiber
`U_{/(δ 0 ≫ g)} ×_U {bU}` (where `y = g(1)`). -/
private def overcategoryVertexToTargetFiber {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU) :
    (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌ :=
  SSet.yonedaEquiv
    ((simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) Δ[0]).symm
      ⟨(simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g)) bO).val,
        by
          rw [SSet.comp_const, simplicialOvercategoryVertexEquiv_apply_val,
            ← simplicialOvercategoryProjection_homEquiv (SSet.const (edgeTarget g))
              (SSet.yonedaEquiv.symm bO), SSet.yonedaEquiv_symm_comp, hb, SSet.yonedaEquiv_symm_zero],
        (simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g)) bO).property.trans
          (delta_zero_comp_eq_const_edgeTarget g).symm⟩)

/-- Convert a vertex of `U_{/(δ 0 ≫ g)} ×_U {bU}` back to a vertex of `U_{/g(1)}` over `bU`. -/
private def targetFiberToOvercategoryVertex {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (h : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g))).symm
    ⟨(simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
        (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) Δ[0] (SSet.yonedaEquiv.symm h)).val,
      (simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
        (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) Δ[0] (SSet.yonedaEquiv.symm h)).property.2.trans
        (delta_zero_comp_eq_const_edgeTarget g)⟩

private theorem targetFiberToOvercategoryVertex_proj {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (h : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌)
        (targetFiberToOvercategoryVertex g bU h) = bU := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val]
  unfold targetFiberToOvercategoryVertex
  rw [Equiv.apply_symm_apply]
  exact ((simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
    (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) Δ[0] (SSet.yonedaEquiv.symm h)).property.1).trans
    (by rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero])

private theorem overcategoryVertexToTargetFiber_leftInv {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (h : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌) :
    overcategoryVertexToTargetFiber g bU (targetFiberToOvercategoryVertex g bU h)
      (targetFiberToOvercategoryVertex_proj g bU h) = h := by
  apply SSet.yonedaEquiv.symm.injective
  apply simplicialOvercategoryFiber_hom_ext
  unfold overcategoryVertexToTargetFiber targetFiberToOvercategoryVertex
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [Equiv.apply_symm_apply]

private theorem overcategoryVertexToTargetFiber_homEquiv {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU)
    (T : SSet.{u}) :
    (simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
      (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) T
      (SSet.const (overcategoryVertexToTargetFiber g bU bO hb))).val =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from T ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialOvercategoryVertexEquiv (SSet.const (edgeTarget g)) bO).val := by
  have hconst : (SSet.const (overcategoryVertexToTargetFiber g bU bO hb) : T ⟶ _) =
      stdSimplex.isTerminalObj₀.from T ≫
        SSet.yonedaEquiv.symm (overcategoryVertexToTargetFiber g bU bO hb) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hconst, simplicialOvercategoryFiberHomEquiv_naturality]
  unfold overcategoryVertexToTargetFiber
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Forward map of `overcategoryEdgeFiberPointEquiv`. -/
private def overcategoryEdgeFiberToFun {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU)
    (T : SSet.{u}) (a : T ⟶ rightMappingSpace bO (edgeToOvercategoryVertex g)) :
    T ⟶ pullback (cartesianEdgeFiberSquareTop g (SSet.const bU))
      (SSet.const (overcategoryVertexToTargetFiber g bU bO hb) : (Δ[0] : SSet.{u}) ⟶ _) := by
  let O := simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)
  let xO : O _⦋0⦌ := edgeToOvercategoryVertex g
  let aO := rightMappingSpaceHomEquiv T bO xO a
  let aU := simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) (simplicialJoin T Δ[0]) aO.val
  let θ : simplicialJoin T (Δ[1] : SSet.{u}) ⟶ U := (joinPtPtRightIso T).inv ≫ aU.val
  have hθ_inr : simplicialJoinInr T (Δ[1] : SSet.{u}) ≫ θ = g := by
    apply (cancel_epi (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [← Category.assoc, ← map_inr_joinPtPtRightIso T, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ O ↦
      (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) Δ[0] k).val) aO.property.2
    rw [simplicialOvercategoryHomEquiv_naturality] at h1
    refine h1.trans ?_
    rw [← SSet.yonedaEquiv_symm_zero xO, ← simplicialOvercategoryVertexEquiv_apply_val]
    unfold xO edgeToOvercategoryVertex
    rw [Equiv.apply_symm_apply]
  have hθ_inl : simplicialJoinInl T (Δ[1] : SSet.{u}) ≫ θ =
      stdSimplex.isTerminalObj₀.from T ≫ SSet.const bU := by
    rw [SSet.comp_const, ← inl_inl_joinPtPtRightIso T, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
    have h4 : simplicialJoinInl T (Δ[0] : SSet.{u}) ≫
        simplicialJoinInl (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫ aU.val =
        simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ aO.val ≫
          simplicialOvercategoryProjection (SSet.const (edgeTarget g)) := by
      rw [← simplicialOvercategoryProjection_homEquiv (SSet.const (edgeTarget g)) aO.val]
    rw [h4, ← Category.assoc, aO.property.1, SSet.const_comp, hb]
  let f1 : T ⟶ simplicialOvercategoryFiber g (SSet.const bU) :=
    (simplicialOvercategoryFiberHomEquiv g (SSet.const bU) T).symm ⟨θ, hθ_inl, hθ_inr⟩
  refine pullback.lift f1 (stdSimplex.isTerminalObj₀.from T) ?_
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict, Equiv.apply_symm_apply]
  dsimp only
  rw [SSet.comp_const (stdSimplex.isTerminalObj₀.from T)
    (overcategoryVertexToTargetFiber g bU bO hb), overcategoryVertexToTargetFiber_homEquiv]
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (joinPtPtRightIso T).inv ≫ aU.val = _
  rw [← map_inl_joinPtPtRightIso T, Category.assoc, Iso.hom_inv_id_assoc]
  have h2 := congrArg (fun k : T ⟶ O ↦
    (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) T k).val) aO.property.1
  rw [simplicialOvercategoryHomEquiv_naturality] at h2
  refine h2.trans ?_
  have hconst : (SSet.const bO : T ⟶ O) =
      stdSimplex.isTerminalObj₀.from T ≫ SSet.yonedaEquiv.symm bO := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hconst, simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryVertexEquiv_apply_val]

private theorem overcategoryEdgeFiberToFun_fst_val {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU)
    (T : SSet.{u}) (a : T ⟶ rightMappingSpace bO (edgeToOvercategoryVertex g)) :
    (simplicialOvercategoryFiberHomEquiv g (SSet.const bU) T
      (overcategoryEdgeFiberToFun g bU bO hb T a ≫ pullback.fst _ _)).val =
      (joinPtPtRightIso T).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) (simplicialJoin T Δ[0])
          (rightMappingSpaceHomEquiv T bO (edgeToOvercategoryVertex g) a).val).val := by
  unfold overcategoryEdgeFiberToFun
  dsimp only
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

/-- Natural bijection on `T`-valued points between `rightMappingSpace bO (edgeToOvercategoryVertex g)`
and the strict fiber of `cartesianEdgeFiberSquareTop g (const bU)` over `bO`. -/
private def overcategoryEdgeFiberPointEquiv {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU)
    (T : SSet.{u}) :
    (T ⟶ rightMappingSpace bO (edgeToOvercategoryVertex g)) ≃
      (T ⟶ pullback (cartesianEdgeFiberSquareTop g (SSet.const bU))
        (SSet.const (overcategoryVertexToTargetFiber g bU bO hb) : (Δ[0] : SSet.{u}) ⟶ _)) where
  toFun := overcategoryEdgeFiberToFun g bU bO hb T
  invFun b := by
    let O := simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)
    let xO : O _⦋0⦌ := edgeToOvercategoryVertex g
    let θ := simplicialOvercategoryFiberHomEquiv g (SSet.const bU) T (b ≫ pullback.fst _ _)
    let ψ : simplicialJoin (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ U :=
      (joinPtPtRightIso T).hom ≫ θ.val
    have hψ_inr : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫ ψ =
        SSet.const (edgeTarget g) := by
      have h0 : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) =
          simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
        (Category.id_comp _).symm.trans
          (simplicialJoinInr_naturality (simplicialJoinInr T Δ[0]) (𝟙 Δ[0])).symm
      rw [h0, Category.assoc, ← Category.assoc _ (joinPtPtRightIso T).hom,
        map_inr_joinPtPtRightIso T, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_joinStdIso00, θ.property.2,
        delta_zero_comp_eq_const_edgeTarget]
    let φ : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ O :=
      (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) (simplicialJoin T Δ[0])).symm
        ⟨ψ, hψ_inr⟩
    have hφ_inl : simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ φ = SSet.const bO := by
      apply (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) T).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      change simplicialJoinBifunctor.map (simplicialJoinInl T Δ[0] ×ₘ 𝟙 Δ[0]) ≫
          (joinPtPtRightIso T).hom ≫ θ.val = _
      rw [← Category.assoc, map_inl_joinPtPtRightIso T]
      have hcond : (b ≫ pullback.fst _ _) ≫ cartesianEdgeFiberSquareTop g (SSet.const bU) =
          SSet.const (overcategoryVertexToTargetFiber g bU bO hb) := by
        rw [Category.assoc, pullback.condition]
        exact SSet.comp_const (b ≫ pullback.snd _ _) _
      have hEq := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv
        (stdSimplex.δ (0 : Fin 2) ≫ g) (SSet.const bU) T k).val) hcond
      rw [simplicialOvercategoryFiberHomEquiv_restrict, overcategoryVertexToTargetFiber_homEquiv] at hEq
      refine hEq.trans ?_
      have hconst : (SSet.const bO : T ⟶ O) =
          stdSimplex.isTerminalObj₀.from T ≫ SSet.yonedaEquiv.symm bO := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hconst, simplicialOvercategoryHomEquiv_naturality,
        simplicialOvercategoryVertexEquiv_apply_val]
    have hφ_inr : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ φ = SSet.const xO := by
      apply (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      change simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 Δ[0]) ≫
          (joinPtPtRightIso T).hom ≫ θ.val = _
      rw [← Category.assoc, map_inr_joinPtPtRightIso T, Category.assoc, θ.property.2]
      rw [← SSet.yonedaEquiv_symm_zero xO, ← simplicialOvercategoryVertexEquiv_apply_val]
      unfold xO edgeToOvercategoryVertex
      rw [Equiv.apply_symm_apply]
    exact (rightMappingSpaceHomEquiv T bO xO).symm ⟨φ, hφ_inl, hφ_inr⟩
  left_inv a := by
    let O := simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)
    let xO : O _⦋0⦌ := edgeToOvercategoryVertex g
    apply (rightMappingSpaceHomEquiv T bO xO).injective
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv (SSet.const (edgeTarget g)) (simplicialJoin T Δ[0])).injective
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [overcategoryEdgeFiberToFun_fst_val, Iso.hom_inv_id_assoc]
  right_inv b := by
    apply pullback.hom_ext
    · apply simplicialOvercategoryFiber_hom_ext
      rw [overcategoryEdgeFiberToFun_fst_val, Equiv.apply_symm_apply]
      dsimp only
      rw [Equiv.apply_symm_apply]
      dsimp only
      exact Iso.inv_hom_id_assoc _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem overcategoryEdgeFiberPointEquiv_naturality {U : SSet.{u}}
    (g : (Δ[1] : SSet.{u}) ⟶ U) (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU)
    {T S : SSet.{u}} (k : T ⟶ S) (a : S ⟶ rightMappingSpace bO (edgeToOvercategoryVertex g)) :
    overcategoryEdgeFiberPointEquiv g bU bO hb T (k ≫ a) =
      k ≫ overcategoryEdgeFiberPointEquiv g bU bO hb S a := by
  apply pullback.hom_ext
  · apply simplicialOvercategoryFiber_hom_ext
    rw [Category.assoc k, simplicialOvercategoryFiberHomEquiv_naturality (k := k)]
    change (simplicialOvercategoryFiberHomEquiv g (SSet.const bU) T
      (overcategoryEdgeFiberToFun g bU bO hb T (k ≫ a) ≫ pullback.fst _ _)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        (simplicialOvercategoryFiberHomEquiv g (SSet.const bU) S
          (overcategoryEdgeFiberToFun g bU bO hb S a ≫ pullback.fst _ _)).val
    rw [overcategoryEdgeFiberToFun_fst_val, overcategoryEdgeFiberToFun_fst_val,
      rightMappingSpaceHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]
    have hnat : (joinPtPtRightIso T).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (joinPtPtRightIso S).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact joinPtPtRightIso_naturality k
    rw [← Category.assoc, hnat, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Identification of `rightMappingSpace bO (edgeToOvercategoryVertex g)` in `U_{/g(1)}` with the
strict vertex fiber of `cartesianEdgeFiberSquareTop g (const bU)` over `bO`. -/
private def overcategoryEdgeFiberIso {U : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ U)
    (bU : U _⦋0⦌)
    (bO : (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌)
    (hb : (simplicialOvercategoryProjection (SSet.const (edgeTarget g))).app (op ⦋0⦌) bO = bU) :
    rightMappingSpace bO (edgeToOvercategoryVertex g) ≅
      pullback (cartesianEdgeFiberSquareTop g (SSet.const bU))
        (SSet.const (overcategoryVertexToTargetFiber g bU bO hb) : (Δ[0] : SSet.{u}) ⟶ _) where
  hom := overcategoryEdgeFiberPointEquiv g bU bO hb _ (𝟙 _)
  inv := (overcategoryEdgeFiberPointEquiv g bU bO hb _).symm (𝟙 _)
  hom_inv_id := by
    apply (overcategoryEdgeFiberPointEquiv g bU bO hb _).injective
    rw [overcategoryEdgeFiberPointEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← overcategoryEdgeFiberPointEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem hasSimplicialHomotopyInverse_comp_of_isIso' {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine ⟨inv g ≫ t, ?_, ?_⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact ⟨H₁⟩
  · obtain ⟨K⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_postcomp H₂ g
    obtain ⟨L⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp (inv g) K
    have e₁ : (inv g ≫ t) ≫ f ≫ g = inv g ≫ (t ≫ f) ≫ g := by simp only [Category.assoc]
    have e₂ : 𝟙 Z = inv g ≫ 𝟙 Y ≫ g := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

private theorem hasSimplicialHomotopyInverse_of_isIso_comp' {X Y Z : SSet.{u}}
    (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hg
  refine ⟨t ≫ inv f, ?_, ?_⟩
  · obtain ⟨K⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_postcomp H₁ (inv f)
    obtain ⟨L⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp f K
    have e₁ : (f ≫ g) ≫ t ≫ inv f = f ≫ (g ≫ t) ≫ inv f := by simp only [Category.assoc]
    have e₂ : 𝟙 X = f ≫ 𝟙 Y ≫ inv f := by simp
    rw [e₁, e₂]
    exact ⟨L⟩
  · rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact ⟨H₂⟩

private theorem hasSimplicialHomotopyInverse_terminal_from_iff_stdSimplex_zero
    {X : SSet.{u}} :
    HasSimplicialHomotopyInverse (terminal.from X) ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) := by
  let e : (⊤_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have h1 : terminal.from X ≫ e.hom = stdSimplex.isTerminalObj₀.from X :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : stdSimplex.isTerminalObj₀.from X ≫ e.inv = terminal.from X :=
    terminal.hom_ext _ _
  constructor
  · intro h
    rw [← h1]
    exact hasSimplicialHomotopyInverse_comp_of_isIso' _ e.hom h
  · intro h
    rw [← h2]
    exact hasSimplicialHomotopyInverse_comp_of_isIso' _ e.inv h

/-- **HTT Remark 5.2.8.3 (trivial-fibration form).** For morphisms `f, g : Δ[1] ⟶ C` in an
∞-category `C`, `f` is left orthogonal to `g` if and only if for every lift `gU : Δ[1] ⟶ C_{f(0)/}`
of `g`, the target restriction
`cartesianEdgeFiberSquareTop gU (const (edgeToUndercategoryVertex f))`
is a trivial Kan fibration. -/
theorem isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop
    {C : SSet.{u}} [C.Quasicategory] {f g : (Δ[1] : SSet.{u}) ⟶ C} :
    IsOrthogonal f g ↔
      let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
      let πU : U ⟶ C := simplicialUndercategoryProjection (SSet.const (edgeSource f))
      ∀ gU : (Δ[1] : SSet.{u}) ⟶ U, gU ≫ πU = g →
        trivialKanFibrations
          (cartesianEdgeFiberSquareTop gU (SSet.const (edgeToUndercategoryVertex f))) := by
  dsimp only
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection (SSet.const (edgeSource f))
  have : U.Quasicategory := quasicategory_simplicialUndercategory (SSet.const (edgeSource f))
  let bU : U _⦋0⦌ := edgeToUndercategoryVertex f
  constructor
  · intro horth gU hgU
    have hRF : IsRightFibration (cartesianEdgeFiberSquareTop gU (SSet.const bU)) :=
      isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl
        (SSet.const bU)
    have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gU) (SSet.const bU)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    have : (simplicialOvercategoryFiber gU (SSet.const bU)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers _ hRF
    intro h
    let hv := SSet.yonedaEquiv h
    let bO := targetFiberToOvercategoryVertex gU bU hv
    have hbO := targetFiberToOvercategoryVertex_proj gU bU hv
    let xO := edgeToOvercategoryVertex gU
    have hxO : overcategoryVertexToEdge (edgeTarget gU) xO ≫ πU = g := by
      rw [overcategoryVertexToEdge_edgeToOvercategoryVertex]
      exact hgU
    have hContr : HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (rightMappingSpace bO xO)) :=
      horth (edgeTarget gU) bO xO hbO hxO
    have hIso := overcategoryEdgeFiberIso gU bU bO hbO
    rw [overcategoryVertexToTargetFiber_leftInv gU bU hv] at hIso
    have hh : (SSet.const hv : (Δ[0] : SSet.{u}) ⟶ _) = h := by
      rw [← SSet.yonedaEquiv_symm_zero hv, Equiv.symm_apply_apply]
    rw [hh] at hIso
    rw [hasSimplicialHomotopyInverse_terminal_from_iff_stdSimplex_zero]
    have hT : hIso.inv ≫ stdSimplex.isTerminalObj₀.from (rightMappingSpace bO xO) =
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hT]
    exact hasSimplicialHomotopyInverse_of_isIso_comp' hIso.inv _ hContr
  · intro hTKF yU bO xO hbO hxO
    let gU := overcategoryVertexToEdge yU xO
    have hgU : gU ≫ πU = g := hxO
    have htk := hTKF gU hgU
    have hy : edgeTarget gU = yU := overcategoryVertexToEdge_target yU xO
    have hEq := edgeToOvercategoryVertex_eq_of_overcategoryVertexToEdge xO (rfl : gU = gU) hy
    have hGen : ∀ (y' : U _⦋0⦌) (hy' : edgeTarget gU = y')
        (bO' xO' : (simplicialOvercategory (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌),
        (simplicialOvercategoryProjection (SSet.const y')).app (op ⦋0⦌) bO' = bU →
        hy' ▸ (edgeToOvercategoryVertex gU) = xO' →
        HasSimplicialHomotopyInverse
          (stdSimplex.isTerminalObj₀.from (rightMappingSpace bO' xO')) := by
      rintro _ rfl bO' _ hbO' rfl
      have hIso := overcategoryEdgeFiberIso gU bU bO' hbO'
      have hFib : HasSimplicialHomotopyInverse (terminal.from
          (pullback (cartesianEdgeFiberSquareTop gU (SSet.const bU))
            (SSet.const (overcategoryVertexToTargetFiber gU bU bO' hbO') : (Δ[0] : SSet.{u}) ⟶ _))) :=
        hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations htk _
      rw [hasSimplicialHomotopyInverse_terminal_from_iff_stdSimplex_zero] at hFib
      have hT : hIso.hom ≫ stdSimplex.isTerminalObj₀.from _ =
          stdSimplex.isTerminalObj₀.from (rightMappingSpace bO' (edgeToOvercategoryVertex gU)) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hT]
      exact hasSimplicialHomotopyInverse_of_isIso_comp' hIso.hom _ hFib
    exact hGen yU hy bO xO hbO hEq

/-- **HTT Remark 5.2.8.3 (homotopy-equivalence form).** In the notation of Remark 5.2.8.3, `f ⊥ g`
holds if and only if for every lift `gU : X ⟶ Y` of `g` in `C_{A/}`, the map
`cartesianEdgeFiberSquareTop gU (const B) : (C_{A/})_{/gU} ×_{C_{A/}} {B} ⟶ Hom^R_{C_{A/}}(B, Y)`
(whose domain is canonically homotopy equivalent to `Hom^R_{C_{A/}}(B, X)` via the trivial Kan
fibration `simplicialOvercategoryFiberRestrict (δ 1)`) has a simplicial homotopy inverse. -/
theorem isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop
    {C : SSet.{u}} [C.Quasicategory] {f g : (Δ[1] : SSet.{u}) ⟶ C} :
    IsOrthogonal f g ↔
      let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
      let πU : U ⟶ C := simplicialUndercategoryProjection (SSet.const (edgeSource f))
      ∀ gU : (Δ[1] : SSet.{u}) ⟶ U, gU ≫ πU = g →
        HasSimplicialHomotopyInverse
          (cartesianEdgeFiberSquareTop gU (SSet.const (edgeToUndercategoryVertex f))) := by
  dsimp only
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection (SSet.const (edgeSource f))
  have : U.Quasicategory := quasicategory_simplicialUndercategory (SSet.const (edgeSource f))
  let bU : U _⦋0⦌ := edgeToUndercategoryVertex f
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  dsimp only
  refine forall_congr' fun gU ↦ imp_congr_right fun _ ↦ ?_
  have hRF : IsRightFibration (cartesianEdgeFiberSquareTop gU (SSet.const bU)) :=
    isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl
      (SSet.const bU)
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gU) (SSet.const bU)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (simplicialOvercategoryFiber gU (SSet.const bU)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : Fibration (cartesianEdgeFiberSquareTop gU (SSet.const bU)) :=
    fibration_of_isRightFibration_of_kanComplex _ hRF
  constructor
  · intro h
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
  · rintro ⟨s, ⟨h1⟩, ⟨h2⟩⟩
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse
      (cartesianEdgeFiberSquareTop gU (SSet.const bU)) s h1 h2

/-! #### Duality of orthogonality (`isOrthogonal_op_iff`) and Remark 5.2.8.5 -/

private theorem kanComplex_stdSimplex_zero : (Δ[0] : SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i a
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem kanComplex_op_local {K : SSet.{u}} [K.KanComplex] : K.op.KanComplex := by
  have hterm : Arrow.mk (SSet.opFunctor.map (terminal.from K)) ≅ Arrow.mk (terminal.from K.op) :=
    Arrow.isoMk (Iso.refl _)
      ((terminalIsTerminal.isTerminalObj SSet.opEquivalence.{u}.functor).uniqueUpToIso
        terminalIsTerminal) (terminal.hom_ext _ _)
  apply (kanComplex_iff_hornFilling _).2
  intro n i a
  have hbase : HasLiftingProperty (horn (n + 1) i.rev).ι (terminal.from K) :=
    ((SSet.modelCategoryQuillen.fibration_iff (terminal.from K)).1 inferInstance) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i.rev)
  have hop : HasLiftingProperty (SSet.opFunctor.map (horn (n + 1) i.rev).ι)
      (SSet.opFunctor.map (terminal.from K)) :=
    (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 hbase
  have hleft : HasLiftingProperty (horn (n + 1) i).ι (SSet.opFunctor.map (terminal.from K)) := by
    have h1 := (HasLiftingProperty.iff_of_arrow_iso_left
      (LeanFormalizations.Quasicategories.opHornIso (n + 1) i.rev) _).1 hop
    rw [Fin.rev_rev] at h1
    exact h1
  have hl : HasLiftingProperty (horn (n + 1) i).ι (terminal.from K.op) :=
    (HasLiftingProperty.iff_of_arrow_iso_right _ hterm).1 hleft
  obtain ⟨l⟩ := (hl.sq_hasLift (⟨terminal.hom_ext _ _⟩ :
    CommSq a (horn (n + 1) i).ι (terminal.from K.op) (terminal.from Δ[n + 1]))).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from Y) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_stdSimplex_zero
  let U : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let V : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let P : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨Δ[0], inferInstance⟩
  have hfIso : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
      (X := U) (Y := V) f) :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      _).2 hf
  have hcomp : f ≫ stdSimplex.isTerminalObj₀.from Y = stdSimplex.isTerminalObj₀.from X :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hcomp,
    ← LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := U) (Y := P),
    ← LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := V) (Y := P),
    LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_comp (Y := V)]
  exact isIso_comp_left_iff _ _

private theorem hasSimplicialHomotopyInverse_terminal_from_op_iff {X : SSet.{u}} [X.KanComplex] :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X.op) ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) := by
  have : X.op.KanComplex := kanComplex_op_local
  rw [← hasSimplicialHomotopyInverse_terminal_from_iff_stdSimplex_zero,
    ← hasSimplicialHomotopyInverse_terminal_from_iff_stdSimplex_zero,
    ← trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse,
    ← trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse,
    trivialKanFibrations_eq_rlp_monomorphisms]
  let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hL : ∀ {A : SSet.{u}},
      MorphismProperty.rlp (MorphismProperty.monomorphisms SSet) (terminal.from A) →
      MorphismProperty.rlp (MorphismProperty.monomorphisms SSet) (terminal.from A.op) := by
    intro A hA U V i hi
    refine ⟨fun {f g} _ ↦ ?_⟩
    have hi' : MorphismProperty.monomorphisms SSet (SSet.opFunctor.map i) :=
      show Mono (SSet.opFunctor.map i) from inferInstance
    let eA : SSet.opFunctor.obj A.op ≅ A := SSet.opEquivalence.counitIso.app A
    have sq : CommSq (SSet.opFunctor.map f ≫ eA.hom) (SSet.opFunctor.map i)
        (terminal.from A) (terminal.from (SSet.opFunctor.obj V)) :=
      CommSq.mk (terminal.hom_ext _ _)
    obtain ⟨L⟩ := (hA _ hi').sq_hasLift sq |>.exists_lift
    let l : V ⟶ A.op := SSet.opFunctor.preimage (L.l ≫ eA.inv)
    have htop : i ≫ l = f := SSet.opFunctor.map_injective (by
      rw [SSet.opFunctor.map_comp, Functor.map_preimage, ← Category.assoc, L.fac_left,
        Category.assoc, Iso.hom_inv_id, Category.comp_id])
    exact ⟨⟨⟨l, htop, terminal.hom_ext _ _⟩⟩⟩
  constructor
  · intro h
    have h2 := hL h
    let eX : X.op.op ≅ X := SSet.opEquivalence.counitIso.app X
    have hterm : eX.inv ≫ terminal.from X.op.op = terminal.from X := terminal.hom_ext _ _
    rw [← hterm]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) h2
  · exact hL

private theorem hasSimplicialHomotopyInverse_rightMappingSpace_op_iff
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
        (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (rightMappingSpace x y)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : (LeanFormalizations.Quasicategories.leftMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have : (LeanFormalizations.Quasicategories.cylinderMappingFiber x y).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex x y
  let e1 := rightMappingSpaceIso (X := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  let e2 := LeanFormalizations.Quasicategories.leftMappingSpaceOpIso x y
  have h1 : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
        (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.leftMappingSpace x y).op) := by
    let e := e1 ≪≫ e2.symm
    constructor
    · intro h
      have hT : e.inv ≫ stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hT]
      exact hasSimplicialHomotopyInverse_of_isIso_comp' e.inv _ h
    · intro h
      have hT : e.hom ≫ stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hT]
      exact hasSimplicialHomotopyInverse_of_isIso_comp' e.hom _ h
  rw [h1, hasSimplicialHomotopyInverse_terminal_from_op_iff]
  exact (hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)).trans
    (hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x y)).symm

private theorem opPointIso_inv_comp_const {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) =
      SSet.const (SSet.opObjEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  have hv : (SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.opObjEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  change (SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
    ((SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
  rw [hv]
  change SSet.opObjEquiv.symm ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
  rw [const_app_zero]

private def opOpIso (Z : SSet.{u}) : Z.op.op ≅ Z :=
  SSet.opEquivalence.counitIso.app Z

private theorem opOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (opOpIso Y).hom = (opOpIso X).hom ≫ f :=
  SSet.opEquivalence.counitIso.hom.naturality f

private theorem opOpIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (opOpIso Y).inv = (opOpIso X).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (opOpIso_naturality f).symm

private theorem opFunctor_map_opOpIso_hom (Z : SSet.{u}) :
    SSet.opFunctor.map (opOpIso Z).hom = (opOpIso Z.op).hom := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem delta_one_comp_opIso_inv :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ (1 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by
    ext i; fin_cases i; rfl
  rw [hrev] at h
  exact h

private theorem delta_zero_comp_opIso_inv :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ (0 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by
    ext i; fin_cases i; rfl
  rw [hrev] at h
  exact h

private theorem edgeOp_source {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeSource (edgeOp f) = SSet.opObjEquiv.symm (edgeTarget f) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
    ← delta_one_comp_eq_const_edgeSource, edgeOp, ← Category.assoc, delta_one_comp_opIso_inv,
    Category.assoc, ← SSet.opFunctor.map_comp, delta_zero_comp_eq_const_edgeTarget,
    opPointIso_inv_comp_const]

private theorem edgeOp_target {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeTarget (edgeOp f) = SSet.opObjEquiv.symm (edgeSource f) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
    ← delta_zero_comp_eq_const_edgeTarget, edgeOp, ← Category.assoc, delta_zero_comp_opIso_inv,
    Category.assoc, ← SSet.opFunctor.map_comp, delta_one_comp_eq_const_edgeSource,
    opPointIso_inv_comp_const]

private theorem edgeOp_edgeOp {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeOp (edgeOp f) ≫ (opOpIso C).hom = f := by
  unfold edgeOp
  rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc, opOpIso_naturality,
    ← Category.assoc, ← Category.assoc]
  have hid : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      (opOpIso Δ[1]).hom = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [← Category.assoc] at hid
  rw [hid, Category.id_comp]

private def bookJoinOpIso (X Y : SSet.{u}) :
    simplicialJoin Y.op X.op ≅ (simplicialJoin X Y).op :=
  (LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y).symm

set_option backward.isDefEq.respectTransparency false in
private theorem bookJoinOpIso_hom_inl (X Y : SSet.{u}) :
    simplicialJoinInl Y.op X.op ≫ (bookJoinOpIso X Y).hom =
      SSet.opFunctor.map (simplicialJoinInr X Y) := by
  rw [bookJoinOpIso, Iso.symm_hom, Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr X Y).symm

set_option backward.isDefEq.respectTransparency false in
private theorem bookJoinOpIso_hom_inr (X Y : SSet.{u}) :
    simplicialJoinInr Y.op X.op ≫ (bookJoinOpIso X Y).hom =
      SSet.opFunctor.map (simplicialJoinInl X Y) := by
  rw [bookJoinOpIso, Iso.symm_hom, Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl X Y).symm

set_option backward.isDefEq.respectTransparency false in
private theorem bookJoinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) ≫
        (bookJoinOpIso X' Y').hom =
      (bookJoinOpIso X Y).hom ≫ SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  rw [bookJoinOpIso, bookJoinOpIso, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq,
    Category.assoc, Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality f g).symm

private theorem yonedaEquiv_stdSimplex_map_comp_general {X : SSet.{u}}
    {m n : SimplexCategory} (φ : m ⟶ n) (f : stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ f) = X.map φ.op (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have h := f.naturality_apply φ.op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))
  change f.app (op m) ((stdSimplex.obj n).map φ.op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))) =
    X.map φ.op (f.app (op n) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))) at h
  have h1 : (stdSimplex.obj n).map φ.op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n))) =
      SSet.yonedaEquiv (stdSimplex.map φ) := rfl
  have h2 : f.app (op n) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n))) = SSet.yonedaEquiv f := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [h1, h2] at h
  exact h

private theorem joinPtPt_opIso :
    simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{u} 0 0).hom =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv := by
  apply (cancel_epi (simplicialJoinStdIso.{u} 0 0).inv).1
  rw [← Category.assoc, Iso.inv_hom_id_assoc]
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  · have hR : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{u} 0 0).hom =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
      rw [← simplicialJoinInr_joinStdIso00, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), bookJoinOpIso_hom_inr,
        ← SSet.opFunctor.map_comp, simplicialJoinInl_joinStdIso00]
    have hR1 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.map (simplicialJoinStdIso.{u} 0 0).hom =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv :=
      hR.trans delta_zero_comp_opIso_inv.symm
    have hR' := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.yonedaEquiv k))) hR1
    rw [yonedaEquiv_stdSimplex_map_comp_general, yonedaEquiv_stdSimplex_map_comp_general] at hR'
    exact hR'
  · have hL : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{u} 0 0).hom =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
      rw [← simplicialJoinInl_joinStdIso00, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), bookJoinOpIso_hom_inl,
        ← SSet.opFunctor.map_comp, simplicialJoinInr_joinStdIso00]
    have hL1 : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.map (simplicialJoinStdIso.{u} 0 0).hom =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv :=
      hL.trans delta_one_comp_opIso_inv.symm
    have hL' := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.yonedaEquiv k))) hL1
    rw [yonedaEquiv_stdSimplex_map_comp_general, yonedaEquiv_stdSimplex_map_comp_general] at hL'
    exact hL'

/-- Double-slice probe equivalence: maps `T ⟶ (C_{a/})_{/yU}` are maps `Δ[0] ⋆ (T ⋆ Δ[0]) ⟶ C`
extending the edge `a → y` classified by `yU`. -/
private def doubleSliceHomEquiv {C : SSet.{u}} (a : C _⦋0⦌)
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ simplicialOvercategory (SSet.const yU :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))) ≃
      { Φ : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ⟶ C //
        simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ≫ Φ = SSet.const a ∧
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) ≫ Φ =
          (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val } where
  toFun α := by
    let α₁ := simplicialOvercategoryHomEquiv (SSet.const yU) T α
    let α₂ := simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0]) α₁.val
    refine ⟨α₂.val, α₂.property, ?_⟩
    have h := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (SSet.const a) Δ[0] k).val) α₁.property
    rw [simplicialUndercategoryHomEquiv_naturality] at h
    exact h.trans (by rw [← SSet.yonedaEquiv_symm_zero yU, simplicialUndercategoryVertexEquiv_apply_val])
  invFun Φ := by
    let α₁ : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a) :=
      (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])).symm ⟨Φ.val, Φ.property.1⟩
    have hα₁ : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ α₁ = SSet.const yU := by
      apply (simplicialUndercategoryHomEquiv (SSet.const a) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      unfold α₁
      rw [Equiv.apply_symm_apply]
      exact Φ.property.2.trans
        (by rw [← SSet.yonedaEquiv_symm_zero yU, simplicialUndercategoryVertexEquiv_apply_val])
    exact (simplicialOvercategoryHomEquiv (SSet.const yU) T).symm ⟨α₁, hα₁⟩
  left_inv α := by
    apply (simplicialOvercategoryHomEquiv (SSet.const yU) T).injective
    apply Subtype.ext
    apply (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])).injective
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv Φ := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Equiv.apply_symm_apply]

private theorem doubleSliceHomEquiv_naturality {C : SSet.{u}} (a : C _⦋0⦌)
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    {T S : SSet.{u}} (k : T ⟶ S)
    (α : S ⟶ simplicialOvercategory (SSet.const yU :
      (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))) :
    (doubleSliceHomEquiv a yU T (k ≫ α)).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      (doubleSliceHomEquiv a yU S α).val := by
  change (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])
    (simplicialOvercategoryHomEquiv (SSet.const yU) T (k ≫ α)).val).val = _
  rw [simplicialOvercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality]
  rfl

/-- Transport of `rightMappingSpace` along an isomorphism of simplicial sets. -/
private def rightMappingSpaceIso_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    {x₀ x₁ : X _⦋0⦌} {y₀ y₁ : Y _⦋0⦌}
    (h₀ : e.hom.app (op ⦋0⦌) x₀ = y₀) (h₁ : e.hom.app (op ⦋0⦌) x₁ = y₁) :
    rightMappingSpace x₀ x₁ ≅ rightMappingSpace y₀ y₁ :=
  have hrt₀ : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x₀) = x₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₀
  have hrt₁ : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x₁) = x₁ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₁
  { hom := rightMappingSpaceMap e.hom x₀ x₁ ≫
      (simplicialOvercategoryFiberCongr (by rw [h₁]) (by rw [h₀])).hom
    inv := (simplicialOvercategoryFiberCongr (by rw [h₁]) (by rw [h₀])).inv ≫
      rightMappingSpaceMap e.inv (e.hom.app (op ⦋0⦌) x₀) (e.hom.app (op ⦋0⦌) x₁) ≫
      (simplicialOvercategoryFiberCongr (by rw [hrt₁]) (by rw [hrt₀])).hom
    hom_inv_id := by
      apply (rightMappingSpaceHomEquiv _ x₀ x₁).injective
      apply Subtype.ext
      simp only [Category.assoc]
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, rightMappingSpaceHomEquiv_val,
        simplicialOvercategoryFiberHomEquiv_congr_hom, ← rightMappingSpaceHomEquiv_val,
        rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap e.hom x₀ x₁),
        rightMappingSpaceMap_homEquiv, Category.assoc, e.hom_inv_id, Category.comp_id]
    inv_hom_id := by
      apply (rightMappingSpaceHomEquiv _ y₀ y₁).injective
      apply Subtype.ext
      simp only [← Category.assoc]
      rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_congr_hom,
        ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
        rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_congr_hom,
        ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv, Category.assoc,
        e.inv_hom_id, Category.comp_id, rightMappingSpaceHomEquiv_val,
        ← simplicialOvercategoryFiberHomEquiv_congr_hom (by rw [h₁]) (by rw [h₀]),
        Iso.inv_hom_id, ← rightMappingSpaceHomEquiv_val] }

/-- Transport of `IsOrthogonal` along an isomorphism of simplicial sets. -/
theorem isOrthogonal_iff_of_iso {C D : SSet.{u}} (e : C ≅ D)
    {f g : (Δ[1] : SSet.{u}) ⟶ C} :
    IsOrthogonal (f ≫ e.hom) (g ≫ e.hom) ↔ IsOrthogonal f g := by
  suffices hImp : ∀ {A B : SSet.{u}} (i : A ≅ B) {u v : (Δ[1] : SSet.{u}) ⟶ A},
      IsOrthogonal u v → IsOrthogonal (u ≫ i.hom) (v ≫ i.hom) by
    refine ⟨fun h ↦ ?_, hImp e⟩
    have h' := hImp e.symm h
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  intro A B i u v horth yU' bO' xO' hbO' hxO'
  let a := edgeSource u
  let a' := edgeSource (u ≫ i.hom)
  have ha' : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ≫ i.hom = SSet.const a' := by
    rw [SSet.const_comp]; rfl
  let eU : simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ≅
      simplicialUndercategory (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ B) :=
    { hom := simplicialUndercategoryChange (SSet.const a) (𝟙 Δ[0]) i.hom
        (by rw [Category.id_comp, ha'])
      inv := simplicialUndercategoryChange (SSet.const a') (𝟙 Δ[0]) i.inv
        (by rw [Category.id_comp, ← ha', Category.assoc, Iso.hom_inv_id, Category.comp_id])
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv (SSet.const a) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (SSet.const a) (𝟙 Δ[0]) i.hom _),
          simplicialUndercategoryHomEquiv_change,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv (SSet.const a') _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (SSet.const a') (𝟙 Δ[0]) i.inv _),
          simplicialUndercategoryHomEquiv_change,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
          Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let yU := eU.inv.app (op ⦋0⦌) yU'
  have hyU : (SSet.const yU : (Δ[0] : SSet.{u}) ⟶ _) ≫ eU.hom = SSet.const yU' := by
    rw [SSet.const_comp]
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eU.inv_hom_id (op ⦋0⦌)) yU'
  let eO : simplicialOvercategory (SSet.const yU : (Δ[0] : SSet.{u}) ⟶ _) ≅
      simplicialOvercategory (SSet.const yU' : (Δ[0] : SSet.{u}) ⟶ _) :=
    { hom := simplicialOvercategoryChange (SSet.const yU) (𝟙 Δ[0]) eU.hom
        (by rw [Category.id_comp, hyU])
      inv := simplicialOvercategoryChange (SSet.const yU') (𝟙 Δ[0]) eU.inv
        (by rw [Category.id_comp, ← hyU, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv (SSet.const yU) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange (SSet.const yU) (𝟙 Δ[0]) eU.hom _),
          simplicialOvercategoryHomEquiv_change,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv (SSet.const yU') _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange (SSet.const yU') (𝟙 Δ[0]) eU.inv _),
          simplicialOvercategoryHomEquiv_change,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
          Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let bO := eO.inv.app (op ⦋0⦌) bO'
  let xO := eO.inv.app (op ⦋0⦌) xO'
  have hbO_eq : eO.hom.app (op ⦋0⦌) bO = bO' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eO.inv_hom_id (op ⦋0⦌)) bO'
  have hxO_eq : eO.hom.app (op ⦋0⦌) xO = xO' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eO.inv_hom_id (op ⦋0⦌)) xO'
  have hbO : (simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO =
      edgeToUndercategoryVertex u := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv (SSet.const a) Δ[0]).injective
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryChange_projection (SSet.const yU') (𝟙 Δ[0]) eU.inv
        (by rw [Category.id_comp, ← hyU, Category.assoc, Iso.hom_inv_id, Category.comp_id])) (op ⦋0⦌)) bO'
    change (simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO =
      eU.inv.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const yU')).app (op ⦋0⦌) bO') at h1
    rw [h1, hbO', ← SSet.yonedaEquiv_symm_comp]
    change (simplicialUndercategoryHomEquiv (SSet.const a) Δ[0]
      (SSet.yonedaEquiv.symm (edgeToUndercategoryVertex (u ≫ i.hom)) ≫
        simplicialUndercategoryChange (SSet.const a') (𝟙 Δ[0]) i.inv _)).val = _
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, ← simplicialUndercategoryVertexEquiv_apply_val,
      ← simplicialUndercategoryVertexEquiv_apply_val]
    unfold edgeToUndercategoryVertex
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hxO : overcategoryVertexToEdge yU xO ≫
      simplicialUndercategoryProjection (SSet.const a) = v := by
    have h1 : overcategoryVertexToEdge yU xO = overcategoryVertexToEdge yU' xO' ≫ eU.inv := by
      unfold overcategoryVertexToEdge
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
        ← SSet.yonedaEquiv_symm_comp]
      change (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const yU) Δ[0]
        (SSet.yonedaEquiv.symm xO' ≫ simplicialOvercategoryChange (SSet.const yU') (𝟙 Δ[0]) eU.inv _)).val = _
      rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc]
    rw [h1, Category.assoc]
    have hproj : eU.inv ≫ simplicialUndercategoryProjection (SSet.const a) =
        simplicialUndercategoryProjection (SSet.const a') ≫ i.inv :=
      simplicialUndercategoryChange_projection (SSet.const a') (𝟙 Δ[0]) i.inv _
    rw [hproj, ← Category.assoc, hxO', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hContr := horth yU bO xO hbO hxO
  let eRM : rightMappingSpace bO xO ≅ rightMappingSpace bO' xO' :=
    rightMappingSpaceIso_of_iso eO hbO_eq hxO_eq
  have hT : eRM.inv ≫ stdSimplex.isTerminalObj₀.from (rightMappingSpace bO xO) =
      stdSimplex.isTerminalObj₀.from (rightMappingSpace bO' xO') :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso eRM.inv := ⟨⟨eRM.hom, eRM.inv_hom_id, eRM.hom_inv_id⟩⟩
  rw [← hT]
  exact hasSimplicialHomotopyInverse_of_isIso_comp' eRM.inv _ hContr

/-- Triple-join opposite isomorphism `Δ[0] ⋆ (T ⋆ Δ[0]) ≅ (Δ[0] ⋆ (Tᵒᵖ ⋆ Δ[0]))ᵒᵖ`. -/
private def joinOpTripleIso (T : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ≅
      (simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u}))).op :=
  (joinAssoc3 (Δ[0] : SSet.{u}) T (Δ[0] : SSet.{u})).symm ≪≫
    simplicialJoinBifunctor.mapIso
      (((simplicialJoinBifunctor.mapIso
          ((SSet.stdSimplex.opIso ⦋0⦌).symm.prod (opOpIso T).symm) ≪≫
        bookJoinOpIso T.op (Δ[0] : SSet.{u})).prod (SSet.stdSimplex.opIso ⦋0⦌).symm)) ≪≫
    bookJoinOpIso (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u}))

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpTripleIso_naturality {T S : SSet.{u}} (k : T ⟶ S) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (joinOpTripleIso S).hom =
      (joinOpTripleIso T).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (SSet.opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u})))) := by
  have hAssoc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) S (Δ[0] : SSet.{u})).inv =
      (joinAssoc3 (Δ[0] : SSet.{u}) T (Δ[0] : SSet.{u})).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
      (𝟙 (Δ[0] : SSet.{u})) k (𝟙 (Δ[0] : SSet.{u}))).symm
  simp only [joinOpTripleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom,
    ← Category.assoc]
  rw [hAssoc]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, ← Category.assoc,
    ← Functor.map_comp, prod_comp, Category.id_comp]
  have hInner : simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ
        (k ≫ (opOpIso S).inv)) ≫
        (bookJoinOpIso S.op (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso T).inv) ≫
        (bookJoinOpIso T.op (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map (SSet.opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
    rw [opOpIso_inv_naturality]
    have hsplit : simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ
        ((opOpIso T).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map k))) =
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso T).inv) ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map (𝟙 (Δ[0] : SSet.{u})) ×ₘ
          SSet.opFunctor.map (SSet.opFunctor.map k)) := by
      rw [← Functor.map_comp, prod_comp, SSet.opFunctor.map_id, Category.comp_id]
    rw [hsplit, Category.assoc, bookJoinOpIso_naturality]
  have h1 : simplicialJoinBifunctor.map ((simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (k ≫ (opOpIso S).inv)) ≫
        (bookJoinOpIso S.op (Δ[0] : SSet.{u})).hom) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) =
      simplicialJoinBifunctor.map ((simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso T).inv) ≫
        (bookJoinOpIso T.op (Δ[0] : SSet.{u})).hom) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      simplicialJoinBifunctor.map
        (SSet.opFunctor.map (simplicialJoinBifunctor.map (SSet.opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ×ₘ
          SSet.opFunctor.map (𝟙 (Δ[0] : SSet.{u}))) := by
    rw [← Functor.map_comp, prod_comp, SSet.opFunctor.map_id]
    dsimp only
    rw [Category.comp_id, Category.assoc, ← hInner]
  rw [h1, Category.assoc, bookJoinOpIso_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpTripleIso_inl (T : SSet.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ≫
        (joinOpTripleIso T).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T.op (Δ[0] : SSet.{u}))) := by
  have hA : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 (Δ[0] : SSet.{u}) T (Δ[0] : SSet.{u})).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) T ≫
        simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) T) (Δ[0] : SSet.{u}) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) T) (Δ[0] : SSet.{u}) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) T (Δ[0] : SSet.{u})).hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl T (Δ[0] : SSet.{u})) :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] T Δ[0]
    rw [h1, simplicialJoinInl_naturality, Category.id_comp]
  simp only [joinOpTripleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom,
    ← Category.assoc]
  rw [hA]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinInl (simplicialJoin _ _) _), simplicialJoinInl_naturality,
    Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
    ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
    Category.assoc, ← Category.assoc (simplicialJoinInl Δ[0].op T.op.op), bookJoinOpIso_hom_inl,
    bookJoinOpIso_hom_inl, ← SSet.opFunctor.map_comp]
  congr 2
  exact (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (simplicialJoinInr T.op Δ[0])).symm

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpTripleIso_outer (T : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) ≫
        (joinOpTripleIso T).hom =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T.op (Δ[0] : SSet.{u}))) := by
  have hA : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 (Δ[0] : SSet.{u}) T (Δ[0] : SSet.{u})).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) T ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator Δ[0] T Δ[0]).symm
  simp only [joinOpTripleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom,
    ← Category.assoc]
  rw [hA, ← Functor.map_comp, prod_comp]
  dsimp only
  rw [Category.id_comp, Category.assoc]
  have hL : simplicialJoinInl (Δ[0] : SSet.{u}) T ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso T).inv) ≫
      (bookJoinOpIso T.op (Δ[0] : SSet.{u})).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInr T.op (Δ[0] : SSet.{u})) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, bookJoinOpIso_hom_inl]
  rw [hL]
  have hsplit : simplicialJoinBifunctor.map (((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (simplicialJoinInr T.op (Δ[0] : SSet.{u}))) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      simplicialJoinBifunctor.map (SSet.opFunctor.map (simplicialJoinInr T.op (Δ[0] : SSet.{u})) ×ₘ
        SSet.opFunctor.map (𝟙 (Δ[0] : SSet.{u}))) := by
    rw [← Functor.map_comp, prod_comp, SSet.opFunctor.map_id, Category.comp_id]
  rw [hsplit, Category.assoc, bookJoinOpIso_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpTripleIso_zero_left :
    simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        (joinOpTripleIso (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map
          ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u}))) := by
  simp only [joinOpTripleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _),
    Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, bookJoinOpIso_hom_inl]
  have hC : (opOpIso (Δ[0] : SSet.{u})).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [hC]
  have hsplit : simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ
      ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv)) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      simplicialJoinBifunctor.map (SSet.opFunctor.map (𝟙 (Δ[0] : SSet.{u})) ×ₘ
        SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv) := by
    rw [← Functor.map_comp, prod_comp, SSet.opFunctor.map_id, Category.comp_id]
  rw [hsplit, Category.assoc (simplicialJoinBifunctor.map _),
    Category.assoc (simplicialJoinBifunctor.map _),
    bookJoinOpIso_naturality, Category.assoc, ← SSet.opFunctor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpTripleIso_zero_right :
    simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) ≫
        (joinOpTripleIso (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
            simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op) (Δ[0] : SSet.{u}) ≫
            (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom) := by
  have hA : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) ≫
      (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator Δ[0] Δ[0] Δ[0]).symm
  simp only [joinOpTripleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom,
    ← Category.assoc]
  rw [hA, ← Functor.map_comp, prod_comp, Category.id_comp]
  have hC : (opOpIso (Δ[0] : SSet.{u})).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hR : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso (Δ[0] : SSet.{u})).inv) ≫
      (bookJoinOpIso (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          simplicialJoinInl (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})) := by
    rw [← Category.assoc, simplicialJoinInr_naturality, hC, Category.assoc, Category.assoc,
      bookJoinOpIso_hom_inr, SSet.opFunctor.map_comp]
  rw [hR]
  have hsplit : simplicialJoinBifunctor.map (((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        simplicialJoinInl (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u}))) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      simplicialJoinBifunctor.map
        (SSet.opFunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          simplicialJoinInl (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})) ×ₘ
          SSet.opFunctor.map (𝟙 (Δ[0] : SSet.{u}))) := by
    rw [← Functor.map_comp, prod_comp, SSet.opFunctor.map_id, Category.comp_id]
  rw [hsplit, Category.assoc, bookJoinOpIso_naturality]
  have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op) (Δ[0] : SSet.{u}) ≫
      (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] (Δ[0] : SSet.{u}).op Δ[0]
  have h2 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      simplicialJoinInl (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u}))) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op) (Δ[0] : SSet.{u}) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom := by
    rw [h1, ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [h2]
  simp only [Category.assoc]

private def doubleSliceOpToFun {X : SSet.{u}}
    {a : X _⦋0⦌}
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    {a' : X.op _⦋0⦌}
    (yU' : (simplicialUndercategory (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌)
    (hdiagOp :
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val =
      (simplicialUndercategoryVertexEquiv (SSet.const a') yU').val)
    (T : SSet.{u})
    (α : T ⟶ (simplicialOvercategory (SSet.const yU :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))).op) :
    T ⟶ simplicialOvercategory (SSet.const yU' :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a')) := by
  let O := simplicialOvercategory (SSet.const yU :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))
  let αOp : T.op ⟶ O := SSet.opFunctor.map α ≫ (opOpIso O).hom
  let Φ := doubleSliceHomEquiv a yU T.op αOp
  let Φ' : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ⟶ X.op :=
    (joinOpTripleIso T).hom ≫ SSet.opFunctor.map Φ.val
  have hΦ'_outer : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) ≫ Φ' =
      (simplicialUndercategoryVertexEquiv _ yU').val := by
    unfold Φ'
    rw [← Category.assoc, joinOpTripleIso_outer, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp, Φ.property.2, hdiagOp]
  have hΦ'_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) ≫
      Φ' = SSet.const a' := by
    have hfac : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T (Δ[0] : SSet.{u})) =
        simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) :=
      (Category.id_comp _).symm.trans (simplicialJoinInl_naturality (𝟙 Δ[0]) (simplicialJoinInr T Δ[0])).symm
    rw [hfac, Category.assoc, hΦ'_outer]
    exact (simplicialUndercategoryVertexEquiv _ yU').property
  exact (doubleSliceHomEquiv a' yU' T).symm ⟨Φ', hΦ'_inl, hΦ'_outer⟩

private theorem doubleSliceOpToFun_eval {X : SSet.{u}}
    {a : X _⦋0⦌}
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    {a' : X.op _⦋0⦌}
    (yU' : (simplicialUndercategory (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌)
    (hdiagOp :
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val =
      (simplicialUndercategoryVertexEquiv (SSet.const a') yU').val)
    (T : SSet.{u})
    (α : T ⟶ (simplicialOvercategory (SSet.const yU :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))).op) :
    (doubleSliceHomEquiv a' yU' T (doubleSliceOpToFun yU yU' hdiagOp T α)).val =
      (joinOpTripleIso T).hom ≫
        SSet.opFunctor.map (doubleSliceHomEquiv a yU T.op
          (SSet.opFunctor.map α ≫ (opOpIso _).hom)).val :=
  congrArg Subtype.val ((doubleSliceHomEquiv a' yU' T).apply_symm_apply _)

/-- Opposite isomorphism `(C_{a//y})ᵒᵖ ≅ (Cᵒᵖ)_{yᵒᵖ//aᵒᵖ}` for dual diagonal edges `a → y`
and `yᵒᵖ → aᵒᵖ`. -/
private def doubleSliceOpIso {X : SSet.{u}}
    {a : X _⦋0⦌}
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    {a' : X.op _⦋0⦌}
    (yU' : (simplicialUndercategory (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌)
    (hdiagOp :
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val =
      (simplicialUndercategoryVertexEquiv (SSet.const a') yU').val) :
    (simplicialOvercategory (SSet.const yU :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))).op ≅
      simplicialOvercategory (SSet.const yU' :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a')) :=
  let O := simplicialOvercategory (SSet.const yU :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))
  let O' := simplicialOvercategory (SSet.const yU' :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a'))
  let ptToFun := doubleSliceOpToFun yU yU' hdiagOp
  let ptInvFun (T : SSet.{u}) (β : T ⟶ O') : T ⟶ O.op := by
    let Φ' := doubleSliceHomEquiv a' yU' T β
    let Φ : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u})) ⟶ X :=
      (opOpIso _).inv ≫ SSet.opFunctor.map ((joinOpTripleIso T).inv ≫ Φ'.val) ≫ (opOpIso X).hom
    have hΦ_outer : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T.op (Δ[0] : SSet.{u})) ≫ Φ =
        (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val := by
      let m := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T.op (Δ[0] : SSet.{u}))
      change m ≫ _ = _
      rw [← Category.assoc, opOpIso_inv_naturality, Category.assoc,
        ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map m)), ← SSet.opFunctor.map_comp]
      have hinner : SSet.opFunctor.map m ≫ (joinOpTripleIso T).inv ≫ Φ'.val =
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
            simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫
            (simplicialUndercategoryVertexEquiv _ yU').val := by
        have h1 := joinOpTripleIso_outer T
        have h2 : SSet.opFunctor.map m ≫ (joinOpTripleIso T).inv =
            (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
              simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T (Δ[0] : SSet.{u})) := by
          rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h1]
          simp only [← Category.assoc]
          rw [Category.assoc (bookJoinOpIso _ _).inv, ← Functor.map_comp, prod_comp, Iso.hom_inv_id,
            ← prod_id, CategoryTheory.Functor.map_id, Category.comp_id, Iso.inv_hom_id,
            Category.id_comp]
        rw [← Category.assoc, h2, Category.assoc, Category.assoc, Φ'.property.2]
      rw [hinner, ← hdiagOp]
      have hcancel : (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom = 𝟙 _ := by
        rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
          Iso.hom_inv_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
      have hmid : (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val =
          SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val := by
        simp only [← Category.assoc] at hcancel ⊢
        rw [hcancel, Category.id_comp]
      rw [hmid, opOpIso_naturality, Iso.inv_hom_id_assoc]
    have hΦ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u})) ≫
        Φ = SSet.const a := by
      have hfac : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u})) =
          simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr T.op (Δ[0] : SSet.{u})) :=
        (Category.id_comp _).symm.trans (simplicialJoinInl_naturality (𝟙 Δ[0]) (simplicialJoinInr T.op Δ[0])).symm
      rw [hfac, Category.assoc, hΦ_outer]
      exact (simplicialUndercategoryVertexEquiv (SSet.const a) yU).property
    let αOp : T.op ⟶ O := (doubleSliceHomEquiv a yU T.op).symm ⟨Φ, hΦ_inl, hΦ_outer⟩
    exact (opOpIso T).inv ≫ SSet.opFunctor.map αOp
  have hOpCancel : ∀ (T : SSet.{u}) (g : T.op ⟶ O),
      SSet.opFunctor.map ((opOpIso T).inv ≫ SSet.opFunctor.map g) ≫ (opOpIso O).hom = g := by
    intro T g
    rw [SSet.opFunctor.map_comp, Category.assoc, opOpIso_naturality,
      ← Category.assoc, ← opFunctor_map_opOpIso_hom, ← SSet.opFunctor.map_comp,
      Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  have hpt_left : ∀ (T : SSet.{u}) (α : T ⟶ O.op), ptInvFun T (ptToFun T α) = α := by
    intro T α
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opFunctor.map_injective
    apply (cancel_mono (opOpIso O).hom).1
    apply (doubleSliceHomEquiv a yU T.op).injective
    apply Subtype.ext
    have h1 : SSet.opFunctor.map (ptInvFun T (ptToFun T α)) ≫ (opOpIso O).hom =
        (doubleSliceHomEquiv a yU T.op).symm
          ⟨(opOpIso _).inv ≫
            SSet.opFunctor.map ((joinOpTripleIso T).inv ≫
              (doubleSliceHomEquiv a' yU' T (ptToFun T α)).val) ≫
            (opOpIso X).hom, by
              have h := (doubleSliceHomEquiv a yU T.op (SSet.opFunctor.map (ptInvFun T (ptToFun T α)) ≫
                (opOpIso O).hom)).property
              dsimp only [ptInvFun] at h ⊢
              rw [hOpCancel, Equiv.apply_symm_apply] at h
              exact h⟩ := by
      dsimp only [ptInvFun]
      exact hOpCancel T _
    rw [h1, (doubleSliceHomEquiv a yU T.op).apply_symm_apply]
    dsimp only
    rw [doubleSliceOpToFun_eval, Iso.inv_hom_id_assoc, opOpIso_naturality, Iso.inv_hom_id_assoc]
  have hpt_right : ∀ (T : SSet.{u}) (β : T ⟶ O'), ptToFun T (ptInvFun T β) = β := by
    intro T β
    apply (doubleSliceHomEquiv a' yU' T).injective
    apply Subtype.ext
    have h2 : (doubleSliceHomEquiv a yU T.op
        (SSet.opFunctor.map (ptInvFun T β) ≫ (opOpIso O).hom)).val =
        (opOpIso _).inv ≫
          SSet.opFunctor.map ((joinOpTripleIso T).inv ≫ (doubleSliceHomEquiv a' yU' T β).val) ≫
          (opOpIso X).hom := by
      dsimp only [ptInvFun]
      rw [hOpCancel]
      exact congrArg Subtype.val ((doubleSliceHomEquiv a yU T.op).apply_symm_apply _)
    rw [doubleSliceOpToFun_eval, h2, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      opFunctor_map_opOpIso_hom, opOpIso_naturality, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    have hcancel : (joinOpTripleIso T).hom ≫
        SSet.opFunctor.map (opOpIso (simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u})))).inv ≫
        (opOpIso (simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin T.op (Δ[0] : SSet.{u}))).op).hom =
        (joinOpTripleIso T).hom := by
      rw [← opFunctor_map_opOpIso_hom, ← SSet.opFunctor.map_comp, Iso.inv_hom_id,
        SSet.opFunctor.map_id, Category.comp_id]
    rw [Category.assoc (joinOpTripleIso T).hom, hcancel, Category.assoc, Iso.hom_inv_id_assoc]
  have hpt_nat : ∀ {T S : SSet.{u}} (k : T ⟶ S) (α : S ⟶ O.op),
      ptToFun T (k ≫ α) = k ≫ ptToFun S α := by
    intro T S k α
    apply (doubleSliceHomEquiv a' yU' T).injective
    apply Subtype.ext
    rw [doubleSliceHomEquiv_naturality, doubleSliceOpToFun_eval, doubleSliceOpToFun_eval]
    rw [SSet.opFunctor.map_comp, Category.assoc, doubleSliceHomEquiv_naturality,
      SSet.opFunctor.map_comp, ← Category.assoc, ← joinOpTripleIso_naturality, Category.assoc]
  { hom := doubleSliceOpToFun yU yU' hdiagOp O.op (𝟙 O.op)
    inv := ptInvFun O' (𝟙 O')
    hom_inv_id := by
      have h1 : ptToFun O.op (ptToFun O.op (𝟙 O.op) ≫ ptInvFun O' (𝟙 O')) =
          ptToFun O.op (𝟙 O.op) := by
        rw [hpt_nat, hpt_right, Category.comp_id]
      have h2 := congrArg (ptInvFun O.op) h1
      rwa [hpt_left, hpt_left] at h2
    inv_hom_id := by
      rw [← hpt_nat, Category.comp_id, hpt_right] }

private theorem doubleSliceOpIso_hom_eval {X : SSet.{u}}
    {a : X _⦋0⦌}
    (yU : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    {a' : X.op _⦋0⦌}
    (yU' : (simplicialUndercategory (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌)
    (hdiagOp :
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const a) yU).val =
      (simplicialUndercategoryVertexEquiv (SSet.const a') yU').val)
    {T : SSet.{u}}
    (α : T ⟶ (simplicialOvercategory (SSet.const yU :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a))).op) :
    (doubleSliceHomEquiv a' yU' T (α ≫ (doubleSliceOpIso yU yU' hdiagOp).hom)).val =
      (joinOpTripleIso T).hom ≫
        SSet.opFunctor.map (doubleSliceHomEquiv a yU T.op
          (SSet.opFunctor.map α ≫ (opOpIso _).hom)).val := by
  rw [doubleSliceHomEquiv_naturality]
  change _ ≫ (doubleSliceHomEquiv a' yU' _ (doubleSliceOpToFun yU yU' hdiagOp _ (𝟙 _))).val = _
  rw [doubleSliceOpToFun_eval, ← Category.assoc, joinOpTripleIso_naturality, Category.assoc,
    ← SSet.opFunctor.map_comp, ← doubleSliceHomEquiv_naturality, ← Category.assoc,
    ← SSet.opFunctor.map_comp, Category.comp_id]

/-- **Duality of orthogonality.** In an ∞-category `C`, `f ⊥ g` holds if and only if
`gᵒᵖ ⊥ fᵒᵖ` in `Cᵒᵖ`. -/
theorem isOrthogonal_op_iff {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} :
    IsOrthogonal (edgeOp g) (edgeOp f) ↔ IsOrthogonal f g := by
  suffices hImp : ∀ {X : SSet.{u}} [X.Quasicategory] {u v : (Δ[1] : SSet.{u}) ⟶ X},
      IsOrthogonal u v → IsOrthogonal (edgeOp v) (edgeOp u) by
    refine ⟨fun h ↦ ?_, hImp⟩
    have : C.op.Quasicategory := quasicategory_op
    have h2 := hImp h
    have h3 := (isOrthogonal_iff_of_iso (opOpIso C)).2 h2
    rwa [edgeOp_edgeOp, edgeOp_edgeOp] at h3
  intro X _ u v horth yU' bO' xO' hbO' hxO'
  have : X.op.Quasicategory := quasicategory_op
  let U' := simplicialUndercategory (SSet.const (edgeSource (edgeOp v)) : (Δ[0] : SSet.{u}) ⟶ X.op)
  let πU' : U' ⟶ X.op := simplicialUndercategoryProjection _
  let O' := simplicialOvercategory (SSet.const yU' : (Δ[0] : SSet.{u}) ⟶ U')
  -- Identify `edgeTarget yU'` with `(edgeSource u)ᵒᵖ`.
  let aY' : (Δ[1] : SSet.{u}) ⟶ X.op :=
    (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv _ yU').val
  have haY'_tgt : edgeTarget aY' = SSet.opObjEquiv.symm (edgeSource u) := by
    have h1 : (simplicialUndercategoryProjection _).app (op ⦋0⦌) yU' =
        edgeTarget (edgeOp u) := by
      have h2 := congrArg edgeTarget hxO'
      have h3 : edgeTarget (overcategoryVertexToEdge yU' xO' ≫ πU') =
          πU'.app (op ⦋0⦌) (edgeTarget (overcategoryVertexToEdge yU' xO')) := rfl
      rw [h3, overcategoryVertexToEdge_target] at h2
      exact h2
    have h4 : edgeTarget aY' = πU'.app (op ⦋0⦌) yU' := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, ← delta_zero_comp_eq_const_edgeTarget,
        ← simplicialJoinInr_joinStdIso00, Category.assoc]
      unfold aY'
      rw [Iso.hom_inv_id_assoc, simplicialUndercategoryVertexEquiv_apply_val,
        ← simplicialUndercategoryProjection_homEquiv _ (SSet.yonedaEquiv.symm yU'),
        SSet.yonedaEquiv_symm_comp]
    exact h4.trans (h1.trans (edgeOp_target u))
  -- Build the opposite diagonal `aY : Δ[1] ⟶ X` from `edgeSource u` to `edgeTarget v`.
  let aY : (Δ[1] : SSet.{u}) ⟶ X := edgeOp aY' ≫ (opOpIso X).hom
  have haY_src : edgeSource aY = edgeSource u := by
    have h1 : edgeSource aY =
        (opOpIso X).hom.app (op ⦋0⦌) (edgeSource (edgeOp aY')) := rfl
    rw [h1, edgeOp_source, haY'_tgt]
    rfl
  let U := simplicialUndercategory (SSet.const (edgeSource u) : (Δ[0] : SSet.{u}) ⟶ X)
  let yU : U _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource u))).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ aY, by
        rw [← Category.assoc, simplicialJoinInl_joinStdIso00, delta_one_comp_eq_const_edgeSource,
          haY_src]⟩
  let O := simplicialOvercategory (SSet.const yU : (Δ[0] : SSet.{u}) ⟶ U)
  have hdiagOp :
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource u)) yU).val =
      (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource (edgeOp v))) yU').val := by
    unfold yU
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [SSet.opFunctor.map_comp]
    simp only [← Category.assoc]
    rw [Category.assoc (simplicialJoinBifunctor.map _), joinPtPt_opIso, Category.assoc]
    have haY_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map aY = aY' := by
      unfold aY edgeOp
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc,
        Category.assoc, Category.assoc, opFunctor_map_opOpIso_hom, opOpIso_naturality,
        ← Category.assoc, ← Category.assoc]
      have hid : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
          (opOpIso Δ[1]).hom = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← Category.assoc] at hid
      rw [hid, Category.id_comp]
    rw [haY_op]
    unfold aY'
    exact Iso.hom_inv_id_assoc _ _
  let eOp : O.op ≅ O' := doubleSliceOpIso yU yU' hdiagOp
  -- Pull back `bO', xO'` along `eOp` to vertices `xO, bO` of `O` (swapping source and target).
  let xO : O _⦋0⦌ := SSet.opObjEquiv (eOp.inv.app (op ⦋0⦌) bO')
  let bO : O _⦋0⦌ := SSet.opObjEquiv (eOp.inv.app (op ⦋0⦌) xO')
  have hxO_eq : eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm xO) = bO' := by
    unfold xO
    rw [Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eOp.inv_hom_id (op ⦋0⦌)) bO'
  have hbO_eq : eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm bO) = xO' := by
    unfold bO
    rw [Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eOp.inv_hom_id (op ⦋0⦌)) xO'
  -- Helper: the `doubleSliceHomEquiv` of `eOp.hom(zᵒᵖ)` equals `(joinOpTripleIso Δ[0]).hom ≫ op(Φ_z)`.
  have hVertexPhi : ∀ (z : O _⦋0⦌),
      (doubleSliceHomEquiv (edgeSource (edgeOp v)) yU' Δ[0]
        (SSet.yonedaEquiv.symm (eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm z)))).val =
      (joinOpTripleIso (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.map ((doubleSliceHomEquiv (edgeSource u) yU (Δ[0] : SSet.{u}).op
          ((SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm z)).val) := by
    intro z
    rw [← SSet.yonedaEquiv_symm_comp, doubleSliceOpIso_hom_eval]
    have hmap : SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm z)) ≫
        (opOpIso O).hom =
        (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm z := by
      apply (cancel_epi (SSet.stdSimplex.opIso ⦋0⦌).inv).1
      rw [Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero,
        ← Category.assoc, opPointIso_inv_comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    rw [hmap]
  have hEpiOp : Epi (simplicialJoinBifunctor.map
      ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv)) :=
    IsIso.epi_of_iso (f := (simplicialJoinBifunctor.mapIso
      ((SSet.stdSimplex.opIso ⦋0⦌).symm.prod (SSet.stdSimplex.opIso ⦋0⦌).symm)).hom)
  -- Verify `hbO : proj(bO) = edgeToUndercategoryVertex u` from `hxO' : edge(xO') ≫ πU' = edgeOp u`.
  have hbO_cond : (simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO =
      edgeToUndercategoryVertex u := by
    have hΦ := hVertexPhi bO
    rw [hbO_eq] at hΦ
    have hR := congrArg (simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫ ·) hΦ
    have hLHS : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        (doubleSliceHomEquiv (edgeSource (edgeOp v)) yU' Δ[0] (SSet.yonedaEquiv.symm xO')).val =
        (simplicialJoinStdIso 0 0).hom ≫ edgeOp u := by
      rw [← hxO', overcategoryVertexToEdge, Category.assoc, Iso.hom_inv_id_assoc]
      change simplicialJoinInr Δ[0] (simplicialJoin Δ[0] Δ[0]) ≫
        (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const yU') Δ[0] (SSet.yonedaEquiv.symm xO')).val).val = _
      rw [← simplicialUndercategoryProjection_homEquiv, simplicialOvercategoryVertexEquiv_apply_val]
    have hRHS_inner : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op) (Δ[0] : SSet.{u}) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom ≫
        (doubleSliceHomEquiv (edgeSource u) yU (Δ[0] : SSet.{u}).op
          ((SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm bO)).val =
        (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource u))
          ((simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO)).val := by
      have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op) (Δ[0] : SSet.{u}) ≫
          (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})).hom =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}).op Δ[0]) :=
        LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] Δ[0].op Δ[0]
      rw [← Category.assoc (simplicialJoinInl _ _), h1, ← Category.assoc, ← Functor.map_comp,
        prod_comp, Category.id_comp]
      change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          simplicialJoinInl Δ[0].op Δ[0])) ≫
        (simplicialUndercategoryHomEquiv (SSet.const (edgeSource u)) (simplicialJoin Δ[0].op Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const yU) Δ[0].op
            ((SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm bO)).val).val = _
      rw [← simplicialUndercategoryHomEquiv_naturality, Category.assoc,
        ← simplicialOvercategoryProjection_homEquiv (SSet.const yU), ← Category.assoc,
        Iso.inv_hom_id_assoc, SSet.yonedaEquiv_symm_comp,
        simplicialUndercategoryVertexEquiv_apply_val]
    rw [hLHS, ← Category.assoc, joinOpTripleIso_zero_right, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp, Category.assoc (simplicialJoinBifunctor.map _),
      Category.assoc (simplicialJoinInl _ _), hRHS_inner] at hR
    have hEdgeOp : (simplicialJoinStdIso 0 0).hom ≫ edgeOp u =
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.map ((simplicialJoinStdIso 0 0).hom ≫ u) := by
      unfold edgeOp
      rw [← Category.assoc, ← joinPtPt_opIso, Category.assoc, Category.assoc, SSet.opFunctor.map_comp]
    rw [hEdgeOp] at hR
    have hCancel1 : SSet.opFunctor.map ((simplicialJoinStdIso 0 0).hom ≫ u) =
        SSet.opFunctor.map (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource u))
          ((simplicialOvercategoryProjection (SSet.const yU)).app (op ⦋0⦌) bO)).val := by
      apply (cancel_epi (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom).1
      apply (cancel_epi (simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv))).1
      simpa only [Category.assoc] using hR
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    have hCancel2 := SSet.opFunctor.map_injective hCancel1
    apply (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource u))).injective
    apply Subtype.ext
    rw [hCancel2.symm]
    unfold edgeToUndercategoryVertex
    rw [Equiv.apply_symm_apply]
  -- Verify `hxO : edge(xO) ≫ πU = v` from `hbO' : proj(bO') = edgeToUndercategoryVertex (edgeOp v)`.
  have hxO_cond : overcategoryVertexToEdge yU xO ≫
      simplicialUndercategoryProjection (SSet.const (edgeSource u)) = v := by
    have hΦ := hVertexPhi xO
    rw [hxO_eq] at hΦ
    have hL := congrArg (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) (Δ[0] : SSet.{u}) ≫
      (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫ ·) hΦ
    have hLHS : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) (Δ[0] : SSet.{u}) ≫
        (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        (doubleSliceHomEquiv (edgeSource (edgeOp v)) yU' Δ[0] (SSet.yonedaEquiv.symm bO')).val =
        (simplicialJoinStdIso 0 0).hom ≫ edgeOp v := by
      have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) (Δ[0] : SSet.{u}) ≫
          (joinAssoc3 (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
        LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] Δ[0] Δ[0]
      rw [← Category.assoc, h1]
      change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInl Δ[0] Δ[0]) ≫
        (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const yU') Δ[0] (SSet.yonedaEquiv.symm bO')).val).val = _
      rw [← simplicialUndercategoryHomEquiv_naturality,
        ← simplicialOvercategoryProjection_homEquiv (SSet.const yU'),
        SSet.yonedaEquiv_symm_comp, ← simplicialUndercategoryVertexEquiv_apply_val, hbO']
      unfold edgeToUndercategoryVertex
      rw [Equiv.apply_symm_apply]
    have hRHS_inner : simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}).op (Δ[0] : SSet.{u})) ≫
        (doubleSliceHomEquiv (edgeSource u) yU (Δ[0] : SSet.{u}).op
          ((SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm xO)).val =
        (simplicialJoinStdIso 0 0).hom ≫ overcategoryVertexToEdge yU xO ≫
          simplicialUndercategoryProjection (SSet.const (edgeSource u)) := by
      change simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
        simplicialJoinInr Δ[0] (simplicialJoin Δ[0].op Δ[0]) ≫
        (simplicialUndercategoryHomEquiv (SSet.const (edgeSource u)) (simplicialJoin Δ[0].op Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const yU) Δ[0].op
            ((SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm xO)).val).val = _
      rw [← simplicialUndercategoryProjection_homEquiv, ← Category.assoc,
        ← simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val]
      unfold overcategoryVertexToEdge
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hLHS, ← Category.assoc _ (joinOpTripleIso _).hom,
      ← Category.assoc (simplicialJoinInl _ _), ← Category.assoc (simplicialJoinInl _ _),
      Category.assoc (simplicialJoinInl _ _), joinOpTripleIso_zero_left, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp, Category.assoc (simplicialJoinBifunctor.map _), hRHS_inner] at hL
    have hEdgeOp : (simplicialJoinStdIso 0 0).hom ≫ edgeOp v =
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.map ((simplicialJoinStdIso 0 0).hom ≫ v) := by
      unfold edgeOp
      rw [← Category.assoc, ← joinPtPt_opIso, Category.assoc, Category.assoc, SSet.opFunctor.map_comp]
    rw [hEdgeOp] at hL
    have hCancel1 : SSet.opFunctor.map ((simplicialJoinStdIso 0 0).hom ≫ v) =
        SSet.opFunctor.map ((simplicialJoinStdIso 0 0).hom ≫ overcategoryVertexToEdge yU xO ≫
          simplicialUndercategoryProjection (SSet.const (edgeSource u))) := by
      apply (cancel_epi (bookJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom).1
      apply (cancel_epi (simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv))).1
      simpa only [Category.assoc] using hL
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    have hCancel2 := SSet.opFunctor.map_injective hCancel1
    exact ((cancel_epi (simplicialJoinStdIso 0 0).hom).1 hCancel2).symm
  -- Apply `horth`, dualize the right mapping space via `O ↦ O.op`, and transport along `eOp : O.op ≅ O'`.
  have hContr : HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (rightMappingSpace bO xO)) :=
    horth yU bO xO hbO_cond hxO_cond
  have : U.Quasicategory := quasicategory_simplicialUndercategory (SSet.const (edgeSource u))
  have : O.Quasicategory := quasicategory_simplicialOvercategory (SSet.const yU)
  have hContrOp : HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from
        (rightMappingSpace (C := O.op) (SSet.opObjEquiv.symm xO) (SSet.opObjEquiv.symm bO))) :=
    (hasSimplicialHomotopyInverse_rightMappingSpace_op_iff bO xO).2 hContr
  let eRM : rightMappingSpace (C := O.op) (SSet.opObjEquiv.symm xO) (SSet.opObjEquiv.symm bO) ≅
      rightMappingSpace bO' xO' :=
    rightMappingSpaceIso_of_iso eOp hxO_eq hbO_eq
  have hT : eRM.inv ≫
      stdSimplex.isTerminalObj₀.from
        (rightMappingSpace (C := O.op) (SSet.opObjEquiv.symm xO) (SSet.opObjEquiv.symm bO)) =
      stdSimplex.isTerminalObj₀.from (rightMappingSpace bO' xO') :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso eRM.inv := ⟨⟨eRM.hom, eRM.inv_hom_id, eRM.hom_inv_id⟩⟩
  rw [← hT]
  exact hasSimplicialHomotopyInverse_of_isIso_comp' eRM.inv _ hContrOp

/-- Duality between left and right orthogonal complements in `C` and `Cᵒᵖ`. -/
theorem mem_rightOrthogonal_op_iff {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeOp f ∈ rightOrthogonal (edgeOp '' S) ↔ f ∈ leftOrthogonal S := by
  constructor
  · intro hf g hg
    exact (isOrthogonal_op_iff (C := C) (f := f) (g := g)).1 (hf (edgeOp g) ⟨g, hg, rfl⟩)
  · rintro hf _ ⟨g, hg, rfl⟩
    exact (isOrthogonal_op_iff (C := C) (f := f) (g := g)).2 (hf g hg)

/-- Duality between right and left orthogonal complements in `C` and `Cᵒᵖ`. -/
theorem mem_leftOrthogonal_op_iff {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (g : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeOp g ∈ leftOrthogonal (edgeOp '' S) ↔ g ∈ rightOrthogonal S := by
  constructor
  · intro hg f hf
    exact (isOrthogonal_op_iff (C := C) (f := f) (g := g)).1 (hg (edgeOp f) ⟨f, hf, rfl⟩)
  · rintro hg _ ⟨f, hf, rfl⟩
    exact (isOrthogonal_op_iff (C := C) (f := f) (g := g)).2 (hg f hf)

/-- View a morphism `f : A ⟶ B` in an ordinary category `𝒜` as an edge `Δ[1] ⟶ nerve 𝒜`. -/
@[expose]
def nerveEdge {𝒜 : Type u} [Category.{u} 𝒜] {A B : 𝒜} (f : A ⟶ B) :
    (Δ[1] : SSet.{u}) ⟶ nerve 𝒜 :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

private theorem yonedaEquiv_nerveEdge {𝒜 : Type u} [Category.{u} 𝒜] {A B : 𝒜} (f : A ⟶ B) :
    SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
  Equiv.apply_symm_apply _ _

/-- **HTT Remark 5.2.8.5.** Let `𝒜` be an ordinary category and `f : A ⟶ B`, `g : X ⟶ Y`
morphisms in `𝒜`. If `f` is left orthogonal to `g` in `nerve 𝒜` (Definition 5.2.8.1), then `f`
has the left lifting property with respect to `g` (and `g` has the right lifting property with
respect to `f`). -/
theorem hasLiftingProperty_of_isOrthogonal_nerve {𝒜 : Type u} [Category.{u} 𝒜]
    {A B X Y : 𝒜} {f : A ⟶ B} {g : X ⟶ Y}
    (horth : IsOrthogonal (nerveEdge f) (nerveEdge g)) :
    HasLiftingProperty f g := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ nerve 𝒜 := SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f v)
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ nerve 𝒜 := SSet.yonedaEquiv.symm (ComposableArrows.mk₂ u g)
  let diag : (Δ[1] : SSet.{u}) ⟶ nerve 𝒜 := nerveEdge (f ≫ v)
  have hsrc_f : edgeSource (nerveEdge f) = ComposableArrows.mk₀ A := by
    have h := delta_one_comp_eq_const_edgeSource (nerveEdge f)
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const] at h'
    rw [← h']
    exact ComposableArrows.ext₀ rfl
  let U := simplicialUndercategory (SSet.const (edgeSource (nerveEdge f)) : (Δ[0] : SSet.{u}) ⟶ nerve 𝒜)
  let πU : U ⟶ nerve 𝒜 := simplicialUndercategoryProjection _
  have hdiag0 : stdSimplex.δ (1 : Fin 2) ≫ diag = SSet.const (edgeSource (nerveEdge f)) := by
    rw [delta_one_comp_eq_const_edgeSource]
    rfl
  let yU : U _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ diag, by
      rw [← Category.assoc, simplicialJoinInl_joinStdIso00, hdiag0]⟩
  have hσ₂_0 : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 1).hom ≫ σ₂ = SSet.const (edgeSource (nerveEdge f)) := by
    rw [← Category.assoc, simplicialJoinStdIso_inl 0 1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, hsrc_f, yonedaEquiv_stdSimplex_map_comp_general]
    exact ComposableArrows.ext₀ rfl
  let gU : (Δ[1] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv _ Δ[1]).symm ⟨(simplicialJoinStdIso 0 1).hom ≫ σ₂, hσ₂_0⟩
  have hgU_proj : gU ≫ πU = nerveEdge g := by
    rw [simplicialUndercategoryProjection_homEquiv _ gU]
    unfold gU
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, simplicialJoinStdIso_inr 0 1]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_nerveEdge, yonedaEquiv_stdSimplex_map_comp_general]
    have hσ₂ : SSet.yonedaEquiv σ₂ = ComposableArrows.mk₂ u g := Equiv.apply_symm_apply _ _
    rw [hσ₂]
    exact ComposableArrows.ext₁ rfl rfl (by
      change g = eqToHom rfl ≫ g ≫ eqToHom rfl
      simp)
  have hσ₁_0 : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 1).hom ≫ σ₁ = SSet.const (edgeSource (nerveEdge f)) := by
    rw [← Category.assoc, simplicialJoinStdIso_inl 0 1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, hsrc_f, yonedaEquiv_stdSimplex_map_comp_general]
    exact ComposableArrows.ext₀ rfl
  let bEdge : (Δ[1] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv _ Δ[1]).symm ⟨(simplicialJoinStdIso 0 1).hom ≫ σ₁, hσ₁_0⟩
  have hMapId0 : (stdSimplex.map (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
    CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
  have hbEdge_src : edgeSource bEdge = edgeToUndercategoryVertex (nerveEdge f) := by
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero (edgeSource bEdge),
      ← delta_one_comp_eq_const_edgeSource bEdge, simplicialUndercategoryHomEquiv_naturality]
    unfold bEdge edgeToUndercategoryVertex
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, show (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) from rfl]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [hMapId0] at hnat
    rw [hnat, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_nerveEdge, yonedaEquiv_stdSimplex_map_comp_general]
    have hσ₁ : SSet.yonedaEquiv σ₁ = ComposableArrows.mk₂ f v := Equiv.apply_symm_apply _ _
    rw [hσ₁]
    exact ComposableArrows.ext₁ rfl rfl (by
      change f = eqToHom rfl ≫ f ≫ eqToHom rfl
      simp)
  have hbEdge_tgt : edgeTarget bEdge = yU := by
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero (edgeTarget bEdge),
      ← delta_zero_comp_eq_const_edgeTarget bEdge, simplicialUndercategoryHomEquiv_naturality]
    unfold bEdge yU
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) from rfl]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [hMapId0] at hnat
    rw [hnat, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [show diag = nerveEdge (f ≫ v) from rfl, yonedaEquiv_nerveEdge,
      yonedaEquiv_stdSimplex_map_comp_general]
    have hσ₁ : SSet.yonedaEquiv σ₁ = ComposableArrows.mk₂ f v := Equiv.apply_symm_apply _ _
    rw [hσ₁]
    exact ComposableArrows.ext₁ rfl rfl (by
      change f ≫ v = eqToHom rfl ≫ (f ≫ v) ≫ eqToHom rfl
      simp)
  have hgU_tgt : edgeTarget gU = yU := by
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero (edgeTarget gU),
      ← delta_zero_comp_eq_const_edgeTarget gU, simplicialUndercategoryHomEquiv_naturality]
    unfold gU yU
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) from rfl]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [hMapId0] at hnat
    rw [hnat, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [show diag = nerveEdge (f ≫ v) from rfl, yonedaEquiv_nerveEdge,
      yonedaEquiv_stdSimplex_map_comp_general]
    have hσ₂ : SSet.yonedaEquiv σ₂ = ComposableArrows.mk₂ u g := Equiv.apply_symm_apply _ _
    rw [hσ₂]
    exact ComposableArrows.ext₁ rfl rfl (by
      change u ≫ g = eqToHom rfl ≫ (f ≫ v) ≫ eqToHom rfl
      simp [sq.w])
  have htkf : trivialKanFibrations
      (cartesianEdgeFiberSquareTop gU (SSet.const (edgeToUndercategoryVertex (nerveEdge f)))) :=
    (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 horth) gU hgU_proj
  let bO : (simplicialOvercategory (SSet.const (edgeTarget gU) : (Δ[0] : SSet.{u}) ⟶ U)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ bEdge, by
      rw [← Category.assoc, simplicialJoinInr_joinStdIso00, delta_zero_comp_eq_const_edgeTarget,
        hbEdge_tgt, hgU_tgt]⟩
  have hbO_proj : (simplicialOvercategoryProjection (SSet.const (edgeTarget gU))).app (op ⦋0⦌) bO =
      edgeToUndercategoryVertex (nerveEdge f) := by
    have h := overcategoryVertexToEdge_source (edgeTarget gU) bO
    rw [← h]
    have hb : overcategoryVertexToEdge (edgeTarget gU) bO = bEdge := by
      unfold overcategoryVertexToEdge bO
      rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    rw [hb, hbEdge_src]
  let hTarget := overcategoryVertexToTargetFiber gU (edgeToUndercategoryVertex (nerveEdge f))
    bO hbO_proj
  have hEmptyLift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u}))
      (cartesianEdgeFiberSquareTop gU (SSet.const (edgeToUndercategoryVertex (nerveEdge f)))) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htkf
    exact htkf _ (show Mono (initial.to (Δ[0] : SSet.{u})) from inferInstance)
  let topMap : (⊥_ SSet.{u}) ⟶ simplicialOvercategoryFiber gU
      (SSet.const (edgeToUndercategoryVertex (nerveEdge f))) := initial.to _
  obtain ⟨L⟩ := (hEmptyLift.sq_hasLift (CommSq.mk (initial.hom_ext _ _) :
    CommSq topMap (initial.to (Δ[0] : SSet.{u}))
      (cartesianEdgeFiberSquareTop gU (SSet.const (edgeToUndercategoryVertex (nerveEdge f))))
      (SSet.yonedaEquiv.symm hTarget))).exists_lift
  let θU := (simplicialOvercategoryFiberHomEquiv gU
    (SSet.const (edgeToUndercategoryVertex (nerveEdge f))) Δ[0] L.l).val
  let τJoin := (simplicialUndercategoryHomEquiv _ (simplicialJoin (Δ[0] : SSet.{u}) Δ[1]) θU).val
  let τIso : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) ≅
      (Δ[3] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (simplicialJoinStdIso 0 1)) ≪≫
      simplicialJoinStdIso 0 2
  let τ : ComposableArrows 𝒜 3 := SSet.yonedaEquiv (τIso.inv ≫ τJoin)
  have hface1 : stdSimplex.δ (1 : Fin 4) ≫ τIso.inv ≫ τJoin = σ₂ := by
    have hδ : stdSimplex.δ (1 : Fin 4) ≫ τIso.inv =
        (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1]) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      simp only [τIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, simplicialJoinStdIso_inr 0 1]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
      rw [hMapId0] at hnat
      change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)) ≫ (simplicialJoinStdIso 0 2).hom =
        (simplicialJoinStdIso 0 1).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)) at hnat
      rw [hnat]
      congr 1
      apply congrArg SSet.stdSimplex.map
      ext i
      fin_cases i <;> rfl
    rw [← Category.assoc, hδ, Category.assoc]
    have hθ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ θU = gU :=
      (simplicialOvercategoryFiberHomEquiv gU _ Δ[0] L.l).property.2
    have hnat := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ Δ[1] k).val) hθ_inr
    rw [simplicialUndercategoryHomEquiv_naturality] at hnat
    change (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInr Δ[0] Δ[1]) ≫ τJoin = σ₂
    rw [hnat]
    unfold gU
    rw [Equiv.apply_symm_apply]
    exact Iso.inv_hom_id_assoc _ _
  have hface2 : stdSimplex.δ (2 : Fin 4) ≫ τIso.inv ≫ τJoin = σ₁ := by
    let σIso : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) ≅
        (Δ[2] : SSet.{u}) :=
      simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (simplicialJoinStdIso 0 0)) ≪≫
        simplicialJoinStdIso 0 1
    have hδ : stdSimplex.δ (2 : Fin 4) ≫ τIso.inv =
        σIso.inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      simp only [σIso, τIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc]
      rw [← Functor.map_comp, prod_comp, Category.id_comp]
      have hnat1 := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
      rw [hMapId0] at hnat1
      have hstep : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialJoinStdIso 0 1).hom)) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            ((simplicialJoinStdIso 0 0).hom ≫
              stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))))) := by
        congr 1
        exact congrArg (𝟙 (Δ[0] : SSet.{u}) ×ₘ ·) hnat1
      rw [hstep]
      have hsplit : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          ((simplicialJoinStdIso 0 0).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))))) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp]
      rw [hsplit, Category.assoc, Category.assoc]
      congr 1
      have hnat2 := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌)
        (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))
      rw [hMapId0] at hnat2
      change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))) ≫
        (simplicialJoinStdIso 0 2).hom =
        (simplicialJoinStdIso 0 1).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))) at hnat2
      rw [hnat2]
      congr 1
      apply congrArg SSet.stdSimplex.map
      ext i
      fin_cases i <;> rfl
    have hL : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ θU =
        (simplicialJoinStdIso 0 0).hom ≫ bEdge := by
      have hEq := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv
        (stdSimplex.δ (0 : Fin 2) ≫ gU) _ Δ[0] k).val) L.fac_right
      rw [simplicialOvercategoryFiberHomEquiv_restrict] at hEq
      refine hEq.trans ?_
      have hT : SSet.yonedaEquiv.symm hTarget = SSet.const hTarget :=
        SSet.yonedaEquiv_symm_zero hTarget
      rw [hT, overcategoryVertexToTargetFiber_homEquiv]
      rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] from
        stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      unfold bO
      rw [Equiv.apply_symm_apply]
    have hnat := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] Δ[0]) k).val) hL
    rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality] at hnat
    rw [← Category.assoc, hδ, Category.assoc]
    change σIso.inv ≫ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ τJoin = σ₁
    rw [hnat]
    unfold bEdge
    rw [Equiv.apply_symm_apply]
    dsimp only
    change σIso.inv ≫ σIso.hom ≫ σ₁ = σ₁
    exact Iso.inv_hom_id_assoc _ _
  have hτ1 : (nerve 𝒜).map (SimplexCategory.δ (1 : Fin 4)).op τ = ComposableArrows.mk₂ u g := by
    have h := congrArg SSet.yonedaEquiv hface1
    rw [show (stdSimplex.δ (1 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) from rfl] at h
    rw [yonedaEquiv_stdSimplex_map_comp_general] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  have hτ2 : (nerve 𝒜).map (SimplexCategory.δ (2 : Fin 4)).op τ = ComposableArrows.mk₂ f v := by
    have h := congrArg SSet.yonedaEquiv hface2
    rw [show (stdSimplex.δ (2 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) from rfl] at h
    rw [yonedaEquiv_stdSimplex_map_comp_general] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  have hobj0 : τ.obj 0 = A := congrArg (fun c : ComposableArrows 𝒜 2 ↦ c.obj 0) hτ1
  have hobj1 : τ.obj 1 = B := congrArg (fun c : ComposableArrows 𝒜 2 ↦ c.obj 1) hτ2
  have hobj2 : τ.obj 2 = X := congrArg (fun c : ComposableArrows 𝒜 2 ↦ c.obj 1) hτ1
  have hobj3 : τ.obj 3 = Y := congrArg (fun c : ComposableArrows 𝒜 2 ↦ c.obj 2) hτ1
  let l : B ⟶ X := eqToHom hobj1.symm ≫ τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫ eqToHom hobj2
  have h01 : τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) =
      eqToHom hobj0 ≫ f ≫ eqToHom hobj1.symm := by
    have hm := CategoryTheory.Functor.congr_hom hτ2 (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    change τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) =
      eqToHom hobj0 ≫ f ≫ eqToHom hobj1.symm at hm
    exact hm
  have h02 : τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) =
      eqToHom hobj0 ≫ u ≫ eqToHom hobj2.symm := by
    have hm := CategoryTheory.Functor.congr_hom hτ1 (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    change τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) =
      eqToHom hobj0 ≫ u ≫ eqToHom hobj2.symm at hm
    exact hm
  have h13 : τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) =
      eqToHom hobj1 ≫ v ≫ eqToHom hobj3.symm := by
    have hm := CategoryTheory.Functor.congr_hom hτ2 (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    change τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) =
      eqToHom hobj1 ≫ v ≫ eqToHom hobj3.symm at hm
    exact hm
  have h23 : τ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) =
      eqToHom hobj2 ≫ g ≫ eqToHom hobj3.symm := by
    have hm := CategoryTheory.Functor.congr_hom hτ1 (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    change τ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) =
      eqToHom hobj2 ≫ g ≫ eqToHom hobj3.symm at hm
    exact hm
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · have hcomp : τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) ≫
        τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) =
        τ.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) :=
      (τ.map_comp _ _).symm
    rw [h01, h02] at hcomp
    simp only [Category.assoc] at hcomp
    calc f ≫ l
        = eqToHom hobj0.symm ≫ (eqToHom hobj0 ≫ f ≫ eqToHom hobj1.symm ≫
            τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 2))) ≫ eqToHom hobj2 := by
            simp [l, Category.assoc]
      _ = eqToHom hobj0.symm ≫ (eqToHom hobj0 ≫ u ≫ eqToHom hobj2.symm) ≫ eqToHom hobj2 := by
            rw [hcomp]
      _ = u := by simp [Category.assoc]
  · have hcomp : τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫
        τ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) =
        τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) :=
      (τ.map_comp _ _).symm
    rw [h23, h13] at hcomp
    calc l ≫ g
        = eqToHom hobj1.symm ≫ (τ.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫
            eqToHom hobj2 ≫ g ≫ eqToHom hobj3.symm) ≫ eqToHom hobj3 := by
            simp [l, Category.assoc]
      _ = eqToHom hobj1.symm ≫ (eqToHom hobj1 ≫ v ≫ eqToHom hobj3.symm) ≫ eqToHom hobj3 := by
            rw [hcomp]
      _ = v := by simp [Category.assoc]

/-- **HTT Remark 5.2.8.5 (right orthogonal inclusion `S^⊥ ⊆ S^□`).** For any collection of
morphisms `S` in an ordinary category `𝒜`, every morphism right orthogonal to `S` in `nerve 𝒜`
has the right lifting property with respect to `S`. -/
theorem mem_rlp_of_mem_rightOrthogonal_nerve {𝒜 : Type u} [Category.{u} 𝒜]
    (S : MorphismProperty 𝒜) {X Y : 𝒜} {g : X ⟶ Y}
    (hg : nerveEdge g ∈ rightOrthogonal
      (Set.ofPred fun e : (Δ[1] : SSet.{u}) ⟶ nerve 𝒜 ↦
        ∃ (A B : 𝒜) (f : A ⟶ B), S f ∧ e = nerveEdge f)) :
    S.rlp g :=
  fun _ _ f hf ↦ hasLiftingProperty_of_isOrthogonal_nerve (hg _ ⟨_, _, f, hf, rfl⟩)

/-- **HTT Remark 5.2.8.5 (left orthogonal inclusion `^⊥ S ⊆ ^□ S`).** For any collection of
morphisms `S` in an ordinary category `𝒜`, every morphism left orthogonal to `S` in `nerve 𝒜`
has the left lifting property with respect to `S`. -/
theorem mem_llp_of_mem_leftOrthogonal_nerve {𝒜 : Type u} [Category.{u} 𝒜]
    (S : MorphismProperty 𝒜) {A B : 𝒜} {f : A ⟶ B}
    (hf : nerveEdge f ∈ leftOrthogonal
      (Set.ofPred fun e : (Δ[1] : SSet.{u}) ⟶ nerve 𝒜 ↦
        ∃ (X Y : 𝒜) (g : X ⟶ Y), S g ∧ e = nerveEdge g)) :
    S.llp f :=
  fun _ _ g hg ↦ hasLiftingProperty_of_isOrthogonal_nerve (hf _ ⟨_, _, g, hg, rfl⟩)

/-! ### Proposition 5.2.8.6 (1)–(4): equivalences, retracts, and cancellation -/

private theorem edgeSource_eq_d1 {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeSource f = C.δ (1 : Fin 2) (SSet.yonedaEquiv f) := by
  have h := congrArg SSet.yonedaEquiv (delta_one_comp_eq_const_edgeSource f)
  rw [SSet.yonedaEquiv_const] at h
  rw [← h]
  exact yonedaEquiv_stdSimplex_map_comp_general (SimplexCategory.δ (1 : Fin 2)) f

private theorem edgeTarget_eq_d0 {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeTarget f = C.δ (0 : Fin 2) (SSet.yonedaEquiv f) := by
  have h := congrArg SSet.yonedaEquiv (delta_zero_comp_eq_const_edgeTarget f)
  rw [SSet.yonedaEquiv_const] at h
  rw [← h]
  exact yonedaEquiv_stdSimplex_map_comp_general (SimplexCategory.δ (0 : Fin 2)) f

private theorem yonedaEquiv_deg_const {C : SSet.{u}} (v : C _⦋0⦌) :
    SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const v) = C.σ (0 : Fin 1) v := by
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const v) = _
  rw [yonedaEquiv_stdSimplex_map_comp_general, SSet.yonedaEquiv_const]
  rfl

/-- Helper: an edge `f : Δ[1] ⟶ C` is an equivalence if and only if its reverse `fᵒᵖ` in `Cᵒᵖ`
is an equivalence. -/
private theorem isEquivalenceEdge_op_imp {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (edgeOp f) := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨e⟩ := (isIso_homMk_iff_nonempty_invStruct (SSet.Edge.mk' (SSet.yonedaEquiv f))).1 hf
  -- Reverse `e.inv`, `e.homInvId`, and `e.invHomId` along `stdSimplex.opIso`.
  let fOp := edgeOp f
  let g : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.inv.edge
  let gOp := edgeOp g
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.homInvId.simplex
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.invHomId.simplex
  let σ₁Op : (Δ[2] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₁
  let σ₂Op : (Δ[2] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₂
  have hδ : ∀ (i j : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j →
      stdSimplex.δ i ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ j) := by
    intro i j hij
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [hij] at h
    exact h
  have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (2 : Fin 3)) :=
    hδ 0 2 (by ext k; fin_cases k <;> rfl)
  have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 3)) :=
    hδ 1 1 (by ext k; fin_cases k <;> rfl)
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 3)) :=
    hδ 2 0 (by ext k; fin_cases k <;> rfl)
  have hσ_face : ∀ {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3),
      SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = X.δ i (SSet.yonedaEquiv σ) := fun σ i ↦
    yonedaEquiv_stdSimplex_map_comp_general (SimplexCategory.δ i) σ
  have hf_eq : stdSimplex.δ (2 : Fin 3) ≫ σ₁ = f := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply]
    exact e.homInvId.d₂
  have hg_eq₁ : stdSimplex.δ (0 : Fin 3) ≫ σ₁ = g := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.homInvId.d₀
  have hid_eq₁ : stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource f) := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply, yonedaEquiv_deg_const, edgeSource_eq_d1]
    exact e.homInvId.d₁
  have hg_eq₂ : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = g := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.invHomId.d₂
  have hf_eq₂ : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = f := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply]
    exact e.invHomId.d₀
  have hid_eq₂ : stdSimplex.δ (1 : Fin 3) ≫ σ₂ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget f) := by
    apply SSet.yonedaEquiv.injective
    rw [hσ_face, Equiv.apply_symm_apply, yonedaEquiv_deg_const, edgeTarget_eq_d0]
    exact e.invHomId.d₁
  have hOpDeg : ∀ (v : C _⦋0⦌),
      edgeOp (stdSimplex.σ (0 : Fin 1) ≫ SSet.const v) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const (SSet.opObjEquiv.symm v) := by
    intro v
    unfold edgeOp
    rw [SSet.opFunctor.map_comp, ← Category.assoc]
    have hs : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (0 : Fin 1)) =
        stdSimplex.σ (0 : Fin 1) ≫ (SSet.stdSimplex.opIso ⦋0⦌).inv := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.σ (0 : Fin 1))
      have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
          SimplexCategory.σ (0 : Fin 1) := by
        ext k; fin_cases k <;> rfl
      rw [hrev] at h
      exact h.symm
    rw [hs, Category.assoc, opPointIso_inv_comp_const]
  have hgOp_src : edgeSource gOp = edgeTarget fOp := by
    rw [edgeOp_source, edgeOp_target]
    congr 1
    rw [edgeTarget_eq_d0, edgeSource_eq_d1, Equiv.apply_symm_apply]
    exact e.inv.tgt_eq
  have hgOp_tgt : edgeTarget gOp = edgeSource fOp := by
    rw [edgeOp_target, edgeOp_source]
    congr 1
    rw [edgeSource_eq_d1, edgeTarget_eq_d0, Equiv.apply_symm_apply]
    exact e.inv.src_eq
  let gOpEdge : C.op.Edge (C.op.δ (0 : Fin 2) (SSet.yonedaEquiv fOp))
      (C.op.δ (1 : Fin 2) (SSet.yonedaEquiv fOp)) :=
    { edge := SSet.yonedaEquiv (X := C.op) gOp
      src_eq := by
        change C.op.δ (1 : Fin 2) (SSet.yonedaEquiv (X := C.op) gOp) = _
        rw [← edgeSource_eq_d1, ← edgeTarget_eq_d0]
        exact hgOp_src
      tgt_eq := by
        change C.op.δ (0 : Fin 2) (SSet.yonedaEquiv (X := C.op) gOp) = _
        rw [← edgeTarget_eq_d0, ← edgeSource_eq_d1]
        exact hgOp_tgt }
  apply (isIso_homMk_iff_nonempty_invStruct (SSet.Edge.mk' (SSet.yonedaEquiv fOp))).2
  refine ⟨⟨gOpEdge, ?_, ?_⟩⟩
  · refine ⟨SSet.yonedaEquiv (X := C.op) σ₂Op, ?_, ?_, ?_⟩
    · change C.op.δ (2 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₂Op) = SSet.yonedaEquiv (X := C.op) fOp
      rw [← hσ_face σ₂Op 2]
      congr 1
      change stdSimplex.δ 2 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₂ = edgeOp f
      rw [← Category.assoc, hδ2, Category.assoc, ← SSet.opFunctor.map_comp, hf_eq₂]; rfl
    · change C.op.δ (0 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₂Op) = SSet.yonedaEquiv (X := C.op) gOp
      rw [← hσ_face σ₂Op 0]
      congr 1
      change stdSimplex.δ 0 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₂ = edgeOp g
      rw [← Category.assoc, hδ0, Category.assoc, ← SSet.opFunctor.map_comp, hg_eq₂]; rfl
    · change C.op.δ (1 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₂Op) =
          C.op.σ (0 : Fin 1) (C.op.δ (1 : Fin 2) (SSet.yonedaEquiv (X := C.op) fOp))
      rw [← hσ_face σ₂Op 1, ← edgeSource_eq_d1]
      have h1 : stdSimplex.δ 1 ≫ σ₂Op = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource fOp) := by
        change stdSimplex.δ 1 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₂ = _
        rw [← Category.assoc, hδ1, Category.assoc, ← SSet.opFunctor.map_comp, hid_eq₂]
        change edgeOp (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget f)) = _
        rw [hOpDeg, ← edgeOp_source]
      rw [h1, yonedaEquiv_deg_const]
  · refine ⟨SSet.yonedaEquiv (X := C.op) σ₁Op, ?_, ?_, ?_⟩
    · change C.op.δ (2 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₁Op) = SSet.yonedaEquiv (X := C.op) gOp
      rw [← hσ_face σ₁Op 2]
      congr 1
      change stdSimplex.δ 2 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₁ = edgeOp g
      rw [← Category.assoc, hδ2, Category.assoc, ← SSet.opFunctor.map_comp, hg_eq₁]; rfl
    · change C.op.δ (0 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₁Op) = SSet.yonedaEquiv (X := C.op) fOp
      rw [← hσ_face σ₁Op 0]
      congr 1
      change stdSimplex.δ 0 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₁ = edgeOp f
      rw [← Category.assoc, hδ0, Category.assoc, ← SSet.opFunctor.map_comp, hf_eq]; rfl
    · change C.op.δ (1 : Fin 3) (SSet.yonedaEquiv (X := C.op) σ₁Op) =
          C.op.σ (0 : Fin 1) (C.op.δ (0 : Fin 2) (SSet.yonedaEquiv (X := C.op) fOp))
      rw [← hσ_face σ₁Op 1, ← edgeTarget_eq_d0]
      have h1 : stdSimplex.δ 1 ≫ σ₁Op = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget fOp) := by
        change stdSimplex.δ 1 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ₁ = _
        rw [← Category.assoc, hδ1, Category.assoc, ← SSet.opFunctor.map_comp, hid_eq₁]
        change edgeOp (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource f)) = _
        rw [hOpDeg, ← edgeOp_target]
      rw [h1, yonedaEquiv_deg_const]

theorem isEquivalenceEdge_iff_of_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) {f : (Δ[1] : SSet.{u}) ⟶ C} :
    IsEquivalenceEdge (f ≫ e.hom) ↔ IsEquivalenceEdge f := by
  suffices hImp : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (q : A ⟶ B)
      {u : (Δ[1] : SSet.{u}) ⟶ A}, IsEquivalenceEdge u → IsEquivalenceEdge (u ≫ q) by
    refine ⟨fun h ↦ ?_, hImp e.hom⟩
    have h' := hImp e.inv h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  intro A B _ _ q u hu
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (SSet.Edge.mk' (SSet.yonedaEquiv u))).1 hu
  have hmap : IsIso (SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv u)).map q)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.map q⟩
  exact isIso_homMk_of_edge_eq ((SSet.Edge.mk' (SSet.yonedaEquiv u)).map q)
    (SSet.Edge.mk' (SSet.yonedaEquiv (u ≫ q)))
    (by rw [SSet.Edge.map_edge, SSet.yonedaEquiv_comp]; rfl) hmap

/-- An edge in an ∞-category is an equivalence if and only if its reverse in the opposite
∞-category is an equivalence. -/
theorem isEquivalenceEdge_op_iff {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} :
    IsEquivalenceEdge (edgeOp f) ↔ IsEquivalenceEdge f := by
  refine ⟨fun h ↦ ?_, isEquivalenceEdge_op_imp⟩
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  have h2 := isEquivalenceEdge_op_imp h
  have h3 := (isEquivalenceEdge_iff_of_iso (opOpIso C)).2 h2
  rwa [edgeOp_edgeOp] at h3

/-- Characterization of equivalences in an ∞-category via target restriction of overcategory
fibers: `e` is an equivalence if and only if `C_{/e} ×_C {x} ⟶ C_{/e(1)} ×_C {x}` is a trivial
Kan fibration for every vertex `x`. -/
theorem isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop
    {C : SSet.{u}} [C.Quasicategory] {e : (Δ[1] : SSet.{u}) ⟶ C} :
    IsEquivalenceEdge e ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C, trivialKanFibrations (cartesianEdgeFiberSquareTop e x) := by
  let p : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  have hEdge : IsEquivalenceEdge e ↔ IsCartesianEdge p e := by
    have h := (isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀
      (SSet.Edge.mk' (SSet.yonedaEquiv e))).symm
    have heq : SSet.yonedaEquiv.symm (SSet.Edge.mk' (SSet.yonedaEquiv e)).edge = e :=
      Equiv.symm_apply_apply _ _
    simpa [IsEquivalenceEdge, heq] using h
  have hBotIso : ∀ x : (Δ[0] : SSet.{u}) ⟶ C, IsIso (cartesianEdgeFiberSquareBottom p e x) := by
    intro x
    have hTerm : ∀ {K : SSet.{u}} (q : K ⟶ (Δ[0] : SSet.{u})) (z : (Δ[0] : SSet.{u}) ⟶ Δ[0]),
        IsTerminal (simplicialOvercategoryFiber q z) := fun q z ↦ by
      refine IsTerminal.ofUniqueHom (fun T ↦ (simplicialOvercategoryFiberHomEquiv q z T).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
          stdSimplex.isTerminalObj₀.hom_ext _ _⟩) (fun T m ↦ ?_)
      apply (simplicialOvercategoryFiberHomEquiv q z T).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have ht₁ := hTerm (e ≫ p) (x ≫ p)
    have ht₂ := hTerm ((stdSimplex.δ (0 : Fin 2) ≫ e) ≫ p) (x ≫ p)
    exact ⟨⟨ht₁.from _, ht₁.hom_ext _ _, ht₂.hom_ext _ _⟩⟩
  rw [hEdge]
  constructor
  · intro hCart x
    let _ := hBotIso x
    exact (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p e x).2
      (trivialKanFibrations_cartesianEdgeFiberComparison hCart x)
  · intro hAll
    have : SSet.InnerFibration p := by
      rw [SSet.innerFibration_iff]
      rintro _ _ _ @⟨n, i, h0, hn⟩
      refine ⟨fun {f g} sq ↦ ?_⟩
      obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling (S := C) h0 hn f
      exact ⟨⟨⟨l, hl.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
    have hPCart : IsPCartesianEdge p e := by
      apply (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison p e).2
      intro x
      let _ := hBotIso x
      have htkf : trivialKanFibrations (cartesianEdgeFiberComparison p e x) :=
        (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p e x).1 (hAll x)
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htkf
      exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htkf
    exact hPCart

/-- **HTT Proposition 5.2.8.6 (1), right orthogonality.** Every equivalence in an ∞-category `C`
is right orthogonal to every morphism `f` in `C`. -/
theorem isOrthogonal_of_isEquivalenceEdge_right {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (hg : IsEquivalenceEdge g) :
    IsOrthogonal f g := by
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  dsimp only
  intro gU hgU
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have hLF : IsLeftFibration πU := isLeftFibration_simplicialUndercategoryProjection _
  have hgU_equiv : IsEquivalenceEdge gU := by
    apply isIso_homMk_of_isLeftFibration πU hLF (SSet.Edge.mk' (SSet.yonedaEquiv gU))
    exact isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv g))
      ((SSet.Edge.mk' (SSet.yonedaEquiv gU)).map πU)
      (by rw [← hgU, SSet.Edge.map_edge, SSet.yonedaEquiv_comp]; rfl) hg
  exact (isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 hgU_equiv)
    (SSet.const (edgeToUndercategoryVertex f))

/-- **HTT Proposition 5.2.8.6 (1), left orthogonality.** Every equivalence in an ∞-category `C`
is left orthogonal to every morphism `g` in `C`. -/
theorem isOrthogonal_of_isEquivalenceEdge_left {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsOrthogonal f g := by
  have : C.op.Quasicategory := quasicategory_op
  rw [← isOrthogonal_op_iff]
  exact isOrthogonal_of_isEquivalenceEdge_right (isEquivalenceEdge_op_iff.2 hf)

/-- **HTT Proposition 5.2.8.6 (1).** `S^⊥` contains every equivalence in `C`. -/
theorem mem_rightOrthogonal_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {g : (Δ[1] : SSet.{u}) ⟶ C} (hg : IsEquivalenceEdge g) :
    g ∈ rightOrthogonal S :=
  fun _ _ ↦ isOrthogonal_of_isEquivalenceEdge_right hg

/-- **HTT Proposition 5.2.8.6 (1).** `^⊥ S` contains every equivalence in `C`. -/
theorem mem_leftOrthogonal_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    f ∈ leftOrthogonal S :=
  fun _ _ ↦ isOrthogonal_of_isEquivalenceEdge_left hf

/-! #### 2-out-of-3 on `cartesianEdgeFiberSquareTop` and Proposition 5.2.8.6 (3)–(4) -/

private theorem hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_triangle_iff
    {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h₀ : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x)) :
    HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x) := by
  -- Use the exact pullback square and composition identity from `LocallyCartesianCriterion`.
  have hLong : HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := σ) (r := stdSimplex.δ (1 : Fin 3) ≫ σ)
        (stdSimplex.δ (1 : Fin 3)) rfl x) := by
    have h := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 3)) LeanFormalizations.Quasicategories.leftAnodyneExtensions_longEdgeTwoSimplex σ x
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
  have hHorn : HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := σ) (r := (horn 2 (1 : Fin 3)).ι ≫ σ)
        (horn 2 (1 : Fin 3)).ι rfl x) := by
    have h := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (horn 2 (1 : Fin 3)).ι (fun _ _ _ hf ↦
        hf _ (LeanFormalizations.Quasicategories.leftHornInclusions.intro 1 (by decide))) σ x
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
  have ha : SSet.horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι ≫ σ = stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, horn.ι_ι]
  have hb : SSet.horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι ≫ σ = stdSimplex.δ 0 ≫ σ := by
    rw [← Category.assoc, horn.ι_ι]
  have hδ10 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
  have hδ00 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  have hj : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, hδ10, Category.assoc]
  have sq := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout SSet.horn₂₁.isPushout
    ha hb rfl hj x
  have hRightTKF : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := stdSimplex.δ 0 ≫ σ)
        (r := stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ) (stdSimplex.δ (1 : Fin 2)) hj x) := by
    have h1 := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2)) LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
      (stdSimplex.δ 0 ≫ σ) x
    let γ₀ := (simplicialOvercategoryFiberCongr hj (rfl : x = x)).hom
    have hcomp : simplicialOvercategoryFiberRestrict (p := stdSimplex.δ 0 ≫ σ)
        (r := stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ) (stdSimplex.δ (1 : Fin 2)) hj x =
        simplicialOvercategoryFiberRestrict (p := stdSimplex.δ 0 ≫ σ)
          (r := stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ) (stdSimplex.δ (1 : Fin 2)) rfl x ≫ γ₀ := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict_self,
        simplicialOvercategoryFiberHomEquiv_restrict_self]
    rw [hcomp]
    exact trivialKanFibrations.comp_mem _ _ h1 (trivialKanFibrations.of_isIso _)
  have hLeftTKF : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := (horn 2 (1 : Fin 3)).ι ≫ σ)
        (r := stdSimplex.δ 2 ≫ σ) SSet.horn₂₁.ι₀₁ ha x) :=
    trivialKanFibrations.of_isPullback sq.flip hRightTKF
  have hRightHE : HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := stdSimplex.δ 0 ≫ σ)
        (r := stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ) (stdSimplex.δ (1 : Fin 2)) hj x) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hRightTKF
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hRightTKF
  have hLeftHE : HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := (horn 2 (1 : Fin 3)).ι ≫ σ)
        (r := stdSimplex.δ 2 ≫ σ) SSet.horn₂₁.ι₀₁ ha x) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hLeftTKF
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hLeftTKF
  -- Now work in `KanHomotopyCategory` using `sq.w` and the exact `key` equation.
  let Kσ : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber σ x, kanComplex_simplicialOvercategoryFiber σ x⟩
  let KΛ : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber ((horn 2 (1 : Fin 3)).ι ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Kd2 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ 2 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Kd0 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Kd1 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ 1 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Ky : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Kz₀ : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  let Kz₁ : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 1 ≫ σ) x,
      kanComplex_simplicialOvercategoryFiber _ x⟩
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  have hSqIso : IsIso (classOf (X := KΛ) (Y := Kd0)
      (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x)) ↔
      IsIso (classOf (X := Kd2) (Y := Ky)
        (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x)) := by
    have hw : classOf (X := KΛ) (Y := Kd2)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₀₁ ha x) ≫
        classOf (X := Kd2) (Y := Ky)
          (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x) =
        classOf (X := KΛ) (Y := Kd0)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x) ≫
        classOf (X := Kd0) (Y := Ky)
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) hj x) := by
      rw [← classOf_comp, ← classOf_comp]
      exact congrArg (classOf (X := KΛ) (Y := Ky)) sq.w
    have : IsIso (classOf (X := KΛ) (Y := Kd2)
        (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₀₁ ha x)) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hLeftHE
    have : IsIso (classOf (X := Kd0) (Y := Ky)
        (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) hj x)) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRightHE
    constructor
    · intro hTop
      have hComp : IsIso (classOf (X := KΛ) (Y := Kd0)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x) ≫
          classOf (X := Kd0) (Y := Ky)
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) hj x)) :=
        inferInstance
      rw [← hw] at hComp
      exact IsIso.of_isIso_comp_left
        (classOf (X := KΛ) (Y := Kd2) (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₀₁ ha x))
        (classOf (X := Kd2) (Y := Ky) (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x))
    · intro hBot
      have hComp : IsIso (classOf (X := KΛ) (Y := Kd2)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₀₁ ha x) ≫
          classOf (X := Kd2) (Y := Ky)
            (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x)) :=
        inferInstance
      rw [hw] at hComp
      exact IsIso.of_isIso_comp_right
        (classOf (X := KΛ) (Y := Kd0) (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x))
        (classOf (X := Kd0) (Y := Ky) (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) hj x))
  have hr : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 1 ≫ σ =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ := by
    rw [← Category.assoc, ← hδ00, Category.assoc]
  let γ := (simplicialOvercategoryFiberCongr hr (rfl : x = x)).hom
  have key : (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x ≫
      simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x) ≫
        cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x ≫
        cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x ≫ γ := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [← Category.assoc _ _ γ, simplicialOvercategoryFiberHomEquiv_congr_hom]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
    have e : (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₁₂) ≫ (horn 2 (1 : Fin 3)).ι =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      rw [Category.assoc, horn.ι_ι, hδ00]
    rw [e]
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Kd2) (Y := Ky),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Kd1) (Y := Kz₁), ← hSqIso]
  have hkey : (classOf (X := Kσ) (Y := KΛ)
          (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x) ≫
        classOf (X := KΛ) (Y := Kd0)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x)) ≫
        classOf (X := Kd0) (Y := Kz₀)
          (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x) =
        classOf (X := Kσ) (Y := Kd1)
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x) ≫
        classOf (X := Kd1) (Y := Kz₁)
          (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x) ≫
        classOf (X := Kz₁) (Y := Kz₀) γ := by
    rw [← classOf_comp, ← classOf_comp, ← classOf_comp, ← classOf_comp]
    exact congrArg (classOf (X := Kσ) (Y := Kz₀)) key
  have : IsIso (classOf (X := Kσ) (Y := KΛ)
      (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hHorn
  have : IsIso (classOf (X := Kσ) (Y := Kd1)
      (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hLong
  have : IsIso (classOf (X := Kd0) (Y := Kz₀)
      (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h₀
  have : IsIso (classOf (X := Kz₁) (Y := Kz₀) γ) := by
    have hγ := trivialKanFibrations.of_isIso γ
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hγ
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hγ)
  constructor
  · intro hι₁₂
    have hLHS : IsIso ((classOf (X := Kσ) (Y := KΛ)
          (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x) ≫
        classOf (X := KΛ) (Y := Kd0)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x)) ≫
        classOf (X := Kd0) (Y := Kz₀)
          (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x)) := inferInstance
    rw [hkey] at hLHS
    have hMid : IsIso (classOf (X := Kd1) (Y := Kz₁)
        (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x) ≫
        classOf (X := Kz₁) (Y := Kz₀) γ) :=
      IsIso.of_isIso_comp_left (classOf (X := Kσ) (Y := Kd1)
        (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x)) _
    exact IsIso.of_isIso_comp_right (classOf (X := Kd1) (Y := Kz₁)
      (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x)) (classOf (X := Kz₁) (Y := Kz₀) γ)
  · intro h₁
    have hRHS : IsIso (classOf (X := Kσ) (Y := Kd1)
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x) ≫
        classOf (X := Kd1) (Y := Kz₁)
          (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x) ≫
        classOf (X := Kz₁) (Y := Kz₀) γ) := inferInstance
    rw [← hkey] at hRHS
    have hMid : IsIso (classOf (X := Kσ) (Y := KΛ)
          (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x) ≫
        classOf (X := KΛ) (Y := Kd0)
          (simplicialOvercategoryFiberRestrict SSet.horn₂₁.ι₁₂ hb x)) :=
      IsIso.of_isIso_comp_right _ (classOf (X := Kd0) (Y := Kz₀)
        (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x))
    exact IsIso.of_isIso_comp_left (classOf (X := Kσ) (Y := KΛ)
      (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x)) _

/-- Lifting a 2-simplex along a left fibration from its `d₂` edge. -/
private theorem exists_twoSimplex_lift_of_d2 {U C : SSet.{u}}
    (p : U ⟶ C) (hp : IsLeftFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (e₂ : (Δ[1] : SSet.{u}) ⟶ U) (he₂ : e₂ ≫ p = stdSimplex.δ (2 : Fin 3) ≫ σ) :
    ∃ σU : (Δ[2] : SSet.{u}) ⟶ U,
      stdSimplex.δ (2 : Fin 3) ≫ σU = e₂ ∧ σU ≫ p = σ := by
  have hδ10 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
  have hSq0 : CommSq (stdSimplex.δ (0 : Fin 2) ≫ e₂)
      (stdSimplex.δ (1 : Fin 2)) p (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    refine ⟨?_⟩
    rw [Category.assoc, he₂, ← Category.assoc, ← hδ10, Category.assoc]
  have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) p :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint p
      ((isLeftFibration_iff_leftFibrations p).1 hp)
  obtain ⟨⟨e₀, he₀_src, he₀_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq0
  let hΛ : (Λ[2, 1] : SSet.{u}) ⟶ U := SSet.horn₂₁.isPushout.desc e₂ e₀ he₀_src.symm
  have hSq1 : CommSq hΛ (horn 2 (1 : Fin 3)).ι p σ := by
    refine ⟨?_⟩
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, he₂, ← Category.assoc, horn.ι_ι]
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, he₀_bot, ← Category.assoc, horn.ι_ι]
  have : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p := hp 1 1 (by decide)
  obtain ⟨⟨σU, hσU_top, hσU_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq1
  refine ⟨σU, ?_, hσU_bot⟩
  have h1 := congrArg (SSet.horn₂₁.ι₀₁ ≫ ·) hσU_top
  rw [← Category.assoc, horn.ι_ι, SSet.horn₂₁.isPushout.inl_desc] at h1
  exact h1

/-- Lifting a 2-simplex along a left fibration from its `d₁` edge. -/
private theorem exists_twoSimplex_lift_of_d1 {U C : SSet.{u}}
    (p : U ⟶ C) (hp : IsLeftFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (e₁ : (Δ[1] : SSet.{u}) ⟶ U) (he₁ : e₁ ≫ p = stdSimplex.δ (1 : Fin 3) ≫ σ) :
    ∃ σU : (Δ[2] : SSet.{u}) ⟶ U,
      stdSimplex.δ (1 : Fin 3) ≫ σU = e₁ ∧ σU ≫ p = σ := by
  have hδ12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  have hSq0 : CommSq (stdSimplex.δ (1 : Fin 2) ≫ e₁)
      (stdSimplex.δ (1 : Fin 2)) p (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
    refine ⟨?_⟩
    rw [Category.assoc, he₁, ← Category.assoc, ← hδ12, Category.assoc]
  have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) p :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint p
      ((isLeftFibration_iff_leftFibrations p).1 hp)
  obtain ⟨⟨e₂, he₂_src, he₂_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq0
  let hΛ : (Λ[2, 0] : SSet.{u}) ⟶ U := SSet.horn₂₀.isPushout.desc e₂ e₁ he₂_src
  have hSq1 : CommSq hΛ (horn 2 (0 : Fin 3)).ι p σ := by
    refine ⟨?_⟩
    apply SSet.horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inl_desc, he₂_bot, ← Category.assoc, horn.ι_ι]
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inr_desc, he₁, ← Category.assoc, horn.ι_ι]
  have : HasLiftingProperty (horn 2 (0 : Fin 3)).ι p := hp 1 0 (by decide)
  obtain ⟨⟨σU, hσU_top, hσU_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq1
  refine ⟨σU, ?_, hσU_bot⟩
  have h1 := congrArg (SSet.horn₂₀.ι₀₂ ≫ ·) hσU_top
  rw [← Category.assoc, horn.ι_ι, SSet.horn₂₀.isPushout.inr_desc] at h1
  exact h1

/-- **HTT Proposition 5.2.8.6 (3), pairwise form.** Given a 2-simplex `σ : Δ[2] ⟶ C` with
`f ⊥ d₀ σ`, we have `f ⊥ d₂ σ ↔ f ⊥ d₁ σ`. -/
theorem isOrthogonal_triangle_right_iff {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hg : IsOrthogonal f (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsOrthogonal f (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsOrthogonal f (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  let bU : (Δ[0] : SSet.{u}) ⟶ U := SSet.const (edgeToUndercategoryVertex f)
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have hLF : IsLeftFibration πU := isLeftFibration_simplicialUndercategoryProjection _
  rw [isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop,
    isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop]
  rw [isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop] at hg
  dsimp only at hg ⊢
  constructor
  · intro hf e₁ he₁
    obtain ⟨σU, hσU1, hσU_proj⟩ := exists_twoSimplex_lift_of_d1 πU hLF σ e₁ he₁
    have h0 : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σU) bU) :=
      hg (stdSimplex.δ 0 ≫ σU) (by rw [Category.assoc, hσU_proj])
    have h2 : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σU) bU) :=
      hf (stdSimplex.δ 2 ≫ σU) (by rw [Category.assoc, hσU_proj])
    have h1 := (hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_triangle_iff σU bU h0).1 h2
    rwa [hσU1] at h1
  · intro hh e₂ he₂
    obtain ⟨σU, hσU2, hσU_proj⟩ := exists_twoSimplex_lift_of_d2 πU hLF σ e₂ he₂
    have h0 : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σU) bU) :=
      hg (stdSimplex.δ 0 ≫ σU) (by rw [Category.assoc, hσU_proj])
    have h1 : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σU) bU) :=
      hh (stdSimplex.δ 1 ≫ σU) (by rw [Category.assoc, hσU_proj])
    have h2 := (hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_triangle_iff σU bU h0).2 h1
    rwa [hσU2] at h2

/-- **HTT Proposition 5.2.8.6 (4), pairwise form.** Given a 2-simplex `σ : Δ[2] ⟶ C` with
`d₂ σ ⊥ g`, we have `d₀ σ ⊥ g ↔ d₁ σ ⊥ g`. -/
theorem isOrthogonal_triangle_left_iff {C : SSet.{u}} [C.Quasicategory]
    {g : (Δ[1] : SSet.{u}) ⟶ C} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : IsOrthogonal (stdSimplex.δ (2 : Fin 3) ≫ σ) g) :
    IsOrthogonal (stdSimplex.δ (0 : Fin 3) ≫ σ) g ↔
      IsOrthogonal (stdSimplex.δ (1 : Fin 3) ≫ σ) g := by
  have : C.op.Quasicategory := quasicategory_op
  let σOp : (Δ[2] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ
  have hδ : ∀ (i j : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j →
      stdSimplex.δ i ≫ σOp = edgeOp (stdSimplex.δ j ≫ σ) := by
    intro i j hij
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [hij] at h
    change stdSimplex.map (SimplexCategory.δ i) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ j) ≫ σ)
    rw [← Category.assoc, h, Category.assoc, SSet.opFunctor.map_comp]
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (2 : Fin 3) ≫ σ) :=
    hδ 0 2 (by ext k; fin_cases k <;> rfl)
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
    hδ 1 1 (by ext k; fin_cases k <;> rfl)
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (0 : Fin 3) ≫ σ) :=
    hδ 2 0 (by ext k; fin_cases k <;> rfl)
  rw [← isOrthogonal_op_iff (C := C) (g := g), ← isOrthogonal_op_iff (C := C) (g := g),
    ← hd2, ← hd1]
  exact isOrthogonal_triangle_right_iff σOp (by rw [hd0]; exact isOrthogonal_op_iff.2 hf)

/-- **HTT Proposition 5.2.8.6 (3).** Given a 2-simplex `σ : Δ[2] ⟶ C` with `d₀ σ ∈ S^⊥`,
we have `d₂ σ ∈ S^⊥ ↔ d₁ σ ∈ S^⊥`. -/
theorem mem_rightOrthogonal_triangle_iff {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ rightOrthogonal S) :
    stdSimplex.δ (2 : Fin 3) ≫ σ ∈ rightOrthogonal S ↔
      stdSimplex.δ (1 : Fin 3) ≫ σ ∈ rightOrthogonal S :=
  ⟨fun hf f hS ↦ (isOrthogonal_triangle_right_iff σ (hg f hS)).1 (hf f hS),
   fun hh f hS ↦ (isOrthogonal_triangle_right_iff σ (hg f hS)).2 (hh f hS)⟩

/-- **HTT Proposition 5.2.8.6 (3), composition.** `S^⊥` is closed under composition. -/
theorem mem_rightOrthogonal_comp {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ rightOrthogonal S)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ rightOrthogonal S) :
    stdSimplex.δ (1 : Fin 3) ≫ σ ∈ rightOrthogonal S :=
  (mem_rightOrthogonal_triangle_iff σ hg).1 hf

/-- **HTT Proposition 5.2.8.6 (4).** Given a 2-simplex `σ : Δ[2] ⟶ C` with `d₂ σ ∈ ^⊥ S`,
we have `d₀ σ ∈ ^⊥ S ↔ d₁ σ ∈ ^⊥ S`. -/
theorem mem_leftOrthogonal_triangle_iff {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ leftOrthogonal S) :
    stdSimplex.δ (0 : Fin 3) ≫ σ ∈ leftOrthogonal S ↔
      stdSimplex.δ (1 : Fin 3) ≫ σ ∈ leftOrthogonal S :=
  ⟨fun hg g hS ↦ (isOrthogonal_triangle_left_iff σ (hf g hS)).1 (hg g hS),
   fun hh g hS ↦ (isOrthogonal_triangle_left_iff σ (hf g hS)).2 (hh g hS)⟩

/-- **HTT Proposition 5.2.8.6 (4), composition.** `^⊥ S` is closed under composition. -/
theorem mem_leftOrthogonal_comp {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ leftOrthogonal S)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ leftOrthogonal S) :
    stdSimplex.δ (1 : Fin 3) ≫ σ ∈ leftOrthogonal S :=
  (mem_leftOrthogonal_triangle_iff σ hf).1 hg

/-! #### Retracts in `h(Fun(Δ¹, C))` and Proposition 5.2.8.6 (2) -/

/-- View an edge `f : Δ[1] ⟶ C` as a vertex of the arrow simplicial set `(ihom Δ[1]).obj C`. -/
@[expose]
def arrowVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f))

/-- Recover an edge `Δ[1] ⟶ C` from a vertex of `(ihom Δ[1]).obj C`. -/
@[expose]
def edgeOfArrowVertex {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v)

@[simp]
theorem edgeOfArrowVertex_arrowVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeOfArrowVertex (arrowVertex f) = f := by
  unfold edgeOfArrowVertex arrowVertex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_fst,
    Category.id_comp]

@[simp]
theorem arrowVertex_edgeOfArrowVertex {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowVertex (edgeOfArrowVertex v) = v := by
  unfold arrowVertex edgeOfArrowVertex
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
  have hid : fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
      𝟙 (Δ[1] ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hid, Category.id_comp]

private theorem arrowVertex_map {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) (arrowVertex f) = arrowVertex (f ≫ p) := by
  unfold arrowVertex
  rw [← SSet.yonedaEquiv_comp]
  congr 1

/-- An edge `f'` is a retract of `f` if `f'` is a retract of `f` in the homotopy category
`h(Fun(Δ¹, C))` (HTT Proposition 5.2.8.6(2)). -/
@[expose]
def IsEdgeRetract {C : SSet.{u}} (f' f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  Nonempty (Retract
    (SSet.HomotopyCategory.mk (arrowVertex f'))
    (SSet.HomotopyCategory.mk (arrowVertex f)))

private def isInitial_tensor_initial (X : SSet.{u}) : IsInitial (X ⊗ ⊥_ SSet.{u}) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ MonoidalClosed.uncurry (initial.to ((ihom X).obj Y)))
    (fun Y f ↦ by apply MonoidalClosed.curry_injective; exact initial.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: if `k : A ⟶ B` is left anodyne, then `𝟙 K ⊗ₘ k : K ⊗ A ⟶ K ⊗ B` is left anodyne. -/
private theorem isLeftAnodyne_whiskerLeft (K : SSet.{u}) {A B : SSet.{u}}
    (k : A ⟶ B) (hk : IsLeftAnodyne k) :
    IsLeftAnodyne (𝟙 K ⊗ₘ k) := by
  have hPP := isLeftAnodyne_pushoutProduct hk (initial.to K)
  have hInitA := isInitial_tensor_initial A
  have hInitB := isInitial_tensor_initial B
  have hIsoInr : IsIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K)) := by
    have : IsIso (k ▷ (⊥_ SSet.{u})) := ⟨⟨hInitB.to _, hInitA.hom_ext _ _, hInitB.hom_ext _ _⟩⟩
    exact (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
  let e : Arrow.mk (Arrow.mk k □ Arrow.mk (initial.to K)).hom ≅ Arrow.mk (𝟙 K ⊗ₘ k) := by
    refine Arrow.isoMk ((asIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).symm ≪≫ β_ A K)
      (β_ B K) ?_
    apply (cancel_epi (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).1
    change (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (asIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).inv ≫ (β_ A K).hom) ≫
        (𝟙 K ⊗ₘ k) =
      (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (Arrow.mk k □ Arrow.mk (initial.to K)).hom) ≫ (β_ B K).hom
    have h1 : pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (Arrow.mk k □ Arrow.mk (initial.to K)).hom = k ▷ K :=
      pushout.inr_desc _ _ _
    rw [h1, asIso_inv, IsIso.hom_inv_id_assoc]
    exact (BraidedCategory.braiding_naturality_left k K).symm
  intro X S p hp
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).1 (hPP p hp)

/-- Any left fibration induces a left fibration on functor simplicial sets `(ihom K).map p`. -/
private theorem isLeftFibration_ihom_map (K : SSet.{u}) {X S : SSet.{u}}
    (p : X ⟶ S) (hp : IsLeftFibration p) :
    IsLeftFibration ((ihom K).map p) := by
  intro n i hi
  apply ((ihom.adjunction K).hasLiftingProperty_iff (horn (n + 1) i).ι p).1
  have hLA : IsLeftAnodyne (horn (n + 1) i).ι := fun _ _ q hq ↦ hq n i hi
  exact isLeftAnodyne_whiskerLeft K (horn (n + 1) i).ι hLA p hp

/-- Opposite isomorphism `(A ⊗ B)ᵒᵖ ≅ Aᵒᵖ ⊗ Bᵒᵖ`. -/
private def opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := CartesianMonoidalCategory.lift (SSet.opFunctor.map (fst A B))
    (SSet.opFunctor.map (snd A B))
  inv := (opOpIso (A.op ⊗ B.op)).inv ≫
    SSet.opFunctor.map (CartesianMonoidalCategory.lift
      (SSet.opFunctor.map (fst A.op B.op) ≫ (opOpIso A).hom)
      (SSet.opFunctor.map (snd A.op B.op) ≫ (opOpIso B).hom))
  hom_inv_id := by
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opFunctor.map_injective
    apply (cancel_mono (opOpIso (A ⊗ B)).hom).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, Category.id_comp, Category.assoc,
        SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map _)), opOpIso_naturality,
        ← Category.assoc (SSet.opFunctor.map (opOpIso _).inv), ← opFunctor_map_opOpIso_hom,
        ← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp,
        lift_fst, ← Category.assoc, ← SSet.opFunctor.map_comp, lift_fst,
        opOpIso_naturality]
    · rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, Category.id_comp, Category.assoc,
        SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map _)), opOpIso_naturality,
        ← Category.assoc (SSet.opFunctor.map (opOpIso _).inv), ← opFunctor_map_opOpIso_hom,
        ← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp,
        lift_snd, ← Category.assoc, ← SSet.opFunctor.map_comp, lift_snd,
        opOpIso_naturality]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.id_comp, Category.assoc, lift_fst, Category.assoc, ← SSet.opFunctor.map_comp,
        lift_fst, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_naturality,
        Iso.inv_hom_id_assoc]
    · rw [Category.id_comp, Category.assoc, lift_snd, Category.assoc, ← SSet.opFunctor.map_comp,
        lift_snd, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_naturality,
        Iso.inv_hom_id_assoc]

private theorem opProdIso_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (opProdIso A B).hom ≫ (SSet.opFunctor.map f ⊗ₘ SSet.opFunctor.map g) =
      SSet.opFunctor.map (f ⊗ₘ g) ≫ (opProdIso A' B').hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [opProdIso, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
      ← SSet.opFunctor.map_comp]
  · simp only [opProdIso, Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd,
      ← SSet.opFunctor.map_comp]

private theorem opProdIso_inv_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (SSet.opFunctor.map f ⊗ₘ SSet.opFunctor.map g) ≫ (opProdIso A' B').inv =
      (opProdIso A B).inv ≫ SSet.opFunctor.map (f ⊗ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (opProdIso_naturality f g).symm

private theorem opProdIso_op (A B : SSet.{u}) :
    SSet.opFunctor.map (opProdIso A B).inv ≫ (opOpIso (A ⊗ B)).hom =
      (opProdIso A.op B.op).hom ≫ ((opOpIso A).hom ⊗ₘ (opOpIso B).hom) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [opProdIso]
    rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map _)), opOpIso_naturality,
      ← Category.assoc (SSet.opFunctor.map (opOpIso _).inv), ← opFunctor_map_opOpIso_hom,
      ← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp,
      lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc]
  · dsimp only [opProdIso]
    rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map _)), opOpIso_naturality,
      ← Category.assoc (SSet.opFunctor.map (opOpIso _).inv), ← opFunctor_map_opOpIso_hom,
      ← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp,
      lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc]

private def arrowOpToFun (C T : SSet.{u})
    (α : T ⟶ ((ihom (Δ[1] : SSet.{u})).obj C).op) :
    T ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op :=
  let αOp : T.op ⟶ (ihom (Δ[1] : SSet.{u})).obj C := SSet.opFunctor.map α ≫ (opOpIso _).hom
  MonoidalClosed.curry
    (((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso T).inv) ≫ (opProdIso Δ[1] T.op).inv ≫
      SSet.opFunctor.map (MonoidalClosed.uncurry αOp))

private theorem arrowOpToFun_naturality (C : SSet.{u}) {T S : SSet.{u}} (k : T ⟶ S)
    (α : S ⟶ ((ihom (Δ[1] : SSet.{u})).obj C).op) :
    arrowOpToFun C T (k ≫ α) = k ≫ arrowOpToFun C S α := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [arrowOpToFun]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left k,
    MonoidalClosed.uncurry_curry, SSet.opFunctor.map_comp, Category.assoc,
    MonoidalClosed.uncurry_natural_left (SSet.opFunctor.map k), SSet.opFunctor.map_comp,
    ← Category.assoc, ← Category.assoc]
  have hW : (Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map k = 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ SSet.opFunctor.map k :=
    rfl
  have hW' : (Δ[1] : SSet.{u}) ◁ k = 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ k := rfl
  rw [hW, hW', Category.assoc _ (opProdIso _ _).inv, ← opProdIso_inv_naturality,
    ← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, SSet.opFunctor.map_id,
    Category.comp_id, opOpIso_inv_naturality, Category.assoc]

/-- Opposite isomorphism `((ihom Δ[1]).obj C)ᵒᵖ ≅ (ihom Δ[1]).obj Cᵒᵖ`. -/
private def arrowOpIso (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C).op ≅ (ihom (Δ[1] : SSet.{u})).obj C.op :=
  let toFun := arrowOpToFun C
  let invFun (T : SSet.{u}) (β : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op) :
      T ⟶ ((ihom (Δ[1] : SSet.{u})).obj C).op :=
    let g : (Δ[1] : SSet.{u}) ⊗ T.op ⟶ C :=
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 T.op) ≫ (opProdIso Δ[1] T).inv ≫
        SSet.opFunctor.map (MonoidalClosed.uncurry β) ≫ (opOpIso C).hom
    (opOpIso T).inv ≫ SSet.opFunctor.map (MonoidalClosed.curry g)
  have hOpCancel : ∀ (T : SSet.{u}) (g : T.op ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      SSet.opFunctor.map ((opOpIso T).inv ≫ SSet.opFunctor.map g) ≫ (opOpIso _).hom = g := by
    intro T g
    rw [SSet.opFunctor.map_comp, Category.assoc, opOpIso_naturality,
      ← Category.assoc, ← opFunctor_map_opOpIso_hom, ← SSet.opFunctor.map_comp,
      Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  have hOp1Inv : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ (opOpIso Δ[1]).hom = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hLeft : ∀ (T : SSet.{u}) (α : T ⟶ ((ihom (Δ[1] : SSet.{u})).obj C).op),
      invFun T (toFun T α) = α := by
    intro T α
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opFunctor.map_injective
    apply (cancel_mono (opOpIso _).hom).1
    apply MonoidalClosed.uncurry_injective
    dsimp only [invFun, toFun, arrowOpToFun]
    rw [hOpCancel, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
      opOpIso_naturality, ← Category.assoc _ (opOpIso (Δ[1] ⊗ T.op)).hom, opProdIso_op]
    have h1 : (((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 T.op) ≫ (opProdIso Δ[1] T).inv ≫
        SSet.opFunctor.map ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso T).inv) ≫
        (opProdIso Δ[1].op T.op.op).hom) ≫ ((opOpIso Δ[1]).hom ⊗ₘ (opOpIso T.op).hom) =
        𝟙 (Δ[1] ⊗ T.op) := by
      rw [← opProdIso_naturality, ← Category.assoc (opProdIso Δ[1] T).inv, Iso.inv_hom_id,
        Category.id_comp, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      have h1b : SSet.opFunctor.map (opOpIso T).inv ≫ (opOpIso T.op).hom = 𝟙 T.op := by
        rw [← opFunctor_map_opOpIso_hom, ← SSet.opFunctor.map_comp, Iso.inv_hom_id,
          SSet.opFunctor.map_id]
      rw [hOp1Inv, h1b, tensorHom_id, MonoidalCategory.id_whiskerRight]
    simp only [← Category.assoc] at h1 ⊢
    rw [h1, Category.id_comp]
  have hRight : ∀ (T : SSet.{u}) (β : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op),
      toFun T (invFun T β) = β := by
    intro T β
    apply MonoidalClosed.uncurry_injective
    dsimp only [toFun, arrowOpToFun, invFun]
    rw [hOpCancel, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      opFunctor_map_opOpIso_hom, opOpIso_naturality, ← Category.assoc _ (opOpIso (Δ[1] ⊗ T)).hom,
      opProdIso_op]
    have h1 : (((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso T).inv) ≫ (opProdIso Δ[1] T.op).inv ≫
        SSet.opFunctor.map ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 T.op) ≫
        (opProdIso Δ[1].op T.op).hom) ≫ ((opOpIso Δ[1]).hom ⊗ₘ (opOpIso T).hom) =
        𝟙 (Δ[1] ⊗ T) := by
      rw [← opProdIso_naturality, ← Category.assoc (opProdIso Δ[1] T.op).inv, Iso.inv_hom_id,
        Category.id_comp, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, SSet.opFunctor.map_id,
        Category.id_comp, hOp1Inv, Iso.inv_hom_id, tensorHom_id, MonoidalCategory.id_whiskerRight]
    simp only [← Category.assoc] at h1 ⊢
    rw [h1, Category.id_comp]
  { hom := arrowOpToFun C _ (𝟙 _)
    inv := invFun _ (𝟙 _)
    hom_inv_id := by
      have h1 : toFun _ (toFun _ (𝟙 _) ≫ invFun _ (𝟙 _)) = toFun _ (𝟙 _) := by
        dsimp only [toFun]
        rw [arrowOpToFun_naturality]
        exact congrArg (toFun _ (𝟙 _) ≫ ·) (hRight _ (𝟙 _)) |>.trans (Category.comp_id _)
      have h2 := congrArg (invFun _) h1
      rwa [hLeft, hLeft] at h2
    inv_hom_id := by
      rw [← arrowOpToFun_naturality, Category.comp_id]
      exact hRight _ (𝟙 _) }

private theorem arrowOpIso_hom_eval (C : SSet.{u}) {T : SSet.{u}}
    (α : T ⟶ ((ihom (Δ[1] : SSet.{u})).obj C).op) :
    α ≫ (arrowOpIso C).hom = arrowOpToFun C T α := by
  change α ≫ arrowOpToFun C _ (𝟙 _) = arrowOpToFun C T α
  rw [← arrowOpToFun_naturality, Category.comp_id]

private theorem arrowOpIso_hom_arrowVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (arrowVertex f)) =
      arrowVertex (edgeOp f) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, arrowOpIso_hom_eval]
  apply MonoidalClosed.uncurry_injective
  dsimp only [arrowOpToFun]
  rw [MonoidalClosed.uncurry_curry]
  have hsrc : SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (arrowVertex f))) ≫
      (opOpIso ((ihom (Δ[1] : SSet.{u})).obj C)).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.yonedaEquiv.symm (arrowVertex f) := by
    apply (cancel_epi (SSet.stdSimplex.opIso ⦋0⦌).inv).1
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, ← Category.assoc,
      opPointIso_inv_comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hsrc, MonoidalClosed.uncurry_natural_left]
  unfold arrowVertex
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← Category.assoc]
  have hW : (Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋0⦌).hom =
      𝟙 (Δ[1] : SSet.{u}) ⊗ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom := rfl
  rw [hW, tensorHom_fst_assoc, Category.id_comp, SSet.opFunctor.map_comp, ← Category.assoc]
  have hfst : ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso (Δ[0] : SSet.{u})).inv) ≫
      (opProdIso (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}).op).inv ≫
      SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}).op) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv := by
    have h1 : (opProdIso (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}).op).inv ≫
        SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}).op) =
        fst (Δ[1] : SSet.{u}).op (Δ[0] : SSet.{u}).op.op := by
      rw [Iso.inv_comp_eq]
      exact (lift_fst _ _).symm
    rw [h1, tensorHom_fst]
  rw [Category.assoc _ (opProdIso _ _).inv, hfst, Category.assoc]
  rfl

/-- A retract of edges in `h(Fun(Δ¹, C))` is witnessed by a 2-simplex in `(ihom Δ[1]).obj C`
whose `d₁` edge is the identity on `f'`. -/
private theorem isEdgeRetract_iff_exists_simplex {C : SSet.{u}} [C.Quasicategory]
    {f' f : (Δ[1] : SSet.{u}) ⟶ C} :
    IsEdgeRetract f' f ↔
      ∃ σ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
        edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σ) = arrowVertex f' ∧
        edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σ) = arrowVertex f ∧
        edgeTarget (stdSimplex.δ (0 : Fin 3) ≫ σ) = arrowVertex f' ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (arrowVertex f') := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  have : A.Quasicategory := quasicategory_ihom Δ[1] C
  have hσ_face : ∀ (σ : (Δ[2] : SSet.{u}) ⟶ A) (i : Fin 3),
      SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = A.δ i (SSet.yonedaEquiv σ) := fun σ i ↦
    yonedaEquiv_stdSimplex_map_comp_general (SimplexCategory.δ i) σ
  constructor
  · rintro ⟨r⟩
    let iE := (homotopyCategoryIsoEdgeHomotopyCategory A).hom.toFunctor.map r.i
    let rE := (homotopyCategoryIsoEdgeHomotopyCategory A).hom.toFunctor.map r.r
    obtain ⟨iEdge, hi⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective iE
    obtain ⟨rEdge, hr⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective rE
    have hcomp : SSet.Truncated.HomotopyCategory₂.homMk iEdge ≫
        SSet.Truncated.HomotopyCategory₂.homMk rEdge =
        SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id (arrowVertex f')).toTruncated := by
      rw [hi, hr]
      change (homotopyCategoryIsoEdgeHomotopyCategory A).hom.toFunctor.map r.i ≫
        (homotopyCategoryIsoEdgeHomotopyCategory A).hom.toFunctor.map r.r = _
      rw [← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
      exact (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
    let t := SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hcomp)
    let σ : (Δ[2] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm t.simplex
    refine ⟨σ, ?_, ?_, ?_, ?_⟩
    · have h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) = iEdge.edge := by
        rw [hσ_face, Equiv.apply_symm_apply]
        exact t.d₂
      rw [edgeSource_eq_d1, h2]
      exact iEdge.src_eq
    · have h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) = iEdge.edge := by
        rw [hσ_face, Equiv.apply_symm_apply]
        exact t.d₂
      rw [edgeTarget_eq_d0, h2]
      exact iEdge.tgt_eq
    · have h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) = rEdge.edge := by
        rw [hσ_face, Equiv.apply_symm_apply]
        exact t.d₀
      rw [edgeTarget_eq_d0, h0]
      exact rEdge.tgt_eq
    · apply SSet.yonedaEquiv.injective
      rw [hσ_face, Equiv.apply_symm_apply, yonedaEquiv_deg_const]
      exact t.d₁
  · rintro ⟨σ, h0, h1, h2, hlong⟩
    let iEdge : A.Edge (arrowVertex f') (arrowVertex f) :=
      { edge := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)
        src_eq := by change A.δ (1 : Fin 2) _ = _; rw [← edgeSource_eq_d1]; exact h0
        tgt_eq := by change A.δ (0 : Fin 2) _ = _; rw [← edgeTarget_eq_d0]; exact h1 }
    have hr_src : edgeSource (stdSimplex.δ (0 : Fin 3) ≫ σ) = arrowVertex f := by
      have hδ10 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        simpa only [CosimplicialObject.δ, Functor.map_comp] using
          congrArg stdSimplex.{u}.map (by decide :
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        ← delta_one_comp_eq_const_edgeSource, ← Category.assoc, hδ10, Category.assoc,
        delta_zero_comp_eq_const_edgeTarget, h1]
    let rEdge : A.Edge (arrowVertex f) (arrowVertex f') :=
      { edge := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)
        src_eq := by change A.δ (1 : Fin 2) _ = _; rw [← edgeSource_eq_d1]; exact hr_src
        tgt_eq := by change A.δ (0 : Fin 2) _ = _; rw [← edgeTarget_eq_d0]; exact h2 }
    let t : SSet.Edge.CompStruct iEdge rEdge (SSet.Edge.id (arrowVertex f')) :=
      { simplex := SSet.yonedaEquiv σ
        d₂ := (hσ_face σ 2).symm
        d₀ := (hσ_face σ 0).symm
        d₁ := by
          change A.δ (1 : Fin 3) (SSet.yonedaEquiv σ) = A.σ (0 : Fin 1) (arrowVertex f')
          rw [← hσ_face σ 1, hlong, yonedaEquiv_deg_const] }
    exact ⟨{ i := SSet.HomotopyCategory.homMk iEdge
             r := SSet.HomotopyCategory.homMk rEdge
             retract := (SSet.HomotopyCategory.homMk_comp_homMk t).trans
               (SSet.HomotopyCategory.homMk_id (arrowVertex f')) }⟩

/-- Retracts in `h(Fun(Δ¹, C))` are preserved under passing to `Cᵒᵖ`. -/
theorem isEdgeRetract_op_iff {C : SSet.{u}} [C.Quasicategory]
    {f' f : (Δ[1] : SSet.{u}) ⟶ C} :
    IsEdgeRetract (edgeOp f') (edgeOp f) ↔ IsEdgeRetract f' f := by
  suffices hImp : ∀ {X : SSet.{u}} [X.Quasicategory] {u' u : (Δ[1] : SSet.{u}) ⟶ X},
      IsEdgeRetract u' u → IsEdgeRetract (edgeOp u') (edgeOp u) by
    refine ⟨fun h ↦ ?_, hImp⟩
    have : C.op.Quasicategory := quasicategory_op
    have : C.op.op.Quasicategory := quasicategory_op
    have h2 := hImp h
    -- Transport `IsEdgeRetract` along `opOpIso C : C.op.op ≅ C`.
    obtain ⟨σ, h0, h1, h2', hlong⟩ := isEdgeRetract_iff_exists_simplex.1 h2
    apply isEdgeRetract_iff_exists_simplex.2
    refine ⟨σ ≫ (ihom (Δ[1] : SSet.{u})).map (opOpIso C).hom, ?_, ?_, ?_, ?_⟩
    · change ((ihom Δ[1]).map (opOpIso C).hom).app (op ⦋0⦌) (edgeSource (stdSimplex.δ 2 ≫ σ)) = _
      rw [h0, arrowVertex_map, edgeOp_edgeOp]
    · change ((ihom Δ[1]).map (opOpIso C).hom).app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 2 ≫ σ)) = _
      rw [h1, arrowVertex_map, edgeOp_edgeOp]
    · change ((ihom Δ[1]).map (opOpIso C).hom).app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 0 ≫ σ)) = _
      rw [h2', arrowVertex_map, edgeOp_edgeOp]
    · rw [← Category.assoc, hlong, Category.assoc, SSet.const_comp, arrowVertex_map, edgeOp_edgeOp]
  intro X _ u' u hr
  have : X.op.Quasicategory := quasicategory_op
  obtain ⟨σ, h0, h1, h2, hlong⟩ := isEdgeRetract_iff_exists_simplex.1 hr
  let σOp : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X.op :=
    (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫ (arrowOpIso X).hom
  have hδ : ∀ (i j : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j →
      stdSimplex.δ i ≫ σOp = edgeOp (stdSimplex.δ j ≫ σ) ≫ (arrowOpIso X).hom := by
    intro i j hij
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [hij] at h
    unfold σOp edgeOp
    change stdSimplex.map (SimplexCategory.δ i) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
        SSet.opFunctor.map σ ≫ (arrowOpIso X).hom =
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ j) ≫ σ)) ≫
        (arrowOpIso X).hom
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp_assoc, Category.assoc]
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ (arrowOpIso X).hom :=
    hδ 2 0 (by ext k; fin_cases k <;> rfl)
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ (arrowOpIso X).hom :=
    hδ 0 2 (by ext k; fin_cases k <;> rfl)
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ (arrowOpIso X).hom :=
    hδ 1 1 (by ext k; fin_cases k <;> rfl)
  have hsrc0 : edgeSource (stdSimplex.δ (0 : Fin 3) ≫ σ) = arrowVertex u := by
    have hδ10 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      simpa only [CosimplicialObject.δ, Functor.map_comp] using
        congrArg stdSimplex.{u}.map (by decide :
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← delta_one_comp_eq_const_edgeSource, ← Category.assoc, hδ10, Category.assoc,
      delta_zero_comp_eq_const_edgeTarget, h1]
  apply isEdgeRetract_iff_exists_simplex.2
  refine ⟨σOp, ?_, ?_, ?_, ?_⟩
  · rw [hd2]
    change (arrowOpIso X).hom.app (op ⦋0⦌) (edgeSource (edgeOp (stdSimplex.δ 0 ≫ σ))) = _
    rw [edgeOp_source, h2, arrowOpIso_hom_arrowVertex]
  · rw [hd2]
    change (arrowOpIso X).hom.app (op ⦋0⦌) (edgeTarget (edgeOp (stdSimplex.δ 0 ≫ σ))) = _
    rw [edgeOp_target, hsrc0, arrowOpIso_hom_arrowVertex]
  · rw [hd0]
    change (arrowOpIso X).hom.app (op ⦋0⦌) (edgeTarget (edgeOp (stdSimplex.δ 2 ≫ σ))) = _
    rw [edgeOp_target, h0, arrowOpIso_hom_arrowVertex]
  · rw [hd1, hlong]
    unfold edgeOp
    rw [SSet.opFunctor.map_comp, ← Category.assoc]
    have hs : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (0 : Fin 1)) =
        stdSimplex.σ (0 : Fin 1) ≫ (SSet.stdSimplex.opIso ⦋0⦌).inv := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.σ (0 : Fin 1))
      have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
          SimplexCategory.σ (0 : Fin 1) := by ext k; fin_cases k <;> rfl
      rw [hrev] at h
      exact h.symm
    change ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (0 : Fin 1))) ≫
        SSet.opFunctor.map (SSet.const (arrowVertex u')) ≫ (arrowOpIso X).hom = _
    rw [hs, Category.assoc, ← Category.assoc (SSet.stdSimplex.opIso ⦋0⦌).inv,
      opPointIso_inv_comp_const, SSet.const_comp, arrowOpIso_hom_arrowVertex]
    rfl

/-- Helper: if `k : A ⟶ B` is left anodyne, then `𝟙 K ⊗ₘ k : K ⊗ A ⟶ K ⊗ B` is left anodyne. -/
private theorem leftAnodyneExtensions_whiskerLeft (K : SSet.{u}) {A B : SSet.{u}}
    (k : A ⟶ B) (hk : IsLeftAnodyne k) :
    LeanFormalizations.Quasicategories.leftAnodyneExtensions (𝟙 K ⊗ₘ k) := fun _ _ p hp ↦
  isLeftAnodyne_whiskerLeft K k hk p ((isLeftFibration_iff_leftFibrations p).2 hp)

private theorem isLeftAnodyne_delta_one : IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2)) :=
  fun _ _ p hp ↦ LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint p
    ((isLeftFibration_iff_leftFibrations p).1 hp)

private theorem isLeftAnodyne_twoSimplex_vertex0 :
    IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) := by
  -- Factor `{0} ↪ Δ[2]` as `{0} ↪ Δ[1] ↪ Λ[2, 1] ↪ Δ[2]`, each left anodyne!
  have hfac : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι := by
    rw [horn.ι_ι]
  rw [hfac]
  have h1 : IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2)) := isLeftAnodyne_delta_one
  have h2 : IsLeftAnodyne (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 1]) := by
    intro X S p hp
    have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) p := isLeftAnodyne_delta_one p hp
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hSq0 : CommSq (stdSimplex.δ (0 : Fin 2) ≫ f) (stdSimplex.δ (1 : Fin 2)) p
        (SSet.horn₂₁.ι₁₂ ≫ g) := by
      refine ⟨?_⟩
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn₂₁.isPushout.w, Category.assoc]
    obtain ⟨⟨l₁, hl₁_top, hl₁_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq0
    refine ⟨⟨⟨SSet.horn₂₁.isPushout.desc f l₁ hl₁_top.symm, SSet.horn₂₁.isPushout.inl_desc _ _ _, ?_⟩⟩⟩
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, sq.w]
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, hl₁_bot]
  have h3 : IsLeftAnodyne (horn 2 (1 : Fin 3)).ι := fun X S p hp ↦ hp 1 1 (by decide)
  intro X S p hp
  have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) p := h1 p hp
  have : HasLiftingProperty (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 1]) p := h2 p hp
  have : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p := h3 p hp
  infer_instance

private abbrev fiberKan {U : SSet.{u}} [U.Quasicategory] (bU : (Δ[0] : SSet.{u}) ⟶ U)
    {K : SSet.{u}} (q : K ⟶ U) : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
  ⟨simplicialOvercategoryFiber q bU, kanComplex_simplicialOvercategoryFiber q bU⟩

private noncomputable def prodTerminalIncl (K : SSet.{u}) : K ⟶ K ⊗ (Δ[0] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)

private instance isIso_prodTerminalIncl (K : SSet.{u}) : IsIso (prodTerminalIncl K) :=
  ⟨⟨fst K Δ[0], by simp [prodTerminalIncl], by
    apply CartesianMonoidalCategory.hom_ext
    · simp [prodTerminalIncl]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

private abbrev cylEndpoint {U K : SSet.{u}} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ U)
    (j : Fin 2) : K ⟶ U :=
  prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ j) ≫ H

private theorem prodTerminalIncl_whisker_nat {L K : SSet.{u}} (k : L ⟶ K) (j : Fin 2) :
    k ≫ prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ j) =
      (prodTerminalIncl L ≫ (𝟙 L ⊗ₘ stdSimplex.δ j)) ≫ (k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [prodTerminalIncl]
  · simp only [prodTerminalIncl, Category.assoc, tensorHom_snd, lift_snd_assoc, Category.comp_id]
    rw [← Category.assoc]
    exact congrArg (· ≫ stdSimplex.δ j) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem cylEndpoint_face {U K : SSet.{u}} (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ U)
    (j : Fin 2) (i : Fin 3) :
    cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ i) ≫ T) j =
      prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ j ≫ stdSimplex.δ i)) ≫ T := by
  dsimp only [cylEndpoint]
  rw [← Category.assoc (𝟙 K ⊗ₘ stdSimplex.δ j), MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp]

private theorem isIso_classOf_fiberCongr {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K : SSet.{u}} {q₁ q₂ : K ⟶ U} (h : q₁ = q₂) :
    IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
      (X := fiberKan bU q₁) (Y := fiberKan bU q₂)
      (simplicialOvercategoryFiberCongr h (rfl : bU = bU)).hom) := by
  have ht := trivialKanFibrations.of_isIso (simplicialOvercategoryFiberCongr h (rfl : bU = bU)).hom
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    _).2 (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)

private theorem isIso_classOf_fiberRestrict_leftAnodyne {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K A : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ A)
    (hk : IsLeftAnodyne k) (M : K ⊗ A ⟶ U) :
    IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
      (X := fiberKan bU M) (Y := fiberKan bU (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M))
      (simplicialOvercategoryFiberRestrict (p := M) (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k)) (Category.assoc _ _ _) bU)) := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  have hcomp : simplicialOvercategoryFiberRestrict (p := M)
      (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M)
      (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k)) (Category.assoc _ _ _) bU =
      simplicialOvercategoryFiberRestrict (p := M) (r := (𝟙 K ⊗ₘ k) ≫ M)
        (𝟙 K ⊗ₘ k) rfl bU ≫
      simplicialOvercategoryFiberRestrict (p := (𝟙 K ⊗ₘ k) ≫ M)
        (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M) (prodTerminalIncl K) rfl bU := by
    apply simplicialOvercategoryFiber_hom_ext
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [hcomp, classOf_comp (Y := fiberKan bU ((𝟙 K ⊗ₘ k) ≫ M))]
  have h1 : HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := M) (r := (𝟙 K ⊗ₘ k) ≫ M)
        (𝟙 K ⊗ₘ k) rfl bU) := by
    have ht := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (𝟙 K ⊗ₘ k) (leftAnodyneExtensions_whiskerLeft K k hk) M bU
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht
  have h2 : IsIso (simplicialOvercategoryFiberRestrict (p := (𝟙 K ⊗ₘ k) ≫ M)
      (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M) (prodTerminalIncl K) rfl bU) :=
    ⟨⟨simplicialOvercategoryFiberRestrict (inv (prodTerminalIncl K))
        (by rw [IsIso.inv_comp_eq]) bU, by
      apply simplicialOvercategoryFiber_hom_ext
      simp only [simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
        ← Functor.map_comp, prod_comp, Category.id_comp, IsIso.inv_hom_id]
      rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp], by
      apply simplicialOvercategoryFiber_hom_ext
      simp only [simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
        ← Functor.map_comp, prod_comp, Category.id_comp, IsIso.hom_inv_id]
      rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩⟩
  have : IsIso (classOf (X := fiberKan bU M) (Y := fiberKan bU ((𝟙 K ⊗ₘ k) ≫ M))
      (simplicialOvercategoryFiberRestrict (𝟙 K ⊗ₘ k) rfl bU)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h1
  have : IsIso (classOf (X := fiberKan bU ((𝟙 K ⊗ₘ k) ≫ M))
      (Y := fiberKan bU (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M))
      (simplicialOvercategoryFiberRestrict (prodTerminalIncl K) rfl bU)) := by
    have ht := trivialKanFibrations.of_isIso
      (simplicialOvercategoryFiberRestrict (p := (𝟙 K ⊗ₘ k) ≫ M)
        (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ k) ≫ M) (prodTerminalIncl K) rfl bU)
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)
  infer_instance

private noncomputable def fiberCylinderMap {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K : SSet.{u}} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ U) :
    fiberKan bU (cylEndpoint H 1) ⟶ fiberKan bU (cylEndpoint H 0) :=
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H
  inv (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
    (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)) ≫
  LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
    (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)

private theorem cylEndpoint_nat {U L K : SSet.{u}} (k : L ⟶ K)
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ U) (j : Fin 2) :
    k ≫ cylEndpoint H j = cylEndpoint ((k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ H) j := by
  dsimp only [cylEndpoint]
  rw [← Category.assoc, ← Category.assoc, Category.assoc k, prodTerminalIncl_whisker_nat k j,
    Category.assoc, Category.assoc]

private theorem fiberCylinderMap_nat {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {L K : SSet.{u}} (k : L ⟶ K)
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ U) :
    let H' := (k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ H
    fiberCylinderMap bU H ≫
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := fiberKan bU (cylEndpoint H 0)) (Y := fiberKan bU (cylEndpoint H' 0))
        (simplicialOvercategoryFiberRestrict k (cylEndpoint_nat k H 0) bU) =
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := fiberKan bU (cylEndpoint H 1)) (Y := fiberKan bU (cylEndpoint H' 1))
        (simplicialOvercategoryFiberRestrict k (cylEndpoint_nat k H 1) bU) ≫
      fiberCylinderMap bU H' := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  intro H'
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H'
  let rH1 := classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let rH0 := classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let rH'1 := classOf (X := fiberKan bU H') (Y := fiberKan bU (cylEndpoint H' 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl L ≫ (𝟙 L ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let rH'0 := classOf (X := fiberKan bU H') (Y := fiberKan bU (cylEndpoint H' 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl L ≫ (𝟙 L ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)
  change (inv rH1 ≫ rH0) ≫ _ = _ ≫ (inv rH'1 ≫ rH'0)
  rw [Category.assoc, IsIso.inv_comp_eq, ← Category.assoc rH1]
  have hsq : ∀ (j : Fin 2),
      classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H j))
          (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ j))
            (Category.assoc _ _ _) bU) ≫
        classOf (X := fiberKan bU (cylEndpoint H j)) (Y := fiberKan bU (cylEndpoint H' j))
          (simplicialOvercategoryFiberRestrict k (cylEndpoint_nat k H j) bU) =
        classOf (X := fiberKan bU H) (Y := fiberKan bU H')
          (simplicialOvercategoryFiberRestrict (k ⊗ₘ 𝟙 Δ[1]) rfl bU) ≫
        classOf (X := fiberKan bU H') (Y := fiberKan bU (cylEndpoint H' j))
          (simplicialOvercategoryFiberRestrict (prodTerminalIncl L ≫ (𝟙 L ⊗ₘ stdSimplex.δ j))
            (Category.assoc _ _ _) bU) := fun j ↦ by
    rw [← classOf_comp, ← classOf_comp]
    congr 1
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [fiberKan]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
    rw [Category.assoc k, prodTerminalIncl_whisker_nat k j]
  rw [hsq 1, Category.assoc, IsIso.hom_inv_id_assoc, ← hsq 0]

private theorem cylEndpoint_face_01 {U K : SSet.{u}} (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ U) :
    cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (2 : Fin 3)) ≫ T) 1 =
      cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ T) 1 := by
  rw [cylEndpoint_face, cylEndpoint_face]
  have h : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  rw [h]

private theorem cylEndpoint_face_12 {U K : SSet.{u}} (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ U) :
    cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (2 : Fin 3)) ≫ T) 0 =
      cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ T) 1 := by
  rw [cylEndpoint_face, cylEndpoint_face]
  have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
  rw [h]

private theorem cylEndpoint_face_20 {U K : SSet.{u}} (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ U) :
    cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ T) 0 =
      cylEndpoint ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ T) 0 := by
  rw [cylEndpoint_face, cylEndpoint_face]
  have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  rw [h]

private theorem fiberCylinderMap_comp {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K : SSet.{u}} (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ U) :
    let H₂ := (𝟙 K ⊗ₘ stdSimplex.δ (2 : Fin 3)) ≫ T
    let H₀ := (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ T
    let H₁ := (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ T
    fiberCylinderMap bU H₂ ≫
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
        (simplicialOvercategoryFiberCongr (cylEndpoint_face_12 T) (rfl : bU = bU)).hom ≫
      fiberCylinderMap bU H₀ ≫
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
        (simplicialOvercategoryFiberCongr (cylEndpoint_face_20 T) (rfl : bU = bU)).hom =
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
        (simplicialOvercategoryFiberCongr (cylEndpoint_face_01 T) (rfl : bU = bU)).hom ≫
      fiberCylinderMap bU H₁ := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  intro H₂ H₀ H₁
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H₂
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H₀
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H₁
  have hr0_eq : prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫ T =
      cylEndpoint H₂ 1 := (cylEndpoint_face T 1 2).symm
  have hT0Iso : IsIso (classOf (X := fiberKan bU T) (Y := fiberKan bU (cylEndpoint H₂ 1))
      (simplicialOvercategoryFiberRestrict (p := T) (r := cylEndpoint H₂ 1)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))))
        (by rw [Category.assoc, hr0_eq]) bU)) := by
    have hA := isIso_classOf_fiberRestrict_leftAnodyne bU
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) isLeftAnodyne_twoSimplex_vertex0 T
    have hB := isIso_classOf_fiberCongr bU hr0_eq
    have hfac : simplicialOvercategoryFiberRestrict (p := T) (r := cylEndpoint H₂ 1)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))))
        (by rw [Category.assoc, hr0_eq]) bU =
        simplicialOvercategoryFiberRestrict (p := T)
          (r := prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫ T)
          (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))))
          (Category.assoc _ _ _) bU ≫
        (simplicialOvercategoryFiberCongr hr0_eq (rfl : bU = bU)).hom := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict_self,
        simplicialOvercategoryFiberHomEquiv_restrict_self]
    rw [hfac, classOf_comp (Y := fiberKan bU
      (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫ T))]
    infer_instance
  let r₂ := classOf (X := fiberKan bU T) (Y := fiberKan bU H₂)
    (simplicialOvercategoryFiberRestrict (𝟙 K ⊗ₘ stdSimplex.δ (2 : Fin 3)) rfl bU)
  let r₀ := classOf (X := fiberKan bU T) (Y := fiberKan bU H₀)
    (simplicialOvercategoryFiberRestrict (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 3)) rfl bU)
  let r₁ := classOf (X := fiberKan bU T) (Y := fiberKan bU H₁)
    (simplicialOvercategoryFiberRestrict (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) rfl bU)
  let a₁ := classOf (X := fiberKan bU H₂) (Y := fiberKan bU (cylEndpoint H₂ 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let a₀ := classOf (X := fiberKan bU H₂) (Y := fiberKan bU (cylEndpoint H₂ 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let b₁ := classOf (X := fiberKan bU H₀) (Y := fiberKan bU (cylEndpoint H₀ 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let b₀ := classOf (X := fiberKan bU H₀) (Y := fiberKan bU (cylEndpoint H₀ 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let c₁ := classOf (X := fiberKan bU H₁) (Y := fiberKan bU (cylEndpoint H₁ 1))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let c₀ := classOf (X := fiberKan bU H₁) (Y := fiberKan bU (cylEndpoint H₁ 0))
    (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
      (Category.assoc _ _ _) bU)
  let g01 := classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_01 T) (rfl : bU = bU)).hom
  let g12 := classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_12 T) (rfl : bU = bU)).hom
  let g20 := classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_20 T) (rfl : bU = bU)).hom
  have hr₂_a₁ : r₂ ≫ a₁ = classOf (X := fiberKan bU T) (Y := fiberKan bU (cylEndpoint H₂ 1))
      (simplicialOvercategoryFiberRestrict (p := T) (r := cylEndpoint H₂ 1)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))))
        (by rw [Category.assoc, hr0_eq]) bU) := by
    dsimp only [r₂, a₁]
    rw [← classOf_comp]; congr 1
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [fiberKan]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.assoc (prodTerminalIncl K),
      MonoidalCategory.tensorHom_comp_tensorHom]
  have hr₂_iso : IsIso r₂ := by
    have : IsIso (r₂ ≫ a₁) := by rw [hr₂_a₁]; exact hT0Iso
    exact IsIso.of_isIso_comp_right r₂ a₁
  have hcomp01 : r₂ ≫ a₁ ≫ g01 = r₁ ≫ c₁ := by
    dsimp only [r₂, a₁, g01, r₁, c₁]
    rw [← Category.assoc, ← classOf_comp, ← classOf_comp, ← classOf_comp]; congr 1
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [fiberKan]
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.assoc (prodTerminalIncl K),
      MonoidalCategory.tensorHom_comp_tensorHom]
    have h : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      simpa only [CosimplicialObject.δ, Functor.map_comp] using
        congrArg stdSimplex.{u}.map (by decide :
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
    rw [h]
  have hcomp12 : r₂ ≫ a₀ ≫ g12 = r₀ ≫ b₁ := by
    dsimp only [r₂, a₀, g12, r₀, b₁]
    rw [← Category.assoc, ← classOf_comp, ← classOf_comp, ← classOf_comp]; congr 1
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [fiberKan]
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.assoc (prodTerminalIncl K),
      MonoidalCategory.tensorHom_comp_tensorHom]
    have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      simpa only [CosimplicialObject.δ, Functor.map_comp] using
        congrArg stdSimplex.{u}.map (by decide :
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
    rw [h]
  have hcomp20 : r₀ ≫ b₀ ≫ g20 = r₁ ≫ c₀ := by
    dsimp only [r₀, b₀, g20, r₁, c₀]
    rw [← Category.assoc, ← classOf_comp, ← classOf_comp, ← classOf_comp]; congr 1
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [fiberKan]
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.assoc (prodTerminalIncl K),
      MonoidalCategory.tensorHom_comp_tensorHom]
    have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      simpa only [CosimplicialObject.δ, Functor.map_comp] using
        congrArg stdSimplex.{u}.map (by decide :
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
    rw [h]
  change (inv a₁ ≫ a₀) ≫ g12 ≫ (inv b₁ ≫ b₀) ≫ g20 = g01 ≫ (inv c₁ ≫ c₀)
  apply (cancel_epi (r₂ ≫ a₁)).1
  calc (r₂ ≫ a₁) ≫ (inv a₁ ≫ a₀) ≫ g12 ≫ (inv b₁ ≫ b₀) ≫ g20
      = (r₂ ≫ a₀ ≫ g12) ≫ inv b₁ ≫ b₀ ≫ g20 := by simp [Category.assoc]
    _ = (r₀ ≫ b₁) ≫ inv b₁ ≫ b₀ ≫ g20 := by rw [hcomp12]
    _ = r₀ ≫ b₀ ≫ g20 := by simp [Category.assoc]
    _ = r₁ ≫ c₀ := hcomp20
    _ = (r₁ ≫ c₁) ≫ inv c₁ ≫ c₀ := by simp [Category.assoc]
    _ = (r₂ ≫ a₁ ≫ g01) ≫ inv c₁ ≫ c₀ := by rw [hcomp01]
    _ = (r₂ ≫ a₁) ≫ g01 ≫ (inv c₁ ≫ c₀) := by simp [Category.assoc]

private theorem isIso_fiberCylinderMap_deg {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K : SSet.{u}} (v : ((ihom K).obj U) _⦋0⦌) :
    IsIso (fiberCylinderMap bU (MonoidalClosed.uncurry (stdSimplex.σ (0 : Fin 1) ≫ SSet.const v))) := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  let H := MonoidalClosed.uncurry (stdSimplex.σ (0 : Fin 1) ≫ SSet.const v)
  have h0 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
    (stdSimplex.{u}.map_comp _ _).symm.trans
      ((congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌)).trans
        (stdSimplex.{u}.map_id ⦋0⦌))
  have h1 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
    (stdSimplex.{u}.map_comp _ _).symm.trans
      ((congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌)).trans
        (stdSimplex.{u}.map_id ⦋0⦌))
  let q₀ := MonoidalClosed.uncurry (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj U)
  have hH : H = (𝟙 K ⊗ₘ stdSimplex.σ (0 : Fin 1)) ≫ q₀ :=
    MonoidalClosed.uncurry_natural_left _ _
  have hep1 : prodTerminalIncl K ≫ q₀ = cylEndpoint H 1 := by
    dsimp only [cylEndpoint]
    rw [hH, ← Category.assoc (𝟙 K ⊗ₘ stdSimplex.δ 1), MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, h1, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hep0 : prodTerminalIncl K ≫ q₀ = cylEndpoint H 0 := by
    dsimp only [cylEndpoint]
    rw [hH, ← Category.assoc (𝟙 K ⊗ₘ stdSimplex.δ 0), MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, h0, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hEq : cylEndpoint H 1 = cylEndpoint H 0 := hep1.symm.trans hep0
  have hcomp : classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 0))
      (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)))
        (Category.assoc _ _ _) bU) =
      classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
        (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
          (Category.assoc _ _ _) bU) ≫
      classOf (X := fiberKan bU (cylEndpoint H 1)) (Y := fiberKan bU (cylEndpoint H 0))
        (simplicialOvercategoryFiberCongr hEq (rfl : bU = bU)).hom := by
    have hA := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
      isLeftAnodyne_delta_one H
    let s : simplicialOvercategoryFiber q₀ bU ⟶ simplicialOvercategoryFiber H bU :=
      simplicialOvercategoryFiberRestrict (p := q₀) (r := H) (𝟙 K ⊗ₘ stdSimplex.σ (0 : Fin 1))
        hH.symm bU
    have hs1 : s ≫ simplicialOvercategoryFiberRestrict (p := H) (r := cylEndpoint H 1)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2))) (Category.assoc _ _ _) bU =
        simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1) (prodTerminalIncl K) hep1 bU := by
      apply simplicialOvercategoryFiber_hom_ext
      simp only [s, simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
        ← Functor.map_comp, prod_comp, Category.assoc (prodTerminalIncl K),
        MonoidalCategory.tensorHom_comp_tensorHom, h1, tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.comp_id]
    have hs0 : s ≫ simplicialOvercategoryFiberRestrict (p := H) (r := cylEndpoint H 0)
        (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2))) (Category.assoc _ _ _) bU =
        simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1) (prodTerminalIncl K) hep1 bU ≫
        (simplicialOvercategoryFiberCongr hEq (rfl : bU = bU)).hom := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
      simp only [s, simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
        ← Functor.map_comp, prod_comp, Category.assoc (prodTerminalIncl K),
        MonoidalCategory.tensorHom_comp_tensorHom, h0, tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.comp_id]
    have hs1_iso : IsIso (classOf (X := fiberKan bU q₀) (Y := fiberKan bU (cylEndpoint H 1))
        (simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1) (prodTerminalIncl K) hep1 bU)) := by
      have hIso : IsIso (simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1)
          (prodTerminalIncl K) hep1 bU) :=
        ⟨⟨simplicialOvercategoryFiberRestrict (inv (prodTerminalIncl K))
            (by rw [IsIso.inv_comp_eq, hep1]) bU, by
          apply simplicialOvercategoryFiber_hom_ext
          simp only [simplicialOvercategoryFiberHomEquiv_restrict,
            simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
            ← Functor.map_comp, prod_comp, Category.id_comp, IsIso.inv_hom_id]
          rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp], by
          apply simplicialOvercategoryFiber_hom_ext
          simp only [simplicialOvercategoryFiberHomEquiv_restrict,
            simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
            ← Functor.map_comp, prod_comp, Category.id_comp, IsIso.hom_inv_id]
          rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩⟩
      have ht := trivialKanFibrations.of_isIso
        (simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1) (prodTerminalIncl K) hep1 bU)
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
      exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)
    have hs_iso : IsIso (classOf (X := fiberKan bU q₀) (Y := fiberKan bU H) s) := by
      have hcomp_s : classOf (X := fiberKan bU q₀) (Y := fiberKan bU H) s ≫
          classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
            (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
              (Category.assoc _ _ _) bU) =
          classOf (X := fiberKan bU q₀) (Y := fiberKan bU (cylEndpoint H 1))
            (simplicialOvercategoryFiberRestrict (p := q₀) (r := cylEndpoint H 1) (prodTerminalIncl K) hep1 bU) := by
        rw [← classOf_comp, hs1]
      have : IsIso (classOf (X := fiberKan bU q₀) (Y := fiberKan bU H) s ≫
          classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
            (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
              (Category.assoc _ _ _) bU)) := by
        rw [hcomp_s]; exact hs1_iso
      exact IsIso.of_isIso_comp_right (classOf (X := fiberKan bU q₀) (Y := fiberKan bU H) s)
        (classOf (X := fiberKan bU H) (Y := fiberKan bU (cylEndpoint H 1))
          (simplicialOvercategoryFiberRestrict (prodTerminalIncl K ≫ (𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)))
            (Category.assoc _ _ _) bU))
    apply (cancel_epi (classOf (X := fiberKan bU q₀) (Y := fiberKan bU H) s)).1
    rw [← classOf_comp, hs0, ← Category.assoc, ← classOf_comp, hs1,
      classOf_comp (Y := fiberKan bU (cylEndpoint H 1))]
  let _ := isIso_classOf_fiberRestrict_leftAnodyne bU (stdSimplex.δ (1 : Fin 2))
    isLeftAnodyne_delta_one H
  let _ := isIso_classOf_fiberCongr bU hEq
  dsimp only [fiberCylinderMap]
  rw [hcomp, IsIso.inv_hom_id_assoc]
  exact isIso_classOf_fiberCongr bU hEq

private theorem isIso_fiberCylinderMap_of_isEquivalenceEdge {U : SSet.{u}} [U.Quasicategory]
    (bU : (Δ[0] : SSet.{u}) ⟶ U) {K : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj U) (he : IsEquivalenceEdge e) :
    IsIso (fiberCylinderMap bU (MonoidalClosed.uncurry e)) := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  have : ((ihom K).obj U).Quasicategory := quasicategory_ihom K U
  obtain ⟨invS⟩ := (isIso_homMk_iff_nonempty_invStruct (SSet.Edge.mk' (SSet.yonedaEquiv e))).1 he
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj U := SSet.yonedaEquiv.symm invS.homInvId.simplex
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj U := SSet.yonedaEquiv.symm invS.invHomId.simplex
  let eInv : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj U := SSet.yonedaEquiv.symm invS.inv.edge
  have h1_d2 : stdSimplex.δ (2 : Fin 3) ≫ σ₁ = e := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ σ₁) = _
    rw [yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]; exact invS.homInvId.d₂
  have h1_d1 : stdSimplex.δ (1 : Fin 3) ≫ σ₁ =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource e) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ σ₁) =
      SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const (edgeSource e))
    rw [yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      yonedaEquiv_stdSimplex_map_comp_general, SSet.yonedaEquiv_const, edgeSource_eq_d1]
    exact invS.homInvId.d₁
  have h2_d0 : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = e := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ σ₂) = _
    rw [yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]; exact invS.invHomId.d₀
  have h2_d1 : stdSimplex.δ (1 : Fin 3) ≫ σ₂ =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget e) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ σ₂) =
      SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const (edgeTarget e))
    rw [yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      yonedaEquiv_stdSimplex_map_comp_general, SSet.yonedaEquiv_const, edgeTarget_eq_d0]
    exact invS.invHomId.d₁
  have hU : ∀ {m : SimplexCategory} (φ : stdSimplex.obj m ⟶ (Δ[2] : SSet.{u}))
      (σ : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj U),
      (𝟙 K ⊗ₘ φ) ≫ MonoidalClosed.uncurry σ = MonoidalClosed.uncurry (φ ≫ σ) := fun φ σ ↦
    (MonoidalClosed.uncurry_natural_left φ σ).symm
  have hCompIso_right : ∀ {H₂ H₀ H₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ U}
      (h01 : cylEndpoint H₂ 1 = cylEndpoint H₁ 1) (h12 : cylEndpoint H₂ 0 = cylEndpoint H₀ 1)
      (h20 : cylEndpoint H₀ 0 = cylEndpoint H₁ 0),
      fiberCylinderMap bU H₂ ≫
        classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
          (simplicialOvercategoryFiberCongr h12 (rfl : bU = bU)).hom ≫
        fiberCylinderMap bU H₀ ≫
        classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
          (simplicialOvercategoryFiberCongr h20 (rfl : bU = bU)).hom =
        classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
          (simplicialOvercategoryFiberCongr h01 (rfl : bU = bU)).hom ≫
        fiberCylinderMap bU H₁ →
      IsIso (fiberCylinderMap bU H₁) → ∃ r, fiberCylinderMap bU H₂ ≫ r = 𝟙 _ := by
    intro H₂ H₀ H₁ h01 h12 h20 hEq hIso1
    let _ := isIso_classOf_fiberCongr bU h01
    let m := classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
        (simplicialOvercategoryFiberCongr h12 (rfl : bU = bU)).hom ≫
      fiberCylinderMap bU H₀ ≫
      classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
        (simplicialOvercategoryFiberCongr h20 (rfl : bU = bU)).hom
    have hIso : IsIso (fiberCylinderMap bU H₂ ≫ m) := by dsimp only [m]; rw [hEq]; infer_instance
    exact ⟨m ≫ inv (fiberCylinderMap bU H₂ ≫ m), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have hCompIso_left : ∀ {H₂ H₀ H₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ U}
      (h01 : cylEndpoint H₂ 1 = cylEndpoint H₁ 1) (h12 : cylEndpoint H₂ 0 = cylEndpoint H₀ 1)
      (h20 : cylEndpoint H₀ 0 = cylEndpoint H₁ 0),
      fiberCylinderMap bU H₂ ≫
        classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
          (simplicialOvercategoryFiberCongr h12 (rfl : bU = bU)).hom ≫
        fiberCylinderMap bU H₀ ≫
        classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
          (simplicialOvercategoryFiberCongr h20 (rfl : bU = bU)).hom =
        classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
          (simplicialOvercategoryFiberCongr h01 (rfl : bU = bU)).hom ≫
        fiberCylinderMap bU H₁ →
      IsIso (fiberCylinderMap bU H₁) → ∃ l, l ≫ fiberCylinderMap bU H₀ = 𝟙 _ := by
    intro H₂ H₀ H₁ h01 h12 h20 hEq hIso1
    let _ := isIso_classOf_fiberCongr bU h01
    let _ := isIso_classOf_fiberCongr bU h20
    let a := fiberCylinderMap bU H₂ ≫
      classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
        (simplicialOvercategoryFiberCongr h12 (rfl : bU = bU)).hom
    let c := classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
      (simplicialOvercategoryFiberCongr h20 (rfl : bU = bU)).hom
    have hIsoAll : IsIso ((a ≫ fiberCylinderMap bU H₀) ≫ c) := by
      have h' : (a ≫ fiberCylinderMap bU H₀) ≫ c =
          classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
            (simplicialOvercategoryFiberCongr h01 (rfl : bU = bU)).hom ≫
          fiberCylinderMap bU H₁ := by
        simpa only [a, c, Category.assoc] using hEq
      rw [h']; infer_instance
    have hIsoMid : IsIso (a ≫ fiberCylinderMap bU H₀) :=
      IsIso.of_isIso_comp_right (a ≫ fiberCylinderMap bU H₀) c
    exact ⟨inv (a ≫ fiberCylinderMap bU H₀) ≫ a, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have hRightInv : ∃ r, fiberCylinderMap bU (MonoidalClosed.uncurry e) ≫ r = 𝟙 _ := by
    have h1 : IsIso (fiberCylinderMap bU ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ MonoidalClosed.uncurry σ₁)) := by
      rw [hU, h1_d1]; exact isIso_fiberCylinderMap_deg bU (edgeSource e)
    have hR := hCompIso_right _ _ _ (fiberCylinderMap_comp bU (MonoidalClosed.uncurry σ₁)) h1
    rw [hU, h1_d2] at hR
    exact hR
  have hLeftInv : ∃ l, l ≫ fiberCylinderMap bU (MonoidalClosed.uncurry e) = 𝟙 _ := by
    have h2 : IsIso (fiberCylinderMap bU ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ MonoidalClosed.uncurry σ₂)) := by
      rw [hU, h2_d1]; exact isIso_fiberCylinderMap_deg bU (edgeTarget e)
    have hL := hCompIso_left _ _ _ (fiberCylinderMap_comp bU (MonoidalClosed.uncurry σ₂)) h2
    rw [hU, h2_d0] at hL
    exact hL
  obtain ⟨r, hr⟩ := hRightInv
  obtain ⟨l, hl⟩ := hLeftInv
  have hlr : l = r := by calc
    l = l ≫ (fiberCylinderMap bU (MonoidalClosed.uncurry e) ≫ r) := by rw [hr, Category.comp_id]
    _ = (l ≫ fiberCylinderMap bU (MonoidalClosed.uncurry e)) ≫ r := (Category.assoc _ _ _).symm
    _ = r := by rw [hl, Category.id_comp]
  exact ⟨⟨r, hr, hlr ▸ hl⟩⟩

/-- Helper: functoriality of the overcategory-fiber natural transformation
`top(g) : U_{/g} ×_U {bU} ⟶ U_{/g(1)} ×_U {bU}` in `KanHomotopyCategory` along edges and
2-simplices of `(ihom Δ[1]).obj U`. -/
private theorem hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_of_arrowRetract
    {U : SSet.{u}} [U.Quasicategory] (bU : (Δ[0] : SSet.{u}) ⟶ U)
    (σU : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj U)
    (hgU : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop
        (edgeOfArrowVertex (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU))) bU))
    (heU : IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σU)) :
    HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop
        (edgeOfArrowVertex (edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σU))) bU) := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  let T₁ : (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ U := MonoidalClosed.uncurry σU
  let T₀ : (Δ[0] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ U :=
    (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[2] : SSet.{u})) ≫ T₁
  let H₂ := (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (2 : Fin 3)) ≫ T₁
  let H₀ := (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ T₁
  let H₁ := (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ T₁
  let K₂ := (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ (2 : Fin 3)) ≫ T₀
  let K₀ := (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ T₀
  let K₁ := (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ (1 : Fin 3)) ≫ T₀
  have hEp_eq : ∀ (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj U) (j : Fin 2),
      cylEndpoint (MonoidalClosed.uncurry α) j =
        edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ j ≫ α)) := by
    intro α j
    dsimp only [cylEndpoint, edgeOfArrowVertex, prodTerminalIncl]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_natural_left]
    rfl
  have hH2_eq : H₂ = MonoidalClosed.uncurry (stdSimplex.δ (2 : Fin 3) ≫ σU) :=
    (MonoidalClosed.uncurry_natural_left _ _).symm
  have hH1_eq : H₁ = MonoidalClosed.uncurry (stdSimplex.δ (1 : Fin 3) ≫ σU) :=
    (MonoidalClosed.uncurry_natural_left _ _).symm
  have hK1_eq : K₁ = MonoidalClosed.uncurry (stdSimplex.δ (1 : Fin 3) ≫ σU ≫
      MonoidalClosed.curry ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app U)) := by
    dsimp only [K₁, T₀, T₁]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    have hW1 : (Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) =
        𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ (1 : Fin 3) := rfl
    have hW2 : (Δ[0] : SSet.{u}) ◁ σU = 𝟙 (Δ[0] : SSet.{u}) ⊗ₘ σU := rfl
    have hW3 : (Δ[1] : SSet.{u}) ◁ σU = 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ σU := rfl
    rw [hW1, hW2, hW3]
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hΦH1_iso : IsIso (fiberCylinderMap bU H₁) := by
    rw [hH1_eq]; exact isIso_fiberCylinderMap_of_isEquivalenceEdge bU _ heU
  have hΦK1_iso : IsIso (fiberCylinderMap bU K₁) := by
    rw [hK1_eq]
    apply isIso_fiberCylinderMap_of_isEquivalenceEdge bU
    have : ((ihom (Δ[1] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[1] U
    have : ((ihom (Δ[0] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[0] U
    let q : (ihom (Δ[1] : SSet.{u})).obj U ⟶ (ihom (Δ[0] : SSet.{u})).obj U :=
      MonoidalClosed.curry ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app U)
    obtain ⟨invS⟩ := (isIso_homMk_iff_nonempty_invStruct
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU)))).1 heU
    have hmap : IsIso (SSet.HomotopyCategory.homMk
        ((SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU))).map q)) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨invS.map q⟩
    exact isIso_homMk_of_edge_eq
      ((SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU))).map q)
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU ≫ q)))
      (by rw [SSet.Edge.map_edge, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl) hmap
  have hSrc_eq : cylEndpoint H₂ 1 = edgeOfArrowVertex (edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σU)) := by
    rw [hH2_eq, hEp_eq]
    congr 1
    rw [delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_const]
  have hTgt_eq : cylEndpoint H₂ 0 = edgeOfArrowVertex (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU)) := by
    rw [hH2_eq, hEp_eq]
    congr 1
    rw [delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]
  have hK_fac : ∀ (i : Fin 3), (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ i) ≫ T₁) =
      (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ i) ≫ T₀ := fun i ↦ by
    dsimp only [T₀]
    rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  have hK_ep : ∀ (i : Fin 3) (j : Fin 2),
      stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ i) ≫ T₁) j =
        cylEndpoint ((𝟙 (Δ[0] : SSet.{u}) ⊗ₘ stdSimplex.δ i) ≫ T₀) j := fun i j ↦ by
    rw [← hK_fac i]
    exact cylEndpoint_nat (stdSimplex.δ (0 : Fin 2)) _ j
  let top_21 := classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint K₂ 1))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 2 1) bU)
  let top_20 := classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint K₂ 0))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 2 0) bU)
  let top_01 := classOf (X := fiberKan bU (cylEndpoint H₀ 1)) (Y := fiberKan bU (cylEndpoint K₀ 1))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 0 1) bU)
  let top_00 := classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint K₀ 0))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 0 0) bU)
  let top_11 := classOf (X := fiberKan bU (cylEndpoint H₁ 1)) (Y := fiberKan bU (cylEndpoint K₁ 1))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 1 1) bU)
  let top_10 := classOf (X := fiberKan bU (cylEndpoint H₁ 0)) (Y := fiberKan bU (cylEndpoint K₁ 0))
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (hK_ep 1 0) bU)
  have htop20_iso : IsIso top_20 := by
    have hA : IsIso (classOf (X := fiberKan bU (cylEndpoint H₂ 0))
        (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 0))
        (cartesianEdgeFiberSquareTop (cylEndpoint H₂ 0) bU)) := by
      rw [isIso_classOf_iff_hasSimplicialHomotopyInverse, hTgt_eq]
      exact hgU
    have hEq0 : stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 0 = cylEndpoint K₂ 0 := hK_ep 2 0
    have hfac : simplicialOvercategoryFiberRestrict (p := cylEndpoint H₂ 0) (r := cylEndpoint K₂ 0)
        (stdSimplex.δ (0 : Fin 2)) hEq0 bU =
        cartesianEdgeFiberSquareTop (cylEndpoint H₂ 0) bU ≫
        (simplicialOvercategoryFiberCongr hEq0 (rfl : bU = bU)).hom := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict_self,
        simplicialOvercategoryFiberHomEquiv_restrict_self]
    have := isIso_classOf_fiberCongr bU hEq0
    change IsIso (classOf _)
    rw [hfac, classOf_comp (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 0))]
    infer_instance
  let c01H := classOf (X := fiberKan bU (cylEndpoint H₂ 1)) (Y := fiberKan bU (cylEndpoint H₁ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_01 T₁) (rfl : bU = bU)).hom
  let c12H := classOf (X := fiberKan bU (cylEndpoint H₂ 0)) (Y := fiberKan bU (cylEndpoint H₀ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_12 T₁) (rfl : bU = bU)).hom
  let c20H := classOf (X := fiberKan bU (cylEndpoint H₀ 0)) (Y := fiberKan bU (cylEndpoint H₁ 0))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_20 T₁) (rfl : bU = bU)).hom
  let c01K := classOf (X := fiberKan bU (cylEndpoint K₂ 1)) (Y := fiberKan bU (cylEndpoint K₁ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_01 T₀) (rfl : bU = bU)).hom
  let c12K := classOf (X := fiberKan bU (cylEndpoint K₂ 0)) (Y := fiberKan bU (cylEndpoint K₀ 1))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_12 T₀) (rfl : bU = bU)).hom
  let c20K := classOf (X := fiberKan bU (cylEndpoint K₀ 0)) (Y := fiberKan bU (cylEndpoint K₁ 0))
    (simplicialOvercategoryFiberCongr (cylEndpoint_face_20 T₀) (rfl : bU = bU)).hom
  have hNatEq : ∀ (H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ U)
      (K : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ U)
      (hHK : (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ H = K)
      (h1 : stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H 1 = cylEndpoint K 1)
      (h0 : stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H 0 = cylEndpoint K 0),
      fiberCylinderMap bU H ≫ classOf (X := fiberKan bU (cylEndpoint H 0))
          (Y := fiberKan bU (cylEndpoint K 0))
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h0 bU) =
        classOf (X := fiberKan bU (cylEndpoint H 1)) (Y := fiberKan bU (cylEndpoint K 1))
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h1 bU) ≫
        fiberCylinderMap bU K := by
    rintro H _ rfl _ _
    exact fiberCylinderMap_nat bU (stdSimplex.δ (0 : Fin 2)) H
  have hSq2 : fiberCylinderMap bU H₂ ≫ top_20 = top_21 ≫ fiberCylinderMap bU K₂ :=
    hNatEq H₂ K₂ (hK_fac 2) _ _
  have hSq0 : fiberCylinderMap bU H₀ ≫ top_00 = top_01 ≫ fiberCylinderMap bU K₀ :=
    hNatEq H₀ K₀ (hK_fac 0) _ _
  have hSq1 : fiberCylinderMap bU H₁ ≫ top_10 = top_11 ≫ fiberCylinderMap bU K₁ :=
    hNatEq H₁ K₁ (hK_fac 1) _ _
  have hCongrTop : ∀ {p₁ p₂ : (Δ[1] : SSet.{u}) ⟶ U} {q₁ q₂ : (Δ[0] : SSet.{u}) ⟶ U}
      (hp : p₁ = p₂) (hq : q₁ = q₂)
      (h₁ : stdSimplex.δ (0 : Fin 2) ≫ p₁ = q₁) (h₂ : stdSimplex.δ (0 : Fin 2) ≫ p₂ = q₂),
      classOf (X := fiberKan bU p₁) (Y := fiberKan bU p₂)
          (simplicialOvercategoryFiberCongr hp (rfl : bU = bU)).hom ≫
        classOf (X := fiberKan bU p₂) (Y := fiberKan bU q₂)
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h₂ bU) =
        classOf (X := fiberKan bU p₁) (Y := fiberKan bU q₁)
          (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h₁ bU) ≫
        classOf (X := fiberKan bU q₁) (Y := fiberKan bU q₂)
          (simplicialOvercategoryFiberCongr hq (rfl : bU = bU)).hom := by
    rintro p₁ _ q₁ _ rfl rfl _ _
    rw [← classOf_comp, ← classOf_comp]; congr 1
  have hC01 : c01H ≫ top_11 = top_21 ≫ c01K := hCongrTop _ _ _ _
  have hC12 : c12H ≫ top_01 = top_20 ≫ c12K := hCongrTop _ _ _ _
  have hC20 : c20H ≫ top_10 = top_00 ≫ c20K := hCongrTop _ _ _ _
  let i₁ := fiberCylinderMap bU H₂
  let r₁ := c12H ≫ fiberCylinderMap bU H₀ ≫ c20H
  let e₁ := c01H ≫ fiberCylinderMap bU H₁
  let i₀ := fiberCylinderMap bU K₂
  let r₀ := c12K ≫ fiberCylinderMap bU K₀ ≫ c20K
  let e₀ := c01K ≫ fiberCylinderMap bU K₁
  have hir₁ : i₁ ≫ r₁ = e₁ := fiberCylinderMap_comp bU T₁
  have hir₀ : i₀ ≫ r₀ = e₀ := fiberCylinderMap_comp bU T₀
  have hNat_r : r₁ ≫ top_10 = top_20 ≫ r₀ := by
    dsimp only [r₁, r₀]
    rw [Category.assoc, Category.assoc, hC20, ← Category.assoc (fiberCylinderMap bU H₀), hSq0,
      Category.assoc, ← Category.assoc c12H, hC12, Category.assoc]
  have hNat_e : e₁ ≫ top_10 = top_21 ≫ e₀ := by
    dsimp only [e₁, e₀]
    rw [Category.assoc, hSq1, ← Category.assoc, hC01, Category.assoc]
  have he₁_iso : IsIso e₁ := by
    have := isIso_classOf_fiberCongr bU (cylEndpoint_face_01 T₁); infer_instance
  have he₀_iso : IsIso e₀ := by
    have := isIso_classOf_fiberCongr bU (cylEndpoint_face_01 T₀); infer_instance
  let t : fiberKan bU (cylEndpoint K₂ 1) ⟶ fiberKan bU (cylEndpoint H₂ 1) :=
    i₀ ≫ inv top_20 ≫ r₁ ≫ inv e₁
  have htop21_iso : IsIso top_21 := by
    refine ⟨⟨t, ?_, ?_⟩⟩
    · dsimp only [t]
      calc top_21 ≫ i₀ ≫ inv top_20 ≫ r₁ ≫ inv e₁
          = (top_21 ≫ i₀) ≫ inv top_20 ≫ r₁ ≫ inv e₁ := by simp [Category.assoc]
        _ = (i₁ ≫ top_20) ≫ inv top_20 ≫ r₁ ≫ inv e₁ := by rw [← hSq2]
        _ = (i₁ ≫ r₁) ≫ inv e₁ := by simp [Category.assoc]
        _ = e₁ ≫ inv e₁ := by rw [hir₁]
        _ = 𝟙 _ := IsIso.hom_inv_id e₁
    · dsimp only [t]
      have hInvE : inv e₁ ≫ top_21 = top_10 ≫ inv e₀ := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, hNat_e, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
      calc (i₀ ≫ inv top_20 ≫ r₁ ≫ inv e₁) ≫ top_21
          = i₀ ≫ inv top_20 ≫ r₁ ≫ (inv e₁ ≫ top_21) := by simp [Category.assoc]
        _ = i₀ ≫ inv top_20 ≫ (r₁ ≫ top_10) ≫ inv e₀ := by rw [hInvE]; simp [Category.assoc]
        _ = i₀ ≫ inv top_20 ≫ (top_20 ≫ r₀) ≫ inv e₀ := by rw [hNat_r]
        _ = (i₀ ≫ r₀) ≫ inv e₀ := by simp [Category.assoc]
        _ = e₀ ≫ inv e₀ := by rw [hir₀]
        _ = 𝟙 _ := IsIso.hom_inv_id e₀
  have hEq1 : stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 1 = cylEndpoint K₂ 1 := hK_ep 2 1
  have hfac : simplicialOvercategoryFiberRestrict (p := cylEndpoint H₂ 1) (r := cylEndpoint K₂ 1)
      (stdSimplex.δ (0 : Fin 2)) hEq1 bU =
      cartesianEdgeFiberSquareTop (cylEndpoint H₂ 1) bU ≫
      (simplicialOvercategoryFiberCongr hEq1 (rfl : bU = bU)).hom := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_restrict_self,
      simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hTopClass : IsIso (classOf (X := fiberKan bU (cylEndpoint H₂ 1))
      (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 1))
      (cartesianEdgeFiberSquareTop (cylEndpoint H₂ 1) bU)) := by
    have := isIso_classOf_fiberCongr bU hEq1
    have hIso : IsIso (classOf (X := fiberKan bU (cylEndpoint H₂ 1))
        (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 1))
        (cartesianEdgeFiberSquareTop (cylEndpoint H₂ 1) bU) ≫
        classOf (X := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 1))
          (Y := fiberKan bU (cylEndpoint K₂ 1))
          (simplicialOvercategoryFiberCongr hEq1 (rfl : bU = bU)).hom) := by
      rw [← classOf_comp, ← hfac]; exact htop21_iso
    exact IsIso.of_isIso_comp_right _
      (classOf (X := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ cylEndpoint H₂ 1))
        (Y := fiberKan bU (cylEndpoint K₂ 1))
        (simplicialOvercategoryFiberCongr hEq1 (rfl : bU = bU)).hom)
  have hRes := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hTopClass
  rw [← hSrc_eq]
  exact hRes

/-- **HTT Proposition 5.2.8.6 (2), right orthogonality.** `S^⊥` is closed under retracts in
`h(Fun(Δ¹, C))`. -/
theorem isOrthogonal_of_isEdgeRetract_right {C : SSet.{u}} [C.Quasicategory]
    {f g' g : (Δ[1] : SSet.{u}) ⟶ C} (hr : IsEdgeRetract g' g) (hg : IsOrthogonal f g) :
    IsOrthogonal f g' := by
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  let bU : (Δ[0] : SSet.{u}) ⟶ U := SSet.const (edgeToUndercategoryVertex f)
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have : ((ihom (Δ[1] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[1] U
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[1] C
  have hLF : IsLeftFibration ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftFibration_ihom_map Δ[1] πU (isLeftFibration_simplicialUndercategoryProjection _)
  obtain ⟨σ, h0, h1, _, hlong⟩ := isEdgeRetract_iff_exists_simplex.1 hr
  rw [isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop] at hg ⊢
  dsimp only at hg ⊢
  intro g'U hg'U
  -- Lift `σ : Δ[2] ⟶ (ihom Δ[1]).obj C` along the left fibration `(ihom Δ[1]).map πU`
  -- starting at `arrowVertex g'U` (using left-anodyne `{0} ↪ Δ[2]`).
  have hSq : CommSq (SSet.const (arrowVertex g'U) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj U)
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))
      ((ihom (Δ[1] : SSet.{u})).map πU) σ := by
    refine ⟨?_⟩
    rw [SSet.const_comp, arrowVertex_map, hg'U, Category.assoc, delta_one_comp_eq_const_edgeSource, h0]
  have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))
      ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftAnodyne_twoSimplex_vertex0 _ hLF
  obtain ⟨⟨σU, hσU_top, hσU_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq
  have hSrcU : edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σU) = arrowVertex g'U := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← delta_one_comp_eq_const_edgeSource, ← Category.assoc]
    exact hσU_top
  -- `σU(1)` is a lift of `g`, so `hg` applies!
  have hgU_proj : edgeOfArrowVertex (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU)) ≫ πU = g := by
    have hTgt : ((ihom (Δ[1] : SSet.{u})).map πU).app (op ⦋0⦌)
        (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU)) = arrowVertex g := by
      change edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU ≫ (ihom Δ[1]).map πU) = arrowVertex g
      rw [hσU_bot, h1]
    have hE := congrArg edgeOfArrowVertex hTgt
    rw [edgeOfArrowVertex_arrowVertex] at hE
    rw [← hE]
    unfold edgeOfArrowVertex
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
  have hgU_he := hg (edgeOfArrowVertex (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σU))) hgU_proj
  -- `d₁ σU` lies over the degenerate edge `d₁ σ`, hence is an equivalence by Prop 2.1.1.5!
  have heU : IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σU) := by
    apply isIso_homMk_of_isLeftFibration ((ihom (Δ[1] : SSet.{u})).map πU) hLF
    refine isIso_homMk_of_edge_eq (SSet.Edge.id (arrowVertex g'))
      ((SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU))).map
        ((ihom (Δ[1] : SSet.{u})).map πU)) ?_ ?_
    · rw [SSet.Edge.map_edge]
      change (SSet.Edge.id (arrowVertex g')).edge =
        ((ihom (Δ[1] : SSet.{u})).map πU).app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σU))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hσU_bot, hlong, yonedaEquiv_deg_const]
      rfl
    · rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  have hRes := hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_of_arrowRetract
    bU σU hgU_he heU
  rw [hSrcU, edgeOfArrowVertex_arrowVertex] at hRes
  exact hRes

/-- **HTT Proposition 5.2.8.6 (2), left orthogonality.** `^⊥ S` is closed under retracts in
`h(Fun(Δ¹, C))`. -/
theorem isOrthogonal_of_isEdgeRetract_left {C : SSet.{u}} [C.Quasicategory]
    {f' f g : (Δ[1] : SSet.{u}) ⟶ C} (hr : IsEdgeRetract f' f) (hf : IsOrthogonal f g) :
    IsOrthogonal f' g := by
  have : C.op.Quasicategory := quasicategory_op
  rw [← isOrthogonal_op_iff]
  exact isOrthogonal_of_isEdgeRetract_right (isEdgeRetract_op_iff.2 hr) (isOrthogonal_op_iff.2 hf)

/-- **HTT Proposition 5.2.8.6 (2).** `S^⊥` is closed under retracts. -/
theorem mem_rightOrthogonal_of_isEdgeRetract {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {g' g : (Δ[1] : SSet.{u}) ⟶ C}
    (hr : IsEdgeRetract g' g) (hg : g ∈ rightOrthogonal S) :
    g' ∈ rightOrthogonal S :=
  fun f hf ↦ isOrthogonal_of_isEdgeRetract_right hr (hg f hf)

/-- **HTT Proposition 5.2.8.6 (2).** `^⊥ S` is closed under retracts. -/
theorem mem_leftOrthogonal_of_isEdgeRetract {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f' f : (Δ[1] : SSet.{u}) ⟶ C}
    (hr : IsEdgeRetract f' f) (hf : f ∈ leftOrthogonal S) :
    f' ∈ leftOrthogonal S :=
  fun g hg ↦ isOrthogonal_of_isEdgeRetract_left hr (hf g hg)

/-! ### Proposition 5.2.8.6 (5)–(6): stability under pullbacks and pushouts -/

private theorem isLimitDiagram_iff_of_iso_right {K X Y : SSet.{u}} (e : X ≅ Y)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram (f ≫ e.hom) ↔ IsLimitDiagram f := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let p' := p ≫ e.hom
  have hp_eq : p' ≫ e.inv = p := by
    dsimp only [p']; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hEqTo : ∀ {q₁ q₂ : K ⟶ X} (h : q₁ = q₂) {T : SSet.{u}}
      (m : T ⟶ simplicialOvercategory q₁),
      (simplicialOvercategoryHomEquiv q₂ T
        (m ≫ (eqToIso (congrArg simplicialOvercategory h)).hom)).val =
        (simplicialOvercategoryHomEquiv q₁ T m).val := by
    rintro q₁ _ rfl T m; simp
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryPostcomp p e.hom
      inv := simplicialOvercategoryPostcomp p' e.inv ≫
        (eqToIso (congrArg simplicialOvercategory hp_eq)).hom
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [← Category.assoc, hEqTo hp_eq, simplicialOvercategoryHomEquiv_postcomp,
          ← Category.id_comp (simplicialOvercategoryPostcomp p e.hom),
          simplicialOvercategoryHomEquiv_postcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_postcomp, hEqTo hp_eq,
          ← Category.id_comp (simplicialOvercategoryPostcomp p' e.inv),
          simplicialOvercategoryHomEquiv_postcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let c' : (simplicialOvercategory p') _⦋0⦌ := (simplicialOvercategoryVertexEquiv p').symm
    ⟨f ≫ e.hom, (Category.assoc _ _ _).symm⟩
  have hApp : iso.hom.app (op ⦋0⦌) c = c' := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    apply Subtype.ext
    dsimp only [iso, c, c']
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hLim' : ∀ (q : K ⟶ Y) (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom = q),
      IsInfinityLimit (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom)
        ((simplicialOvercategoryVertexEquiv _).symm ⟨f ≫ e.hom, rfl⟩) ↔
      IsInfinityLimit q ((simplicialOvercategoryVertexEquiv q).symm ⟨f ≫ e.hom, hq⟩) := by
    rintro _ rfl; rfl
  change IsInfinityLimit (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom) _ ↔ _
  rw [hLim' p' (Category.assoc _ _ _).symm]
  change IsFinal (simplicialOvercategory p') c' ↔ IsFinal (simplicialOvercategory p) c
  rw [← hApp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso iso⟩
  have h' := h.map_iso iso.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) c
  change iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) c) = c at he
  rwa [Iso.symm_hom, he] at h'

private theorem isLimitDiagram_iff_of_iso_left {K' K X : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f) ↔
      IsLimitDiagram f := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let f' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f
  let p' := simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ f'
  have hp' : e.hom ≫ p = p' := by
    dsimp only [p', f', p]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
      (𝟙 (Δ[0] : SSet.{u})) e.hom).symm
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryRestrict e.hom hp'
      inv := simplicialOvercategoryRestrict e.inv (by rw [← hp', Iso.inv_hom_id_assoc])
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict e.hom hp'),
          simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Category.id_comp, Iso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict e.inv _),
          simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Category.id_comp, Iso.hom_inv_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp] }
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let c' : (simplicialOvercategory p') _⦋0⦌ := (simplicialOvercategoryVertexEquiv p').symm ⟨f', rfl⟩
  have hApp : iso.hom.app (op ⦋0⦌) c = c' := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    apply Subtype.ext
    dsimp only [iso, c, c', f']
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  change IsFinal (simplicialOvercategory p') c' ↔ IsFinal (simplicialOvercategory p) c
  rw [← hApp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso iso⟩
  have h' := h.map_iso iso.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) c
  change iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) c) = c at he
  rwa [Iso.symm_hom, he] at h'

private theorem isColimitDiagram_iff_of_iso_right {K X Y : SSet.{u}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    oppositeCoconeDiagram_postcomp]
  exact isLimitDiagram_iff_of_iso_right (SSet.opFunctor.mapIso e) (oppositeCoconeDiagram f)

private theorem simplicialUndercategoryOpIso_projection {T C : SSet.{u}} (q : T ⟶ C) :
    (simplicialUndercategoryOpIso q).hom ≫ simplicialOvercategoryProjection (SSet.opFunctor.map q) =
      SSet.opFunctor.map (simplicialUndercategoryProjection q) := by
  unfold simplicialUndercategoryOpIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  have h1 : (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv ≫
      simplicialOvercategoryProjection (SSet.opFunctor.map q) =
      LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.opFunctor.map q) := by
    rw [Iso.inv_comp_eq]
    exact (simplicialOvercategoryIsoShared_projection (SSet.opFunctor.map q)).symm
  rw [h1, LeanFormalizations.Quasicategories.joinExtensionsOpIso_projection q,
    ← SSet.opFunctor.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 1.2.13.8 (2), dual ("if" direction for limits).** A map
`f : Δ⁰ ⋆ K ⟶ C_{q/}` is a limit diagram whenever its composite with the projection
`C_{q/} ⟶ C` is a limit diagram. -/
private theorem isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection {K T C : SSet.{u}}
    (q : T ⟶ C)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialUndercategory q)
    (hf : IsLimitDiagram (f ≫ simplicialUndercategoryProjection q)) :
    IsLimitDiagram f := by
  let U := simplicialUndercategory q
  let πU := simplicialUndercategoryProjection q
  let eJoin : simplicialJoin (Δ[0] : SSet.{u}) K.op.op ≅ simplicialJoin (Δ[0] : SSet.{u}) K :=
    simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (Δ[0] : SSet.{u})) (opOpIso K))
  let g : simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ U.op :=
    (opOpIso _).inv ≫
      SSet.opFunctor.map
        ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K.op ⦋0⦌).hom ≫
          eJoin.hom ≫ f ≫ (opOpIso U).inv) ≫ (opOpIso U.op).hom
  have hg_opp : oppositeCoconeDiagram g = eJoin.hom ≫ f ≫ (opOpIso U).inv := by
    unfold oppositeCoconeDiagram g
    have hMap : SSet.opFunctor.map
        ((opOpIso (simplicialJoin K.op (Δ[0] : SSet.{u}))).inv ≫
          SSet.opFunctor.map
            ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K.op ⦋0⦌).hom ≫
              eJoin.hom ≫ f ≫ (opOpIso U).inv) ≫ (opOpIso U.op).hom) =
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K.op ⦋0⦌).hom ≫
          eJoin.hom ≫ f ≫ (opOpIso U).inv := by
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom,
        opOpIso_naturality, ← Category.assoc, ← opFunctor_map_opOpIso_hom,
        ← SSet.opFunctor.map_comp, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
    rw [hMap, Iso.inv_hom_id_assoc]
  have hg_iff : IsColimitDiagram g ↔ IsLimitDiagram f := by
    rw [isColimitDiagram_iff_isLimitDiagram_opposite, hg_opp, ← Category.assoc]
    have h1 := isLimitDiagram_iff_of_iso_right (opOpIso U).symm (eJoin.hom ≫ f)
    rw [Iso.symm_hom] at h1
    rw [h1]
    exact isLimitDiagram_iff_of_iso_left (opOpIso K) f
  apply hg_iff.1
  rw [← isColimitDiagram_iff_of_iso_right (simplicialUndercategoryOpIso q) g]
  apply isColimitDiagram_of_isColimitDiagram_comp_projection (SSet.opFunctor.map q)
  rw [Category.assoc, simplicialUndercategoryOpIso_projection,
    isColimitDiagram_iff_isLimitDiagram_opposite, oppositeCoconeDiagram_postcomp, hg_opp,
    Category.assoc, Category.assoc, ← opOpIso_inv_naturality, ← Category.assoc f,
    ← Category.assoc eJoin.hom]
  have h1 := isLimitDiagram_iff_of_iso_right (opOpIso C).symm (eJoin.hom ≫ (f ≫ πU))
  rw [Iso.symm_hom] at h1
  rw [h1]
  exact (isLimitDiagram_iff_of_iso_left (opOpIso K) (f ≫ πU)).2 hf

/-- If `f : Δ⁰ ⋆ K ⟶ X` is a limit diagram, then for every vertex `b` of `X`, the fiber
restriction `X_{/f} ×_X {b} ⟶ X_{/f|_K} ×_X {b}` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram
    {K X : SSet.{u}}
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (hf : IsLimitDiagram f) (b : (Δ[0] : SSet.{u}) ⟶ X) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := f)
        (r := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f)
        (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl b) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let c' := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  have hLim : LeanFormalizations.Quasicategories.IsLimitCone p c' :=
    (isInfinityLimit_iff_isLimitCone p c).1 hf
  have hc : LeanFormalizations.Quasicategories.overcategoryConeDiagram p c' = f := by
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm c
    let m := v ≫ (simplicialOvercategoryIsoShared p).hom
    let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
      (Δ[0] : SSet.{u}) (Under.mk p)
    let t := e.symm m
    have ht : t.right = (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) v).val :=
      simplicialOvercategoryIsoShared_homEquiv p v
    have hv : (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) v).val = f := by
      dsimp only [v]
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
    have hmt : e t = m := e.apply_symm_apply m
    have hv₀ : (e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = c' :=
      (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.leftJoinExtensions p ↦
        z.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) hmt).trans
        (congrArg ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌))
          (SSet.yonedaEquiv_symm_app_id c))
    have h1 : LeanFormalizations.Quasicategories.overcategoryConeDiagram p c' = c'.right :=
      LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right p c'
    have h2 : c'.right = ((e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right :=
      congrArg Under.Hom.right hv₀.symm
    have h3 : ((e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ 𝟙 K) ≫ t.right :=
      LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right t (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    have h4 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ 𝟙 K) ≫ t.right =
        t.right := by
      rw [Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id]
      exact Category.id_comp t.right
    exact h1.trans (h2.trans (h3.trans (h4.trans (ht.trans hv))))
  have hRlpShared : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K) f) := by
    have hF := (LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection c').1 hLim
    rw [← LeanFormalizations.Quasicategories.iteratedOvercategoryIso_hom_comp_restrict p c'] at hF
    rw [← Category.assoc,
      (MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso,
      (MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso] at hF
    rw [← hc]
    exact hF
  have hRlpOver : trivialKanFibrations
      (simplicialOvercategoryRestrict (p := f) (r := p)
        (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hCmp := simplicialOvercategoryRestrict_isoShared
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) f
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk (simplicialOvercategoryIsoShared f) (simplicialOvercategoryIsoShared p)
        hCmp.symm)).2 hRlpShared
  have outer : IsPullback
      (simplicialOvercategoryFiberRestrict (p := f) (r := p)
        (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl b ≫
        pullback.snd (simplicialOvercategoryProjection p) b)
      (pullback.fst (simplicialOvercategoryProjection f) b)
      b (simplicialOvercategoryRestrict (p := f) (r := p)
        (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl ≫
        simplicialOvercategoryProjection p) := by
    rw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
    exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection f) b).flip
  have hp := outer.of_right
    (simplicialOvercategoryFiberRestrict_fst (p := f) (r := p)
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl b)
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) b).flip
  exact trivialKanFibrations.of_isPullback hp.flip hRlpOver

/-- The inclusion of the first triangle `Δ² ⟶ Δ⁰ ⋆ Λ[2, 2]` is left anodyne. -/
private theorem isLeftAnodyne_cospanConeTriangle :
    IsLeftAnodyne (LeanFormalizations.Quasicategories.cospanConeTriangle.{u} SSet.horn₂₂.ι₀₂) := by
  intro X S p hp
  have hLong : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 3)) p :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_longEdgeTwoSimplex p
      ((isLeftFibration_iff_leftFibrations p).1 hp)
  have hPush := LeanFormalizations.Quasicategories.isPushout_cospanCone.{u}
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq₀ : CommSq (stdSimplex.δ (1 : Fin 3) ≫ f) (stdSimplex.δ (1 : Fin 3)) p
      (LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ g) := by
    refine ⟨?_⟩
    rw [Category.assoc, sq.w, ← Category.assoc, hPush.w, Category.assoc]
  obtain ⟨⟨l₁, hl₁_top, hl₁_bot⟩⟩ := HasLiftingProperty.sq_hasLift sq₀
  let l := hPush.desc f l₁ hl₁_top.symm
  refine ⟨⟨⟨l, hPush.inl_desc _ _ _, ?_⟩⟩⟩
  apply hPush.hom_ext
  · rw [← Category.assoc, hPush.inl_desc, sq.w]
  · rw [← Category.assoc, hPush.inr_desc, hl₁_bot]

private theorem cospanConeProductIso_inl :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom =
      SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
        ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) := by
  have hinl_val : SSet.yonedaEquiv
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.{u}.hom) =
      (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) := by
    set v := SSet.yonedaEquiv
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.{u}.hom)
    have hInj : Function.Injective (cospanConeProductIso.{u}.hom.app (op ⦋0⦌)) := by
      intro x y hxy
      have := congrArg (cospanConeProductIso.{u}.inv.app (op ⦋0⦌)) hxy
      have hx := ConcreteCategory.congr_hom
        (NatTrans.congr_app cospanConeProductIso.{u}.hom_inv_id (op ⦋0⦌)) x
      have hy := ConcreteCategory.congr_hom
        (NatTrans.congr_app cospanConeProductIso.{u}.hom_inv_id (op ⦋0⦌)) y
      exact hx.symm.trans (this.trans hy)
    have hDisj : ∀ (y : (Λ[2, 2] : SSet.{u}) _⦋0⦌),
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2]).app
          (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ≠
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]).app
          (op ⦋0⦌) y := by
      intro y heq
      let π : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶
          (Δ[1] : SSet.{u}) :=
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{u})) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
      have hApp := congrArg (π.app (op ⦋0⦌)) heq
      have hL : π.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2]).app
            (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
          SSet.stdSimplex.obj₀Equiv.symm 0 := by
        change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            π).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = _
        have h1 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            π = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
          dsimp only [π]
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
            Category.id_comp, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        rw [h1]
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hR : π.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]).app
            (op ⦋0⦌) y) =
          SSet.stdSimplex.obj₀Equiv.symm 1 := by
        change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            π).app (op ⦋0⦌) y = _
        have h1 : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            π = stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{u}) ≫
              stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
          dsimp only [π]
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        rw [h1]
        change (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app (op ⦋0⦌)
            ((stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) y) = _
        have hy0 : (stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) y =
            SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
          apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [hy0]
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hL, hR] at hApp
      exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective hApp)
    have hNeq : ∀ (y : (Λ[2, 2] : SSet.{u}) _⦋0⦌),
        v ≠ productSquareCospan.{u}.app (op ⦋0⦌) y := by
      intro y heq
      apply hDisj y
      apply hInj
      have hv : cospanConeProductIso.{u}.hom.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2]).app
            (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = v := rfl
      have hy : cospanConeProductIso.{u}.hom.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]).app
            (op ⦋0⦌) y) = productSquareCospan.{u}.app (op ⦋0⦌) y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app productSquareCospan_eq (op ⦋0⦌)) y
      rw [hv, hy]; exact heq
    have h01 : v ≠ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) := by
      have h := hNeq (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      have hEq : productSquareCospan.{u}.app (op ⦋0⦌)
          (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) := by
        change (SSet.horn₂₂.ι₀₂ ≫ productSquareCospan.{u}).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = _
        rw [productSquareCospan_first]; rfl
      rwa [← hEq]
    have h11 : v ≠ (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 1) := by
      have h := hNeq (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))
      have hEq : productSquareCospan.{u}.app (op ⦋0⦌)
          (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) =
          (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 1) := by
        change (SSet.horn₂₂.ι₀₂ ≫ productSquareCospan.{u}).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 1) = _
        rw [productSquareCospan_first]; rfl
      rwa [← hEq]
    have h10 : v ≠ (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0) := by
      have h := hNeq (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      have hEq : productSquareCospan.{u}.app (op ⦋0⦌)
          (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0) := by
        change (SSet.horn₂₂.ι₁₂ ≫ productSquareCospan.{u}).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = _
        rw [productSquareCospan_second]; rfl
      rwa [← hEq]
    obtain ⟨a, b⟩ := v
    have ha : a = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv a) :=
      (SSet.stdSimplex.obj₀Equiv.symm_apply_apply a).symm
    have hb : b = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv b) :=
      (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm
    generalize SSet.stdSimplex.obj₀Equiv a = ia at ha
    generalize SSet.stdSimplex.obj₀Equiv b = ib at hb
    fin_cases ia <;> fin_cases ib
    · exact Prod.ext ha hb
    · exact (h01 (Prod.ext ha hb)).elim
    · exact (h10 (Prod.ext ha hb)).elim
    · exact (h11 (Prod.ext ha hb)).elim
  apply SSet.yonedaEquiv.injective
  exact hinl_val.trans (SSet.yonedaEquiv_const (X := (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)).symm

/-- **HTT Proposition 5.2.8.6 (5), right orthogonality.** If `F` is a pullback square in an
∞-category `C` (an edge in `Fun(Δ¹, C)` whose coherent square is a limit diagram), and its target
edge is right orthogonal to `f`, then its source edge (the pullback) is also right orthogonal to `f`. -/
theorem isOrthogonal_of_isPullback_right {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hPb : IsLimitDiagram (arrowCoherentSquare F))
    (hg : IsOrthogonal f (edgeOfArrowVertex (edgeTarget F))) :
    IsOrthogonal f (edgeOfArrowVertex (edgeSource F)) := by
  open LeanFormalizations.Quasicategories.KanHomotopyCategory in
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  let bU : (Δ[0] : SSet.{u}) ⟶ U := SSet.const (edgeToUndercategoryVertex f)
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have : ((ihom (Δ[1] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[1] U
  have hLF : IsLeftFibration ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftFibration_ihom_map Δ[1] πU (isLeftFibration_simplicialUndercategoryProjection _)
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop] at hg
  rw [isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop]
  dsimp only at hg ⊢
  intro g'U hg'U
  -- Step 1: Lift `F : Δ[1] ⟶ (ihom Δ[1]).obj C` along the left fibration `(ihom Δ[1]).map πU`
  -- starting at `arrowVertex g'U`.
  have hSq : CommSq (SSet.const (arrowVertex g'U) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj U)
      (stdSimplex.δ (1 : Fin 2)) ((ihom (Δ[1] : SSet.{u})).map πU) F := by
    refine ⟨?_⟩
    rw [SSet.const_comp, arrowVertex_map, hg'U, delta_one_comp_eq_const_edgeSource,
      arrowVertex_edgeOfArrowVertex]
  have : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftAnodyne_delta_one _ hLF
  obtain ⟨⟨FU, hFU_top, hFU_bot⟩⟩ := HasLiftingProperty.sq_hasLift hSq
  have hSrcU : edgeOfArrowVertex (edgeSource FU) = g'U := by
    have hV : edgeSource FU = arrowVertex g'U := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        ← delta_one_comp_eq_const_edgeSource]
      exact hFU_top
    rw [hV, edgeOfArrowVertex_arrowVertex]
  let gU : (Δ[1] : SSet.{u}) ⟶ U := edgeOfArrowVertex (edgeTarget FU)
  have hgU_proj : gU ≫ πU = edgeOfArrowVertex (edgeTarget F) := by
    have hTgt : ((ihom (Δ[1] : SSet.{u})).map πU).app (op ⦋0⦌) (edgeTarget FU) = edgeTarget F := by
      change edgeTarget (FU ≫ (ihom Δ[1]).map πU) = edgeTarget F
      rw [hFU_bot]
    rw [← hTgt]
    unfold gU edgeOfArrowVertex
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
  have hgU_tkf : trivialKanFibrations (cartesianEdgeFiberSquareTop gU bU) := hg gU hgU_proj
  -- Step 2: `arrowCoherentSquare FU` is a limit diagram in `U` (HTT Prop 1.2.13.8 dual).
  let sU : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ U := arrowCoherentSquare FU
  have hsU_proj : sU ≫ πU = arrowCoherentSquare F := by
    change arrowCoherentSquare FU ≫ πU = arrowCoherentSquare F
    rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, Category.assoc, Category.assoc,
      ← MonoidalClosed.uncurry_natural_right, hFU_bot]
  have hsU_lim : IsLimitDiagram sU :=
    isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection _ sU (hsU_proj.symm ▸ hPb)
  -- Step 3: `Fib sU ⟶ Fib cospanU` is a trivial Kan fibration.
  let cospanU : (Λ[2, 2] : SSet.{u}) ⟶ U :=
    simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ sU
  have hLim_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := sU) (r := cospanU)
        (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram sU hsU_lim bU
  -- Identify the two legs of `cospanU`:
  -- leg 1 (`ι₁₂ ≫ cospanU`) is `gU`!
  have hLeg1 : SSet.horn₂₂.ι₁₂ ≫ cospanU = gU := by
    change SSet.horn₂₂.ι₁₂ ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        arrowCoherentSquare FU = gU
    rw [arrowCoherentSquare_eq, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      productSquareCospan_eq, ← Category.assoc, ← Category.assoc, productSquareCospan_second]
    unfold gU edgeOfArrowVertex
    have hSwap : CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSwap]
    have hEnd : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hEnd, Category.assoc, ← MonoidalClosed.uncurry_natural_left,
      delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_symm_zero]
  -- Step 4: By `SSet.horn₂₂.isPushout`, `Fib cospanU ⟶ Fib (ι₀₂ ≫ cospanU)` is a pullback of
  -- `cartesianEdgeFiberSquareTop gU bU`, hence a trivial Kan fibration!
  let botEdge := SSet.horn₂₂.ι₀₂ ≫ cospanU
  have hCospan_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := cospanU) (r := botEdge) SSet.horn₂₂.ι₀₂ rfl bU) := by
    have hEq22 : stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ ≫ cospanU =
        stdSimplex.δ (0 : Fin 2) ≫ botEdge := by
      dsimp only [botEdge]
      rw [← Category.assoc, ← SSet.horn₂₂.isPushout.w, Category.assoc]
    have sq22 := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout SSet.horn₂₂.isPushout
      (rfl : SSet.horn₂₂.ι₀₂ ≫ cospanU = botEdge) rfl rfl hEq22 bU
    have hBotTkf : trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₂.ι₁₂ ≫ cospanU)
          (r := stdSimplex.δ (0 : Fin 2) ≫ botEdge)
          (stdSimplex.δ (0 : Fin 2)) hEq22 bU) := by
      have hfac : simplicialOvercategoryFiberRestrict (p := SSet.horn₂₂.ι₁₂ ≫ cospanU)
          (r := stdSimplex.δ (0 : Fin 2) ≫ botEdge) (stdSimplex.δ (0 : Fin 2)) hEq22 bU =
          cartesianEdgeFiberSquareTop (SSet.horn₂₂.ι₁₂ ≫ cospanU) bU ≫
          (simplicialOvercategoryFiberCongr hEq22 (rfl : bU = bU)).hom := by
        apply simplicialOvercategoryFiber_hom_ext
        rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
          simplicialOvercategoryFiberHomEquiv_restrict_self,
          simplicialOvercategoryFiberHomEquiv_restrict_self]
      rw [hfac]
      refine trivialKanFibrations.comp_mem _ _ ?_ (trivialKanFibrations.of_isIso _)
      rw [hLeg1]; exact hgU_tkf
    exact trivialKanFibrations.of_isPullback sq22.flip hBotTkf
  -- Step 5: Composing gives `Fib sU ⟶ Fib botEdge` is a trivial Kan fibration!
  have hComp_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := sU) (r := botEdge)
        (SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2])
        (Category.assoc _ _ _) bU) := by
    have hfac : simplicialOvercategoryFiberRestrict (p := sU) (r := botEdge)
        (SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2])
        (Category.assoc _ _ _) bU =
        simplicialOvercategoryFiberRestrict (p := sU) (r := cospanU)
          (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]) rfl bU ≫
        simplicialOvercategoryFiberRestrict (p := cospanU) (r := botEdge) SSet.horn₂₂.ι₀₂ rfl bU := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict_self,
        simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
        ← Functor.map_comp, prod_comp, Category.id_comp]
    rw [hfac]
    exact trivialKanFibrations.comp_mem _ _ hLim_tkf hCospan_tkf
  -- Step 6: Look at the left-anodyne inclusion `Λ[2, 1] ↪ Δ[2] ⟶ Δ⁰ ⋆ Λ[2, 2]`.
  let τ : (Δ[2] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] :=
    LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂
  let jHorn : (Λ[2, 1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] :=
    (horn 2 (1 : Fin 3)).ι ≫ τ
  have hjHorn_LA : LeanFormalizations.Quasicategories.leftAnodyneExtensions jHorn := by
    intro X S p hp
    have hpL : IsLeftFibration p := (isLeftFibration_iff_leftFibrations p).2 hp
    have : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p := hpL 1 1 (by decide)
    have : HasLiftingProperty τ p := isLeftAnodyne_cospanConeTriangle p hpL
    infer_instance
  let hornU := jHorn ≫ sU
  have hHorn_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := sU) (r := hornU) jHorn rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne jHorn hjHorn_LA sU bU
  -- Check the two edges of `hornU`:
  -- `ι₁₂ ≫ jHorn = ι₀₂ ≫ simplicialJoinInr Δ[0] Λ[2, 2]` (so `ι₁₂ ≫ hornU = botEdge`),
  -- and `ι₀₁ ≫ hornU = g'U`!
  have hHorn_12 : SSet.horn₂₁.ι₁₂ ≫ jHorn =
      SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] := by
    change SSet.horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ =
      SSet.horn₂₂.ι₀₂ ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]
    rw [← Category.assoc, horn.ι_ι]
    have hδ0 : stdSimplex.δ.{u} (0 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hδ0, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    unfold LeanFormalizations.Quasicategories.cospanConeTriangle
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₀₂) = _
    rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  have hHorn_12_U : SSet.horn₂₁.ι₁₂ ≫ hornU = botEdge := by
    dsimp only [hornU, botEdge, cospanU]
    rw [← Category.assoc, hHorn_12]
    exact Category.assoc _ _ _
  have hHorn_01_U : SSet.horn₂₁.ι₀₁ ≫ hornU = g'U := by
    rw [← hSrcU]
    change SSet.horn₂₁.ι₀₁ ≫ ((horn 2 (1 : Fin 3)).ι ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂) ≫
        arrowCoherentSquare FU = edgeOfArrowVertex (edgeSource FU)
    rw [← Category.assoc, ← Category.assoc, horn.ι_ι, arrowCoherentSquare_eq,
      ← Category.assoc, ← Category.assoc]
    have hTri0 : stdSimplex.δ (2 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
        cospanConeProductIso.{u}.hom =
        CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (𝟙 (Δ[1] : SSet.{u})) := by
      have hv0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
          cospanConeProductIso.{u}.hom =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            cospanConeProductIso.{u}.hom := by
        rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc]
        congr 1
        unfold LeanFormalizations.Quasicategories.cospanConeTriangle
        change (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) = _
        have h12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [h12, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
          Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
          Category.id_comp]
      have hv1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
          cospanConeProductIso.{u}.hom =
          stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ := by
        rw [← productSquareCospan_first, ← Category.assoc (stdSimplex.δ 1), ← productSquareCospan_eq,
          ← Category.assoc, ← Category.assoc, ← Category.assoc]
        congr 1
        have h0 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          simpa only [CosimplicialObject.δ, Functor.map_comp] using
            congrArg stdSimplex.{u}.map (by decide :
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
                SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
        rw [h0, Category.assoc]
        have hδ0 : stdSimplex.δ.{u} (0 : Fin 3) =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
        rw [hδ0, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        unfold LeanFormalizations.Quasicategories.cospanConeTriangle
        change stdSimplex.δ (1 : Fin 2) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₀₂) = _
        rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          ← Category.assoc]
      -- A 1-simplex in `Δ[1] ⊗ Δ[1]` is uniquely determined by its two vertices `δ 1` and `δ 0`!
      have hEq1 : ∀ (u v : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
          stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ v →
          stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) ≫ v → u = v := by
        intro u v h1 h0
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k
        · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h1
          rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general,
            yonedaEquiv_stdSimplex_map_comp_general] at h
          exact h
        · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h0
          rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general,
            yonedaEquiv_stdSimplex_map_comp_general] at h
          exact h
      have hinl_eq : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.{u}.hom =
          SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
            ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) := by
        exact cospanConeProductIso_inl
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        apply hEq1
        · rw [← Category.assoc, hv0, hinl_eq]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · rw [← Category.assoc, hv1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      · rw [lift_snd]
        apply hEq1
        · rw [← Category.assoc, hv0, hinl_eq]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · rw [← Category.assoc, hv1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [Category.assoc (stdSimplex.δ (2 : Fin 3)), hTri0]
    unfold edgeOfArrowVertex
    have hSwap : CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSwap]
    have hEnd : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hEnd, Category.assoc, ← MonoidalClosed.uncurry_natural_left,
      delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_symm_zero]
  -- Step 7: In `KanHomotopyCategory`, conclude `classOf (cartesianEdgeFiberSquareTop g'U bU)` is an iso!
  have hIsoOfTkf : ∀ {A B : SSet.{u}} (qA : A ⟶ U) (qB : B ⟶ U)
      (m : simplicialOvercategoryFiber qA bU ⟶ simplicialOvercategoryFiber qB bU),
      trivialKanFibrations m →
      IsIso (classOf (X := fiberKan bU qA) (Y := fiberKan bU qB) m) := fun qA qB m hm ↦ by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hm
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hm)
  have hIsoComp := hIsoOfTkf sU botEdge _ hComp_tkf
  have hIsoHorn := hIsoOfTkf sU hornU _ hHorn_tkf
  have hTri : simplicialOvercategoryFiberRestrict (p := sU) (r := botEdge)
      (SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2])
      (Category.assoc _ _ _) bU =
      simplicialOvercategoryFiberRestrict (p := sU) (r := hornU) jHorn rfl bU ≫
      simplicialOvercategoryFiberRestrict (p := hornU) (r := botEdge) SSet.horn₂₁.ι₁₂ hHorn_12_U bU := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp, hHorn_12]
  have hIso12 : IsIso (classOf (X := fiberKan bU hornU) (Y := fiberKan bU botEdge)
      (simplicialOvercategoryFiberRestrict (p := hornU) (r := botEdge) SSet.horn₂₁.ι₁₂ hHorn_12_U bU)) := by
    have : IsIso (classOf (X := fiberKan bU sU) (Y := fiberKan bU hornU)
        (simplicialOvercategoryFiberRestrict (p := sU) (r := hornU) jHorn rfl bU) ≫
        classOf (X := fiberKan bU hornU) (Y := fiberKan bU botEdge)
        (simplicialOvercategoryFiberRestrict (p := hornU) (r := botEdge) SSet.horn₂₁.ι₁₂ hHorn_12_U bU)) := by
      rw [← classOf_comp, ← hTri]; exact hIsoComp
    exact IsIso.of_isIso_comp_left
      (classOf (X := fiberKan bU sU) (Y := fiberKan bU hornU)
        (simplicialOvercategoryFiberRestrict (p := sU) (r := hornU) jHorn rfl bU)) _
  -- Step 8: Pullback square on `SSet.horn₂₁.isPushout`!
  have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ hornU =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU := by
    rw [← Category.assoc, SSet.horn₂₁.isPushout.w, Category.assoc]
  have sq21 := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout SSet.horn₂₁.isPushout
    (rfl : SSet.horn₂₁.ι₀₁ ≫ hornU = SSet.horn₂₁.ι₀₁ ≫ hornU) rfl hTgtEq rfl bU
  have hRight_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₁₂ ≫ hornU)
        (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
        (stdSimplex.δ (1 : Fin 2)) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2)) LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
      (SSet.horn₂₁.ι₁₂ ≫ hornU) bU
  have hLeft_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₀₁ ≫ hornU)
        SSet.horn₂₁.ι₀₁ rfl bU) :=
    trivialKanFibrations.of_isPullback sq21.flip hRight_tkf
  have hIsoRight := hIsoOfTkf (SSet.horn₂₁.ι₁₂ ≫ hornU)
    (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU) _ hRight_tkf
  have hIsoLeft := hIsoOfTkf hornU (SSet.horn₂₁.ι₀₁ ≫ hornU) _ hLeft_tkf
  have hIso12' : IsIso (classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU))
      (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₁₂ ≫ hornU)
        SSet.horn₂₁.ι₁₂ rfl bU)) := by
    have hfac : simplicialOvercategoryFiberRestrict (p := hornU) (r := botEdge)
        SSet.horn₂₁.ι₁₂ hHorn_12_U bU =
        simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₁₂ ≫ hornU)
          SSet.horn₂₁.ι₁₂ rfl bU ≫
        (simplicialOvercategoryFiberCongr hHorn_12_U (rfl : bU = bU)).hom := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict_self,
        simplicialOvercategoryFiberHomEquiv_restrict_self]
    have := isIso_classOf_fiberCongr bU hHorn_12_U
    have : IsIso (classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU))
        (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₁₂ ≫ hornU)
          SSet.horn₂₁.ι₁₂ rfl bU) ≫
        classOf (X := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU)) (Y := fiberKan bU botEdge)
          (simplicialOvercategoryFiberCongr hHorn_12_U (rfl : bU = bU)).hom) := by
      rw [← classOf_comp, ← hfac]; exact hIso12
    exact IsIso.of_isIso_comp_right _
      (classOf (X := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU)) (Y := fiberKan bU botEdge)
        (simplicialOvercategoryFiberCongr hHorn_12_U (rfl : bU = bU)).hom)
  have hBotIso : IsIso (classOf (X := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
      (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
      (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₀₁ ≫ hornU)
        (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
        (stdSimplex.δ (0 : Fin 2)) hTgtEq bU)) := by
    have hSqClass : classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₀₁ ≫ hornU)
            SSet.horn₂₁.ι₀₁ rfl bU) ≫
        classOf (X := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
          (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₀₁ ≫ hornU)
            (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
            (stdSimplex.δ (0 : Fin 2)) hTgtEq bU) =
        classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₁₂ ≫ hornU)
            SSet.horn₂₁.ι₁₂ rfl bU) ≫
        classOf (X := fiberKan bU (SSet.horn₂₁.ι₁₂ ≫ hornU))
          (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₁₂ ≫ hornU)
            (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
            (stdSimplex.δ (1 : Fin 2)) rfl bU) := by
      rw [← classOf_comp, ← classOf_comp]; congr 1
      exact sq21.w
    have : IsIso (classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₀₁ ≫ hornU)
            SSet.horn₂₁.ι₀₁ rfl bU) ≫
        classOf (X := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
          (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
          (simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₀₁ ≫ hornU)
            (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
            (stdSimplex.δ (0 : Fin 2)) hTgtEq bU)) := by
      rw [hSqClass]; infer_instance
    exact IsIso.of_isIso_comp_left
      (classOf (X := fiberKan bU hornU) (Y := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
        (simplicialOvercategoryFiberRestrict (p := hornU) (r := SSet.horn₂₁.ι₀₁ ≫ hornU)
          SSet.horn₂₁.ι₀₁ rfl bU)) _
  -- Transport `hBotIso` across `hHorn_01_U : SSet.horn₂₁.ι₀₁ ≫ hornU = g'U`!
  have hBotFac : simplicialOvercategoryFiberRestrict (p := SSet.horn₂₁.ι₀₁ ≫ hornU)
      (r := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU)
      (stdSimplex.δ (0 : Fin 2)) hTgtEq bU =
      cartesianEdgeFiberSquareTop (SSet.horn₂₁.ι₀₁ ≫ hornU) bU ≫
      (simplicialOvercategoryFiberCongr hTgtEq (rfl : bU = bU)).hom := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_restrict_self,
      simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hTopIso : IsIso (classOf (X := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
      (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ hornU))
      (cartesianEdgeFiberSquareTop (SSet.horn₂₁.ι₀₁ ≫ hornU) bU)) := by
    have := isIso_classOf_fiberCongr bU hTgtEq
    have : IsIso (classOf (X := fiberKan bU (SSet.horn₂₁.ι₀₁ ≫ hornU))
        (Y := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ hornU))
        (cartesianEdgeFiberSquareTop (SSet.horn₂₁.ι₀₁ ≫ hornU) bU) ≫
        classOf (X := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ hornU))
          (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
          (simplicialOvercategoryFiberCongr hTgtEq (rfl : bU = bU)).hom) := by
      rw [← classOf_comp, ← hBotFac]; exact hBotIso
    exact IsIso.of_isIso_comp_right _
      (classOf (X := fiberKan bU (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁ ≫ hornU))
        (Y := fiberKan bU (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂ ≫ hornU))
        (simplicialOvercategoryFiberCongr hTgtEq (rfl : bU = bU)).hom)
  have hRes := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hTopIso
  rw [hHorn_01_U] at hRes
  exact hRes

/-- **HTT Proposition 5.2.8.6 (5).** `S^⊥` is closed under pullbacks. -/
theorem mem_rightOrthogonal_of_isPullback {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hPb : IsLimitDiagram (arrowCoherentSquare F))
    (hg : edgeOfArrowVertex (edgeTarget F) ∈ rightOrthogonal S) :
    edgeOfArrowVertex (edgeSource F) ∈ rightOrthogonal S :=
  fun f hf ↦ isOrthogonal_of_isPullback_right hPb (hg f hf)

/-- The coherent square of an edge in `Fun(Δ¹, X)` viewed as a cocone under the span `Λ[2, 0]`. -/
@[expose]
def arrowCoherentPushoutSquare {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X :=
  LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv ≫ arrowCoherentSquare F

/-- Canonical isomorphism `Λ[2, 2] ≅ Λ[2, 0]ᵒᵖ` reversing the two legs. -/
private theorem isPushout_horn₂₀_op :
    IsPushout (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2))
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map SSet.horn₂₀.ι₀₂)
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map SSet.horn₂₀.ι₀₁) := by
  let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hOpPush := (SSet.opFunctor.{u}.map_isPushout SSet.horn₂₀.isPushout).flip
  have hδ0 : SSet.opFunctor.map (stdSimplex.δ.{u} (1 : Fin 2)) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ (0 : Fin 2))
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
    rw [hrev] at h
    rw [← Iso.eq_comp_inv, Category.assoc]
    change _ = (SSet.stdSimplex.opIso ⦋0⦌).hom ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv
    rw [h, Iso.hom_inv_id_assoc]
    rfl
  refine hOpPush.of_iso (SSet.stdSimplex.opIso ⦋0⦌) (SSet.stdSimplex.opIso ⦋1⦌)
    (SSet.stdSimplex.opIso ⦋1⦌) (Iso.refl _) hδ0 hδ0 ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]

private def horn₂₂OpIso : (Λ[2, 2] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{u}).op :=
  SSet.horn₂₂.isPushout.isoIsPushout _ _ isPushout_horn₂₀_op

private theorem horn₂₂OpIso_ι₀₂ :
    SSet.horn₂₂.ι₀₂ ≫ horn₂₂OpIso.{u}.hom =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map SSet.horn₂₀.ι₀₂ :=
  SSet.horn₂₂.isPushout.inl_isoIsPushout_hom _ _ isPushout_horn₂₀_op

private theorem horn₂₂OpIso_ι₁₂ :
    SSet.horn₂₂.ι₁₂ ≫ horn₂₂OpIso.{u}.hom =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map SSet.horn₂₀.ι₀₁ :=
  SSet.horn₂₂.isPushout.inr_isoIsPushout_hom _ _ isPushout_horn₂₀_op

private theorem op_simplicialJoinStdIso_10 :
    (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (Δ[1] : SSet.{u}) ⦋0⦌).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) := by
  -- Transport to an equality of maps `Δ[2] ⟶ Δ[2]` via `(simplicialJoinStdIso 0 1).hom`,
  -- then check on the 3 vertices `0, 1, 2`!
  have : IsIso (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom)) :=
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (Iso.refl (Δ[0] : SSet.{u})) (SSet.stdSimplex.opIso ⦋1⦌))).isIso_hom
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom)).1
  have hRHS : ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv)) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom =
      𝟙 (Δ[2] : SSet.{u}) := by
    rw [Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  rw [hRHS]
  set φ : (Δ[2] : SSet.{u}) ⟶ Δ[2] :=
    ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (Δ[1] : SSet.{u}) ⦋0⦌).hom) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom
  -- Check `δ 0 ≫ φ = δ 0` (vertices 1, 2) and `δ 1 ≫ δ 2 ≫ φ = δ 1 ≫ δ 2` (vertex 0)!
  have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ φ = stdSimplex.δ (0 : Fin 3) := by
    dsimp only [φ]
    have hδ0 : stdSimplex.δ.{u} (0 : Fin 3) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (2 : Fin 3)) := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (0 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) =
          SimplexCategory.δ (2 : Fin 3) := by ext i; fin_cases i <;> rfl
      rw [hrev] at h; exact h
    have hδ2 : stdSimplex.δ.{u} (2 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hδ0' : stdSimplex.δ.{u} (0 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hδ0]
    simp only [Category.assoc]
    rw [← Category.assoc (SSet.opFunctor.map (stdSimplex.δ (2 : Fin 3))), ← SSet.opFunctor.map_comp,
      hδ2, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
      Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl _ _)),
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hδ0']
  have hVert0 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ φ =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    dsimp only [φ]
    have h0 : (stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
        (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i; rfl
      rw [hrev] at h
      simpa only [CosimplicialObject.δ, Functor.map_comp] using h
    have hinr : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have hinl : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h0]
    simp only [Category.assoc]
    rw [← Category.assoc (SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3))),
      ← SSet.opFunctor.map_comp, hinr,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc,
      Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)),
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free,
      ← Category.assoc (SSet.stdSimplex.opIso ⦋0⦌).inv, Iso.inv_hom_id_assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, hinl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k
  · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) hVert0
    rw [← Category.assoc, Category.assoc, CosimplicialObject.δ, CosimplicialObject.δ,
      ← stdSimplex.map_comp, yonedaEquiv_stdSimplex_map_comp_general] at h
    exact h
  · have h := congrArg (fun (m : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ↦ SSet.yonedaEquiv m 0) hFace0
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general] at h
    exact h
  · have h := congrArg (fun (m : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ↦ SSet.yonedaEquiv m 1) hFace0
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- **Duality of pullback and pushout squares:** an arrow morphism `F` in `C` is a pushout square
if and only if its opposite `edgeOp F ≫ (arrowOpIso C).hom` is a pullback square in `Cᵒᵖ`. -/
private theorem isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op
    {C : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsColimitDiagram (arrowCoherentPushoutSquare F) ↔
      IsLimitDiagram (arrowCoherentSquare (edgeOp F ≫ (arrowOpIso C).hom)) := by
  let FOp : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op :=
    edgeOp F ≫ (arrowOpIso C).hom
  rw [isColimitDiagram_iff_isLimitDiagram_opposite]
  rw [← isLimitDiagram_iff_of_iso_left horn₂₂OpIso (oppositeCoconeDiagram (arrowCoherentPushoutSquare F))]
  suffices hEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂OpIso.hom) ≫
      oppositeCoconeDiagram (arrowCoherentPushoutSquare F) = arrowCoherentSquare FOp by
    rw [hEq]
  -- Compute `MonoidalClosed.uncurry FOp`:
  have hUncurryOp : MonoidalClosed.uncurry FOp =
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        (opProdIso Δ[1] Δ[1]).inv ≫ SSet.opFunctor.map (MonoidalClosed.uncurry F) := by
    dsimp only [FOp]
    rw [arrowOpIso_hom_eval]
    dsimp only [arrowOpToFun]
    rw [MonoidalClosed.uncurry_curry]
    have hOpF : SSet.opFunctor.map (edgeOp F) ≫ (opOpIso ((ihom (Δ[1] : SSet.{u})).obj C)).hom =
        SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ (opOpIso Δ[1]).hom ≫ F := by
      unfold edgeOp
      rw [SSet.opFunctor.map_comp, Category.assoc, opOpIso_naturality]
    rw [hOpF, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    have hW1 : (Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv =
        𝟙 (Δ[1] : SSet.{u}) ⊗ₘ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv := rfl
    have hW2 : (Δ[1] : SSet.{u}) ◁ (opOpIso (Δ[1] : SSet.{u})).hom =
        𝟙 (Δ[1] : SSet.{u}) ⊗ₘ (opOpIso (Δ[1] : SSet.{u})).hom := rfl
    rw [hW1, hW2, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      ← Category.assoc (opProdIso _ _).inv, ← opProdIso_inv_naturality,
      Category.assoc, ← Category.assoc (opProdIso _ _).inv, ← opProdIso_inv_naturality]
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, SSet.opFunctor.map_id,
      Category.comp_id]
    have h1 : (opOpIso (Δ[1] : SSet.{u})).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        SSet.opFunctor.map (opOpIso (Δ[1] : SSet.{u})).hom =
        (SSet.stdSimplex.opIso ⦋1⦌).inv := by
      rw [opFunctor_map_opOpIso_hom, opOpIso_naturality, Iso.inv_hom_id_assoc]
    rw [Category.assoc (opOpIso (Δ[1] : SSet.{u})).inv, h1, Category.assoc]
  have hSwapOp : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
      (opProdIso Δ[1] Δ[1]).inv =
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
      (opProdIso Δ[1] Δ[1]).inv ≫ SSet.opFunctor.map (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc]
    congr 1
  -- Helper: check `cospanConeTriangle leg ≫ (𝟙 Δ[0] ⋆ horn₂₂OpIso.hom) ≫ (oppositeUnderJoinSimplexIso _ _).inv`!
  have hSpanNat : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (leg' : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]),
      leg' ≫ horn₂₂OpIso.{u}.hom = (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map leg →
      LeanFormalizations.Quasicategories.cospanConeTriangle leg' ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂OpIso.hom) ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Λ[2, 0] ⦋0⦌).inv =
      (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.spanCoconeTriangle leg) := by
    intro leg leg' hleg
    rw [← Category.assoc, Iso.comp_inv_eq]
    unfold LeanFormalizations.Quasicategories.cospanConeTriangle
      LeanFormalizations.Quasicategories.spanCoconeTriangle
    change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg')) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ horn₂₂OpIso.hom) =
      (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
        SSet.opFunctor.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (leg ×ₘ 𝟙 Δ[0])) ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Λ[2, 0] ⦋0⦌).hom
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hleg,
      SSet.opFunctor.map_comp, Category.assoc]
    have hNat : SSet.opFunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (leg ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Λ[2, 0] ⦋0⦌).hom =
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[1] ⦋0⦌).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map leg) := by
      have hInv : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map leg) ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Λ[2, 0] ⦋0⦌).inv =
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[1] ⦋0⦌).inv ≫
          SSet.opFunctor.map
            (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (leg ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
        let X : SSet.{u} := LeanFormalizations.Quasicategories.simplicialJoin Λ[2, 0] Δ[0]
        let p : (Λ[2, 0] : SSet.{u}) ⟶ X :=
          LeanFormalizations.Quasicategories.simplicialJoinInl Λ[2, 0] Δ[0]
        let u : (LeanFormalizations.Quasicategories.joinExtensions p) _⦋0⦌ :=
          Under.homMk (𝟙 X) (Category.comp_id p)
        let s : (LeanFormalizations.Quasicategories.joinExtensions p).op _⦋0⦌ :=
          SSet.opObjEquiv.symm u
        have hr := congrArg (fun f ↦ (f.app (op ⦋0⦌) s).right)
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso_restrict leg p)
        have hEqToHom : ∀ {A B : SSet.{u}} {q₁ q₂ : A ⟶ B} (hq : q₁ = q₂)
            (t : (LeanFormalizations.Quasicategories.leftJoinExtensions q₁) _⦋0⦌),
            (ConcreteCategory.hom
              ((eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq)).app
                (op ⦋0⦌)) t).right = t.right := by
          intro A B q₁ q₂ hq t; subst hq; rfl
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
          LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right] at hr
        rw [hEqToHom (SSet.opFunctor.map_comp leg p).symm] at hr
        change (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[1] ⦋0⦌).inv ≫
            SSet.opFunctor.map (LeanFormalizations.Quasicategories.restrictJoinUnderLeft leg p
              (SSet.opObjEquiv s)).right =
          (LeanFormalizations.Quasicategories.restrictJoinUnderRight
            (SSet.opFunctor.map leg) (SSet.opFunctor.map p)
            ((LeanFormalizations.Quasicategories.joinExtensionsOpIso p).hom.app (op ⦋0⦌) s)).right at hr
        simp only [LeanFormalizations.Quasicategories.restrictJoinUnderLeft,
          LeanFormalizations.Quasicategories.restrictJoinUnderRight,
          LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right,
          s, u, Equiv.apply_symm_apply, Under.homMk_right] at hr
        rw [Category.comp_id, SSet.opFunctor.map_id, Category.comp_id] at hr
        exact hr.symm
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← hInv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hNat, ← Category.assoc (SSet.opFunctor.map _), ← Category.assoc (SSet.stdSimplex.opIso ⦋2⦌).inv,
      op_simplicialJoinStdIso_10, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  -- Helper: check the two 2-simplices in `Δ[1] ⊗ Δ[1]` are reversed into each other!
  have hTriRev : ∀ (i₀ i₁ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
      (hswap : (i₀ = SSet.horn₂₂.ι₀₂ ∧ i₁ = SSet.horn₂₂.ι₁₂) ∨
               (i₀ = SSet.horn₂₂.ι₁₂ ∧ i₁ = SSet.horn₂₂.ι₀₂)),
      (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.cospanConeTriangle i₁ ≫
          cospanConeProductIso.{u}.hom) =
      LeanFormalizations.Quasicategories.cospanConeTriangle i₀ ≫
        cospanConeProductIso.{u}.hom ≫
        ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        (opProdIso Δ[1] Δ[1]).inv := by
    intro i₀ i₁ hswap
    -- Postcompose with `(opProdIso Δ[1] Δ[1]).hom ≫ ((opIso ⦋1⦌).hom ⊗ₘ (opIso ⦋1⦌).hom)` to land in `Δ[1] ⊗ Δ[1]`,
    -- then check the 3 vertices `0, 1, 2` in each coordinate `fst`, `snd`!
    apply (cancel_mono ((opProdIso (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      ((SSet.stdSimplex.opIso ⦋1⦌).hom ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom))).1
    have hRHS : (LeanFormalizations.Quasicategories.cospanConeTriangle i₀ ≫
        cospanConeProductIso.{u}.hom ≫
        ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        (opProdIso Δ[1] Δ[1]).inv) ≫
        (opProdIso Δ[1] Δ[1]).hom ≫
        ((SSet.stdSimplex.opIso ⦋1⦌).hom ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) =
        LeanFormalizations.Quasicategories.cospanConeTriangle i₀ ≫ cospanConeProductIso.{u}.hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
    rw [hRHS]
    -- Helper: two maps `u, v : Δ[2] ⟶ Δ[1]` are equal iff they agree on the 3 vertices `v0, v1, v2`!
    let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)
    let v1 : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
    let v2 : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
    have hEq2 : ∀ (u v : (Δ[2] : SSet.{u}) ⟶ Δ[1]),
        v0 ≫ u = v0 ≫ v → v1 ≫ u = v1 ≫ v → v2 ≫ u = v2 ≫ v → u = v := by
      intro u v h0 h1 h2
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k
      · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h0
        dsimp only [v0] at h
        rw [CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp,
          yonedaEquiv_stdSimplex_map_comp_general, yonedaEquiv_stdSimplex_map_comp_general] at h
        exact h
      · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h1
        dsimp only [v1] at h
        rw [CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp,
          yonedaEquiv_stdSimplex_map_comp_general, yonedaEquiv_stdSimplex_map_comp_general] at h
        exact h
      · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h2
        dsimp only [v2] at h
        rw [CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp,
          yonedaEquiv_stdSimplex_map_comp_general, yonedaEquiv_stdSimplex_map_comp_general] at h
        exact h
    -- Evaluate `v0, v1, v2` on `cospanConeTriangle leg ≫ cospanConeProductIso.hom`:
    have hv0_tri : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]),
        v0 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom =
          SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
            ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) := fun leg ↦ by
      rw [← cospanConeProductIso_inl, ← Category.assoc]
      congr 1
      unfold LeanFormalizations.Quasicategories.cospanConeTriangle
      change v0 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) = _
      have h12 : v0 = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [h12, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
        Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        Category.id_comp]
    have hv12_tri : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) (j : Fin 2),
        (stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin 3)) ≫
          LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom =
          stdSimplex.δ j ≫ leg ≫ productSquareCospan.{u} := fun leg j ↦ by
      rw [← productSquareCospan_eq, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ j)]
      have hδ0 : stdSimplex.δ.{u} (0 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [hδ0, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      unfold LeanFormalizations.Quasicategories.cospanConeTriangle
      change (stdSimplex.δ j ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg)) ≫
          cospanConeProductIso.{u}.hom = _
      rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc]
      rfl
    have hv1_tri : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]),
        v1 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom =
          stdSimplex.δ (1 : Fin 2) ≫ leg ≫ productSquareCospan.{u} := fun leg ↦
      hv12_tri leg 1
    have hv2_tri : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]),
        v2 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom =
          stdSimplex.δ (0 : Fin 2) ≫ leg ≫ productSquareCospan.{u} := fun leg ↦
      hv12_tri leg 0
    have hv0_tri' : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) {Z : SSet.{u}}
        (k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z),
        v0 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom ≫ k =
          SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
            ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) ≫ k := fun leg _ k ↦ by
      rw [← Category.assoc, ← Category.assoc, Category.assoc v0, hv0_tri]
    have hv1_tri' : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) {Z : SSet.{u}}
        (k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z),
        v1 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom ≫ k =
          stdSimplex.δ (1 : Fin 2) ≫ leg ≫ productSquareCospan.{u} ≫ k := fun leg _ k ↦ by
      rw [← Category.assoc, ← Category.assoc, Category.assoc v1, hv1_tri, Category.assoc,
        Category.assoc]
    have hv2_tri' : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) {Z : SSet.{u}}
        (k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z),
        v2 ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫
          cospanConeProductIso.{u}.hom ≫ k =
          stdSimplex.δ (0 : Fin 2) ≫ leg ≫ productSquareCospan.{u} ≫ k := fun leg _ k ↦ by
      rw [← Category.assoc, ← Category.assoc, Category.assoc v2, hv2_tri, Category.assoc,
        Category.assoc]
    -- Helper: how `v0, v1, v2` pass through `(opIso ⦋2⦌).inv`:
    have hv0_op : v0 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map v2 := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i; rfl
      rw [hrev] at h; simpa only [v0, v2, CosimplicialObject.δ, Functor.map_comp] using h
    have hv1_op : v1 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map v1 := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i; rfl
      rw [hrev] at h; simpa only [v1, CosimplicialObject.δ, Functor.map_comp] using h
    have hv2_op : v2 ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map v0 := by
      have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i; rfl
      rw [hrev] at h; simpa only [v0, v2, CosimplicialObject.δ, Functor.map_comp] using h
    -- Helper: `(opIso ⦋0⦌).inv ≫ opFunctor.map (const (a, b)) ≫ (opProdIso _ _).hom ≫ ((opIso ⦋1⦌).hom ⊗ₘ (opIso ⦋1⦌).hom)`:
    have hProjFst : (opProdIso (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        ((SSet.stdSimplex.opIso ⦋1⦌).hom ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
        fst (Δ[1] : SSet.{u}) Δ[1] =
        SSet.opFunctor.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom := by
      rw [tensorHom_fst, opProdIso, lift_fst_assoc]
    have hProjSnd : (opProdIso (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        ((SSet.stdSimplex.opIso ⦋1⦌).hom ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
        snd (Δ[1] : SSet.{u}) Δ[1] =
        SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) Δ[1]) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom := by
      rw [tensorHom_snd, opProdIso, lift_snd_assoc]
    have hOpPt : ∀ (a : Fin 2), (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm a)) ≫
        (SSet.stdSimplex.opIso ⦋1⦌).hom =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 - a)) := fun a ↦ by
      fin_cases a
      · change (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
        have h0 : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = stdSimplex.δ.{u} (1 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        have h1 : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = stdSimplex.δ.{u} (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [h0, h1]
        have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
          (SimplexCategory.δ (0 : Fin 2))
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
            SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
        rw [hrev] at h
        change (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · change (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
        have h0 : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = stdSimplex.δ.{u} (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        have h1 : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = stdSimplex.δ.{u} (1 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [h0, h1]
        have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
          (SimplexCategory.δ (1 : Fin 2))
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
            SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
        rw [hrev] at h
        change (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply CartesianMonoidalCategory.hom_ext
      · apply hEq2
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v0, hv0_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v2), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v2, Category.assoc v2, hv2_tri SSet.horn₂₂.ι₁₂, productSquareCospan_second,
            hv0_tri' SSet.horn₂₂.ι₀₂]
          have hL : (stdSimplex.δ (0 : Fin 2) ≫
              CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
                (𝟙 (Δ[1] : SSet.{u}))) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            rw [Category.assoc, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext
            intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v1, hv1_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v1), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v1, Category.assoc v1, hv1_tri SSet.horn₂₂.ι₁₂, productSquareCospan_second,
            hv1_tri' SSet.horn₂₂.ι₀₂, ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
          have hL : (stdSimplex.δ (1 : Fin 2) ≫
              CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
                (𝟙 (Δ[1] : SSet.{u}))) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            rw [Category.assoc, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext
            intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v2, hv2_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v0), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v0, Category.assoc v0, hv0_tri SSet.horn₂₂.ι₁₂,
            hv2_tri' SSet.horn₂₂.ι₀₂, ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
          have hL : (SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
              ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ _) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      · apply hEq2
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v0, hv0_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v2), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v2, Category.assoc v2, hv2_tri SSet.horn₂₂.ι₁₂, productSquareCospan_second,
            hv0_tri' SSet.horn₂₂.ι₀₂]
          have hL : (stdSimplex.δ (0 : Fin 2) ≫
              CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
                (𝟙 (Δ[1] : SSet.{u}))) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            rw [Category.assoc, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext
            intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v1, hv1_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v1), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v1, Category.assoc v1, hv1_tri SSet.horn₂₂.ι₁₂, productSquareCospan_second,
            hv1_tri' SSet.horn₂₂.ι₀₂, ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
          have hL : (stdSimplex.δ (1 : Fin 2) ≫
              CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
                (𝟙 (Δ[1] : SSet.{u}))) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            rw [Category.assoc, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext
            intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v2, hv2_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v0), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v0, Category.assoc v0, hv0_tri SSet.horn₂₂.ι₁₂,
            hv2_tri' SSet.horn₂₂.ι₀₂, ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
          have hL : (SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
              ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ _) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · apply hEq2
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v0, hv0_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v2), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v2, Category.assoc v2, hv2_tri SSet.horn₂₂.ι₀₂, productSquareCospan_first,
            hv0_tri' SSet.horn₂₂.ι₁₂]
          have hL : (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v1, hv1_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v1), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v1, Category.assoc v1, hv1_tri SSet.horn₂₂.ι₀₂, productSquareCospan_first,
            hv1_tri' SSet.horn₂₂.ι₁₂, ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
          have hL : (stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjFst, ← Category.assoc v2, hv2_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v0), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v0, Category.assoc v0, hv0_tri SSet.horn₂₂.ι₀₂,
            hv2_tri' SSet.horn₂₂.ι₁₂, ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
          have hL : (SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
              ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ _) ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      · apply hEq2
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v0, hv0_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v2), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v2, Category.assoc v2, hv2_tri SSet.horn₂₂.ι₀₂, productSquareCospan_first,
            hv0_tri' SSet.horn₂₂.ι₁₂]
          have hL : (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v1, hv1_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v1), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v1, Category.assoc v1, hv1_tri SSet.horn₂₂.ι₀₂, productSquareCospan_first,
            hv1_tri' SSet.horn₂₂.ι₁₂, ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
          have hL : (stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 1]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · simp only [Category.assoc]
          rw [hProjSnd, ← Category.assoc v2, hv2_op, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map v0), ← SSet.opFunctor.map_comp,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
            ← Category.assoc v0, Category.assoc v0, hv0_tri SSet.horn₂₂.ι₀₂,
            hv2_tri' SSet.horn₂₂.ι₁₂, ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
          have hL : (SSet.const ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
              ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ _) ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [hL, hOpPt 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  -- Now finish `hEq` using `isPushout_cospanCone.hom_ext` on the two triangles!
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · unfold oppositeCoconeDiagram arrowCoherentPushoutSquare
    rw [← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _),
      ← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _ ≫ _),
      Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _),
      hSpanNat SSet.horn₂₀.ι₀₂ SSet.horn₂₂.ι₀₂ horn₂₂OpIso_ι₀₂,
      Category.assoc, ← SSet.opFunctor.map_comp,
      ← LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_second_triangle,
      Category.assoc, Iso.hom_inv_id_assoc, arrowCoherentSquare_eq, arrowCoherentSquare_eq,
      hUncurryOp, ← Category.assoc ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ _),
      ← Category.assoc (β_ (Δ[1] : SSet.{u}) Δ[1]).hom, hSwapOp,
      ← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _)]
    rw [SSet.opFunctor.map_comp, ← Category.assoc (SSet.stdSimplex.opIso ⦋2⦌).inv,
      hTriRev SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₁₂ (Or.inl ⟨rfl, rfl⟩)]
    simp only [Category.assoc, SSet.opFunctor.map_comp]
  · unfold oppositeCoconeDiagram arrowCoherentPushoutSquare
    rw [← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _),
      ← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _ ≫ _),
      Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _),
      hSpanNat SSet.horn₂₀.ι₀₁ SSet.horn₂₂.ι₁₂ horn₂₂OpIso_ι₁₂,
      Category.assoc, ← SSet.opFunctor.map_comp,
      ← LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_first_triangle,
      Category.assoc, Iso.hom_inv_id_assoc, arrowCoherentSquare_eq, arrowCoherentSquare_eq,
      hUncurryOp, ← Category.assoc ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ _),
      ← Category.assoc (β_ (Δ[1] : SSet.{u}) Δ[1]).hom, hSwapOp,
      ← Category.assoc (LeanFormalizations.Quasicategories.cospanConeTriangle _)]
    rw [SSet.opFunctor.map_comp, ← Category.assoc (SSet.stdSimplex.opIso ⦋2⦌).inv,
      hTriRev SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₀₂ (Or.inr ⟨rfl, rfl⟩)]
    simp only [Category.assoc, SSet.opFunctor.map_comp]

/-- **HTT Proposition 5.2.8.6 (6), left orthogonality.** If `F` is a pushout square in an
∞-category `C` (an edge in `Fun(Δ¹, C)` whose coherent pushout square is a colimit diagram),
and its source edge is left orthogonal to `g`, then its target edge (the pushout) is also
left orthogonal to `g`. -/
theorem isOrthogonal_of_isPushout_left {C : SSet.{u}} [C.Quasicategory]
    {g : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hPo : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hf : IsOrthogonal (edgeOfArrowVertex (edgeSource F)) g) :
    IsOrthogonal (edgeOfArrowVertex (edgeTarget F)) g := by
  have : C.op.Quasicategory := quasicategory_op
  let FOp : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op :=
    edgeOp F ≫ (arrowOpIso C).hom
  have hSrcOp : edgeOfArrowVertex (edgeSource FOp) = edgeOp (edgeOfArrowVertex (edgeTarget F)) := by
    have hv : edgeSource FOp = arrowVertex (edgeOp (edgeOfArrowVertex (edgeTarget F))) := by
      dsimp only [FOp]
      change (arrowOpIso C).hom.app (op ⦋0⦌) (edgeSource (edgeOp F)) = _
      rw [edgeOp_source]
      have h1 := arrowOpIso_hom_arrowVertex (edgeOfArrowVertex (edgeTarget F))
      rwa [arrowVertex_edgeOfArrowVertex] at h1
    rw [hv, edgeOfArrowVertex_arrowVertex]
  have hTgtOp : edgeOfArrowVertex (edgeTarget FOp) = edgeOp (edgeOfArrowVertex (edgeSource F)) := by
    have hv : edgeTarget FOp = arrowVertex (edgeOp (edgeOfArrowVertex (edgeSource F))) := by
      dsimp only [FOp]
      change (arrowOpIso C).hom.app (op ⦋0⦌) (edgeTarget (edgeOp F)) = _
      rw [edgeOp_target]
      have h1 := arrowOpIso_hom_arrowVertex (edgeOfArrowVertex (edgeSource F))
      rwa [arrowVertex_edgeOfArrowVertex] at h1
    rw [hv, edgeOfArrowVertex_arrowVertex]
  rw [← isOrthogonal_op_iff, ← hSrcOp]
  refine isOrthogonal_of_isPullback_right
    ((isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op F).1 hPo) ?_
  rw [hTgtOp]
  exact isOrthogonal_op_iff.2 hf

/-- **HTT Proposition 5.2.8.6 (6).** `^⊥ S` is closed under pushouts. -/
theorem mem_leftOrthogonal_of_isPushout {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hPo : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hf : edgeOfArrowVertex (edgeSource F) ∈ leftOrthogonal S) :
    edgeOfArrowVertex (edgeTarget F) ∈ leftOrthogonal S :=
  fun g hg ↦ isOrthogonal_of_isPushout_left hPo (hf g hg)

/-! ### Proposition 5.2.8.6 (7)–(8): stability under limits and colimits -/

/-- For a Kan complex `X`, `X ⟶ ⊤_ SSet` is a trivial Kan fibration iff it becomes an isomorphism
in the Kan homotopy category. -/
private theorem trivialKanFibrations_terminal_from_iff_isIso_toKanHomotopyCategory
    (X : SSet.{u}) [X.KanComplex] :
    trivialKanFibrations (terminal.from X) ↔
      IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (terminal.from X)) := by
  have : (⊤_ SSet.{u}).KanComplex :=
    ⟨fun _ _ _ _ ↦ ⟨fun {_ _} _ ↦ ⟨⟨⟨terminal.from _, terminal.hom_ext _ _,
      terminal.hom_ext _ _⟩⟩⟩⟩⟩
  constructor
  · intro h
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan
      (terminal.from X)).2 (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h)
  · intro hIso
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
      (terminal.from X) hIso

/-- Equivalences preserve strong finality in a quasicategory. -/
private theorem isFinal_iff_of_isEquivalenceEdge {B : SSet.{u}} [B.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ B} (he : IsEquivalenceEdge e) :
    IsFinal B (edgeSource e) ↔ IsFinal B (edgeTarget e) := by
  open LeanFormalizations.Quasicategories in
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace,
    isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun x ↦ ?_
  let xPt : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  have : (simplicialOvercategoryFiber e xPt).KanComplex := kanComplex_simplicialOvercategoryFiber e xPt
  have : (rightMappingSpace x (edgeSource e)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (SSet.const (edgeSource e)) xPt
  have : (rightMappingSpace x (edgeTarget e)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (SSet.const (edgeTarget e)) xPt
  have hr0_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := e) (r := SSet.const (edgeSource e))
        (stdSimplex.δ (1 : Fin 2)) (delta_one_comp_eq_const_edgeSource e) xPt) := by
    apply Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_of_leftAnodyne
    have hd1 : stdSimplex.δ.{u} (1 : Fin 2) = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hd1]
    exact Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex 1
  have hr1_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := e) (r := SSet.const (edgeTarget e))
        (stdSimplex.δ (0 : Fin 2)) (delta_zero_comp_eq_const_edgeTarget e) xPt) := by
    have h1 := (isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 he) xPt
    exact Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_congr rfl
      (delta_zero_comp_eq_const_edgeTarget e) rfl rfl (delta_zero_comp_eq_const_edgeTarget e) xPt h1
  let r0 : simplicialOvercategoryFiber e xPt ⟶ rightMappingSpace x (edgeSource e) :=
    simplicialOvercategoryFiberRestrict (p := e) (r := SSet.const (edgeSource e))
      (stdSimplex.δ (1 : Fin 2)) (delta_one_comp_eq_const_edgeSource e) xPt
  let r1 : simplicialOvercategoryFiber e xPt ⟶ rightMappingSpace x (edgeTarget e) :=
    simplicialOvercategoryFiberRestrict (p := e) (r := SSet.const (edgeTarget e))
      (stdSimplex.δ (0 : Fin 2)) (delta_zero_comp_eq_const_edgeTarget e) xPt
  have hr0_iso : IsIso (toKanHomotopyCategory.map r0) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr0_tkf
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan r0).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms r0 hr0_tkf)
  have hr1_iso : IsIso (toKanHomotopyCategory.map r1) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr1_tkf
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan r1).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms r1 hr1_tkf)
  rw [trivialKanFibrations_terminal_from_iff_isIso_toKanHomotopyCategory,
    trivialKanFibrations_terminal_from_iff_isIso_toKanHomotopyCategory]
  have hfac0 : toKanHomotopyCategory.map r0 ≫
      toKanHomotopyCategory.map (terminal.from (rightMappingSpace x (edgeSource e))) =
      toKanHomotopyCategory.map (terminal.from (simplicialOvercategoryFiber e xPt)) := by
    rw [← toKanHomotopyCategory.map_comp]; congr 1; exact terminal.hom_ext _ _
  have hfac1 : toKanHomotopyCategory.map r1 ≫
      toKanHomotopyCategory.map (terminal.from (rightMappingSpace x (edgeTarget e))) =
      toKanHomotopyCategory.map (terminal.from (simplicialOvercategoryFiber e xPt)) := by
    rw [← toKanHomotopyCategory.map_comp]; congr 1; exact terminal.hom_ext _ _
  constructor
  · intro h0
    have hMid : IsIso (toKanHomotopyCategory.map (terminal.from (simplicialOvercategoryFiber e xPt))) := by
      rw [← hfac0]; exact inferInstance
    rw [← hfac1] at hMid
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map r1) _
  · intro h1
    have hMid : IsIso (toKanHomotopyCategory.map (terminal.from (simplicialOvercategoryFiber e xPt))) := by
      rw [← hfac1]; exact inferInstance
    rw [← hfac0] at hMid
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map r0) _

/-- Limits in the arrow ∞-category `Fun(Δ¹, C)` are computed pointwise when `C` admits `K`-indexed
limits: both endpoint evaluations `q ≫ ev₀` and `q ≫ ev₁` of a limit diagram `q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)`
are limit diagrams in `C`. -/
private theorem isLimitDiagram_eval_of_isLimitDiagram_arrow {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q) (i : Fin 2) :
    IsLimitDiagram (q ≫ LeanFormalizations.Quasicategories.arrowEndpoint C i) := by
  open LeanFormalizations.Quasicategories in
  let p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  obtain ⟨q'Raw, hq'_inrRaw, hq'_0, hq'_1, hq'_lim⟩ :=
    Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow (K := K) (C := C) hLim p
  let q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C := q'Raw
  have hq'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p := hq'_inrRaw
  let vq : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let vq' : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q', hq'_inr⟩
  have hvq : IsFinal (simplicialOvercategory p) vq := hq
  have hvq' : IsFinal (simplicialOvercategory p) vq' := by
    have hEq : ∀ (r : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (hr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q' = r),
        IsFinal (simplicialOvercategory (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q'))
          ((simplicialOvercategoryVertexEquiv _).symm ⟨q', rfl⟩) →
        IsFinal (simplicialOvercategory r) ((simplicialOvercategoryVertexEquiv r).symm ⟨q', hr⟩) := by
      rintro _ rfl h; exact h
    exact hEq p hq'_inr hq'_lim
  obtain ⟨e, e', σ, τ, hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ :=
    Chapter5.ArrowLimits.exists_homotopyEquiv_of_isFinal hvq hvq'
  let F : simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ arrowEndpoint C i) :=
    simplicialOvercategoryPostcomp p (arrowEndpoint C i)
  let Z := simplicialOvercategory (p ≫ arrowEndpoint C i)
  have : Z.Quasicategory := quasicategory_simplicialOvercategory _
  let eF : (Δ[1] : SSet.{u}) ⟶ Z := e ≫ F
  have hSrcE : edgeSource e = vq := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← delta_one_comp_eq_const_edgeSource,
      ← hσ2, ← Category.assoc]
    have h12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h12, Category.assoc, hσ1, SSet.comp_const]
  have hTgtE : edgeTarget e = vq' := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← delta_zero_comp_eq_const_edgeTarget,
      ← hτ0, ← Category.assoc]
    have h00 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h00, Category.assoc, hτ1, SSet.comp_const]
  have hSrcE' : edgeSource e' = vq' := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← delta_one_comp_eq_const_edgeSource,
      ← hτ2, ← Category.assoc]
    have h12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h12, Category.assoc, hτ1, SSet.comp_const]
  have hTgtE' : edgeTarget e' = vq := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← delta_zero_comp_eq_const_edgeTarget,
      ← hσ0, ← Category.assoc]
    have h00 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h00, Category.assoc, hσ1, SSet.comp_const]
  have heF_equiv : IsEquivalenceEdge eF := by
    have hδFace : ∀ (s : (Δ[2] : SSet.{u}) ⟶ Z) (j : Fin 3),
        SSet.yonedaEquiv (stdSimplex.δ j ≫ s) = Z.δ j (SSet.yonedaEquiv s) := fun s j ↦
      yonedaEquiv_stdSimplex_map_comp_general (SimplexCategory.δ j) s
    rw [IsEquivalenceEdge, isIso_homMk_iff_nonempty_invStruct]
    let eEdge := SSet.Edge.mk' (SSet.yonedaEquiv eF)
    let e'Edge : Z.Edge (Z.δ (0 : Fin 2) (SSet.yonedaEquiv eF))
        (Z.δ (1 : Fin 2) (SSet.yonedaEquiv eF)) :=
      { edge := SSet.yonedaEquiv (e' ≫ F)
        src_eq := by
          change Z.δ (1 : Fin 2) (SSet.yonedaEquiv (e' ≫ F)) = _
          rw [← edgeSource_eq_d1, ← edgeTarget_eq_d0]
          change F.app (op ⦋0⦌) (edgeSource e') = F.app (op ⦋0⦌) (edgeTarget e)
          rw [hSrcE', hTgtE]
        tgt_eq := by
          change Z.δ (0 : Fin 2) (SSet.yonedaEquiv (e' ≫ F)) = _
          rw [← edgeTarget_eq_d0, ← edgeSource_eq_d1]
          change F.app (op ⦋0⦌) (edgeTarget e') = F.app (op ⦋0⦌) (edgeSource e)
          rw [hTgtE', hSrcE] }
    refine ⟨⟨e'Edge, ?_, ?_⟩⟩
    · refine ⟨SSet.yonedaEquiv (σ ≫ F), ?_, ?_, ?_⟩
      · change Z.δ (2 : Fin 3) (SSet.yonedaEquiv (σ ≫ F)) = SSet.yonedaEquiv eF
        rw [← hδFace (σ ≫ F) 2, ← Category.assoc, hσ2]
      · change Z.δ (0 : Fin 3) (SSet.yonedaEquiv (σ ≫ F)) = SSet.yonedaEquiv (e' ≫ F)
        rw [← hδFace (σ ≫ F) 0, ← Category.assoc, hσ0]
      · change Z.δ (1 : Fin 3) (SSet.yonedaEquiv (σ ≫ F)) =
          Z.σ (0 : Fin 1) (Z.δ (1 : Fin 2) (SSet.yonedaEquiv eF))
        rw [← hδFace (σ ≫ F) 1, ← Category.assoc, hσ1, SSet.const_comp, ← edgeSource_eq_d1,
          ← yonedaEquiv_deg_const]
        congr 1
        rw [SSet.comp_const]
        change SSet.const (F.app (op ⦋0⦌) vq) = SSet.const (F.app (op ⦋0⦌) (edgeSource e))
        rw [hSrcE]
    · refine ⟨SSet.yonedaEquiv (τ ≫ F), ?_, ?_, ?_⟩
      · change Z.δ (2 : Fin 3) (SSet.yonedaEquiv (τ ≫ F)) = SSet.yonedaEquiv (e' ≫ F)
        rw [← hδFace (τ ≫ F) 2, ← Category.assoc, hτ2]
      · change Z.δ (0 : Fin 3) (SSet.yonedaEquiv (τ ≫ F)) = SSet.yonedaEquiv eF
        rw [← hδFace (τ ≫ F) 0, ← Category.assoc, hτ0]
      · change Z.δ (1 : Fin 3) (SSet.yonedaEquiv (τ ≫ F)) =
          Z.σ (0 : Fin 1) (Z.δ (0 : Fin 2) (SSet.yonedaEquiv eF))
        rw [← hδFace (τ ≫ F) 1, ← Category.assoc, hτ1, SSet.const_comp, ← edgeTarget_eq_d0,
          ← yonedaEquiv_deg_const]
        congr 1
        rw [SSet.comp_const]
        change SSet.const (F.app (op ⦋0⦌) vq') = SSet.const (F.app (op ⦋0⦌) (edgeTarget e))
        rw [hTgtE]
  have hFin_iff := isFinal_iff_of_isEquivalenceEdge heF_equiv
  have hMapV : ∀ (r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (hr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r = p),
      F.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩) =
        (simplicialOvercategoryVertexEquiv (p ≫ arrowEndpoint C i)).symm
          ⟨r ≫ arrowEndpoint C i, by rw [← Category.assoc, hr]⟩ := by
    intro r hr
    apply (simplicialOvercategoryVertexEquiv (p ≫ arrowEndpoint C i)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [F]
    rw [simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hSrcEF : edgeSource eF =
      (simplicialOvercategoryVertexEquiv (p ≫ arrowEndpoint C i)).symm
        ⟨q ≫ arrowEndpoint C i, (Category.assoc _ _ _).symm⟩ := by
    change F.app (op ⦋0⦌) (edgeSource e) = _
    rw [hSrcE]
    exact hMapV q rfl
  have hTgtEF : edgeTarget eF =
      (simplicialOvercategoryVertexEquiv (p ≫ arrowEndpoint C i)).symm
        ⟨q' ≫ arrowEndpoint C i, by rw [← Category.assoc, hq'_inr]⟩ := by
    change F.app (op ⦋0⦌) (edgeTarget e) = _
    rw [hTgtE]
    exact hMapV q' hq'_inr
  have hEqFin : ∀ (r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (b : K ⟶ C)
      (hb : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r = b),
      IsLimitDiagram r ↔
        IsFinal (simplicialOvercategory b) ((simplicialOvercategoryVertexEquiv b).symm ⟨r, hb⟩) := by
    rintro r _ rfl; rfl
  rw [hEqFin (q ≫ arrowEndpoint C i) (p ≫ arrowEndpoint C i) (Category.assoc _ _ _).symm,
    ← hSrcEF, hFin_iff, hTgtEF, ← hEqFin (q' ≫ arrowEndpoint C i) (p ≫ arrowEndpoint C i)
      (by rw [← Category.assoc, hq'_inr])]
  fin_cases i
  · exact hq'_0
  · exact hq'_1

/-- **HTT Proposition 5.2.8.6 (8), right orthogonality.** If an ∞-category `C` admits `K`-indexed
limits and `q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)` is a limit diagram whose diagram vertices `q(x)` (for
`x ∈ K₀`) are all right orthogonal to `f`, then the cone-point edge `q(0)` is also right
orthogonal to `f`. -/
theorem isOrthogonal_of_isLimitDiagram_right {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q)
    (hg : ∀ x : K _⦋0⦌, IsOrthogonal f
      (edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)))) :
    IsOrthogonal f
      (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
  open LeanFormalizations.Quasicategories in
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  let bU : (Δ[0] : SSet.{u}) ⟶ U := SSet.const (edgeToUndercategoryVertex f)
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have : ((ihom (Δ[1] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[1] U
  have hLF : IsLeftFibration ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftFibration_ihom_map Δ[1] πU (isLeftFibration_simplicialUndercategoryProjection _)
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  dsimp only
  intro gInfU hgInfU
  -- Step 1: Lift `q` along the left fibration `(ihom Δ¹).map πU` starting at `arrowVertex gInfU`.
  have hSq : CommSq (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj U)
      (simplicialJoinInl (Δ[0] : SSet.{u}) K) ((ihom (Δ[1] : SSet.{u})).map πU) q := by
    refine ⟨?_⟩
    rw [SSet.const_comp, arrowVertex_map, hgInfU, arrowVertex_edgeOfArrowVertex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    congr 1
    exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌))
      (by apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hLift : HasLiftingProperty (simplicialJoinInl (Δ[0] : SSet.{u}) K)
      ((ihom (Δ[1] : SSet.{u})).map πU) :=
    (leftAnodyneExtensions_simplicialJoinInl_point K) _
      ((isLeftFibration_iff_leftFibrations _).1 hLF)
  obtain ⟨⟨qU, hqU_inl, hqU_proj⟩⟩ := hLift.sq_hasLift hSq
  -- Step 2: Both endpoint cones `qU ≫ ev₀` and `qU ≫ ev₁` are limit diagrams in `U`.
  have hqU_ev : ∀ i : Fin 2, IsLimitDiagram (qU ≫ arrowEndpoint U i) := fun i ↦ by
    have hProj : (qU ≫ arrowEndpoint U i) ≫ πU = q ≫ arrowEndpoint C i := by
      rw [← MonoidalClosed.curry_uncurry qU, curry_arrowEndpoint, ← MonoidalClosed.curry_uncurry q,
        curry_arrowEndpoint, Category.assoc, ← MonoidalClosed.uncurry_natural_right, hqU_proj]
    exact isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection _ (qU ≫ arrowEndpoint U i)
      (hProj.symm ▸ isLimitDiagram_eval_of_isLimitDiagram_arrow hLim hq i)
  have hqU0 : IsLimitDiagram (qU ≫ arrowEndpoint U 0) := hqU_ev 0
  have hqU1 : IsLimitDiagram (qU ≫ arrowEndpoint U 1) := hqU_ev 1
  -- Step 3: `HU := (intervalProdConeIso K).hom ≫ uncurry qU` is a limit diagram in `U`.
  let qU' : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj U := qU
  let HU : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ⟶ U :=
    (Chapter5.ArrowLimits.intervalProdConeIso K).hom ≫ MonoidalClosed.uncurry qU'
  have hHU : IsLimitDiagram (HU : simplicialJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ⟶ U) :=
    (Chapter5.ArrowLimits.isLimitDiagram_intervalCone_iff qU' hqU1).2 hqU0
  -- Step 4: Set up the base diagrams and compatibility identities.
  let dU : Chapter5.ArrowLimits.coneCylBase K ⟶ U :=
    Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ≫ HU
  let pU : (Δ[1] : SSet.{u}) ⊗ K ⟶ U :=
    MonoidalClosed.uncurry (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ qU')
  let q1U : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ U := qU' ≫ arrowEndpoint U 1
  let p1U : K ⟶ U := Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ q1U
  let inlC : (Δ[1] : SSet.{u}) ⊗ K ⟶ Chapter5.ArrowLimits.coneCylBase K :=
    pushout.inl (leftCylinderEndpoint 1 K) (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
  let inrC : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ Chapter5.ArrowLimits.coneCylBase K :=
    pushout.inr (leftCylinderEndpoint 1 K) (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
  have hdU_inl : inlC ≫ dU = pU := by
    dsimp only [inlC, dU, HU, pU]
    have h := congrArg (pushout.inl (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inl_desc] at h
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pushout.inl _ _), h,
      MonoidalClosed.uncurry_natural_left]
  have hdU_inr : inrC ≫ dU = q1U := by
    dsimp only [inrC, dU, HU, q1U]
    have h := congrArg (pushout.inr (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pushout.inr _ _), h,
      ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hpU_one : leftCylinderEndpoint 1 K ≫ pU = p1U := by
    rw [← hdU_inl, ← Category.assoc, pushout.condition, Category.assoc, hdU_inr]
  let ePt : (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])
      inv := fst (Δ[1] : SSet.{u}) Δ[0]
      hom_inv_id := lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hPt1 : leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) = stdSimplex.δ (0 : Fin 2) ≫ ePt.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, leftCylinderEndpoint, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hq1U_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ q1U =
      stdSimplex.δ (0 : Fin 2) ≫ gInfU := by
    dsimp only [q1U]
    rw [← Category.assoc]
    have hqU'_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ qU' =
        SSet.const (arrowVertex gInfU) := hqU_inl
    rw [hqU'_inl, ← MonoidalClosed.curry_uncurry (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ _),
      curry_arrowEndpoint, hPt1, Category.assoc]
    have hEv : ePt.hom ≫ MonoidalClosed.uncurry (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ _) =
        gInfU := by
      rw [← SSet.yonedaEquiv_symm_zero (X := (ihom (Δ[1] : SSet.{u})).obj U)]
      exact edgeOfArrowVertex_arrowVertex gInfU
    rw [hEv]
  let ιg : (Δ[1] : SSet.{u}) ⟶ Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) :=
    ePt.hom ≫ ((Δ[1] : SSet.{u}) ◁ Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) ≫
      (Chapter5.ArrowLimits.intervalProdConeIso K).inv
  have hιg_HU : ιg ≫ HU = gInfU := by
    dsimp only [ιg, HU]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalClosed.uncurry_natural_left]
    have hqU'_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ qU' =
        SSet.const (arrowVertex gInfU) := hqU_inl
    rw [hqU'_inl, ← SSet.yonedaEquiv_symm_zero (X := (ihom (Δ[1] : SSet.{u})).obj U)]
    exact edgeOfArrowVertex_arrowVertex gInfU
  have hιg_d0 : stdSimplex.δ (0 : Fin 2) ≫ ιg =
      Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ inrC ≫
        Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) := by
    apply (cancel_mono (Chapter5.ArrowLimits.intervalProdConeIso K).hom).1
    dsimp only [ιg, inrC]
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Category.assoc]
    have h := congrArg (pushout.inr (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h
    rw [h, ← Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, hPt1, Category.assoc]
  -- Step 5: Every restriction arrow in the fiber diagram is a trivial Kan fibration!
  have h1_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := HU) (r := dU)
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K)) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram HU hHU bU
  have h4_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := q1U) (r := p1U)
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram q1U hqU1 bU
  have h2_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := dU) (r := pU) inlC hdU_inl bU) := by
    have hPo := IsPushout.of_hasPushout (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
    have hPb := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPo
      (p := dU) (pB := pU) (pD := q1U) (pA := p1U) hdU_inl hdU_inr hpU_one rfl bU
    exact trivialKanFibrations.of_isPullback hPb.flip h4_tkf
  have h3_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := pU) (r := p1U)
        (leftCylinderEndpoint 1 K) hpU_one bU) := by
    have hRaw := Chapter5.ArrowLimits.trivialKanFibrations_fiberIntervalRestrict bU pU (by
      intro x
      let gxU : (Δ[1] : SSet.{u}) ⟶ U :=
        edgeOfArrowVertex (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
      have hgxU_proj : gxU ≫ πU =
          edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) := by
        have hV : ((ihom (Δ[1] : SSet.{u})).map πU).app (op ⦋0⦌)
            (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) =
            q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hqU_proj (op ⦋0⦌))
            ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)
        rw [← hV]
        dsimp only [gxU, edgeOfArrowVertex]
        rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
      have hOrth : trivialKanFibrations (cartesianEdgeFiberSquareTop gxU bU) :=
        (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 (hg x)) gxU hgxU_proj
      have hComp : ePt.hom ≫ ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU = gxU := by
        dsimp only [pU, gxU, edgeOfArrowVertex]
        rw [← MonoidalClosed.uncurry_natural_left]
        have hConst : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫
            Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ qU' =
            SSet.const (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) := by
          rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
          rfl
        rw [hConst, SSet.yonedaEquiv_symm_zero]
      let eTop : simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU) bU ≅
          simplicialOvercategoryFiber gxU bU :=
        { hom := simplicialOvercategoryFiberRestrict ePt.hom hComp bU
          inv := simplicialOvercategoryFiberRestrict ePt.inv
            (by rw [← hComp, Iso.inv_hom_id_assoc]) bU
          hom_inv_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ hComp
              (by rw [← hComp, Iso.inv_hom_id_assoc]) (by rw [Iso.inv_hom_id, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr ePt.inv_hom_id _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU)
          inv_hom_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ (by rw [← hComp, Iso.inv_hom_id_assoc]) hComp
              (by rw [Iso.hom_inv_id, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr ePt.hom_inv_id _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU) }
      have hBotEq : SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU =
          stdSimplex.δ (0 : Fin 2) ≫ gxU := by
        rw [← hComp, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), ← hPt1, ← Category.assoc,
          ← Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc]
      let eBot : simplicialOvercategoryFiber (SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU) bU ≅
          simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gxU) bU :=
        { hom := simplicialOvercategoryFiberRestrict (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp, hBotEq]) bU
          inv := simplicialOvercategoryFiberRestrict (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp, ← hBotEq]) bU
          hom_inv_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU)
          inv_hom_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU) }
      have hSqIso : Arrow.mk (simplicialOvercategoryFiberRestrict
            (p := ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU)
            (r := SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU)
            (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
            (by rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc]) bU) ≅
          Arrow.mk (cartesianEdgeFiberSquareTop gxU bU) := by
        refine Arrow.isoMk eTop eBot ?_
        dsimp only [eTop, eBot, cartesianEdgeFiberSquareTop, Arrow.mk_hom]
        rw [Chapter5.ArrowLimits.fiberRestrict_comp (stdSimplex.δ (0 : Fin 2)) ePt.hom hComp rfl
            (by rw [Category.assoc, hComp]) bU,
          Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
            (by rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc])
            (by rw [Category.id_comp, hBotEq])
            (by rw [Category.id_comp, ← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality,
              Category.assoc, hBotEq]) bU]
        exact Chapter5.ArrowLimits.fiberRestrict_congr (by rw [Category.id_comp, hPt1]) _ _ bU
      exact (trivialKanFibrations.arrow_mk_iso_iff hSqIso).2 hOrth)
    exact Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_congr rfl hpU_one rfl rfl hpU_one bU hRaw
  have h5_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := q1U) (r := stdSimplex.δ (0 : Fin 2) ≫ gInfU)
        (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) hq1U_inl bU) :=
    Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_simplicialJoinInl_point K) hq1U_inl bU
  have h6_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := HU) (r := gInfU) ιg hιg_HU bU) := by
    apply Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_of_leftAnodyne _ _ hιg_HU bU
    have : IsIso ePt.hom := Iso.isIso_hom ePt
    refine leftFibrations.llp.comp_mem _ _ (fun _ _ _ _ ↦ inferInstance) ?_
    refine leftFibrations.llp.comp_mem _ _ ?_ (fun _ _ _ _ ↦ inferInstance)
    intro _ _ p hp
    exact isLeftAnodyne_whiskerLeft (Δ[1] : SSet.{u}) (simplicialJoinInl (Δ[0] : SSet.{u}) K)
      (fun _ _ q hq ↦ leftAnodyneExtensions_simplicialJoinInl_point K q
        ((isLeftFibration_iff_leftFibrations q).1 hq))
      p ((isLeftFibration_iff_leftFibrations p).2 hp)
  -- Step 6: 2-out-of-3 in `KanHomotopyCategory` yields `cartesianEdgeFiberSquareTop gInfU bU`!
  have : (simplicialOvercategoryFiber HU bU).KanComplex := kanComplex_simplicialOvercategoryFiber HU bU
  have : (simplicialOvercategoryFiber dU bU).KanComplex := kanComplex_simplicialOvercategoryFiber dU bU
  have : (simplicialOvercategoryFiber pU bU).KanComplex := kanComplex_simplicialOvercategoryFiber pU bU
  have : (simplicialOvercategoryFiber q1U bU).KanComplex := kanComplex_simplicialOvercategoryFiber q1U bU
  have : (simplicialOvercategoryFiber p1U bU).KanComplex := kanComplex_simplicialOvercategoryFiber p1U bU
  have : (simplicialOvercategoryFiber gInfU bU).KanComplex := kanComplex_simplicialOvercategoryFiber gInfU bU
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gInfU) bU).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gInfU) bU
  have mkIso : ∀ {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (m : X ⟶ Y),
      trivialKanFibrations m → IsIso (toKanHomotopyCategory.map m) := fun m hm ↦ by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hm
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan m).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms m hm)
  let f1 := simplicialOvercategoryFiberRestrict (p := HU) (r := dU)
    (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K)) rfl bU
  let f2 := simplicialOvercategoryFiberRestrict (p := dU) (r := pU) inlC hdU_inl bU
  let f3 := simplicialOvercategoryFiberRestrict (p := pU) (r := p1U)
    (leftCylinderEndpoint 1 K) hpU_one bU
  let f4 := simplicialOvercategoryFiberRestrict (p := q1U) (r := p1U)
    (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) rfl bU
  let f5 := simplicialOvercategoryFiberRestrict (p := q1U) (r := stdSimplex.δ (0 : Fin 2) ≫ gInfU)
    (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) hq1U_inl bU
  let f6 := simplicialOvercategoryFiberRestrict (p := HU) (r := gInfU) ιg hιg_HU bU
  let fInr := simplicialOvercategoryFiberRestrict (p := dU) (r := q1U) inrC hdU_inr bU
  have : IsIso (toKanHomotopyCategory.map f1) := mkIso f1 h1_tkf
  have : IsIso (toKanHomotopyCategory.map f2) := mkIso f2 h2_tkf
  have : IsIso (toKanHomotopyCategory.map f3) := mkIso f3 h3_tkf
  have : IsIso (toKanHomotopyCategory.map f4) := mkIso f4 h4_tkf
  have : IsIso (toKanHomotopyCategory.map f5) := mkIso f5 h5_tkf
  have : IsIso (toKanHomotopyCategory.map f6) := mkIso f6 h6_tkf
  have hSqBot : f2 ≫ f3 = fInr ≫ f4 := by
    dsimp only [f2, f3, fInr, f4, inlC, inrC]
    rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ hdU_inl hpU_one (by rw [Category.assoc, hdU_inl, hpU_one]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp _ _ hdU_inr rfl (by rw [Category.assoc, hdU_inr]) bU]
    exact Chapter5.ArrowLimits.fiberRestrict_congr pushout.condition _ _ bU
  have : IsIso (toKanHomotopyCategory.map fInr) := by
    have hComp : IsIso (toKanHomotopyCategory.map fInr ≫ toKanHomotopyCategory.map f4) := by
      rw [← toKanHomotopyCategory.map_comp, ← hSqBot, toKanHomotopyCategory.map_comp]
      exact inferInstance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map f4)
  have hSqTop : f6 ≫ cartesianEdgeFiberSquareTop gInfU bU = f1 ≫ fInr ≫ f5 := by
    dsimp only [f6, f1, fInr, f5, cartesianEdgeFiberSquareTop]
    rw [Chapter5.ArrowLimits.fiberRestrict_comp (stdSimplex.δ (0 : Fin 2)) ιg hιg_HU rfl
        (by rw [Category.assoc, hιg_HU]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K)
        inrC hdU_inr hq1U_inl (by rw [Category.assoc, hdU_inr, hq1U_inl]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp _
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K))
        rfl (by rw [Category.assoc, hdU_inr, hq1U_inl])
        (by rw [Category.assoc, Category.assoc, hdU_inr, hq1U_inl]) bU]
    exact Chapter5.ArrowLimits.fiberRestrict_congr (by rw [hιg_d0, Category.assoc]) _ _ bU
  have hTopIso : IsIso (toKanHomotopyCategory.map (cartesianEdgeFiberSquareTop gInfU bU)) := by
    have hComp : IsIso (toKanHomotopyCategory.map f6 ≫
        toKanHomotopyCategory.map (cartesianEdgeFiberSquareTop gInfU bU)) := by
      rw [← toKanHomotopyCategory.map_comp, hSqTop, toKanHomotopyCategory.map_comp,
        toKanHomotopyCategory.map_comp]
      exact inferInstance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f6) _
  have : Fibration (cartesianEdgeFiberSquareTop gInfU bU) :=
    fibration_of_rightFibrations_of_kanComplex
      (cartesianEdgeFiberSquareTop gInfU bU)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl bU))
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
    (cartesianEdgeFiberSquareTop gInfU bU) hTopIso

/-- **HTT Proposition 5.2.8.6 (8).** If `C` admits `K`-indexed limits, then `S^⊥` is closed under
`K`-indexed limits in `Fun(Δ¹, C)`. -/
theorem mem_rightOrthogonal_of_isLimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q)
    (hg : ∀ x : K _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) ∈
        rightOrthogonal S) :
    edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∈
      rightOrthogonal S :=
  fun f hf ↦ isOrthogonal_of_isLimitDiagram_right hLim hq (fun x ↦ hg x f hf)

/-- **HTT Proposition 5.2.8.6 (7), left orthogonality.** If an ∞-category `C` admits `K`-indexed
colimits and `q : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` is a colimit diagram whose diagram vertices `q(x)` (for
`x ∈ K₀`) are all left orthogonal to `g`, then the cocone-point edge `q(0)` is also left
orthogonal to `g`. -/
theorem isOrthogonal_of_isColimitDiagram_left {K C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = r ∧ IsColimitDiagram c)
    {g : (Δ[1] : SSet.{u}) ⟶ C}
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsColimitDiagram q)
    (hf : ∀ x : K _⦋0⦌, IsOrthogonal
      (edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) x))) g) :
    IsOrthogonal
      (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) g := by
  have : C.op.Quasicategory := quasicategory_op
  have hLimOp : ∀ (r : K.op ⟶ C.op), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ C.op,
      simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫ c = r ∧ IsLimitDiagram c := by
    intro r
    let r' : K ⟶ C := (opOpIso K).inv ≫ SSet.opFunctor.map r ≫ (opOpIso C).hom
    obtain ⟨c', hc'_inl, hc'_colim⟩ := hColim r'
    refine ⟨oppositeCoconeDiagram c', ?_, (isColimitDiagram_iff_isLimitDiagram_opposite c').1 hc'_colim⟩
    rw [oppositeCoconeDiagram_restrict, hc'_inl]
    dsimp only [r']
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  let qOp : simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op :=
    oppositeCoconeDiagram q ≫ (arrowOpIso C).hom
  have hqOp_lim : IsLimitDiagram qOp :=
    (isLimitDiagram_iff_of_iso_right (arrowOpIso C) (oppositeCoconeDiagram q)).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)
  have hInlPt : (simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ qOp).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
      arrowVertex (edgeOp (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))) := by
    let q' : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⟶
        (ihom (Δ[1] : SSet.{u})).obj C := q
    have hFree : simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ oppositeCoconeDiagram q =
        (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q') := by
      change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫
          ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
            SSet.opFunctor.map q') = _
      have h := congrArg (· ≫ (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      have h' := congrArg ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ ·) h
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h'
      rw [← Category.assoc, ← h', Category.assoc, ← SSet.opFunctor.map_comp]
    have hConst : LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q' =
        SSet.const (q.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      exact congrArg (q.app (op ⦋0⦌))
        (congrArg ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌))
          (by apply stdSimplex.ext; intro i; fin_cases i; rfl))
    let w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
      q.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hInlHom : simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ qOp =
        SSet.const ((arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w)) := by
      dsimp only [qOp, w]
      rw [← Category.assoc, hFree, hConst, opPointIso_inv_comp_const, SSet.const_comp]
    have hApp : (simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ qOp).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = (arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w) := by
      have h := congrArg SSet.yonedaEquiv hInlHom
      rw [SSet.yonedaEquiv_const] at h
      exact (congrArg ((simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ qOp).app (op ⦋0⦌))
        (by apply stdSimplex.ext; intro i; fin_cases i; rfl)).trans h
    rw [hApp]
    have h1 := arrowOpIso_hom_arrowVertex (edgeOfArrowVertex w)
    rwa [arrowVertex_edgeOfArrowVertex] at h1
  have hInrPt : ∀ x : K.op _⦋0⦌,
      edgeOfArrowVertex (qOp.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K.op).app (op ⦋0⦌) x)) =
      edgeOp (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.opObjEquiv x)))) := by
    intro x
    have hv : qOp.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K.op).app (op ⦋0⦌) x) =
        arrowVertex (edgeOp (edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.opObjEquiv x))))) := by
      change (simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫ qOp).app (op ⦋0⦌) x = _
      dsimp only [qOp]
      rw [← Category.assoc, oppositeCoconeDiagram_restrict]
      change (arrowOpIso C).hom.app (op ⦋0⦌)
        ((SSet.opFunctor.map (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q)).app (op ⦋0⦌) x) = _
      have h1 := arrowOpIso_hom_arrowVertex (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.opObjEquiv x))))
      rw [arrowVertex_edgeOfArrowVertex] at h1
      exact h1
    rw [hv, edgeOfArrowVertex_arrowVertex]
  rw [← isOrthogonal_op_iff]
  have hMain := isOrthogonal_of_isLimitDiagram_right hLimOp hqOp_lim (f := edgeOp g) (fun x ↦ by
    rw [hInrPt x]
    exact isOrthogonal_op_iff.2 (hf (SSet.opObjEquiv x)))
  have hTgt : edgeOfArrowVertex (qOp.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) K.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
      edgeOp (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
    change edgeOfArrowVertex ((simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ qOp).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [hInlPt, edgeOfArrowVertex_arrowVertex]
  rwa [hTgt] at hMain

/-- **HTT Proposition 5.2.8.6 (7).** If `C` admits `K`-indexed colimits, then `^⊥ S` is closed
under `K`-indexed colimits in `Fun(Δ¹, C)`. -/
theorem mem_leftOrthogonal_of_isColimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = r ∧ IsColimitDiagram c)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsColimitDiagram q)
    (hf : ∀ x : K _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) x)) ∈
        leftOrthogonal S) :
    edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∈
      leftOrthogonal S :=
  fun g hg ↦ isOrthogonal_of_isColimitDiagram_left hColim hq (fun x ↦ hf x g hg)

/-! ### Section 4: Factorization systems (HTT 5.2.8.8–5.2.8.14) -/

/-- Retracts of equivalence edges in an ∞-category are equivalence edges. -/
private theorem isEquivalenceEdge_of_isEdgeRetract {C : SSet.{u}} [C.Quasicategory]
    {f' f : (Δ[1] : SSet.{u}) ⟶ C} (hr : IsEdgeRetract f' f) (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge f' := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[1] C
  obtain ⟨σ, h0, h1, _, hlong⟩ := isEdgeRetract_iff_exists_simplex.1 hr
  rw [isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop] at hf ⊢
  intro x
  have hg_he : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop (edgeOfArrowVertex (edgeTarget (stdSimplex.δ (2 : Fin 3) ≫ σ))) x) := by
    rw [h1, edgeOfArrowVertex_arrowVertex]
    have htkf := hf x
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htkf
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htkf
  have he_equiv : IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
    rw [hlong]
    apply isIso_homMk_of_edge_eq (SSet.Edge.id (arrowVertex f'))
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (arrowVertex f'))))
      (by rw [yonedaEquiv_deg_const]; rfl)
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  have hRes := hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_of_arrowRetract
    x σ hg_he he_equiv
  rw [h0, edgeOfArrowVertex_arrowVertex] at hRes
  have : (simplicialOvercategoryFiber f' x).KanComplex := kanComplex_simplicialOvercategoryFiber f' x
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f') x).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x
  have : Fibration (cartesianEdgeFiberSquareTop f' x) :=
    LeanFormalizations.Quasicategories.fibration_of_rightFibrations_of_kanComplex
      (cartesianEdgeFiberSquareTop f' x)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl x))
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
    (cartesianEdgeFiberSquareTop f' x)
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hRes)

/-- **HTT Definition 5.2.8.8 (Joyal).** A factorization system on an ∞-category `C` is a pair
`(SL, SR)` of collections of edges of `C` such that:
1. `SL` and `SR` are closed under retracts (in `h(Fun(Δ¹, C))`);
2. every edge in `SL` is left orthogonal to every edge in `SR`;
3. every edge `h` of `C` admits a 2-simplex `σ : Δ² ⟶ C` with `d₁ σ = h`, `d₂ σ ∈ SL`,
   and `d₀ σ ∈ SR`. -/
structure IsFactorizationSystem {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  left_retract : ∀ {f' f : (Δ[1] : SSet.{u}) ⟶ C}, IsEdgeRetract f' f → f ∈ SL → f' ∈ SL
  right_retract : ∀ {g' g : (Δ[1] : SSet.{u}) ⟶ C}, IsEdgeRetract g' g → g ∈ SR → g' ∈ SR
  orthogonal : ∀ {f g : (Δ[1] : SSet.{u}) ⟶ C}, f ∈ SL → g ∈ SR → IsOrthogonal f g
  exists_factorization : ∀ h : (Δ[1] : SSet.{u}) ⟶ C,
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR

/-- **HTT Example 5.2.8.9.** Every ∞-category `C` admits a trivial factorization system
`(SL, SR)` where `SL` consists of all equivalences in `C` and `SR` consists of all morphisms. -/
theorem trivialFactorizationSystem (C : SSet.{u}) [C.Quasicategory] :
    IsFactorizationSystem (Set.ofPred (IsEquivalenceEdge (C := C))) Set.univ where
  left_retract hr hf := isEquivalenceEdge_of_isEdgeRetract hr hf
  right_retract _ _ := Set.mem_univ _
  orthogonal hf _ := isOrthogonal_of_isEquivalenceEdge_left hf
  exists_factorization h := by
    refine ⟨stdSimplex.σ (0 : Fin 2) ≫ h, ?_, ?_, Set.mem_univ _⟩
    · rw [← Category.assoc]
      have h10 : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h10, Category.id_comp]
    · have h20 : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← Category.assoc, h20, Category.assoc, delta_one_comp_eq_const_edgeSource]
      apply isIso_homMk_of_edge_eq (SSet.Edge.id (edgeSource h))
        (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource h))))
        (by rw [yonedaEquiv_deg_const]; rfl)
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance

/-- Every edge in `Cᵒᵖ` is the opposite of a unique edge in `C`. -/
private theorem exists_edgeOp_eq {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C.op) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ C, edgeOp f = e := by
  let f : (Δ[1] : SSet.{u}) ⟶ C := edgeOp e ≫ (opOpIso C).hom
  refine ⟨f, ?_⟩
  have h1 : edgeOp f = edgeOp (edgeOp e) ≫ SSet.opFunctor.map (opOpIso C).hom := by
    dsimp only [f, edgeOp]
    rw [SSet.opFunctor.map_comp, Category.assoc]
  rw [h1]
  unfold edgeOp
  rw [SSet.opFunctor.map_comp, ← Category.assoc, Category.assoc (SSet.stdSimplex.opIso ⦋1⦌).inv]
  have hopInv : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv = (opOpIso Δ[1]).inv := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [← Category.assoc, hopInv, Category.assoc]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- **HTT Remark 5.2.8.10.** If `(SL, SR)` is a factorization system on `C`, then
`(edgeOp '' SR, edgeOp '' SL)` is a factorization system on `Cᵒᵖ`. -/
theorem IsFactorizationSystem.op {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    IsFactorizationSystem (edgeOp '' SR) (edgeOp '' SL) where
  left_retract := by
    rintro f' f hr ⟨g, hg, rfl⟩
    obtain ⟨g', rfl⟩ := exists_edgeOp_eq f'
    exact ⟨g', h.right_retract (isEdgeRetract_op_iff.1 hr) hg, rfl⟩
  right_retract := by
    rintro g' g hr ⟨f, hf, rfl⟩
    obtain ⟨f', rfl⟩ := exists_edgeOp_eq g'
    exact ⟨f', h.left_retract (isEdgeRetract_op_iff.1 hr) hf, rfl⟩
  orthogonal := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩
    exact isOrthogonal_op_iff.2 (h.orthogonal hf hg)
  exists_factorization k := by
    obtain ⟨k0, rfl⟩ := exists_edgeOp_eq k
    obtain ⟨σ, h1, h2, h0⟩ := h.exists_factorization k0
    let σOp : (Δ[2] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ
    have hδ : ∀ (i j : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j →
        stdSimplex.δ i ≫ σOp = edgeOp (stdSimplex.δ j ≫ σ) := by
      intro i j hij
      dsimp only [σOp, edgeOp]
      rw [← Category.assoc]
      have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ i)
      rw [hij] at hnat
      rw [CosimplicialObject.δ, CosimplicialObject.δ, hnat, Category.assoc, ← SSet.opFunctor.map_comp]
    refine ⟨σOp, ?_, ?_, ?_⟩
    · rw [hδ 1 1 (by ext t; fin_cases t <;> rfl), h1]
    · rw [hδ 2 0 (by ext t; fin_cases t <;> rfl)]
      exact ⟨stdSimplex.δ (0 : Fin 3) ≫ σ, h0, rfl⟩
    · rw [hδ 0 2 (by ext t; fin_cases t <;> rfl)]
      exact ⟨stdSimplex.δ (2 : Fin 3) ≫ σ, h2, rfl⟩

/-- The order-preserving map `φ : Δ¹ ⊗ Δ² ⟶ Δ³` sending `(0, j) ↦ 0` and `(1, j) ↦ j + 1`. -/
private def retractPrismMap : (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ Δ[3] where
  app d := TypeCat.ofHom fun p : ((Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u})).obj d ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (0 : Fin 4)
          else (((SSet.stdSimplex.objEquiv p.2).toOrderHom i).succ : Fin 4),
        fun i j hij ↦ by
          dsimp only
          have ha := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hij
          have hb := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hij
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            have : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
              le_antisymm (ha.trans h2.le) (Fin.zero_le _)
            exact h1 this
          · exact Fin.succ_le_succ_iff.2 hb⟩)
  naturality _ _ _ := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl

private def retractDiagMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app d := TypeCat.ofHom fun p : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj d ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (0 : Fin 3)
          else if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then 1 else 2,
        fun i j hij ↦ by
          dsimp only
          have ha := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hij
          have hb := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hij
          by_cases h1 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0
          · simp [h1]
          · by_cases h2 : (SSet.stdSimplex.objEquiv p.1).toOrderHom j = 0
            · exfalso; exact h1 (le_antisymm (ha.trans h2.le) (Fin.zero_le _))
            · simp only [h1, h2, ↓reduceIte]
              by_cases h3 : (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0
              · by_cases h4 : (SSet.stdSimplex.objEquiv p.2).toOrderHom j = 0
                · simp [h3, h4]
                · simp [h3, h4]
              · by_cases h4 : (SSet.stdSimplex.objEquiv p.2).toOrderHom j = 0
                · exfalso; exact h3 (le_antisymm (hb.trans h4.le) (Fin.zero_le _))
                · simp [h3, h4]⟩)
  naturality _ _ _ := by
    ext p; apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

private theorem whiskerLeft_delta_one_retractPrismMap :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ retractPrismMap =
      retractDiagMap ≫ stdSimplex.δ (2 : Fin 4) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext i
  change (if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (0 : Fin 4)
    else ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
      ((SSet.stdSimplex.objEquiv p.2).toOrderHom i)).succ) =
    (SimplexCategory.δ (2 : Fin 4)).toOrderHom
      (if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (0 : Fin 3)
      else if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then 1 else 2)
  generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom i = a
  generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom i = b
  fin_cases a <;> fin_cases b <;> rfl

private theorem retractDiagMap_comp_sigma_one :
    retractDiagMap ≫ stdSimplex.σ (1 : Fin 2) = fst (Δ[1] : SSet.{u}) Δ[1] := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext i
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      (if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (0 : Fin 3)
      else if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then 1 else 2) =
    (SSet.stdSimplex.objEquiv p.1).toOrderHom i
  generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom i = a
  generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom i = b
  fin_cases a <;> fin_cases b <;> rfl

/-- Given a 2-simplex `σ : Δ² ⟶ C` factoring `h = d₁ σ` as `f = d₂ σ` followed by `g = d₀ σ`,
if `h ⊥ g`, then in `U := C_{h(0)/}` there is a 2-simplex `ΔU : Δ² ⟶ U` with `d₀ ΔU` lifting `g`
via `σ` and `d₁ ΔU = id_{bU}`, whose underlying 3-simplex `Δ : Δ³ ⟶ C` exhibits `IsEdgeRetract h f`. -/
private theorem exists_retract_data_of_isOrthogonal {C : SSet.{u}} [C.Quasicategory]
    {h : (Δ[1] : SSet.{u}) ⟶ C} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = h)
    (horth : IsOrthogonal h (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    let U := simplicialUndercategory (SSet.const (edgeSource h) : (Δ[0] : SSet.{u}) ⟶ C)
    let bU : U _⦋0⦌ := edgeToUndercategoryVertex h
    ∃ (gU : (Δ[1] : SSet.{u}) ⟶ U) (ΔU : (Δ[2] : SSet.{u}) ⟶ U),
      gU ≫ simplicialUndercategoryProjection _ = stdSimplex.δ (0 : Fin 3) ≫ σ ∧
      stdSimplex.δ (0 : Fin 3) ≫ ΔU = gU ∧
      stdSimplex.δ (1 : Fin 3) ≫ ΔU = SSet.const bU ∧
      (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[0] (SSet.const (edgeSource gU))).val =
        (simplicialJoinStdIso 0 0).hom ≫ (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
      IsEdgeRetract h (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
  intro U bU
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[1] C
  -- Lift `g = δ 0 ≫ σ` to an edge `gU : Δ¹ ⟶ U` via `σ : Δ² ⟶ C`.
  let gU : (Δ[1] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[1]).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σ, by
        rw [← Category.assoc, simplicialJoinStdIso_inl, ← h1,
          ← delta_one_comp_eq_const_edgeSource, ← Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
        change ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).toOrderHom 0 : Fin 3) = _
        rw [AugmentedSimplexCategory.inl'_eval]; rfl⟩
  have hgU_val : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[1] gU).val =
      (simplicialJoinStdIso 0 1).hom ≫ σ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hgU_proj : gU ≫ simplicialUndercategoryProjection _ = stdSimplex.δ (0 : Fin 3) ≫ σ := by
    rw [simplicialUndercategoryProjection_homEquiv, hgU_val]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hgU_d0 : stdSimplex.δ (0 : Fin 2) ≫ gU = SSet.const bU := by
    apply (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hgU_val]
    have hbU_val : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[0] (SSet.const bU)).val =
        (simplicialJoinStdIso 0 0).hom ≫ h := by
      rw [← SSet.yonedaEquiv_symm_zero (X := U), ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [bU, edgeToUndercategoryVertex]
      rw [Equiv.apply_symm_apply]
    rw [hbU_val]
    change simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom ≫ σ =
      (simplicialJoinStdIso 0 0).hom ≫ h
    rw [← h1, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    rw [Iso.inv_hom_id_assoc]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    rw [CosimplicialObject.δ, hnat, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hgU_src : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[0]
      (SSet.const (edgeSource gU))).val =
      (simplicialJoinStdIso 0 0).hom ≫ (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
    rw [← delta_one_comp_eq_const_edgeSource (f := gU), simplicialUndercategoryHomEquiv_naturality, hgU_val]
    change simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom ≫ σ =
      (simplicialJoinStdIso 0 0).hom ≫ (stdSimplex.δ (2 : Fin 3) ≫ σ)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    rw [Iso.inv_hom_id_assoc]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    rw [CosimplicialObject.δ, hnat, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  -- Lift the identity vertex of `U_{/gU(1)} ×_U {bU}` along the trivial Kan fibration
  -- `cartesianEdgeFiberSquareTop gU (const bU)`!
  have hTriv : trivialKanFibrations (cartesianEdgeFiberSquareTop gU (SSet.const bU)) :=
    (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 horth) gU hgU_proj
  let v0 : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gU) (SSet.const bU) :=
    (simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ gU) (SSet.const bU) Δ[0]).symm
      ⟨SSet.const bU, by rw [SSet.comp_const, SSet.comp_const], by rw [SSet.comp_const, hgU_d0]⟩
  have hLift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u}))
      (cartesianEdgeFiberSquareTop gU (SSet.const bU)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv _ inferInstance
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift
    (⟨initialIsInitial.hom_ext _ _⟩ :
      CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u}))
        (cartesianEdgeFiberSquareTop gU (SSet.const bU)) v0)
  let w := simplicialOvercategoryFiberHomEquiv gU (SSet.const bU) Δ[0] l.l
  let ΔU : (Δ[2] : SSet.{u}) ⟶ U :=
    (simplicialJoinStdIso 0 1).inv ≫ w.val
  have hΔU_d0 : stdSimplex.δ (0 : Fin 3) ≫ ΔU = gU := by
    dsimp only [ΔU]
    rw [← Category.assoc]
    have hd0 : stdSimplex.δ.{u} (0 : Fin 3) ≫
        (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hd0]
    exact w.property.2
  have hΔU_d1 : stdSimplex.δ (1 : Fin 3) ≫ ΔU = SSet.const bU := by
    have hfac := congrArg
      (fun m ↦ (simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ gU) (SSet.const bU) Δ[0] m).val)
      l.fac_right
    rw [simplicialOvercategoryFiberHomEquiv_restrict, Equiv.apply_symm_apply] at hfac
    dsimp only [ΔU]
    rw [← Category.assoc]
    have hd1 : stdSimplex.δ.{u} (1 : Fin 3) ≫
        (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.δ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hd1, Category.assoc, hfac, SSet.comp_const]
  -- Extract the 3-simplex `Δ : Δ³ ⟶ C` and build `IsEdgeRetract h (δ 2 ≫ σ)`!
  let Δ : (Δ[3] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 2).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[2] ΔU).val
  have hΔ_d1 : stdSimplex.δ (1 : Fin 4) ≫ Δ = σ := by
    dsimp only [Δ]
    rw [← Category.assoc]
    have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const (edgeSource h))
      (stdSimplex.δ (0 : Fin 3)) ΔU
    rw [hΔU_d0, Equiv.apply_symm_apply] at hNat
    have hMap : stdSimplex.δ.{u} (1 : Fin 4) ≫
        (simplicialJoinStdIso 0 2).inv =
        (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 3)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.δ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hMap, Category.assoc, ← hNat, Iso.inv_hom_id_assoc]
  have hΔ_d2 : stdSimplex.δ (2 : Fin 4) ≫ Δ = stdSimplex.σ (1 : Fin 2) ≫ h := by
    dsimp only [Δ]
    rw [← Category.assoc]
    have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const (edgeSource h))
      (stdSimplex.δ (1 : Fin 3)) ΔU
    have hConstU : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[1]
        (SSet.const bU : (Δ[1] : SSet.{u}) ⟶ U)).val =
        (simplicialJoinStdIso 0 1).hom ≫
          stdSimplex.σ (1 : Fin 2) ≫ h := by
      have h1' : (SSet.const bU : (Δ[1] : SSet.{u}) ⟶ U) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.const bU := (SSet.comp_const _ _).symm
      rw [h1', simplicialUndercategoryHomEquiv_naturality]
      have hbU_val : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource h)) Δ[0] (SSet.const bU)).val =
          (simplicialJoinStdIso 0 0).hom ≫ h := by
        rw [← SSet.yonedaEquiv_symm_zero (X := U), ← simplicialUndercategoryVertexEquiv_apply_val]
        dsimp only [bU, edgeToUndercategoryVertex]
        rw [Equiv.apply_symm_apply]
      rw [hbU_val]
      change simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.σ (0 : Fin 1)) ≫
          (simplicialJoinStdIso 0 0).hom ≫ h = _
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
      rw [Iso.inv_hom_id_assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.σ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hΔU_d1, hConstU] at hNat
    have hMap : stdSimplex.δ.{u} (2 : Fin 4) ≫
        (simplicialJoinStdIso 0 2).inv =
        (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 3)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.δ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hMap, Category.assoc, ← hNat, Iso.inv_hom_id_assoc]
  have hRet : IsEdgeRetract h (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
    rw [isEdgeRetract_iff_exists_simplex]
    let τ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
      MonoidalClosed.curry (retractPrismMap ≫ Δ)
    have hVert : ∀ (k : Fin 3) (e : (Δ[1] : SSet.{u}) ⟶ C),
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ k)) ≫
          retractPrismMap ≫ Δ = e →
        τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = arrowVertex e := by
      intro k e he
      rw [← arrowVertex_edgeOfArrowVertex (τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k))]
      apply congrArg arrowVertex
      unfold edgeOfArrowVertex
      rw [SSet.yonedaEquiv_symm_zero]
      have hConst : (SSet.const (τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) :
          (Δ[0] : SSet.{u}) ⟶ _) = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k) ≫ τ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
        exact congrArg (τ.app (op ⦋0⦌)) (by apply stdSimplex.ext; intro i; fin_cases i; rfl)
      rw [hConst, MonoidalClosed.uncurry_natural_left]
      dsimp only [τ]
      rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
      have hLift : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k)) =
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ k)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [hLift]
      exact he
    have hV0 : τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = arrowVertex h := by
      apply hVert 0 h
      have hFac : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0)) ≫
          retractPrismMap = stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← Category.assoc, hFac, Category.assoc, hΔ_d2, ← Category.assoc]
      have h21 : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h21, Category.id_comp]
    have hV1 : τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
      apply hVert 1 (stdSimplex.δ (2 : Fin 3) ≫ σ)
      have hFac : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1)) ≫
          retractPrismMap = stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← Category.assoc, hFac, Category.assoc, hΔ_d1]
    have hV2 : τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = arrowVertex h := by
      apply hVert 2 h
      have hFac : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2)) ≫
          retractPrismMap = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← Category.assoc, hFac, Category.assoc, hΔ_d1, h1]
    refine ⟨τ, ?_, ?_, ?_, ?_⟩
    · change (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = arrowVertex h
      rw [← Category.assoc]
      have hd : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hd]
      exact hV0
    · change (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = arrowVertex (stdSimplex.δ (2 : Fin 3) ≫ σ)
      rw [← Category.assoc]
      have hd : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hd]
      exact hV1
    · change (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = arrowVertex h
      rw [← Category.assoc]
      have hd : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hd]
      exact hV2
    · rw [← MonoidalClosed.curry_uncurry (stdSimplex.δ (1 : Fin 3) ≫ τ),
        ← MonoidalClosed.curry_uncurry (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (arrowVertex h))]
      congr 1
      dsimp only [τ]
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc]
      rw [whiskerLeft_delta_one_retractPrismMap, Category.assoc, hΔ_d2, ← Category.assoc,
        retractDiagMap_comp_sigma_one, SSet.comp_const]
      have hConstUncurry : MonoidalClosed.uncurry (SSet.const (arrowVertex h) : (Δ[1] : SSet.{u}) ⟶ _) =
          fst (Δ[1] : SSet.{u}) Δ[1] ≫ h := by
        have h1' : (SSet.const (arrowVertex h) : (Δ[1] : SSet.{u}) ⟶ _) =
            stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const (arrowVertex h) :=
          (SSet.comp_const _ _).symm
        rw [h1', MonoidalClosed.uncurry_natural_left]
        have hEv : MonoidalClosed.uncurry (SSet.const (arrowVertex h) : (Δ[0] : SSet.{u}) ⟶ _) =
            fst (Δ[1] : SSet.{u}) Δ[0] ≫ h := by
          have := edgeOfArrowVertex_arrowVertex h
          unfold edgeOfArrowVertex at this
          rw [SSet.yonedaEquiv_symm_zero] at this
          have hid : fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) =
              𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[0]) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          calc MonoidalClosed.uncurry (SSet.const (arrowVertex h) : (Δ[0] : SSet.{u}) ⟶ _)
              = (fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1])) ≫
                  MonoidalClosed.uncurry (SSet.const (arrowVertex h) : (Δ[0] : SSet.{u}) ⟶ _) := by
                rw [hid, Category.id_comp]
            _ = fst (Δ[1] : SSet.{u}) Δ[0] ≫ h := by rw [Category.assoc, this]
        rw [hEv, ← Category.assoc, whiskerLeft_fst]
      exact hConstUncurry.symm
  exact ⟨gU, ΔU, hgU_proj, hΔU_d0, hΔU_d1, hgU_src, hRet⟩

/-- **HTT Proposition 5.2.8.11 (left class).** For any factorization system `(SL, SR)` on an
∞-category `C`, `SL = ^⊥ SR`. -/
theorem IsFactorizationSystem.left_eq_leftOrthogonal {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    SL = leftOrthogonal SR := by
  ext k
  constructor
  · exact fun hk g hg ↦ h.orthogonal hk hg
  · intro hk
    obtain ⟨σ, h1, h2, h0⟩ := h.exists_factorization k
    obtain ⟨_, _, _, _, _, _, hRet⟩ :=
      exists_retract_data_of_isOrthogonal σ h1 (hk _ h0)
    exact h.left_retract hRet h2

/-- **HTT Proposition 5.2.8.11 (right class).** For any factorization system `(SL, SR)` on an
∞-category `C`, `SR = SL^⊥`. -/
theorem IsFactorizationSystem.right_eq_rightOrthogonal {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    SR = rightOrthogonal SL := by
  have : C.op.Quasicategory := quasicategory_op
  have hOp := h.op.left_eq_leftOrthogonal
  ext g
  constructor
  · exact fun hg f hf ↦ h.orthogonal hf hg
  · intro hg
    have hgOp : edgeOp g ∈ leftOrthogonal (edgeOp '' SL) := by
      rintro _ ⟨f, hf, rfl⟩
      exact isOrthogonal_op_iff.2 (hg f hf)
    rw [← hOp] at hgOp
    rcases hgOp with ⟨g', hg', heq⟩
    have hEq : g' = g := by
      have := congrArg (fun m ↦ edgeOp m ≫ (opOpIso C).hom) heq
      have hid : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, edgeOp (edgeOp u) ≫ (opOpIso C).hom = u := by
        intro u
        unfold edgeOp
        rw [SSet.opFunctor.map_comp, ← Category.assoc]
        have hopInv : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
            SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).inv = (opOpIso Δ[1]).inv := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [hopInv, Category.assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rwa [hid, hid] at this
    rwa [← hEq]

/-- **HTT Remark 5.2.8.12 (uniqueness from left class).** A factorization system is uniquely
determined by its left class `SL`. -/
theorem IsFactorizationSystem.ext_left {C : SSet.{u}} [C.Quasicategory]
    {SL₁ SR₁ SL₂ SR₂ : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (h₁ : IsFactorizationSystem SL₁ SR₁) (h₂ : IsFactorizationSystem SL₂ SR₂)
    (hL : SL₁ = SL₂) : SR₁ = SR₂ := by
  rw [h₁.right_eq_rightOrthogonal, h₂.right_eq_rightOrthogonal, hL]

/-- **HTT Remark 5.2.8.12 (uniqueness from right class).** A factorization system is uniquely
determined by its right class `SR`. -/
theorem IsFactorizationSystem.ext_right {C : SSet.{u}} [C.Quasicategory]
    {SL₁ SR₁ SL₂ SR₂ : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (h₁ : IsFactorizationSystem SL₁ SR₁) (h₂ : IsFactorizationSystem SL₂ SR₂)
    (hR : SR₁ = SR₂) : SL₁ = SL₂ := by
  rw [h₁.left_eq_leftOrthogonal, h₂.left_eq_leftOrthogonal, hR]

/-- **HTT Corollary 5.2.8.13.** `SL` contains all equivalences. -/
theorem IsFactorizationSystem.left_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) : f ∈ SL := by
  rw [h.left_eq_leftOrthogonal]
  exact mem_leftOrthogonal_of_isEquivalenceEdge hf

/-- **HTT Corollary 5.2.8.13.** `SR` contains all equivalences. -/
theorem IsFactorizationSystem.right_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    {g : (Δ[1] : SSet.{u}) ⟶ C} (hg : IsEquivalenceEdge g) : g ∈ SR := by
  rw [h.right_eq_rightOrthogonal]
  exact mem_rightOrthogonal_of_isEquivalenceEdge hg

/-- **HTT Corollary 5.2.8.13.** `SL` is closed under composition. -/
theorem IsFactorizationSystem.left_comp {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SL) :
    stdSimplex.δ (1 : Fin 3) ≫ σ ∈ SL := by
  rw [h.left_eq_leftOrthogonal] at hf hg ⊢
  exact mem_leftOrthogonal_comp σ hf hg

/-- **HTT Corollary 5.2.8.13.** `SR` is closed under composition. -/
theorem IsFactorizationSystem.right_comp {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SR)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR) :
    stdSimplex.δ (1 : Fin 3) ≫ σ ∈ SR := by
  rw [h.right_eq_rightOrthogonal] at hf hg ⊢
  exact mem_rightOrthogonal_comp σ hf hg

/-- Two edges representing the same morphism in `C.HomotopyCategory` lie in `SL` together. -/
private theorem IsFactorizationSystem.mem_left_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    {f₁ f₂ : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : edgeSource f₁ = edgeSource f₂) (ht : edgeTarget f₁ = edgeTarget f₂)
    (heq : SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv f₁)).ofEq
        (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0])) =
      SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f₂))) :
    f₁ ∈ SL ↔ f₂ ∈ SL := by
  have hComp : Nonempty (SSet.Edge.CompStruct
      (SSet.Edge.id (C.δ (1 : Fin 2) (SSet.yonedaEquiv f₂)))
      ((SSet.Edge.mk' (SSet.yonedaEquiv f₁)).ofEq
        (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0]))
      (SSet.Edge.mk' (SSet.yonedaEquiv f₂))) := by
    have hId := SSet.HomotopyCategory.homMk_id (C.δ (1 : Fin 2) (SSet.yonedaEquiv f₂))
    have hEq2 : SSet.HomotopyCategory.homMk (SSet.Edge.id (C.δ (1 : Fin 2) (SSet.yonedaEquiv f₂))) ≫
        SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv f₁)).ofEq
          (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
          (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0])) =
        SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f₂)) := by
      rw [hId, Category.id_comp, heq]
    have hMap := congrArg (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map hEq2
    rw [CategoryTheory.Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hMap
    exact ⟨SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMap)⟩
  obtain ⟨t⟩ := hComp
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource f₂) := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      yonedaEquiv_deg_const]
    exact t.d₂.trans (congrArg (C.σ (0 : Fin 1)) (edgeSource_eq_d1 f₂).symm)
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = f₁ := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact t.d₀
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = f₂ := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact t.d₁
  have hid_mem : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL := by
    rw [hd2]
    apply h.left_of_isEquivalenceEdge
    apply isIso_homMk_of_edge_eq (SSet.Edge.id (edgeSource f₂))
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeSource f₂))))
      (by rw [yonedaEquiv_deg_const]; rfl)
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  rw [h.left_eq_leftOrthogonal] at hid_mem ⊢
  rw [← hd0, ← hd1]
  exact mem_leftOrthogonal_triangle_iff σ hid_mem

/-- Two edges representing the same morphism in `C.HomotopyCategory` lie in `SR` together. -/
private theorem IsFactorizationSystem.mem_right_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    {g₁ g₂ : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : edgeSource g₁ = edgeSource g₂) (ht : edgeTarget g₁ = edgeTarget g₂)
    (heq : SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv g₁)).ofEq
        (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0])) =
      SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g₂))) :
    g₁ ∈ SR ↔ g₂ ∈ SR := by
  have hComp : Nonempty (SSet.Edge.CompStruct
      ((SSet.Edge.mk' (SSet.yonedaEquiv g₁)).ofEq
        (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0]))
      (SSet.Edge.id (C.δ (0 : Fin 2) (SSet.yonedaEquiv g₂)))
      (SSet.Edge.mk' (SSet.yonedaEquiv g₂))) := by
    have hId := SSet.HomotopyCategory.homMk_id (C.δ (0 : Fin 2) (SSet.yonedaEquiv g₂))
    have hEq2 : SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv g₁)).ofEq
          (by rw [← edgeSource_eq_d1, hs, edgeSource_eq_d1])
          (by rw [← edgeTarget_eq_d0, ht, edgeTarget_eq_d0])) ≫
        SSet.HomotopyCategory.homMk (SSet.Edge.id (C.δ (0 : Fin 2) (SSet.yonedaEquiv g₂))) =
        SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g₂)) := by
      rw [hId, Category.comp_id, heq]
    have hMap := congrArg (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map hEq2
    rw [CategoryTheory.Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hMap
    exact ⟨SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMap)⟩
  obtain ⟨t⟩ := hComp
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget g₂) := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      yonedaEquiv_deg_const]
    exact t.d₀.trans (congrArg (C.σ (0 : Fin 1)) (edgeTarget_eq_d0 g₂).symm)
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = g₁ := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact t.d₂
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = g₂ := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact t.d₁
  have hid_mem : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR := by
    rw [hd0]
    apply h.right_of_isEquivalenceEdge
    apply isIso_homMk_of_edge_eq (SSet.Edge.id (edgeTarget g₂))
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget g₂))))
      (by rw [yonedaEquiv_deg_const]; rfl)
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  rw [h.right_eq_rightOrthogonal] at hid_mem ⊢
  rw [← hd2, ← hd1]
  exact mem_rightOrthogonal_triangle_iff σ hid_mem

/-- The multiplicative morphism property on `C.HomotopyCategory` induced by the left class `SL`
of a factorization system (HTT Remark 5.2.8.14). -/
def IsFactorizationSystem.leftMorphismProperty {C : SSet.{u}}
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (_h : IsFactorizationSystem SL SR) :
    MorphismProperty C.HomotopyCategory :=
  fun x y φ ↦ ∃ (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hx : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) = x)
    (hy : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv f)) = y),
    f ∈ SL ∧
      eqToHom hx.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)) ≫ eqToHom hy = φ

/-- The multiplicative morphism property on `C.HomotopyCategory` induced by the right class `SR`
of a factorization system (HTT Remark 5.2.8.14). -/
def IsFactorizationSystem.rightMorphismProperty {C : SSet.{u}}
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (_h : IsFactorizationSystem SL SR) :
    MorphismProperty C.HomotopyCategory :=
  fun x y φ ↦ ∃ (g : (Δ[1] : SSet.{u}) ⟶ C)
    (hx : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) = x)
    (hy : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) = y),
    g ∈ SR ∧
      eqToHom hx.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g)) ≫ eqToHom hy = φ

private theorem exists_homotopyCategory_mk {C : SSet.{u}} (x : C.HomotopyCategory) :
    ∃ v : C _⦋0⦌, SSet.HomotopyCategory.mk v = x :=
  ⟨x.as.as, rfl⟩

private theorem IsFactorizationSystem.leftMorphismProperty_isMultiplicative {C : SSet.{u}}
    [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    h.leftMorphismProperty.IsMultiplicative where
  id_mem x := by
    obtain ⟨v, rfl⟩ := exists_homotopyCategory_mk x
    let e : (Δ[1] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 1) ≫ SSet.const v
    have heSrc : C.δ (1 : Fin 2) (SSet.yonedaEquiv e) = v := by
      dsimp only [e]; rw [yonedaEquiv_deg_const]; exact (SSet.Edge.id v).src_eq
    have heTgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv e) = v := by
      dsimp only [e]; rw [yonedaEquiv_deg_const]; exact (SSet.Edge.id v).tgt_eq
    refine ⟨e, congrArg SSet.HomotopyCategory.mk heSrc, congrArg SSet.HomotopyCategory.mk heTgt, ?_, ?_⟩
    · apply h.left_of_isEquivalenceEdge
      apply isIso_homMk_of_edge_eq (SSet.Edge.id v) (SSet.Edge.mk' (SSet.yonedaEquiv e))
        (by dsimp only [e]; rw [yonedaEquiv_deg_const]; rfl)
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance
    · rw [← SSet.HomotopyCategory.homMk_id v]
      have hEdgeEq : ∀ {a b : C _⦋0⦌} (ea : C.Edge a b) (ha : a = v) (hb : b = v),
          ea.edge = (SSet.Edge.id v).edge →
          eqToHom (congrArg SSet.HomotopyCategory.mk ha).symm ≫ SSet.HomotopyCategory.homMk ea ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hb) =
            SSet.HomotopyCategory.homMk (SSet.Edge.id v) := by
        rintro _ _ ea rfl rfl hedge
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext hedge)
      exact hEdgeEq (SSet.Edge.mk' (SSet.yonedaEquiv e)) heSrc heTgt
        (by dsimp only [e]; rw [yonedaEquiv_deg_const]; rfl)
  comp_mem := by
    rintro x y z φ ψ ⟨f, hfx, hfy, hf, rfl⟩ ⟨g, hgy, hgz, hg, rfl⟩
    subst hfx hgz
    have hfy' : C.δ (0 : Fin 2) (SSet.yonedaEquiv f) = C.δ (1 : Fin 2) (SSet.yonedaEquiv g) := by
      have : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv f)) =
          SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) := hfy.trans hgy.symm
      exact congrArg (fun a : C.HomotopyCategory ↦ a.as.as) this
    let ef : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) :=
      (SSet.Edge.mk' (SSet.yonedaEquiv f)).ofEq rfl hfy'
    let eg : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) :=
      SSet.Edge.mk' (SSet.yonedaEquiv g)
    obtain ⟨ehT, hehT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
      ((homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map
        (SSet.HomotopyCategory.homMk ef ≫ SSet.HomotopyCategory.homMk eg))
    let eh : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) :=
      SSet.Edge.ofTruncated ehT
    have hMap : SSet.Truncated.HomotopyCategory₂.homMk ef.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk eg.toTruncated =
        SSet.Truncated.HomotopyCategory₂.homMk eh.toTruncated := by
      have h1 := ((homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map_comp
        (SSet.HomotopyCategory.homMk ef) (SSet.HomotopyCategory.homMk eg)).symm.trans hehT.symm
      rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
        homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h1
      exact h1
    let t := SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMap)
    let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = f := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
      exact t.d₂
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = g := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
      exact t.d₀
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eh.edge := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact t.d₁
    have h1Src : C.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ (1 : Fin 2) (SSet.yonedaEquiv f) := by
      rw [hd1, Equiv.apply_symm_apply]; exact eh.src_eq
    have h1Tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ (0 : Fin 2) (SSet.yonedaEquiv g) := by
      rw [hd1, Equiv.apply_symm_apply]; exact eh.tgt_eq
    refine ⟨stdSimplex.δ (1 : Fin 3) ≫ σ,
      congrArg SSet.HomotopyCategory.mk h1Src, congrArg SSet.HomotopyCategory.mk h1Tgt,
      h.left_comp σ (hd2.symm ▸ hf) (hd0.symm ▸ hg), ?_⟩
    have hGen : ∀ {a b c d : C _⦋0⦌} (e1 : C.Edge a b) (e2 : C.Edge c d)
        (hbc : b = c) (e3 : C.Edge a d) (h3 : (e1.ofEq rfl hbc).CompStruct e2 e3)
        {a' d' : C _⦋0⦌} (e3' : C.Edge a' d') (ha : a' = a) (hd : d' = d) (he3 : e3'.edge = e3.edge)
        (hb' : SSet.HomotopyCategory.mk b = y) (hc' : SSet.HomotopyCategory.mk c = y),
        eqToHom (congrArg SSet.HomotopyCategory.mk ha).symm ≫ SSet.HomotopyCategory.homMk e3' ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hd) =
        (eqToHom (rfl : SSet.HomotopyCategory.mk a = _).symm ≫ SSet.HomotopyCategory.homMk e1 ≫ eqToHom hb') ≫
          (eqToHom hc'.symm ≫ SSet.HomotopyCategory.homMk e2 ≫ eqToHom rfl) := by
      rintro a b _ d e1 e2 rfl e3 h3 _ _ e3' rfl rfl he3 rfl hc'
      have hcc : hc' = rfl := rfl
      subst hcc
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [show e3' = e3 from SSet.Edge.ext he3, ← SSet.HomotopyCategory.homMk_comp_homMk h3,
        show e1.ofEq rfl rfl = e1 from SSet.Edge.ext rfl]
    exact hGen (SSet.Edge.mk' (SSet.yonedaEquiv f)) eg hfy' eh t
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) h1Src h1Tgt
      (by rw [SSet.Edge.mk'_edge, hd1, Equiv.apply_symm_apply]) hfy hgy

private theorem IsFactorizationSystem.rightMorphismProperty_isMultiplicative {C : SSet.{u}}
    [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    h.rightMorphismProperty.IsMultiplicative where
  id_mem x := by
    obtain ⟨v, rfl⟩ := exists_homotopyCategory_mk x
    let e : (Δ[1] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 1) ≫ SSet.const v
    have heSrc : C.δ (1 : Fin 2) (SSet.yonedaEquiv e) = v := by
      dsimp only [e]; rw [yonedaEquiv_deg_const]; exact (SSet.Edge.id v).src_eq
    have heTgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv e) = v := by
      dsimp only [e]; rw [yonedaEquiv_deg_const]; exact (SSet.Edge.id v).tgt_eq
    refine ⟨e, congrArg SSet.HomotopyCategory.mk heSrc, congrArg SSet.HomotopyCategory.mk heTgt, ?_, ?_⟩
    · apply h.right_of_isEquivalenceEdge
      apply isIso_homMk_of_edge_eq (SSet.Edge.id v) (SSet.Edge.mk' (SSet.yonedaEquiv e))
        (by dsimp only [e]; rw [yonedaEquiv_deg_const]; rfl)
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance
    · rw [← SSet.HomotopyCategory.homMk_id v]
      have hEdgeEq : ∀ {a b : C _⦋0⦌} (ea : C.Edge a b) (ha : a = v) (hb : b = v),
          ea.edge = (SSet.Edge.id v).edge →
          eqToHom (congrArg SSet.HomotopyCategory.mk ha).symm ≫ SSet.HomotopyCategory.homMk ea ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hb) =
            SSet.HomotopyCategory.homMk (SSet.Edge.id v) := by
        rintro _ _ ea rfl rfl hedge
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext hedge)
      exact hEdgeEq (SSet.Edge.mk' (SSet.yonedaEquiv e)) heSrc heTgt
        (by dsimp only [e]; rw [yonedaEquiv_deg_const]; rfl)
  comp_mem := by
    rintro x y z φ ψ ⟨f, hfx, hfy, hf, rfl⟩ ⟨g, hgy, hgz, hg, rfl⟩
    subst hfx hgz
    have hfy' : C.δ (0 : Fin 2) (SSet.yonedaEquiv f) = C.δ (1 : Fin 2) (SSet.yonedaEquiv g) := by
      have : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv f)) =
          SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) := hfy.trans hgy.symm
      exact congrArg (fun a : C.HomotopyCategory ↦ a.as.as) this
    let ef : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) :=
      (SSet.Edge.mk' (SSet.yonedaEquiv f)).ofEq rfl hfy'
    let eg : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) :=
      SSet.Edge.mk' (SSet.yonedaEquiv g)
    obtain ⟨ehT, hehT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
      ((homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map
        (SSet.HomotopyCategory.homMk ef ≫ SSet.HomotopyCategory.homMk eg))
    let eh : C.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) :=
      SSet.Edge.ofTruncated ehT
    have hMap : SSet.Truncated.HomotopyCategory₂.homMk ef.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk eg.toTruncated =
        SSet.Truncated.HomotopyCategory₂.homMk eh.toTruncated := by
      have h1 := ((homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map_comp
        (SSet.HomotopyCategory.homMk ef) (SSet.HomotopyCategory.homMk eg)).symm.trans hehT.symm
      rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
        homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h1
      exact h1
    let t := SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMap)
    let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = f := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
      exact t.d₂
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = g := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
      exact t.d₀
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eh.edge := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact t.d₁
    have h1Src : C.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ (1 : Fin 2) (SSet.yonedaEquiv f) := by
      rw [hd1, Equiv.apply_symm_apply]; exact eh.src_eq
    have h1Tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ (0 : Fin 2) (SSet.yonedaEquiv g) := by
      rw [hd1, Equiv.apply_symm_apply]; exact eh.tgt_eq
    refine ⟨stdSimplex.δ (1 : Fin 3) ≫ σ,
      congrArg SSet.HomotopyCategory.mk h1Src, congrArg SSet.HomotopyCategory.mk h1Tgt,
      h.right_comp σ (hd2.symm ▸ hf) (hd0.symm ▸ hg), ?_⟩
    have hGen : ∀ {a b c d : C _⦋0⦌} (e1 : C.Edge a b) (e2 : C.Edge c d)
        (hbc : b = c) (e3 : C.Edge a d) (h3 : (e1.ofEq rfl hbc).CompStruct e2 e3)
        {a' d' : C _⦋0⦌} (e3' : C.Edge a' d') (ha : a' = a) (hd : d' = d) (he3 : e3'.edge = e3.edge)
        (hb' : SSet.HomotopyCategory.mk b = y) (hc' : SSet.HomotopyCategory.mk c = y),
        eqToHom (congrArg SSet.HomotopyCategory.mk ha).symm ≫ SSet.HomotopyCategory.homMk e3' ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hd) =
        (eqToHom (rfl : SSet.HomotopyCategory.mk a = _).symm ≫ SSet.HomotopyCategory.homMk e1 ≫ eqToHom hb') ≫
          (eqToHom hc'.symm ≫ SSet.HomotopyCategory.homMk e2 ≫ eqToHom rfl) := by
      rintro a b _ d e1 e2 rfl e3 h3 _ _ e3' rfl rfl he3 rfl hc'
      have hcc : hc' = rfl := rfl
      subst hcc
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [show e3' = e3 from SSet.Edge.ext he3, ← SSet.HomotopyCategory.homMk_comp_homMk h3,
        show e1.ofEq rfl rfl = e1 from SSet.Edge.ext rfl]
    exact hGen (SSet.Edge.mk' (SSet.yonedaEquiv f)) eg hfy' eh t
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) h1Src h1Tgt
      (by rw [SSet.Edge.mk'_edge, hd1, Equiv.apply_symm_apply]) hfy hgy

/-- **HTT Remark 5.2.8.14 (left subcategory `C_L`).** The wide subcategory of `C` whose morphisms
are the elements of `SL`. -/
def IsFactorizationSystem.leftSubcategory {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    C.Subcomplex :=
  letI := h.leftMorphismProperty_isMultiplicative
  wideHomotopySubcategory C h.leftMorphismProperty

/-- **HTT Remark 5.2.8.14 (right subcategory `C_R`).** The wide subcategory of `C` whose morphisms
are the elements of `SR`. -/
def IsFactorizationSystem.rightSubcategory {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    C.Subcomplex :=
  letI := h.rightMorphismProperty_isMultiplicative
  wideHomotopySubcategory C h.rightMorphismProperty

/-- `C_L` is an ∞-category (quasicategory). -/
theorem IsFactorizationSystem.quasicategory_leftSubcategory {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    (h.leftSubcategory : SSet.{u}).Quasicategory :=
  letI := h.leftMorphismProperty_isMultiplicative
  quasicategory_homotopySubcategory (wideSubcategoryInclusion h.leftMorphismProperty)
    (fun _ _ eq ↦ WideSubcategory.ext eq)

/-- `C_R` is an ∞-category (quasicategory). -/
theorem IsFactorizationSystem.quasicategory_rightSubcategory {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) :
    (h.rightSubcategory : SSet.{u}).Quasicategory :=
  letI := h.rightMorphismProperty_isMultiplicative
  quasicategory_homotopySubcategory (wideSubcategoryInclusion h.rightMorphismProperty)
    (fun _ _ eq ↦ WideSubcategory.ext eq)

/-- `C_L` contains every object of `C`. -/
theorem IsFactorizationSystem.mem_leftSubcategory_vertex {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) (x : C _⦋0⦌) :
    x ∈ h.leftSubcategory.obj (Opposite.op ⦋0⦌) :=
  let _ := h.leftMorphismProperty_isMultiplicative
  mem_wideHomotopySubcategory_vertex C h.leftMorphismProperty x

/-- `C_R` contains every object of `C`. -/
theorem IsFactorizationSystem.mem_rightSubcategory_vertex {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR) (x : C _⦋0⦌) :
    x ∈ h.rightSubcategory.obj (Opposite.op ⦋0⦌) :=
  let _ := h.rightMorphismProperty_isMultiplicative
  mem_wideHomotopySubcategory_vertex C h.rightMorphismProperty x

/-- An edge of `C` lies in `C_L` if and only if it belongs to `SL`. -/
theorem IsFactorizationSystem.mem_leftSubcategory_edge_iff {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv f ∈ h.leftSubcategory.obj (Opposite.op ⦋1⦌) ↔ f ∈ SL := by
  let _ := h.leftMorphismProperty_isMultiplicative
  change SSet.yonedaEquiv f ∈ (wideHomotopySubcategory C h.leftMorphismProperty).obj (Opposite.op ⦋1⦌) ↔ f ∈ SL
  rw [mem_wideHomotopySubcategory_iff_edges]
  constructor
  · intro hAll
    obtain ⟨f', hfs, hft, hf', heq⟩ := hAll (𝟙 ⦋1⦌)
    have hMapId : C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv f) = SSet.yonedaEquiv f := by
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    have hfs0 : C.δ (1 : Fin 2) (SSet.yonedaEquiv f') = C.δ (1 : Fin 2) (SSet.yonedaEquiv f) := by
      have h1 : C.δ (1 : Fin 2) (SSet.yonedaEquiv f') =
          C.δ (1 : Fin 2) (C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv f)) :=
        congrArg (fun a : C.HomotopyCategory ↦ a.as.as) hfs
      rw [hMapId] at h1; exact h1
    have hft0 : C.δ (0 : Fin 2) (SSet.yonedaEquiv f') = C.δ (0 : Fin 2) (SSet.yonedaEquiv f) := by
      have h1 : C.δ (0 : Fin 2) (SSet.yonedaEquiv f') =
          C.δ (0 : Fin 2) (C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv f)) :=
        congrArg (fun a : C.HomotopyCategory ↦ a.as.as) hft
      rw [hMapId] at h1; exact h1
    have hfs' : edgeSource f' = edgeSource f := by
      rw [edgeSource_eq_d1, edgeSource_eq_d1]; exact hfs0
    have hft' : edgeTarget f' = edgeTarget f := by
      rw [edgeTarget_eq_d0, edgeTarget_eq_d0]; exact hft0
    have heq' : SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv f')).ofEq
        (by rw [← edgeSource_eq_d1, hfs', edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, hft', edgeTarget_eq_d0])) =
        SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)) := by
      have hGen : ∀ {x₁ y₁ x₂ y₂ : C _⦋0⦌} (e₁ : C.Edge x₁ y₁) (e₂ : C.Edge x₂ y₂)
          (hx : x₁ = x₂) (hy : y₁ = y₂) (hx' : SSet.HomotopyCategory.mk x₁ = SSet.HomotopyCategory.mk x₂)
          (hy' : SSet.HomotopyCategory.mk y₁ = SSet.HomotopyCategory.mk y₂),
          eqToHom hx'.symm ≫ SSet.HomotopyCategory.homMk e₁ ≫ eqToHom hy' = SSet.HomotopyCategory.homMk e₂ →
          SSet.HomotopyCategory.homMk (e₁.ofEq hx hy) = SSet.HomotopyCategory.homMk e₂ := by
        rintro _ _ _ _ e₁ e₂ rfl rfl hx' hy' hEq
        have : hx' = rfl := rfl
        have : hy' = rfl := rfl
        subst this
        rw [show e₁.ofEq rfl rfl = e₁ from SSet.Edge.ext rfl]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hEq
      have heq2 : eqToHom (congrArg SSet.HomotopyCategory.mk hfs0).symm ≫
          SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f')) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hft0) =
          SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)) := by
        have hEqMap : ∀ {z : C _⦋1⦌} (hz : z = SSet.yonedaEquiv f)
            (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv f')) =
              SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z))
            (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv f')) =
              SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z)),
            eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f')) ≫ eqToHom h2 =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' z) →
            eqToHom (congrArg SSet.HomotopyCategory.mk hfs0).symm ≫
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f')) ≫
              eqToHom (congrArg SSet.HomotopyCategory.mk hft0) =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)) := by
          rintro _ rfl _ _ H; exact H
        exact hEqMap hMapId hfs hft heq
      exact hGen (SSet.Edge.mk' (SSet.yonedaEquiv f')) (SSet.Edge.mk' (SSet.yonedaEquiv f))
        hfs0 hft0 (congrArg SSet.HomotopyCategory.mk hfs0) (congrArg SSet.HomotopyCategory.mk hft0) heq2
    exact (h.mem_left_iff_of_homMk_eq hfs' hft' heq').1 hf'
  · intro hf e
    change ⦋1⦌ ⟶ ⦋1⦌ at e
    by_cases hId : e = 𝟙 ⦋1⦌
    · subst hId
      have hMapId : C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv f) = SSet.yonedaEquiv f := by
        rw [op_id, CategoryTheory.Functor.map_id]; rfl
      refine ⟨f, by rw [hMapId], by rw [hMapId], hf, ?_⟩
      have hGen : ∀ {z : C _⦋1⦌} (hz : z = SSet.yonedaEquiv f)
          (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv f)) =
            SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z))
          (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv f)) =
            SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z)),
          eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)) ≫ eqToHom h2 =
            SSet.HomotopyCategory.homMk (SSet.Edge.mk' z) := by
        rintro _ rfl h1 h2
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hGen hMapId (by rw [hMapId]) (by rw [hMapId])
    · have hDeg : ∃ v : C _⦋0⦌, C.map e.op (SSet.yonedaEquiv f) = C.σ (0 : Fin 1) v := by
        have he01 : e.toOrderHom 0 = e.toOrderHom 1 := by
          have hle := e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          have h0_cases : e.toOrderHom 0 = 0 ∨ e.toOrderHom 0 = 1 := by
            generalize e.toOrderHom 0 = x; fin_cases x <;> simp
          have h1_cases : e.toOrderHom 1 = 0 ∨ e.toOrderHom 1 = 1 := by
            generalize e.toOrderHom 1 = x; fin_cases x <;> simp
          rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
          · rw [h0, h1]
          · exfalso; apply hId
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
            · exact h0
            · exact h1
          · exfalso; rw [h0, h1] at hle; exact absurd hle (by decide)
          · rw [h0, h1]
        let c : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (e.toOrderHom 0)
        have hfac : e = SimplexCategory.σ (0 : Fin 1) ≫ c := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
          · rfl
          · exact he01.symm
        refine ⟨C.map c.op (SSet.yonedaEquiv f), ?_⟩
        rw [hfac, op_comp, CategoryTheory.Functor.map_comp]
        rfl
      obtain ⟨v, hv⟩ := hDeg
      let eDeg : (Δ[1] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 1) ≫ SSet.const v
      have heEq : SSet.yonedaEquiv eDeg = C.map e.op (SSet.yonedaEquiv f) := by
        dsimp only [eDeg]; rw [yonedaEquiv_deg_const, hv]
      refine ⟨eDeg, by rw [heEq], by rw [heEq], ?_, ?_⟩
      · apply h.left_of_isEquivalenceEdge
        apply isIso_homMk_of_edge_eq (SSet.Edge.id v)
          (SSet.Edge.mk' (SSet.yonedaEquiv eDeg)) (by dsimp only [eDeg]; rw [yonedaEquiv_deg_const]; rfl)
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance
      · have hGen : ∀ {z₁ z₂ : C _⦋1⦌} (hz : z₁ = z₂)
            (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z₁) =
              SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z₂))
            (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z₁) =
              SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z₂)),
            eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' z₁) ≫ eqToHom h2 =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' z₂) := by
          rintro _ _ rfl h1 h2
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hGen heEq (by rw [heEq]) (by rw [heEq])

/-- An edge of `C` lies in `C_R` if and only if it belongs to `SR`. -/
theorem IsFactorizationSystem.mem_rightSubcategory_edge_iff {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    (g : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv g ∈ h.rightSubcategory.obj (Opposite.op ⦋1⦌) ↔ g ∈ SR := by
  let _ := h.rightMorphismProperty_isMultiplicative
  change SSet.yonedaEquiv g ∈ (wideHomotopySubcategory C h.rightMorphismProperty).obj (Opposite.op ⦋1⦌) ↔ g ∈ SR
  rw [mem_wideHomotopySubcategory_iff_edges]
  constructor
  · intro hAll
    obtain ⟨g', hgs, hgt, hg', heq⟩ := hAll (𝟙 ⦋1⦌)
    have hMapId : C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv g) = SSet.yonedaEquiv g := by
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    have hgs0 : C.δ (1 : Fin 2) (SSet.yonedaEquiv g') = C.δ (1 : Fin 2) (SSet.yonedaEquiv g) := by
      have h1 : C.δ (1 : Fin 2) (SSet.yonedaEquiv g') =
          C.δ (1 : Fin 2) (C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv g)) :=
        congrArg (fun a : C.HomotopyCategory ↦ a.as.as) hgs
      rw [hMapId] at h1; exact h1
    have hgt0 : C.δ (0 : Fin 2) (SSet.yonedaEquiv g') = C.δ (0 : Fin 2) (SSet.yonedaEquiv g) := by
      have h1 : C.δ (0 : Fin 2) (SSet.yonedaEquiv g') =
          C.δ (0 : Fin 2) (C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv g)) :=
        congrArg (fun a : C.HomotopyCategory ↦ a.as.as) hgt
      rw [hMapId] at h1; exact h1
    have hgs' : edgeSource g' = edgeSource g := by
      rw [edgeSource_eq_d1, edgeSource_eq_d1]; exact hgs0
    have hgt' : edgeTarget g' = edgeTarget g := by
      rw [edgeTarget_eq_d0, edgeTarget_eq_d0]; exact hgt0
    have heq' : SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv g')).ofEq
        (by rw [← edgeSource_eq_d1, hgs', edgeSource_eq_d1])
        (by rw [← edgeTarget_eq_d0, hgt', edgeTarget_eq_d0])) =
        SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g)) := by
      have hGen : ∀ {x₁ y₁ x₂ y₂ : C _⦋0⦌} (e₁ : C.Edge x₁ y₁) (e₂ : C.Edge x₂ y₂)
          (hx : x₁ = x₂) (hy : y₁ = y₂) (hx' : SSet.HomotopyCategory.mk x₁ = SSet.HomotopyCategory.mk x₂)
          (hy' : SSet.HomotopyCategory.mk y₁ = SSet.HomotopyCategory.mk y₂),
          eqToHom hx'.symm ≫ SSet.HomotopyCategory.homMk e₁ ≫ eqToHom hy' = SSet.HomotopyCategory.homMk e₂ →
          SSet.HomotopyCategory.homMk (e₁.ofEq hx hy) = SSet.HomotopyCategory.homMk e₂ := by
        rintro _ _ _ _ e₁ e₂ rfl rfl hx' hy' hEq
        have : hx' = rfl := rfl
        have : hy' = rfl := rfl
        subst this
        rw [show e₁.ofEq rfl rfl = e₁ from SSet.Edge.ext rfl]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hEq
      have heq2 : eqToHom (congrArg SSet.HomotopyCategory.mk hgs0).symm ≫
          SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g')) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hgt0) =
          SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g)) := by
        have hEqMap : ∀ {z : C _⦋1⦌} (hz : z = SSet.yonedaEquiv g)
            (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv g')) =
              SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z))
            (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv g')) =
              SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z)),
            eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g')) ≫ eqToHom h2 =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' z) →
            eqToHom (congrArg SSet.HomotopyCategory.mk hgs0).symm ≫
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g')) ≫
              eqToHom (congrArg SSet.HomotopyCategory.mk hgt0) =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g)) := by
          rintro _ rfl _ _ H; exact H
        exact hEqMap hMapId hgs hgt heq
      exact hGen (SSet.Edge.mk' (SSet.yonedaEquiv g')) (SSet.Edge.mk' (SSet.yonedaEquiv g))
        hgs0 hgt0 (congrArg SSet.HomotopyCategory.mk hgs0) (congrArg SSet.HomotopyCategory.mk hgt0) heq2
    exact (h.mem_right_iff_of_homMk_eq hgs' hgt' heq').1 hg'
  · intro hg e
    change ⦋1⦌ ⟶ ⦋1⦌ at e
    by_cases hId : e = 𝟙 ⦋1⦌
    · subst hId
      have hMapId : C.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv g) = SSet.yonedaEquiv g := by
        rw [op_id, CategoryTheory.Functor.map_id]; rfl
      refine ⟨g, by rw [hMapId], by rw [hMapId], hg, ?_⟩
      have hGen : ∀ {z : C _⦋1⦌} (hz : z = SSet.yonedaEquiv g)
          (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) (SSet.yonedaEquiv g)) =
            SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z))
          (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) (SSet.yonedaEquiv g)) =
            SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z)),
          eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g)) ≫ eqToHom h2 =
            SSet.HomotopyCategory.homMk (SSet.Edge.mk' z) := by
        rintro _ rfl h1 h2
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hGen hMapId (by rw [hMapId]) (by rw [hMapId])
    · have hDeg : ∃ v : C _⦋0⦌, C.map e.op (SSet.yonedaEquiv g) = C.σ (0 : Fin 1) v := by
        have he01 : e.toOrderHom 0 = e.toOrderHom 1 := by
          have hle := e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          have h0_cases : e.toOrderHom 0 = 0 ∨ e.toOrderHom 0 = 1 := by
            generalize e.toOrderHom 0 = x; fin_cases x <;> simp
          have h1_cases : e.toOrderHom 1 = 0 ∨ e.toOrderHom 1 = 1 := by
            generalize e.toOrderHom 1 = x; fin_cases x <;> simp
          rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
          · rw [h0, h1]
          · exfalso; apply hId
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
            · exact h0
            · exact h1
          · exfalso; rw [h0, h1] at hle; exact absurd hle (by decide)
          · rw [h0, h1]
        let c : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (e.toOrderHom 0)
        have hfac : e = SimplexCategory.σ (0 : Fin 1) ≫ c := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
          · rfl
          · exact he01.symm
        refine ⟨C.map c.op (SSet.yonedaEquiv g), ?_⟩
        rw [hfac, op_comp, CategoryTheory.Functor.map_comp]
        rfl
      obtain ⟨v, hv⟩ := hDeg
      let eDeg : (Δ[1] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 1) ≫ SSet.const v
      have heEq : SSet.yonedaEquiv eDeg = C.map e.op (SSet.yonedaEquiv g) := by
        dsimp only [eDeg]; rw [yonedaEquiv_deg_const, hv]
      refine ⟨eDeg, by rw [heEq], by rw [heEq], ?_, ?_⟩
      · apply h.right_of_isEquivalenceEdge
        apply isIso_homMk_of_edge_eq (SSet.Edge.id v)
          (SSet.Edge.mk' (SSet.yonedaEquiv eDeg)) (by dsimp only [eDeg]; rw [yonedaEquiv_deg_const]; rfl)
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance
      · have hGen : ∀ {z₁ z₂ : C _⦋1⦌} (hz : z₁ = z₂)
            (h1 : SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z₁) =
              SSet.HomotopyCategory.mk (C.δ (1 : Fin 2) z₂))
            (h2 : SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z₁) =
              SSet.HomotopyCategory.mk (C.δ (0 : Fin 2) z₂)),
            eqToHom h1.symm ≫ SSet.HomotopyCategory.homMk (SSet.Edge.mk' z₁) ≫ eqToHom h2 =
              SSet.HomotopyCategory.homMk (SSet.Edge.mk' z₂) := by
          rintro _ _ rfl h1 h2
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hGen heEq (by rw [heEq]) (by rw [heEq])

/-! ### Section 5: CoCartesian fibrations and factorization systems (HTT Example 5.2.8.15) -/

/-- Postcomposition map `C_{x/} ⟶ D_{(x ≫ p)/}` on simplicial undercategories. -/
private def undercategoryPostcomp {K C D : SSet.{u}} (x : K ⟶ C) (p : C ⟶ D) :
    simplicialUndercategory x ⟶ simplicialUndercategory (x ≫ p) :=
  (simplicialUndercategoryHomEquiv (x ≫ p) (simplicialUndercategory x)).symm
    ⟨(simplicialUndercategoryHomEquiv x (simplicialUndercategory x) (𝟙 _)).val ≫ p, by
      rw [← Category.assoc, (simplicialUndercategoryHomEquiv x _ (𝟙 _)).property]⟩

private theorem undercategoryPostcomp_homEquiv {K C D T : SSet.{u}} (x : K ⟶ C) (p : C ⟶ D)
    (u : T ⟶ simplicialUndercategory x) :
    (simplicialUndercategoryHomEquiv (x ≫ p) T (u ≫ undercategoryPostcomp x p)).val =
      (simplicialUndercategoryHomEquiv x T u).val ≫ p := by
  rw [simplicialUndercategoryHomEquiv_naturality]
  dsimp only [undercategoryPostcomp]
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have hNat := simplicialUndercategoryHomEquiv_naturality x u (𝟙 _)
  rw [Category.comp_id] at hNat
  rw [← hNat]

private theorem undercategoryPostcomp_projection {K C D : SSet.{u}} (x : K ⟶ C) (p : C ⟶ D) :
    undercategoryPostcomp x p ≫ simplicialUndercategoryProjection (x ≫ p) =
      simplicialUndercategoryProjection x ≫ p := by
  rw [simplicialUndercategoryProjection_homEquiv]
  dsimp only [undercategoryPostcomp]
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have hProj := simplicialUndercategoryProjection_homEquiv x (𝟙 (simplicialUndercategory x))
  rw [Category.id_comp] at hProj
  rw [← hProj]

/-- Book-typed wrapper for `simplicialJoinOpIso`. -/
private def joinOpIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj (simplicialJoin X Y) ≅
      simplicialJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y

private theorem joinOpIso_inv_inl (X Y : SSet.{u}) :
    simplicialJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫ (joinOpIso X Y).inv =
      SSet.opFunctor.map (simplicialJoinInr X Y) := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr X Y).symm

private theorem joinOpIso_inv_inr (X Y : SSet.{u}) :
    simplicialJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫ (joinOpIso X Y).inv =
      SSet.opFunctor.map (simplicialJoinInl X Y) := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl X Y).symm

private theorem opFunctor_map_inj {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : SSet.opFunctor.map f = SSet.opFunctor.map g) : f = g := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h d) (SSet.opObjEquiv.symm x)
  exact SSet.opObjEquiv.symm.injective h1

private theorem opOpIso_hom_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (opOpIso Y).hom = (opOpIso X).hom ≫ f := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem opOpIso_inv_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (opOpIso Y).inv = (opOpIso X).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem opFunctor_map_opOpIso_inv' (X : SSet.{u}) :
    SSet.opFunctor.map (opOpIso X).inv = (opOpIso (SSet.opFunctor.obj X)).inv := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem opFunctor_map_opOpIso_hom' (X : SSet.{u}) :
    SSet.opFunctor.map (opOpIso X).hom = (opOpIso (SSet.opFunctor.obj X)).hom := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem joinOpIso_inv_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) ≫
        (joinOpIso X' Y').inv =
      (joinOpIso X Y).inv ≫ SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality f g).symm

/-- Natural isomorphism `(C_{/x})ᵒᵖ ≅ Cᵒᵖ_{x'/}` for a vertex `x : Δ⁰ ⟶ C`, where
`x' = (stdSimplex.opIso ⦋0⦌).inv ≫ op x : Δ⁰ ⟶ Cᵒᵖ`. -/
private def overcategoryOpIsoUndercategory {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.opFunctor.obj (simplicialOvercategory x) ≅
      simplicialUndercategory ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x) := by
  let x' : (Δ[0] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x
  let φ : SSet.opFunctor.obj (simplicialOvercategory x) ⟶ simplicialUndercategory x' :=
    (simplicialUndercategoryHomEquiv x' _).symm
      ⟨simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) ≫
          (joinOpIso (simplicialOvercategory x) Δ[0]).inv ≫
          SSet.opFunctor.map (simplicialOvercategoryHomEquiv x _ (𝟙 _)).val, by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInl _ _), joinOpIso_inv_inl,
          ← SSet.opFunctor.map_comp, (simplicialOvercategoryHomEquiv x _ (𝟙 _)).property]⟩
  let ψ' : SSet.opFunctor.obj (simplicialUndercategory x') ⟶ simplicialOvercategory x :=
    (simplicialOvercategoryHomEquiv x _).symm
      ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (joinOpIso Δ[0] (simplicialUndercategory x')).inv ≫
          SSet.opFunctor.map (simplicialUndercategoryHomEquiv x' _ (𝟙 _)).val ≫
          (opOpIso C).hom, by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInr _ _), joinOpIso_inv_inr,
          ← SSet.opFunctor.map_comp_assoc, (simplicialUndercategoryHomEquiv x' _ (𝟙 _)).property]
        dsimp only [x']
        rw [SSet.opFunctor.map_comp_assoc, opOpIso_hom_nat]
        have hOp0 : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv = (opOpIso (Δ[0] : SSet.{u})).inv := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [← Category.assoc, hOp0, Iso.inv_hom_id_assoc]⟩
  let ψ : simplicialUndercategory x' ⟶ SSet.opFunctor.obj (simplicialOvercategory x) :=
    (opOpIso _).inv ≫ SSet.opFunctor.map ψ'
  have hJoinId (A B : SSet.{u}) :
      simplicialJoinBifunctor.map ((opOpIso A).inv ×ₘ (opOpIso B).inv) ≫
        (joinOpIso (SSet.opFunctor.obj B) (SSet.opFunctor.obj A)).inv ≫
        SSet.opFunctor.map (joinOpIso A B).inv ≫
        (opOpIso (simplicialJoin A B)).hom = 𝟙 (simplicialJoin A B) := by
    apply LeanFormalizations.Quasicategories.simplicialJoin_endomorphism_eq_id
    · change simplicialJoinInl A B ≫ _ = simplicialJoinInl A B
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), joinOpIso_inv_inl,
        ← SSet.opFunctor.map_comp_assoc, joinOpIso_inv_inr, opOpIso_hom_nat,
        Iso.inv_hom_id_assoc]
    · change simplicialJoinInr A B ≫ _ = simplicialJoinInr A B
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), joinOpIso_inv_inr,
        ← SSet.opFunctor.map_comp_assoc, joinOpIso_inv_inl, opOpIso_hom_nat,
        Iso.inv_hom_id_assoc]
  have hOp0 : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv = (opOpIso (Δ[0] : SSet.{u})).inv := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  refine
    { hom := φ
      inv := ψ
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply opFunctor_map_inj
    apply (cancel_epi (opOpIso (simplicialOvercategory x)).inv).1
    rw [SSet.opFunctor.map_id, Category.comp_id]
    dsimp only [ψ]
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_inv',
      ← opOpIso_inv_nat, ← Category.assoc, ← Category.assoc]
    suffices hEq : (opOpIso (simplicialOvercategory x)).inv ≫ SSet.opFunctor.map φ ≫ ψ' =
        𝟙 (simplicialOvercategory x) by
      rw [Category.assoc ((opOpIso (simplicialOvercategory x)).inv), hEq, Category.id_comp]
    apply (simplicialOvercategoryHomEquiv x _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, ← CategoryTheory.Functor.map_comp_assoc,
      ← CategoryTheory.Functor.map_comp_assoc]
    have hSplit1 :
        simplicialJoinBifunctor.map
            ((((opOpIso (simplicialOvercategory x)).inv ×ₘ 𝟙 Δ[0]) ≫
              (SSet.opFunctor.map φ ×ₘ 𝟙 Δ[0])) ≫
              (𝟙 _ ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv)) =
          simplicialJoinBifunctor.map
              ((opOpIso (simplicialOvercategory x)).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
            simplicialJoinBifunctor.map (SSet.opFunctor.map φ ×ₘ 𝟙 _) := by
      rw [← CategoryTheory.Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      apply Prod.ext <;> simp
    have hNat := joinOpIso_inv_naturality (𝟙 (Δ[0] : SSet.{u})) φ
    rw [SSet.opFunctor.map_id] at hNat
    rw [hSplit1, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (SSet.opFunctor.map φ ×ₘ _)),
      hNat, Category.assoc, ← SSet.opFunctor.map_comp_assoc,
      show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ φ) ≫
          (simplicialUndercategoryHomEquiv x' _ (𝟙 _)).val =
        (simplicialUndercategoryHomEquiv x' _ φ).val from by
          have := simplicialUndercategoryHomEquiv_naturality x' φ (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp_assoc, SSet.opFunctor.map_comp_assoc,
      opOpIso_hom_nat]
    have hNat2 := joinOpIso_inv_naturality (SSet.stdSimplex.opIso ⦋0⦌).inv
      (𝟙 (simplicialOvercategory x).op)
    rw [SSet.opFunctor.map_id] at hNat2
    rw [← Category.assoc (joinOpIso _ _).inv, ← hNat2, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
    have hProd : ((opOpIso (simplicialOvercategory x)).inv ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv) =
        (opOpIso (simplicialOvercategory x)).inv ×ₘ (opOpIso (Δ[0] : SSet.{u})).inv := by
      apply Prod.ext <;> simp [hOp0]
    rw [hProd]
    have hId_assoc := reassoc_of% (hJoinId (simplicialOvercategory x) Δ[0])
    simpa only [Category.assoc] using hId_assoc (simplicialOvercategoryHomEquiv x _ (𝟙 _)).val
  · apply (simplicialUndercategoryHomEquiv x' _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [φ, ψ]
    rw [Equiv.apply_symm_apply]
    have hSplit1 :
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ((opOpIso _).inv ≫ SSet.opFunctor.map ψ')) ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) =
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso _).inv) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.opFunctor.map ψ') := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      apply Prod.ext <;> simp
    rw [← Category.assoc, hSplit1, Category.assoc]
    have hNat := joinOpIso_inv_naturality ψ' (𝟙 (Δ[0] : SSet.{u}))
    rw [SSet.opFunctor.map_id] at hNat
    rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.opFunctor.map ψ')),
      hNat, Category.assoc, ← SSet.opFunctor.map_comp,
      show simplicialJoinBifunctor.map (ψ' ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialOvercategoryHomEquiv x _ (𝟙 _)).val =
        (simplicialOvercategoryHomEquiv x _ ψ').val from by
          have := simplicialOvercategoryHomEquiv_naturality x ψ' (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom', opOpIso_hom_nat]
    have hNat2 := joinOpIso_inv_naturality
      (𝟙 (SSet.opFunctor.obj (simplicialUndercategory x'))) (SSet.stdSimplex.opIso ⦋0⦌).inv
    rw [SSet.opFunctor.map_id] at hNat2
    have hNat2_assoc := reassoc_of% hNat2.symm
    have hId_assoc := reassoc_of% (hJoinId (Δ[0] : SSet.{u}) (simplicialUndercategory x'))
    have hProd : ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ (opOpIso (simplicialUndercategory x')).inv) ≫
        (SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) =
      (opOpIso (Δ[0] : SSet.{u})).inv ×ₘ (opOpIso (simplicialUndercategory x')).inv := by
      apply Prod.ext <;> simp [hOp0]
    simp only [hNat2_assoc, ← simplicialJoinBifunctor.map_comp_assoc, hProd, hId_assoc]
    rfl

private theorem overcategoryOpIsoUndercategory_projection {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (overcategoryOpIsoUndercategory x).hom ≫
        simplicialUndercategoryProjection ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x) =
      SSet.opFunctor.map (simplicialOvercategoryProjection x) := by
  rw [simplicialUndercategoryProjection_homEquiv]
  dsimp only [overcategoryOpIsoUndercategory]
  rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc, joinOpIso_inv_inr, ← SSet.opFunctor.map_comp]
  exact congrArg SSet.opFunctor.map
    ((simplicialOvercategoryProjection_homEquiv x (𝟙 _)).symm.trans (Category.id_comp _))

private theorem overcategoryOpIsoUndercategory_postcomp {C D : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) :
    SSet.opFunctor.map (simplicialOvercategoryPostcomp x p) ≫
        (overcategoryOpIsoUndercategory (x ≫ p)).hom =
      (overcategoryOpIsoUndercategory x).hom ≫
        undercategoryPostcomp ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x)
          (SSet.opFunctor.map p) ≫
        eqToHom (by rw [SSet.opFunctor.map_comp, Category.assoc]) := by
  let x' : (Δ[0] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x
  let xp' : (Δ[0] : SSet.{u}) ⟶ D.op := (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (x ≫ p)
  have hxp : x' ≫ SSet.opFunctor.map p = xp' := by
    dsimp only [x', xp']; rw [Category.assoc, ← SSet.opFunctor.map_comp]
  have hRHS : ∀ {z : (Δ[0] : SSet.{u}) ⟶ D.op} (hz : x' ≫ SSet.opFunctor.map p = z),
      (simplicialUndercategoryHomEquiv z _
        ((overcategoryOpIsoUndercategory x).hom ≫
          undercategoryPostcomp x' (SSet.opFunctor.map p) ≫
          eqToHom (congrArg simplicialUndercategory hz))).val =
      (simplicialUndercategoryHomEquiv x' _ (overcategoryOpIsoUndercategory x).hom).val ≫
        SSet.opFunctor.map p := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id, undercategoryPostcomp_homEquiv]
  apply (simplicialUndercategoryHomEquiv xp' _).injective
  apply Subtype.ext
  rw [hRHS hxp, simplicialUndercategoryHomEquiv_naturality]
  dsimp only [overcategoryOpIsoUndercategory]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hSplit :
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.opFunctor.map (simplicialOvercategoryPostcomp x p)) ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.opFunctor.map (simplicialOvercategoryPostcomp x p)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg simplicialJoinBifunctor.map ?_
    apply Prod.ext <;> simp
  rw [← Category.assoc, hSplit, Category.assoc]
  have hNat := joinOpIso_inv_naturality (simplicialOvercategoryPostcomp x p) (𝟙 (Δ[0] : SSet.{u}))
  rw [SSet.opFunctor.map_id] at hNat
  rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ _)), hNat, Category.assoc,
    ← SSet.opFunctor.map_comp]
  have hPost : simplicialJoinBifunctor.map (simplicialOvercategoryPostcomp x p ×ₘ 𝟙 Δ[0]) ≫
      (simplicialOvercategoryHomEquiv (x ≫ p) _ (𝟙 _)).val =
      (simplicialOvercategoryHomEquiv x _ (𝟙 _)).val ≫ p := by
    have h1 := simplicialOvercategoryHomEquiv_naturality (x ≫ p) (simplicialOvercategoryPostcomp x p) (𝟙 _)
    rw [Category.comp_id] at h1
    rw [← h1]
    have h2 := simplicialOvercategoryHomEquiv_change x (𝟙 (Δ[0] : SSet.{u})) p (Category.id_comp _) (𝟙 _)
    rw [Category.id_comp, show (𝟙 (simplicialOvercategory x) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, Category.id_comp] at h2
    exact h2
  rw [hPost, SSet.opFunctor.map_comp]
  simp only [Category.assoc]

/-- If `p : C ⟶ D` is a coCartesian fibration, every `p`-coCartesian edge is left orthogonal to
every morphism `g` whose image `p(g)` is an equivalence in `D`. -/
private theorem isOrthogonal_of_isCocartesianEdge_of_isEquivalenceEdge_map
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : IsCocartesianFibration p) {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsCocartesianEdge p f) (hg : IsEquivalenceEdge (g ≫ p)) :
    IsOrthogonal f g := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  rw [← isOrthogonal_op_iff, isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  let q : C.op ⟶ D.op := SSet.opFunctor.map p
  let u : (Δ[1] : SSet.{u}) ⟶ C.op := edgeOp g
  let e : (Δ[1] : SSet.{u}) ⟶ C.op := edgeOp f
  have hSrcU : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ C) =
      SSet.const (edgeSource u) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have h1 : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ g) =
        stdSimplex.δ (1 : Fin 2) ≫ u := by
      dsimp only [u, edgeOp]
      rw [← Category.assoc]
      have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
        ext t; fin_cases t; rfl
      rw [hrev] at hnat
      rw [CosimplicialObject.δ, CosimplicialObject.δ, hnat, Category.assoc, ← SSet.opFunctor.map_comp]
    rw [← delta_zero_comp_eq_const_edgeTarget, h1, delta_one_comp_eq_const_edgeSource,
      SSet.yonedaEquiv_const]
  have hSrcUq : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.const (edgeTarget g) ≫ p) =
      SSet.const (edgeSource (u ≫ q)) := by
    rw [SSet.opFunctor.map_comp, ← Category.assoc, hSrcU, SSet.const_comp]
    have : edgeSource (u ≫ q) = q.app (op ⦋0⦌) (edgeSource u) := rfl
    rw [this]
  have hUq_eq : u ≫ q = edgeOp (g ≫ p) := by
    dsimp only [u, q, edgeOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp]
  have hEq_eq : e ≫ q = edgeOp (f ≫ p) := by
    dsimp only [e, q, edgeOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp]
  have huq_equiv : IsEquivalenceEdge (u ≫ q) := by
    rw [hUq_eq]; exact isEquivalenceEdge_op_iff.2 hg
  let U := simplicialUndercategory (SSet.const (edgeSource u) : (Δ[0] : SSet.{u}) ⟶ C.op)
  let V := simplicialUndercategory (SSet.const (edgeSource (u ≫ q)) : (Δ[0] : SSet.{u}) ⟶ D.op)
  let qU : U ⟶ V :=
    undercategoryPostcomp (SSet.const (edgeSource u)) q ≫
      eqToHom (congrArg simplicialUndercategory (by
        rw [SSet.const_comp]; rfl))
  have hqU_proj : qU ≫ simplicialUndercategoryProjection _ =
      simplicialUndercategoryProjection _ ≫ q := by
    have hGen : ∀ {z : (Δ[0] : SSet.{u}) ⟶ D.op} (hz : SSet.const (edgeSource u) ≫ q = z),
        undercategoryPostcomp (SSet.const (edgeSource u)) q ≫
          eqToHom (congrArg simplicialUndercategory hz) ≫
          simplicialUndercategoryProjection z =
        simplicialUndercategoryProjection (SSet.const (edgeSource u)) ≫ q := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp, undercategoryPostcomp_projection]
    simpa only [qU, Category.assoc] using hGen (by rw [SSet.const_comp]; rfl)
  let eU_iso : SSet.opFunctor.obj (simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ C)) ≅ U :=
    overcategoryOpIsoUndercategory (SSet.const (edgeTarget g)) ≪≫
      eqToIso (congrArg simplicialUndercategory hSrcU)
  let eV_iso : SSet.opFunctor.obj (simplicialOvercategory (SSet.const (edgeTarget g) ≫ p)) ≅ V :=
    overcategoryOpIsoUndercategory (SSet.const (edgeTarget g) ≫ p) ≪≫
      eqToIso (congrArg simplicialUndercategory hSrcUq)
  have hIso_sq : SSet.opFunctor.map (simplicialOvercategoryPostcomp (SSet.const (edgeTarget g)) p) ≫
      eV_iso.hom = eU_iso.hom ≫ qU := by
    dsimp only [eU_iso, eV_iso, qU]
    rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, ← Category.assoc,
      overcategoryOpIsoUndercategory_postcomp]
    have hGen : ∀ {x₁ x₂ : (Δ[0] : SSet.{u}) ⟶ C.op} (hx : x₁ = x₂)
        {y₁ y₂ : (Δ[0] : SSet.{u}) ⟶ D.op} (hy1 : x₁ ≫ q = y₁) (hy2 : x₂ ≫ q = y₂)
        (hy : y₁ = y₂),
        undercategoryPostcomp x₁ q ≫ eqToHom (congrArg simplicialUndercategory hy1) ≫
          eqToHom (congrArg simplicialUndercategory hy) =
        eqToHom (congrArg simplicialUndercategory hx) ≫ undercategoryPostcomp x₂ q ≫
          eqToHom (congrArg simplicialUndercategory hy2) := by
      rintro x₁ _ rfl _ _ rfl rfl hy
      have : hy = rfl := rfl
      subst this
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    simpa only [Category.assoc] using
      congrArg (fun m ↦ (overcategoryOpIsoUndercategory (SSet.const (edgeTarget g))).hom ≫ m)
        (hGen hSrcU (by rw [Category.assoc, ← SSet.opFunctor.map_comp]) (by rw [SSet.const_comp]; rfl) hSrcUq)
  have hIso_proj : eU_iso.hom ≫ simplicialUndercategoryProjection _ =
      SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const (edgeTarget g))) := by
    dsimp only [eU_iso]
    have hGen : ∀ {z : (Δ[0] : SSet.{u}) ⟶ C.op} (hz : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const (edgeTarget g)) = z),
        (overcategoryOpIsoUndercategory (SSet.const (edgeTarget g))).hom ≫
          (eqToIso (congrArg simplicialUndercategory hz)).hom ≫
          simplicialUndercategoryProjection z =
        SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const (edgeTarget g))) := by
      rintro _ rfl
      rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, overcategoryOpIsoUndercategory_projection]
    simpa only [Iso.trans_hom, Category.assoc] using hGen hSrcU
  dsimp only
  intro eU heU
  -- Show `eU` is `qU`-Cartesian via HTT Prop 2.4.3.2 (`isCartesianEdge_op_simplicialOvercategoryPostcomp_iff`).
  have heU_cart : IsCartesianEdge qU eU := by
    obtain ⟨f₀, hf₀⟩ := exists_edgeOp_eq (eU ≫ eU_iso.inv)
    have hOpEdge : LeanFormalizations.Quasicategories.opEdgeMap f₀ = eU ≫ eU_iso.inv := hf₀
    have hProj_f0 : LeanFormalizations.Quasicategories.opEdgeMap
        (f₀ ≫ simplicialOvercategoryProjection (SSet.const (edgeTarget g))) = e := by
      have hComp : LeanFormalizations.Quasicategories.opEdgeMap
          (f₀ ≫ simplicialOvercategoryProjection (SSet.const (edgeTarget g))) =
          LeanFormalizations.Quasicategories.opEdgeMap f₀ ≫
            SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const (edgeTarget g))) := by
        change (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map _ = _
        rw [SSet.opFunctor.map_comp, ← Category.assoc]; rfl
      rw [hComp, hOpEdge, Category.assoc, ← hIso_proj, Iso.inv_hom_id_assoc]
      exact heU
    have hCart_f0 : IsCartesianEdge
        (SSet.opFunctor.map (simplicialOvercategoryPostcomp (SSet.const (edgeTarget g)) p))
        (LeanFormalizations.Quasicategories.opEdgeMap f₀) := by
      rw [hp.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff, hProj_f0]
      exact hf
    have hPB : IsPullback eU_iso.inv qU
        (SSet.opFunctor.map (simplicialOvercategoryPostcomp (SSet.const (edgeTarget g)) p))
        eV_iso.inv := by
      have hw : eU_iso.inv ≫ SSet.opFunctor.map
            (simplicialOvercategoryPostcomp (SSet.const (edgeTarget g)) p) =
          qU ≫ eV_iso.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hIso_sq
      exact IsPullback.of_horiz_isIso ⟨hw⟩
    exact isCartesianEdge_of_isPullback hPB eU (by rw [← hOpEdge]; exact hCart_f0)
  -- Factor `cartesianEdgeFiberSquareTop eU (const bU)` through `cartesianEdgeFiberComparison qU eU (const bU)`.
  let bU : U _⦋0⦌ := edgeToUndercategoryVertex u
  let bV : V _⦋0⦌ := edgeToUndercategoryVertex (u ≫ q)
  have hbU_qU : (SSet.const bU : (Δ[0] : SSet.{u}) ⟶ U) ≫ qU = SSet.const bV := by
    apply (simplicialUndercategoryHomEquiv (SSet.const (edgeSource (u ≫ q))) Δ[0]).injective
    apply Subtype.ext
    have hLHS : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource (u ≫ q))) Δ[0]
        (SSet.const bU ≫ qU)).val = (simplicialJoinStdIso 0 0).hom ≫ (u ≫ q) := by
      have hGen : ∀ {z : (Δ[0] : SSet.{u}) ⟶ D.op} (hz : SSet.const (edgeSource u) ≫ q = z),
          (simplicialUndercategoryHomEquiv z Δ[0]
            (SSet.const bU ≫ undercategoryPostcomp (SSet.const (edgeSource u)) q ≫
              eqToHom (congrArg simplicialUndercategory hz))).val =
          (simplicialUndercategoryHomEquiv (SSet.const (edgeSource u)) Δ[0] (SSet.const bU)).val ≫ q := by
        rintro _ rfl
        rw [eqToHom_refl, Category.comp_id, undercategoryPostcomp_homEquiv]
      rw [show SSet.const bU ≫ qU =
          SSet.const bU ≫ undercategoryPostcomp (SSet.const (edgeSource u)) q ≫
            eqToHom (congrArg simplicialUndercategory (by rw [SSet.const_comp]; rfl)) from rfl]
      rw [hGen (by rw [SSet.const_comp]; rfl)]
      rw [← SSet.yonedaEquiv_symm_zero (X := U), ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [bU, edgeToUndercategoryVertex]
      rw [Equiv.apply_symm_apply]
      exact Category.assoc _ _ _
    have hRHS : (simplicialUndercategoryHomEquiv (SSet.const (edgeSource (u ≫ q))) Δ[0]
        (SSet.const bV)).val = (simplicialJoinStdIso 0 0).hom ≫ (u ≫ q) := by
      rw [← SSet.yonedaEquiv_symm_zero (X := V), ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [bV, edgeToUndercategoryVertex]
      rw [Equiv.apply_symm_apply]
    rw [hLHS, hRHS]
  have hOrth_base : IsOrthogonal (u ≫ q) (e ≫ q) :=
    isOrthogonal_of_isEquivalenceEdge_left huq_equiv
  have hTriv_bot : trivialKanFibrations (cartesianEdgeFiberSquareBottom qU eU (SSet.const bU)) := by
    have hTrivV : trivialKanFibrations (cartesianEdgeFiberSquareTop (eU ≫ qU) (SSet.const bV)) :=
      (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 hOrth_base) (eU ≫ qU)
        (by rw [Category.assoc, hqU_proj, ← Category.assoc, heU])
    have hEqBot : cartesianEdgeFiberSquareBottom qU eU (SSet.const bU) =
        eqToHom (congrArg (simplicialOvercategoryFiber (eU ≫ qU)) hbU_qU) ≫
        cartesianEdgeFiberSquareTop (eU ≫ qU) (SSet.const bV) ≫
        eqToHom (congrArg (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ eU ≫ qU)) hbU_qU.symm) := by
      have hGen : ∀ {x₁ x₂ : (Δ[0] : SSet.{u}) ⟶ V} (hx : x₁ = x₂),
          cartesianEdgeFiberSquareTop (eU ≫ qU) x₁ =
          eqToHom (congrArg (simplicialOvercategoryFiber (eU ≫ qU)) hx) ≫
          cartesianEdgeFiberSquareTop (eU ≫ qU) x₂ ≫
          eqToHom (congrArg (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ eU ≫ qU)) hx.symm) := by
        rintro _ _ rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hGen hbU_qU
    rw [hEqBot, trivialKanFibrations_eq_rlp_monomorphisms] at *
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ hTrivV (MorphismProperty.of_isIso _ _))
  have hTriv_comp : trivialKanFibrations (cartesianEdgeFiberComparison qU eU (SSet.const bU)) :=
    trivialKanFibrations_cartesianEdgeFiberComparison heU_cart (SSet.const bU)
  have hTriv_fst : trivialKanFibrations
      (pullback.fst (cartesianEdgeFiberSquareRight qU eU (SSet.const bU))
        (cartesianEdgeFiberSquareBottom qU eU (SSet.const bU))) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv_bot ⊢
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip hTriv_bot
  have hFac : cartesianEdgeFiberComparison qU eU (SSet.const bU) ≫
      cartesianEdgeFiberPullbackComparison qU eU (SSet.const bU) ≫
      pullback.fst (cartesianEdgeFiberSquareRight qU eU (SSet.const bU))
        (cartesianEdgeFiberSquareBottom qU eU (SSet.const bU)) =
      cartesianEdgeFiberSquareTop eU (SSet.const bU) := by
    rw [← Category.assoc, cartesianEdgeFiberComparison_comp_pullbackComparison, pullback.lift_fst]
  have : IsIso (cartesianEdgeFiberPullbackComparison qU eU (SSet.const bU)) :=
    isIso_cartesianEdgeFiberPullbackComparison qU eU (SSet.const bU)
  rw [← hFac, trivialKanFibrations_eq_rlp_monomorphisms] at *
  exact MorphismProperty.comp_mem _ _ _ hTriv_comp
    (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hTriv_fst)

/-- If `cartesianEdgeFiberSquareTop e (const x)` is a trivial Kan fibration in a quasicategory `U`,
then postcomposition with `e` in `U.HomotopyCategory` is injective on `Hom(x, e(0))`. -/
private theorem homMk_cancel_right_of_trivialKanFibrations_cartesianEdgeFiberSquareTop
    {U : SSet.{u}} [U.Quasicategory] {e a b : (Δ[1] : SSet.{u}) ⟶ U} {x y : U _⦋0⦌}
    (ha_src : edgeSource a = x)
    (hb_src : edgeSource b = x)
    (he_tgt : edgeTarget e = y)
    (hTriv : trivialKanFibrations (cartesianEdgeFiberSquareTop e (SSet.const x)))
    (ea : U.Edge x (edgeSource e)) (hea : ea.edge = SSet.yonedaEquiv a)
    (eb : U.Edge x (edgeSource e)) (heb : eb.edge = SSet.yonedaEquiv b)
    (ee : U.Edge (edgeSource e) y) (hee : ee.edge = SSet.yonedaEquiv e)
    (hEq : SSet.HomotopyCategory.homMk ea ≫ SSet.HomotopyCategory.homMk ee =
      SSet.HomotopyCategory.homMk eb ≫ SSet.HomotopyCategory.homMk ee) :
    SSet.HomotopyCategory.homMk ea = SSet.HomotopyCategory.homMk eb := by
  subst he_tgt
  obtain ⟨ecT, hecT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    ((homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map
      (SSet.HomotopyCategory.homMk ea ≫ SSet.HomotopyCategory.homMk ee))
  let ec : U.Edge x (edgeTarget e) := SSet.Edge.ofTruncated ecT
  have hMapA : SSet.Truncated.HomotopyCategory₂.homMk ea.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk ee.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk ec.toTruncated := by
    have h1 := ((homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map_comp
      (SSet.HomotopyCategory.homMk ea) (SSet.HomotopyCategory.homMk ee)).symm.trans hecT.symm
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h1
    exact h1
  have hMapB : SSet.Truncated.HomotopyCategory₂.homMk eb.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk ee.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk ec.toTruncated := by
    have h1 := ((homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map_comp
      (SSet.HomotopyCategory.homMk eb) (SSet.HomotopyCategory.homMk ee)).symm.trans
      ((congrArg (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map hEq.symm).trans hecT.symm)
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h1
    exact h1
  let ta := SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMapA)
  let tb := SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMapB)
  let σa : (Δ[2] : SSet.{u}) ⟶ U := SSet.yonedaEquiv.symm ta.simplex
  let σb : (Δ[2] : SSet.{u}) ⟶ U := SSet.yonedaEquiv.symm tb.simplex
  let c : (Δ[1] : SSet.{u}) ⟶ U := SSet.yonedaEquiv.symm ec.edge
  have hσa_d2 : stdSimplex.δ (2 : Fin 3) ≫ σa = a := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact ta.d₂.trans hea
  have hσa_d0 : stdSimplex.δ (0 : Fin 3) ≫ σa = e := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact ta.d₀.trans hee
  have hσa_d1 : stdSimplex.δ (1 : Fin 3) ≫ σa = c := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact ta.d₁
  have hσb_d2 : stdSimplex.δ (2 : Fin 3) ≫ σb = b := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact tb.d₂.trans heb
  have hσb_d0 : stdSimplex.δ (0 : Fin 3) ≫ σb = e := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply]
    exact tb.d₀.trans hee
  have hσb_d1 : stdSimplex.δ (1 : Fin 3) ≫ σb = c := by
    apply SSet.yonedaEquiv.injective
    rw [CosimplicialObject.δ, yonedaEquiv_stdSimplex_map_comp_general, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact tb.d₁
  -- Build vertices `va, vb` of `U_{/e} ×_U {x}` from `σa, σb`, both mapping to the same vertex `vc`.
  have hInl01 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
    change ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).toOrderHom 0 : Fin 3) = _
    rw [AugmentedSimplexCategory.inl'_eval]; rfl
  have hInr01 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (0 : Fin 3) := by
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  let va : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber e (SSet.const x) :=
    (simplicialOvercategoryFiberHomEquiv e (SSet.const x) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σa, by
        rw [← Category.assoc, hInl01, Category.assoc, hσa_d2, delta_one_comp_eq_const_edgeSource,
          ha_src, SSet.comp_const], by
        rw [← Category.assoc, hInr01, hσa_d0]⟩
  let vb : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber e (SSet.const x) :=
    (simplicialOvercategoryFiberHomEquiv e (SSet.const x) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σb, by
        rw [← Category.assoc, hInl01, Category.assoc, hσb_d2, delta_one_comp_eq_const_edgeSource,
          hb_src, SSet.comp_const], by
        rw [← Category.assoc, hInr01, hσb_d0]⟩
  let vc : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e) (SSet.const x) :=
    va ≫ cartesianEdgeFiberSquareTop e (SSet.const x)
  have hvb_eq : vb ≫ cartesianEdgeFiberSquareTop e (SSet.const x) = vc := by
    apply (simplicialOvercategoryFiberHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) (SSet.const x) Δ[0]).injective
    apply Subtype.ext
    dsimp only [vc]
    rw [simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict]
    dsimp only [va, vb]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    have hD1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) =
        (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [CosimplicialObject.δ, hnat, hD1, Category.assoc, Category.assoc, hσa_d1, hσb_d1]
  -- Construct `bdry : ∂Δ[1] ⟶ U_{/e} ×_U {x}` sending `0 ↦ va` and `1 ↦ vb`, and lift over `σ 0 ≫ vc`.
  have hconst : ∀ (m : ℕ) (s : (∂Δ[1] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)), s.val i = s.val 0 := by
    intro m s i
    have hmem : ¬ Function.Surjective s.val := by
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.property
      exact fun hsurj ↦ hj (hsurj j)
    by_contra hne
    apply hmem
    intro t; fin_cases t
    · by_cases h0 : s.val 0 = 0
      · exact ⟨0, h0⟩
      · have h1 : s.val 0 = 1 := by
          generalize ha : s.val 0 = a at h0 ⊢; fin_cases a
          · exact absurd rfl h0
          · rfl
        have hi0 : s.val i = 0 := by
          generalize hb : s.val i = b; rw [hb] at hne; fin_cases b
          · rfl
          · exact absurd h1.symm hne
        exact ⟨i, hi0⟩
    · by_cases h0 : s.val 0 = 1
      · exact ⟨0, h0⟩
      · have h1 : s.val 0 = 0 := by
          generalize ha : s.val 0 = a at h0 ⊢; fin_cases a
          · rfl
          · exact absurd rfl h0
        have hi1 : s.val i = 1 := by
          generalize hb : s.val i = b; rw [hb] at hne; fin_cases b
          · exact absurd h1.symm hne
          · rfl
        exact ⟨i, hi1⟩
  let va0 : (simplicialOvercategoryFiber e (SSet.const x)) _⦋0⦌ := SSet.yonedaEquiv va
  let vb0 : (simplicialOvercategoryFiber e (SSet.const x)) _⦋0⦌ := SSet.yonedaEquiv vb
  have hva_const : SSet.const va0 = va := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hvb_const : SSet.const vb0 = vb := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let bdry : (∂Δ[1] : SSet.{u}) ⟶ simplicialOvercategoryFiber e (SSet.const x) :=
    { app := fun ⟨⟨m⟩⟩ ↦ TypeCat.ofHom fun s ↦
        if s.val 0 = 0 then (SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
        else (SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
      naturality := fun ⟨⟨m₁⟩⟩ ⟨⟨m₂⟩⟩ φ ↦ by
        apply ConcreteCategory.hom_ext; intro s
        change (if s.val (φ.unop.toOrderHom 0) = 0 then _ else _) =
          (simplicialOvercategoryFiber e (SSet.const x)).map φ (if s.val 0 = 0 then _ else _)
        rw [hconst m₁ s (φ.unop.toOrderHom 0)]
        split_ifs with h0
        · exact ConcreteCategory.congr_hom ((SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _).naturality φ) s.val
        · exact ConcreteCategory.congr_hom ((SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _).naturality φ) s.val }
  have hsq : CommSq bdry (SSet.boundary 1).ι (cartesianEdgeFiberSquareTop e (SSet.const x))
      (stdSimplex.σ (0 : Fin 1) ≫ vc) := ⟨by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro s
    change (cartesianEdgeFiberSquareTop e (SSet.const x)).app (op ⦋m⦌)
        (if s.val 0 = 0 then (SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
         else (SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val) =
      (stdSimplex.σ (0 : Fin 1) ≫ vc).app (op ⦋m⦌) s.val
    have hvc_const : (stdSimplex.σ (0 : Fin 1) ≫ vc) =
        SSet.const (SSet.yonedaEquiv vc) := by
      have h1 : vc = SSet.const (SSet.yonedaEquiv vc) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      conv_lhs => rw [h1]
      rw [SSet.comp_const]
    have hva_map : (SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _) ≫
        cartesianEdgeFiberSquareTop e (SSet.const x) = SSet.const (SSet.yonedaEquiv vc) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc, hva_const]
      exact hvc_const
    have hvb_map : (SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _) ≫
        cartesianEdgeFiberSquareTop e (SSet.const x) = SSet.const (SSet.yonedaEquiv vc) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc, hvb_const, hvb_eq]
      exact hvc_const
    rw [hvc_const]
    split_ifs with h0
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hva_map (op ⦋m⦌)) s.val
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hvb_map (op ⦋m⦌)) s.val⟩
  have hLift : HasLiftingProperty (SSet.boundary 1).ι (cartesianEdgeFiberSquareTop e (SSet.const x)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv _ inferInstance
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
  let γ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategoryFiber e (SSet.const x) := l.l
  have hconst0 : ∀ (z : (simplicialOvercategoryFiber e (SSet.const x)) _⦋0⦌)
      (y : (Δ[1] : SSet.{u}) _⦋0⦌),
      (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) y = z := fun z y ↦ by
    have h := congrArg (fun m ↦ SSet.yonedaEquiv m)
      (SSet.comp_const (SSet.yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ Δ[1]) z)
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using h
  have hγ_d1 : stdSimplex.δ (1 : Fin 2) ≫ γ = va := by
    let liftδ1 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
      SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
        rintro ⟨⟨r⟩⟩ y ⟨z, rfl⟩
        exact (SSet.mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨k, hk⟩ ↦
          Fin.succAbove_ne (1 : Fin 2) (z k) hk⟩)
    have hfac : stdSimplex.δ (1 : Fin 2) ≫ γ = liftδ1 ≫ (SSet.boundary 1).ι ≫ γ := by
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    rw [hfac, l.fac_left]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← hva_const, SSet.yonedaEquiv_const]
    have h0 : (SSet.yonedaEquiv liftδ1).val 0 = 0 := rfl
    change (if (SSet.yonedaEquiv liftδ1).val 0 = 0 then
        (SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ1).val
      else
        (SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ1).val) = va0
    simp only [h0, ↓reduceIte, hconst0]
  have hγ_d0 : stdSimplex.δ (0 : Fin 2) ≫ γ = vb := by
    let liftδ0 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
      SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
        rintro ⟨⟨r⟩⟩ y ⟨z, rfl⟩
        exact (SSet.mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨k, hk⟩ ↦
          Fin.succAbove_ne (0 : Fin 2) (z k) hk⟩)
    have hfac : stdSimplex.δ (0 : Fin 2) ≫ γ = liftδ0 ≫ (SSet.boundary 1).ι ≫ γ := by
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    rw [hfac, l.fac_left]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← hvb_const, SSet.yonedaEquiv_const]
    have h0 : (SSet.yonedaEquiv liftδ0).val 0 = 1 := rfl
    change (if (SSet.yonedaEquiv liftδ0).val 0 = 0 then
        (SSet.const va0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ0).val
      else
        (SSet.const vb0 : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ0).val) = vb0
    rw [h0]
    simp only [one_ne_zero, ↓reduceIte, hconst0]
  -- Restrict `γ` along `δ 1 : Δ⁰ ⟶ Δ¹` on the right join factor to get a 2-simplex `τ : Δ² ⟶ U`
  -- witnessing `(Edge.id x).CompStruct eb ea`!
  let wγ := simplicialOvercategoryFiberHomEquiv e (SSet.const x) Δ[1] γ
  let τ : (Δ[2] : SSet.{u}) ⟶ U :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ wγ.val
  have hτ_d2 : stdSimplex.δ (2 : Fin 3) ≫ τ = stdSimplex.σ (0 : Fin 1) ≫ SSet.const x := by
    dsimp only [τ]
    rw [← Category.assoc, ← Category.assoc]
    have hd2 : stdSimplex.δ.{u} (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hd2, simplicialJoinInl_naturality, Category.id_comp, wγ.property.1, SSet.comp_const,
      SSet.comp_const]
  have hτ_d1 : stdSimplex.δ (1 : Fin 3) ≫ τ = a := by
    dsimp only [τ]
    rw [← Category.assoc, ← Category.assoc]
    have hd1 : stdSimplex.δ.{u} (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.δ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hd1, Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp]
    have hSwap : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
      apply Prod.ext <;> simp
    rw [hSwap, CategoryTheory.Functor.map_comp, Category.assoc]
    have hNat := simplicialOvercategoryFiberHomEquiv_naturality e (SSet.const x) (stdSimplex.δ (1 : Fin 2)) γ
    rw [hγ_d1] at hNat
    rw [← hNat]
    dsimp only [va]
    rw [Equiv.apply_symm_apply, ← Category.assoc (simplicialJoinBifunctor.map _)]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    rw [CosimplicialObject.δ, hnat, ← Category.assoc, Iso.inv_hom_id_assoc]
    have hD2 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) =
        (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hD2, hσa_d2]
  have hτ_d0 : stdSimplex.δ (0 : Fin 3) ≫ τ = b := by
    dsimp only [τ]
    rw [← Category.assoc, ← Category.assoc]
    have hd0 : stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      simp only [CosimplicialObject.δ]
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hd0, Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp]
    have hSwap : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
      apply Prod.ext <;> simp
    rw [hSwap, CategoryTheory.Functor.map_comp, Category.assoc]
    have hNat := simplicialOvercategoryFiberHomEquiv_naturality e (SSet.const x) (stdSimplex.δ (0 : Fin 2)) γ
    rw [hγ_d0] at hNat
    rw [← hNat]
    dsimp only [vb]
    rw [Equiv.apply_symm_apply, ← Category.assoc (simplicialJoinBifunctor.map _)]
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    rw [CosimplicialObject.δ, hnat, ← Category.assoc, Iso.inv_hom_id_assoc]
    have hD2 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) =
        (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hD2, hσb_d2]
  have hComp : (SSet.Edge.id x).CompStruct eb ea :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := by
        change U.map (SimplexCategory.δ (2 : Fin 3)).op (SSet.yonedaEquiv τ) = (SSet.Edge.id x).edge
        rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ, hτ_d2,
          yonedaEquiv_deg_const]; rfl
      d₀ := by
        change U.map (SimplexCategory.δ (0 : Fin 3)).op (SSet.yonedaEquiv τ) = eb.edge
        rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ, hτ_d0, heb]
      d₁ := by
        change U.map (SimplexCategory.δ (1 : Fin 3)).op (SSet.yonedaEquiv τ) = ea.edge
        rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ, hτ_d1, hea] }
  rw [← SSet.HomotopyCategory.homMk_comp_homMk hComp, SSet.HomotopyCategory.homMk_id,
    Category.id_comp]

/-- **HTT Example 5.2.8.15.** Let `p : C ⟶ D` be a coCartesian fibration of ∞-categories. Then
`(SL, SR)` is a factorization system on `C`, where `SL` is the class of `p`-coCartesian morphisms
and `SR` is the class of morphisms `g` of `C` such that `p(g)` is an equivalence in `D`. -/
theorem IsCocartesianFibration.factorizationSystem {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D} (hp : IsCocartesianFibration p) :
    IsFactorizationSystem
      (Set.ofPred (IsCocartesianEdge p))
      (Set.ofPred fun g : (Δ[1] : SSet.{u}) ⟶ C ↦ IsEquivalenceEdge (g ≫ p)) := by
  let SL : Set ((Δ[1] : SSet.{u}) ⟶ C) := Set.ofPred (IsCocartesianEdge p)
  let SR : Set ((Δ[1] : SSet.{u}) ⟶ C) := Set.ofPred fun g ↦ IsEquivalenceEdge (g ≫ p)
  have hOrth : ∀ ⦃f g : (Δ[1] : SSet.{u}) ⟶ C⦄, f ∈ SL → g ∈ SR → IsOrthogonal f g :=
    fun _ _ hf hg ↦ isOrthogonal_of_isCocartesianEdge_of_isEquivalenceEdge_map hp hf hg
  have hFact : ∀ h : (Δ[1] : SSet.{u}) ⟶ C,
      ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
        stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧
        stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR := by
    intro h
    obtain ⟨_, hLiftCocart⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp
    obtain ⟨f, hf_src, hf_p, hf_cocart⟩ :=
      hLiftCocart (h ≫ p) (SSet.const (edgeSource h)) (by
        rw [← delta_one_comp_eq_const_edgeSource, Category.assoc])
    -- Build the outer horn `Λ[2, 0] ⟶ C` with `d₂ = f` and `d₁ = h`, over `σ 1 ≫ (h ≫ p)`.
    let d : (Λ[2, 0] : SSet.{u}) ⟶ C :=
      SSet.horn₂₀.isPushout.desc f h (by
        rw [hf_src, delta_one_comp_eq_const_edgeSource])
    have hd_01 : SSet.horn₂₀.ι₀₁ ≫ d = f := SSet.horn₂₀.isPushout.inl_desc _ _ _
    have hd_02 : SSet.horn₂₀.ι₀₂ ≫ d = h := SSet.horn₂₀.isPushout.inr_desc _ _ _
    have hι01 : SSet.horn₂₀.ι₀₁ ≫ (horn (2 : ℕ) 0).ι = (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hι02 : SSet.horn₂₀.ι₀₂ ≫ (horn (2 : ℕ) 0).ι = (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = SSet.horn₂₀.ι₀₁ := by
      apply (cancel_mono (horn (2 : ℕ) 0).ι).1
      rw [hι01, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hsq : CommSq d (horn (0 + 0 + 2) 0).ι p (stdSimplex.σ (1 : Fin 2) ≫ h ≫ p) := ⟨by
      apply SSet.horn₂₀.isPushout.hom_ext
      · rw [← Category.assoc, hd_01, hf_p, ← Category.assoc, hι01, ← Category.assoc]
        have h21 : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [h21, Category.id_comp]
      · rw [← Category.assoc, hd_02, ← Category.assoc, hι02, ← Category.assoc]
        have h11 : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [h11, Category.id_comp]⟩
    obtain ⟨⟨l⟩⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p f).1 hf_cocart) 0 hsq
      (by rw [hInit, hd_01])
    refine ⟨l.l, ?_, ?_, ?_⟩
    · rw [← hι02, Category.assoc, l.fac_left, hd_02]
    · rw [← hι01, Category.assoc, l.fac_left, hd_01]; exact hf_cocart
    · change IsEquivalenceEdge ((stdSimplex.δ (0 : Fin 3) ≫ l.l) ≫ p)
      rw [Category.assoc, l.fac_right, ← Category.assoc]
      have h01 : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h01, Category.assoc, delta_zero_comp_eq_const_edgeTarget]
      apply isIso_homMk_of_edge_eq (SSet.Edge.id (edgeTarget (h ≫ p)))
        (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const (edgeTarget (h ≫ p)))))
        (by rw [yonedaEquiv_deg_const]; rfl)
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  refine
    { left_retract := ?_
      right_retract := ?_
      orthogonal := fun hf hg ↦ hOrth hf hg
      exists_factorization := hFact }
  · -- Retract stability of `SL`: use `exists_retract_data_of_isOrthogonal` + right-cancellation + HTT 2.4.1.5 & 2.4.1.7.
    intro f' f hr hf
    have hf_orth : f ∈ leftOrthogonal SR := fun g hg ↦ hOrth hf hg
    have hf'_orth : f' ∈ leftOrthogonal SR := mem_leftOrthogonal_of_isEdgeRetract hr hf_orth
    obtain ⟨σ, h1, h2, h0⟩ := hFact f'
    obtain ⟨g₁U, ΔU, hg₁_proj, hΔU_d0, hΔU_d1, hg₁_src, _⟩ :=
      exists_retract_data_of_isOrthogonal σ h1 (hf'_orth _ h0)
    let U := simplicialUndercategory (SSet.const (edgeSource f') : (Δ[0] : SSet.{u}) ⟶ C)
    let bU : U _⦋0⦌ := edgeToUndercategoryVertex f'
    have : U.Quasicategory := quasicategory_simplicialUndercategory _
    -- Show `g₁U` is an equivalence in `U` (hence `g₁ = δ 0 ≫ σ` is an equivalence in `C`).
    let rU : (Δ[1] : SSet.{u}) ⟶ U := stdSimplex.δ (2 : Fin 3) ≫ ΔU
    let v₁ : U _⦋0⦌ := edgeSource g₁U
    have hrU_src : edgeSource rU = bU := by
      have : stdSimplex.δ (1 : Fin 2) ≫ rU = SSet.const bU := by
        dsimp only [rU]; rw [← Category.assoc]
        have h12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [h12, Category.assoc, hΔU_d1, SSet.comp_const]
      have hEq := congrArg SSet.yonedaEquiv ((delta_one_comp_eq_const_edgeSource rU).symm.trans this)
      simpa [SSet.yonedaEquiv_const] using hEq
    have hrU_tgt : edgeTarget rU = v₁ := by
      have : stdSimplex.δ (0 : Fin 2) ≫ rU = SSet.const v₁ := by
        dsimp only [rU]; rw [← Category.assoc]
        have h02 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [h02, Category.assoc, hΔU_d0, delta_one_comp_eq_const_edgeSource]
      have hEq := congrArg SSet.yonedaEquiv ((delta_zero_comp_eq_const_edgeTarget rU).symm.trans this)
      simpa [SSet.yonedaEquiv_const] using hEq
    have hg₁_tgt : edgeTarget g₁U = bU := by
      have : stdSimplex.δ (0 : Fin 2) ≫ g₁U = SSet.const bU := by
        rw [← hΔU_d0, ← Category.assoc]
        have h00 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [h00, Category.assoc, hΔU_d1, SSet.comp_const]
      have hEq := congrArg SSet.yonedaEquiv ((delta_zero_comp_eq_const_edgeTarget g₁U).symm.trans this)
      simpa [SSet.yonedaEquiv_const] using hEq
    let erU : U.Edge bU v₁ := (SSet.Edge.mk' (SSet.yonedaEquiv rU)).ofEq
      (by rw [← edgeSource_eq_d1, hrU_src]) (by rw [← edgeTarget_eq_d0, hrU_tgt])
    let eg₁U : U.Edge v₁ bU := (SSet.Edge.mk' (SSet.yonedaEquiv g₁U)).ofEq
      (by rw [← edgeSource_eq_d1]) (by rw [← edgeTarget_eq_d0, hg₁_tgt])
    have hComp_rg : erU.CompStruct eg₁U (SSet.Edge.id bU) :=
      { simplex := SSet.yonedaEquiv ΔU
        d₂ := by
          change U.map (SimplexCategory.δ (2 : Fin 3)).op (SSet.yonedaEquiv ΔU) = erU.edge
          rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ]; rfl
        d₀ := by
          change U.map (SimplexCategory.δ (0 : Fin 3)).op (SSet.yonedaEquiv ΔU) = eg₁U.edge
          rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ, hΔU_d0]; rfl
        d₁ := by
          change U.map (SimplexCategory.δ (1 : Fin 3)).op (SSet.yonedaEquiv ΔU) = (SSet.Edge.id bU).edge
          rw [← yonedaEquiv_stdSimplex_map_comp_general, ← CosimplicialObject.δ, hΔU_d1]
          have : (SSet.const bU : (Δ[1] : SSet.{u}) ⟶ U) = stdSimplex.σ (0 : Fin 1) ≫ SSet.const bU :=
            (SSet.comp_const _ _).symm
          rw [this, yonedaEquiv_deg_const]; rfl }
    have hrg : SSet.HomotopyCategory.homMk erU ≫ SSet.HomotopyCategory.homMk eg₁U =
        𝟙 (SSet.HomotopyCategory.mk bU) := by
      rw [SSet.HomotopyCategory.homMk_comp_homMk hComp_rg, SSet.HomotopyCategory.homMk_id]
    -- Represent `homMk eg₁U ≫ homMk erU` by an edge `a : Δ¹ ⟶ U` from `v₁` to `v₁`.
    obtain ⟨eaT, heaT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
      ((homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map
        (SSet.HomotopyCategory.homMk eg₁U ≫ SSet.HomotopyCategory.homMk erU))
    let ea : U.Edge v₁ v₁ := SSet.Edge.ofTruncated eaT
    have hMapGR : SSet.Truncated.HomotopyCategory₂.homMk eg₁U.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk erU.toTruncated =
        SSet.Truncated.HomotopyCategory₂.homMk ea.toTruncated := by
      have h1 := ((homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map_comp
        (SSet.HomotopyCategory.homMk eg₁U) (SSet.HomotopyCategory.homMk erU)).symm.trans heaT.symm
      rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
        homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h1
      exact h1
    let t_gr := SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hMapGR)
    have hea_eq : SSet.HomotopyCategory.homMk ea =
        SSet.HomotopyCategory.homMk eg₁U ≫ SSet.HomotopyCategory.homMk erU :=
      (SSet.HomotopyCategory.homMk_comp_homMk t_gr).symm
    let a : (Δ[1] : SSet.{u}) ⟶ U := SSet.yonedaEquiv.symm ea.edge
    have ha_src : edgeSource a = v₁ := by
      rw [edgeSource_eq_d1, Equiv.apply_symm_apply]; exact ea.src_eq
    have ha_tgt : edgeTarget a = v₁ := by
      rw [edgeTarget_eq_d0, Equiv.apply_symm_apply]; exact ea.tgt_eq
    -- Since `f₁ := δ 2 ≫ σ ∈ SL` and `g₁ := δ 0 ≫ σ ∈ SR`, `IsOrthogonal f₁ g₁` holds!
    have hOrth1 : IsOrthogonal (stdSimplex.δ (2 : Fin 3) ≫ σ) (stdSimplex.δ (0 : Fin 3) ≫ σ) :=
      hOrth h2 h0
    have hSrc_eq : edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σ) = edgeSource f' := by
      have : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const (edgeSource f') := by
        rw [← Category.assoc]
        have h12 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [h12, Category.assoc, h1, delta_one_comp_eq_const_edgeSource]
      have hEq := congrArg SSet.yonedaEquiv ((delta_one_comp_eq_const_edgeSource _).symm.trans this)
      simpa [SSet.yonedaEquiv_const] using hEq
    have hTriv1 : trivialKanFibrations (cartesianEdgeFiberSquareTop g₁U (SSet.const v₁)) := by
      have hTriv_raw :=
        (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 hOrth1)
      have hGen : ∀ {x : C _⦋0⦌} (hx : edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σ) = x)
          (e' : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
          (he' : e' ≫ simplicialUndercategoryProjection _ = stdSimplex.δ (0 : Fin 3) ≫ σ)
          (v' : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
          (hv' : (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0] (SSet.const v')).val =
            (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) ≫ σ),
          trivialKanFibrations (cartesianEdgeFiberSquareTop e' (SSet.const v')) := by
        rintro _ rfl e' he' v' hv'
        have hv_eq : v' = edgeToUndercategoryVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
          apply (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource (stdSimplex.δ (2 : Fin 3) ≫ σ)))).injective
          apply Subtype.ext
          rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, hv']
          dsimp only [edgeToUndercategoryVertex]
          rw [Equiv.apply_symm_apply]
        rw [hv_eq]
        exact hTriv_raw e' he'
      exact hGen hSrc_eq g₁U hg₁_proj v₁ hg₁_src
    have hgr : SSet.HomotopyCategory.homMk eg₁U ≫ SSet.HomotopyCategory.homMk erU =
        𝟙 (SSet.HomotopyCategory.mk v₁) := by
      rw [← hea_eq, ← SSet.HomotopyCategory.homMk_id v₁]
      apply homMk_cancel_right_of_trivialKanFibrations_cartesianEdgeFiberSquareTop
        ha_src (by rw [edgeSource_eq_d1, yonedaEquiv_deg_const]; exact (SSet.Edge.id v₁).src_eq)
        hg₁_tgt hTriv1 ea (by dsimp only [a]; rw [Equiv.apply_symm_apply])
        (SSet.Edge.id v₁) (by rw [yonedaEquiv_deg_const]; rfl)
        eg₁U rfl
      rw [hea_eq, Category.assoc, hrg, Category.comp_id, SSet.HomotopyCategory.homMk_id,
        Category.id_comp]
    have : IsIso (SSet.HomotopyCategory.homMk eg₁U) :=
      ⟨SSet.HomotopyCategory.homMk erU, hgr, hrg⟩
    have hg₁_equiv : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
      rw [← hg₁_proj]
      have hMapIso : IsIso ((SSet.mapHomotopyCategory
          (simplicialUndercategoryProjection (SSet.const (edgeSource f')))).map
          (SSet.HomotopyCategory.homMk eg₁U)) := inferInstance
      rw [SSet.mapHomotopyCategory_map_homMk] at hMapIso
      exact isIso_homMk_of_edge_eq (eg₁U.map (simplicialUndercategoryProjection _))
        (SSet.Edge.mk' (SSet.yonedaEquiv (g₁U ≫ simplicialUndercategoryProjection _)))
        (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl) hMapIso
    -- Reverse `σ` to `σOp : Δ² ⟶ Cᵒᵖ` and apply HTT 2.4.1.5 + HTT 2.4.1.7!
    have : C.op.Quasicategory := quasicategory_op
    have : D.op.Quasicategory := quasicategory_op
    let σOp : (Δ[2] : SSet.{u}) ⟶ C.op := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ
    have hδ : ∀ (i j : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j →
        stdSimplex.δ i ≫ σOp = edgeOp (stdSimplex.δ j ≫ σ) := by
      intro i j hij
      dsimp only [σOp, edgeOp]
      rw [← Category.assoc]
      have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
        (SimplexCategory.δ i)
      rw [hij] at hnat
      rw [CosimplicialObject.δ, CosimplicialObject.δ, hnat, Category.assoc, ← SSet.opFunctor.map_comp]
    have hd0_op : stdSimplex.δ (0 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (2 : Fin 3) ≫ σ) :=
      hδ 0 2 (by ext t; fin_cases t <;> rfl)
    have hd2_op : stdSimplex.δ (2 : Fin 3) ≫ σOp = edgeOp (stdSimplex.δ (0 : Fin 3) ≫ σ) :=
      hδ 2 0 (by ext t; fin_cases t <;> rfl)
    have hd1_op : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp f' := by
      rw [hδ 1 1 (by ext t; fin_cases t <;> rfl), h1]
    have : SSet.InnerFibration (SSet.opFunctor.map p) := hp.innerFibration
    have hCart_d0 : IsPCartesianEdge (SSet.opFunctor.map p) (stdSimplex.δ (0 : Fin 3) ≫ σOp) := by
      rw [hd0_op]
      exact h2
    have hCart_d2 : IsPCartesianEdge (SSet.opFunctor.map p) (stdSimplex.δ (2 : Fin 3) ≫ σOp) := by
      rw [hd2_op]
      have hEqOp : IsEquivalenceEdge (edgeOp (stdSimplex.δ (0 : Fin 3) ≫ σ)) :=
        isEquivalenceEdge_op_iff.2 hg₁_equiv
      have h2415 := (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (SSet.opFunctor.map p)
        (SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp (stdSimplex.δ (0 : Fin 3) ≫ σ))))).1 hEqOp
      simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using h2415.1
    have hCart_d1 : IsPCartesianEdge (SSet.opFunctor.map p) (stdSimplex.δ (1 : Fin 3) ≫ σOp) :=
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (SSet.opFunctor.map p) σOp hCart_d0).1
        hCart_d2
    rw [hd1_op] at hCart_d1
    exact hCart_d1
  · -- Retract stability of `SR`: push forward `IsEdgeRetract g' g` along `p` and apply `isEquivalenceEdge_of_isEdgeRetract`.
    intro g' g hr hg
    have hrp : IsEdgeRetract (g' ≫ p) (g ≫ p) := by
      let F := (ihom (Δ[1] : SSet.{u})).map p
      have hA : IsEdgeRetract g' g := hr
      obtain ⟨r⟩ := hA
      refine ⟨?_⟩
      have hsrc : (SSet.mapHomotopyCategory F).obj (SSet.HomotopyCategory.mk (arrowVertex g')) =
          SSet.HomotopyCategory.mk (arrowVertex (g' ≫ p)) :=
        congrArg SSet.HomotopyCategory.mk (arrowVertex_map p g')
      have htgt : (SSet.mapHomotopyCategory F).obj (SSet.HomotopyCategory.mk (arrowVertex g)) =
          SSet.HomotopyCategory.mk (arrowVertex (g ≫ p)) :=
        congrArg SSet.HomotopyCategory.mk (arrowVertex_map p g)
      let rMap := r.map (SSet.mapHomotopyCategory F)
      exact
        { i := eqToHom hsrc.symm ≫ rMap.i ≫ eqToHom htgt
          r := eqToHom htgt.symm ≫ rMap.r ≫ eqToHom hsrc
          retract := by
            rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, ← Category.assoc rMap.i, rMap.retract, Category.id_comp,
              eqToHom_trans, eqToHom_refl] }
    exact isEquivalenceEdge_of_isEdgeRetract hrp hg

/-- **HTT Example 5.2.8.15 (specialization `D ≃ Δ⁰`, right class).** If `D ⟶ Δ⁰` is a categorical
equivalence, then every morphism of `C` maps to an equivalence in `D`, so the right class of
`hp.factorizationSystem` is `Set.univ` (matching Example 5.2.8.9). -/
theorem IsCocartesianFibration.right_eq_univ_of_isCategoricalEquivalence_toPt
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (_hp : IsCocartesianFibration p)
    (hD : SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from D)) :
    (Set.ofPred fun g : (Δ[1] : SSet.{u}) ⟶ C ↦ IsEquivalenceEdge (g ≫ p)) = Set.univ := by
  ext g
  simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
  have : (SSet.mapHomotopyCategory (stdSimplex.isTerminalObj₀.from D)).IsEquivalence :=
    hD.isEquivalence_mapHomotopyCategory
  let e := SSet.Edge.mk' (SSet.yonedaEquiv (g ≫ p))
  have hMapEq : (SSet.mapHomotopyCategory (stdSimplex.isTerminalObj₀.from D)).map
      (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (e.map (stdSimplex.isTerminalObj₀.from D)) :=
    SSet.mapHomotopyCategory_map_homMk _ e
  have hMapIso : IsIso ((SSet.mapHomotopyCategory (stdSimplex.isTerminalObj₀.from D)).map
      (SSet.HomotopyCategory.homMk e)) := by
    rw [hMapEq]
    let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hId : (e.map (stdSimplex.isTerminalObj₀.from D)).edge = (SSet.Edge.id v0).edge := by
      apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    exact isIso_homMk_of_edge_eq (SSet.Edge.id v0) (e.map (stdSimplex.isTerminalObj₀.from D))
      hId.symm (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  exact isIso_of_reflects_iso (SSet.HomotopyCategory.homMk e)
    (SSet.mapHomotopyCategory (stdSimplex.isTerminalObj₀.from D))

/-- **HTT Example 5.2.8.15 (specialization `D ≃ Δ⁰`, left class).** If `p : C ⟶ D` is a
coCartesian fibration and `D ⟶ Δ⁰` is a categorical equivalence, then `p`-coCartesian edges are
precisely the equivalences in `C`, recovering `trivialFactorizationSystem C` (Example 5.2.8.9). -/
theorem IsCocartesianFibration.left_eq_equivalences_of_isCategoricalEquivalence_toPt
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : IsCocartesianFibration p)
    (hD : SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from D)) :
    Set.ofPred (IsCocartesianEdge p) = Set.ofPred (IsEquivalenceEdge (C := C)) := by
  have hR := hp.right_eq_univ_of_isCategoricalEquivalence_toPt hD
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  ext f
  simp only [Set.mem_ofPred]
  have : SSet.InnerFibration (SSet.opFunctor.map p) := hp.innerFibration
  have h2415 := isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (SSet.opFunctor.map p)
    (SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp f)))
  simp only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h2415
  have hfp_equiv : IsEquivalenceEdge (f ≫ p) := by
    have : f ∈ Set.univ := Set.mem_univ f
    rw [← hR] at this
    exact this
  have hfp_op : IsIso (SSet.HomotopyCategory.homMk
      ((SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp f))).map (SSet.opFunctor.map p))) := by
    have hEqOp : IsEquivalenceEdge (edgeOp (f ≫ p)) := isEquivalenceEdge_op_iff.2 hfp_equiv
    have hEdgeEq : (edgeOp f ≫ SSet.opFunctor.map p) = edgeOp (f ≫ p) := by
      dsimp only [edgeOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp]
    exact isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp (f ≫ p))))
      ((SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp f))).map (SSet.opFunctor.map p))
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← hEdgeEq, SSet.yonedaEquiv_comp]; rfl)
      hEqOp
  rw [← isEquivalenceEdge_op_iff]
  change IsCartesianEdge (SSet.opFunctor.map p) (edgeOp f) ↔
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (edgeOp f))))
  rw [h2415]
  exact ⟨fun hf ↦ ⟨hf, hfp_op⟩, fun h ↦ h.1⟩

/-- **HTT Example 5.2.8.15 (specialization `IsIso p`, left class).** If `p : C ⟶ D` is an
isomorphism, every morphism of `C` is `p`-coCartesian. -/
theorem IsCocartesianFibration.left_eq_univ_of_isIso
    {C D : SSet.{u}} {p : C ⟶ D} [IsIso p] :
    Set.ofPred (IsCocartesianEdge p) = Set.univ := by
  ext f
  simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
  exact isCartesianEdge_of_isIso (SSet.opFunctor.map p) (edgeOp f)

/-- **HTT Example 5.2.8.15 (specialization `IsIso p`, right class).** If `p : C ⟶ D` is an
isomorphism, then `p(g)` is an equivalence in `D` if and only if `g` is an equivalence in `C`,
recovering the opposite of Example 5.2.8.9 (`(Set.univ, Set.ofPred IsEquivalenceEdge)`). -/
theorem IsCocartesianFibration.right_eq_equivalences_of_isIso
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D} [IsIso p] :
    (Set.ofPred fun g : (Δ[1] : SSet.{u}) ⟶ C ↦ IsEquivalenceEdge (g ≫ p)) =
      Set.ofPred (IsEquivalenceEdge (C := C)) := by
  ext g
  simp only [Set.mem_ofPred]
  have : (SSet.mapHomotopyCategory p).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso p).isEquivalence_mapHomotopyCategory
  let e := SSet.Edge.mk' (SSet.yonedaEquiv g)
  have hMapEq : (SSet.mapHomotopyCategory p).map (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (e.map p) :=
    SSet.mapHomotopyCategory_map_homMk p e
  have hEq : IsEquivalenceEdge (g ≫ p) ↔
      IsIso ((SSet.mapHomotopyCategory p).map (SSet.HomotopyCategory.homMk e)) := by
    rw [hMapEq]
    constructor
    · intro hg
      exact isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (g ≫ p))) (e.map p)
        (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl) hg
    · intro hg
      exact isIso_homMk_of_edge_eq (e.map p) (SSet.Edge.mk' (SSet.yonedaEquiv (g ≫ p)))
        (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl) hg
  rw [hEq]
  exact ⟨fun hg ↦ isIso_of_reflects_iso (SSet.HomotopyCategory.homMk e) (SSet.mapHomotopyCategory p),
    fun hg ↦ let _ : IsIso (SSet.HomotopyCategory.homMk e) := hg; inferInstance⟩

end

end HigherToposTheory
