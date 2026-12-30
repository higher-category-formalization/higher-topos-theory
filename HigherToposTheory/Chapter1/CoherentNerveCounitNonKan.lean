module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
public import LeanFormalizations.Quasicategories.RightMappingTranspose
public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Non-Kan extensions for the enriched coherent nerve counit

[HTT Warning 1.2.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=47) (April 9, 2017,
printed p. 29) cautions that for a simplicial category `C` one should not necessarily expect
`hC ≃ hN(C)` unless every mapping simplicial set of `C` is a Kan complex. The Book proves the
ordinary-category comparison unconditionally (`nerveHomotopyCategoryToComponents_isEquivalence`)
and the enriched comparison when every mapping simplicial set is a Kan complex
(`coherentNerveCounit_isGeometricEquivalence`).

This module formalizes two non-Kan positive results on the actual enriched coherent nerve counit
`C[N(C)] ⟶ C` (in a common object and hom universe `u`), following `@Yonoha`'s mathematical
routes posted on Hub `#3574`:

1. **Unconditional split-surjectivity in `KanHomotopyCategory`** (adapted from `@Yonoha`,
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8030258168):
   for every `C : SmallSimplicialCategory.{u}` (with no Kan or inner-fibrancy assumption) and
   every pair of nerve vertices `x y`, the explicit right-mapping lift
   `coherentNerveCounitHomLift x y` satisfies the strict factorization
   `coherentNerveCounitHomLift_comp` against the unconditional `Q`-projection
   `coherentRightMappingProjection`. Inverting the `Q`-projection in `KanHomotopyCategory` gives
   an explicit natural section `coherentNerveCounitHomSection x y` of the actual enriched counit
   hom map (`coherentNerveCounitHomSection_comp`, `coherentNerveCounitHomSection_naturality`,
   `coherentNerveCounitHom_hasSection_inKanHo`, `coherentNerveCounitHom_splitEpi_inKanHo`).

2. **Non-inner-fibrant positive case on nonsingular walking arrows `W(K)`** (following `@Yonoha`,
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540):
   for every nonsingular simplicial set `K` (`[K.Nonsingular]`), including non-inner-fibrant
   examples such as `∂Δ[2]` and `Λ[2, 1]`, the actual enriched counit
   `coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)` is a geometric
   equivalence (`coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence`) and a
   geometric weak equivalence on every hom object
   (`coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence`).

## Scope note

Neither result decides the general enriched question of HTT Warning 1.2.3.3 for arbitrary
non-fibrant simplicial categories (which remains open in the Book); `docs/ledger.csv` row
`1.2.3.3` therefore remains `planned`.

## Attribution

* `@Yonoha`,
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8030258168:
  mathematical route and Lean candidate for `coherentNerveCounitHomLift`,
  `coherentNerveCounitHomLift_comp`, and `coherentNerveCounitHom_hasSection_inKanHo`, plus the
  naturality-of-sections architecture.
* `@Yonoha`,
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540:
  mathematical proof architecture for nonsingular walking arrows (adjacent-repeat prism rigidity
  `nonsingular_δ_eq_of_adjacent_vertices_eq` and `nonsingular_homotopy_eq_of_vertex_eq`,
  `Q_p × Q_q` projection rigidity, two-block quotient identification, and double `Q`-realization
  evaluation via bisimplicial diagonal invariance).
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open LeanFormalizations.Quasicategories RightMappingComparison SimplicialWalkingArrow
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "v" =>
  (coherentRealizationObjectsIso :
    coherentRealization ⋙ RightMappingComparison.objects ≅ RightMappingComparison.vertices)
local notation "vertexOf" => vertex coherentRealization v

/-! ### Part 1: Unconditional split-surjectivity of the actual enriched counit -/

/-- The actual enriched counit hom map between `vertexOf x` and `vertexOf y`, transported along
`coherentNerveVertexEquiv_apply` to the nerve-vertex hom object. -/
private abbrev counitHom {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    (vertexOf x ⟶[SSet.{u}] vertexOf y) ⟶
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) :=
  homMap (coherentRealizationAdjunction.counit.app C)
    (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm

/-- The explicit lift from the `Q`-realization of `C(x, y)` into the realized hom object of
`C[N(C)]`, without any Kan or inner-fibrancy hypothesis on `C`.

Adapted from `@Yonoha`'s candidate in
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8030258168. -/
def coherentNerveCounitHomLift {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    rightMappingRealization.obj
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) ⟶
      (vertexOf x ⟶[SSet.{u}] vertexOf y) :=
  let K := coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y
  rightMappingRealization.map
    (((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app K) ≫
      (coherentNerveRightMappingIso x y).inv) ≫
    rightMappingComparison x y

/-- Strict factorization of the actual enriched counit hom map along `coherentNerveCounitHomLift`:
composing with the counit recovers the unconditional `Q`-realization projection.

Adapted from `@Yonoha`'s candidate in
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8030258168. -/
theorem coherentNerveCounitHomLift_comp {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveCounitHomLift x y ≫
      homMap (coherentRealizationAdjunction.counit.app C)
        (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm =
      coherentRightMappingProjection.app _ := by
  let K := coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y
  let i := coherentNerveRightMappingIso x y
  let m : K ⟶ _ :=
    (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app K
  have h : rightMappingRealization.map i.hom ≫ coherentRightMappingAdjunction.counit.app K =
      coherentNerveRightMappingComposite x y := by
    dsimp only [i]
    rw [coherentNerveRightMappingIso_hom]
    exact rightMappingAdjunction_map_homEquiv_counit v _
  change (rightMappingRealization.map (m ≫ i.inv) ≫ rightMappingComparison x y) ≫
      homMap (coherentRealizationAdjunction.counit.app C)
        (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm =
    coherentRightMappingProjection.app K
  rw [Category.assoc, ← coherentNerveRightMappingComposite_eq_homMap,
    ← h, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact projectionMate_counit _ _ K

/-- Naturality of `coherentNerveCounitHomLift` under any enriched functor `F : C ⟶ D`. -/
theorem coherentNerveCounitHomLift_naturality {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    rightMappingRealization.map
      (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) ≫
      coherentNerveCounitHomLift
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x)
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y) =
    coherentNerveCounitHomLift x y ≫
      realizedHomMap coherentRealization v (simplicialNerveFunctor.map F) (x := x) (y := y)
        rfl rfl := by
  let x' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) x
  let y' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) y
  let f := homMap F (coherentNerveVertexEquiv_naturality F x).symm
    (coherentNerveVertexEquiv_naturality F y).symm
  let m := projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
  have hIso : (rightMappingSingular v).map f ≫ (coherentNerveRightMappingIso x' y').inv =
      (coherentNerveRightMappingIso x y).inv ≫
        rightMappingSpaceMap (simplicialNerveFunctor.map F) x y :=
    (Iso.comp_inv_eq _).mpr ((Iso.eq_inv_comp _).mpr
      (coherentNerveRightMappingIso_naturality x y F).symm)
  have hMap : f ≫ m.app _ ≫ (coherentNerveRightMappingIso x' y').inv =
      m.app _ ≫ (coherentNerveRightMappingIso x y).inv ≫
        rightMappingSpaceMap (simplicialNerveFunctor.map F) x y := by
    rw [← Category.assoc]
    have hnat : f ≫ m.app _ = m.app _ ≫ (rightMappingSingular v).map f := m.naturality f
    rw [hnat, Category.assoc, hIso]
  unfold coherentNerveCounitHomLift
  change rightMappingRealization.map f ≫
      rightMappingRealization.map (m.app _ ≫ (coherentNerveRightMappingIso x' y').inv) ≫
        rightMappingComparison x' y' =
    (rightMappingRealization.map (m.app _ ≫ (coherentNerveRightMappingIso x y).inv) ≫
      rightMappingComparison x y) ≫ _
  rw [← Functor.map_comp_assoc, hMap, ← Category.assoc (m.app _), Functor.map_comp,
    Category.assoc, Category.assoc,
    rightMappingComparison_naturality (simplicialNerveFunctor.map F) x y]

/-- The explicit section of the actual enriched counit hom map in `KanHomotopyCategory`,
defined unconditionally for every small simplicial category `C` and nerve vertices `x y`. -/
def coherentNerveCounitHomSection {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    toKanHomotopyCategory.obj
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) ⟶
    toKanHomotopyCategory.obj (vertexOf x ⟶[SSet.{u}] vertexOf y) :=
  letI := isIso_map_coherentRightMappingProjection
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y)
  inv (toKanHomotopyCategory.map (coherentRightMappingProjection.app _)) ≫
    toKanHomotopyCategory.map (coherentNerveCounitHomLift x y)

/-- The section `coherentNerveCounitHomSection x y` is a right inverse to the image of the
actual enriched counit hom map in `KanHomotopyCategory`. -/
theorem coherentNerveCounitHomSection_comp {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveCounitHomSection x y ≫
      toKanHomotopyCategory.map
        (homMap (coherentRealizationAdjunction.counit.app C)
          (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm) =
      𝟙 _ := by
  let _ := isIso_map_coherentRightMappingProjection
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y)
  unfold coherentNerveCounitHomSection
  rw [Category.assoc, ← Functor.map_comp, coherentNerveCounitHomLift_comp, IsIso.inv_hom_id]

/-- Naturality of `coherentNerveCounitHomSection` in `KanHomotopyCategory` under any enriched
functor `F : C ⟶ D`. -/
theorem coherentNerveCounitHomSection_naturality {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    toKanHomotopyCategory.map
      (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) ≫
      coherentNerveCounitHomSection
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x)
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y) =
    coherentNerveCounitHomSection x y ≫
      toKanHomotopyCategory.map
        (realizedHomMap coherentRealization v (simplicialNerveFunctor.map F) (x := x) (y := y)
          rfl rfl) := by
  let x' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) x
  let y' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) y
  let f := homMap F (coherentNerveVertexEquiv_naturality F x).symm
    (coherentNerveVertexEquiv_naturality F y).symm
  let _ := isIso_map_coherentRightMappingProjection
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y)
  let _ := isIso_map_coherentRightMappingProjection
    (coherentNerveVertexEquiv D x' ⟶[SSet.{u}] coherentNerveVertexEquiv D y')
  unfold coherentNerveCounitHomSection
  have hProj : toKanHomotopyCategory.map f ≫
      inv (toKanHomotopyCategory.map (coherentRightMappingProjection.app _)) =
      inv (toKanHomotopyCategory.map (coherentRightMappingProjection.app _)) ≫
        toKanHomotopyCategory.map (rightMappingRealization.map f) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality f).symm
  rw [← Category.assoc, hProj, Category.assoc, ← Functor.map_comp,
    coherentNerveCounitHomLift_naturality F x y, Functor.map_comp, Category.assoc]

/-- Unconditional split-surjectivity of the actual enriched counit hom map in
`KanHomotopyCategory` (no Kan or inner-fibrancy assumption on `C`).

Adapted from `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8030258168. -/
theorem coherentNerveCounitHom_hasSection_inKanHo {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    ∃ s : toKanHomotopyCategory.obj
        ((coherentRealizationAdjunction.counit.app C).obj (vertexOf x) ⟶[SSet.{u}]
          (coherentRealizationAdjunction.counit.app C).obj (vertexOf y)) ⟶
        toKanHomotopyCategory.obj (vertexOf x ⟶[SSet.{u}] vertexOf y),
      s ≫ toKanHomotopyCategory.map
        ((coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)) = 𝟙 _ := by
  have heq : ((coherentRealizationAdjunction.counit.app C).obj (vertexOf x) ⟶[SSet.{u}]
      (coherentRealizationAdjunction.counit.app C).obj (vertexOf y)) =
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) := by
    rw [coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_apply]
  refine ⟨toKanHomotopyCategory.map (eqToHom heq) ≫ coherentNerveCounitHomSection x y, ?_⟩
  have hcancel : toKanHomotopyCategory.map
      ((coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)) =
      toKanHomotopyCategory.map
        (homMap (coherentRealizationAdjunction.counit.app C)
          (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm) ≫
      toKanHomotopyCategory.map (eqToHom heq.symm) := by
    rw [← Functor.map_comp]
    congr 1
    simp [homMap]
  rw [Category.assoc, hcancel, ← Category.assoc (coherentNerveCounitHomSection x y),
    coherentNerveCounitHomSection_comp, Category.id_comp, ← Functor.map_comp,
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]

/-- Packaged `SplitEpi` witness for the actual enriched counit hom map in `KanHomotopyCategory`. -/
def coherentNerveCounitHom_splitEpi_inKanHo {C : SmallSimplicialCategory.{u}}
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    SplitEpi (toKanHomotopyCategory.map
      ((coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y))) where
  section_ := (coherentNerveCounitHom_hasSection_inKanHo x y).choose
  id := (coherentNerveCounitHom_hasSection_inKanHo x y).choose_spec

/-- Object-indexed form of unconditional split-surjectivity in `KanHomotopyCategory`. -/
theorem coherentNerveCounitHom_hasSection_inKanHo_ofObjects {C : SmallSimplicialCategory.{u}}
    (X Y : C) :
    ∃ s : toKanHomotopyCategory.obj (X ⟶[SSet.{u}] Y) ⟶
        toKanHomotopyCategory.obj
          (vertexOf ((coherentNerveVertexEquiv C).symm X) ⟶[SSet.{u}]
            vertexOf ((coherentNerveVertexEquiv C).symm Y)),
      s ≫ toKanHomotopyCategory.map
        (homMap (coherentRealizationAdjunction.counit.app C)
          (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
          (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])) = 𝟙 _ := by
  let x := (coherentNerveVertexEquiv C).symm X
  let y := (coherentNerveVertexEquiv C).symm Y
  have hx : (coherentRealizationAdjunction.counit.app C).obj (vertexOf x) = X := by
    rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]
  have hy : (coherentRealizationAdjunction.counit.app C).obj (vertexOf y) = Y := by
    rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]
  have eHom : ((coherentRealizationAdjunction.counit.app C).obj (vertexOf x) ⟶[SSet.{u}]
      (coherentRealizationAdjunction.counit.app C).obj (vertexOf y)) = (X ⟶[SSet.{u}] Y) := by
    rw [hx, hy]
  obtain ⟨s, hs⟩ := coherentNerveCounitHom_hasSection_inKanHo x y
  refine ⟨toKanHomotopyCategory.map (eqToHom eHom.symm) ≫ s, ?_⟩
  have hc : homMap (coherentRealizationAdjunction.counit.app C) hx hy =
      (coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y) ≫
        eqToHom eHom := rfl
  rw [Category.assoc, hc, Functor.map_comp, ← Category.assoc s, hs, Category.id_comp,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]

/-! ### Part 2: Adjacent-repeat prism rigidity for nonsingular simplicial sets -/

/-- In a nonsingular simplicial set `K`, if two adjacent vertices `i` and `i + 1` of a
`(d + 1)`-simplex `z` agree, then its `i`-th and `(i + 1)`-th faces are equal.

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
theorem nonsingular_δ_eq_of_adjacent_vertices_eq {K : SSet.{u}} [K.Nonsingular]
    {d : ℕ} (z : K _⦋d + 1⦌) (i : Fin (d + 1))
    (h : K.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op z =
      K.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op z) :
    K.δ i.castSucc z = K.δ i.succ z := by
  obtain ⟨m, σ, _, ⟨y, hy⟩, rfl⟩ := K.exists_nonDegenerate z
  have hconst : SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc ≫ σ =
      SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ ≫ σ := by
    apply SSet.Nonsingular.injective_map y hy
    have hcomp : ∀ (f : ⦋0⦌ ⟶ ⦋d + 1⦌),
        K.map (f ≫ σ).op y = K.map f.op (K.map σ.op y) := fun f ↦ by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rw [hcomp, hcomp]
    exact h
  have hσ : σ.toOrderHom i.castSucc = σ.toOrderHom i.succ :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋m⦌ ↦ f.toOrderHom 0) hconst
  have hδ : SimplexCategory.δ i.castSucc ≫ σ = SimplexCategory.δ i.succ ≫ σ := by
    apply SimplexCategory.Hom.ext
    ext k
    apply congrArg Fin.val
    change σ.toOrderHom (i.castSucc.succAbove k) = σ.toOrderHom (i.succ.succAbove k)
    rcases lt_trichotomy k i with hlt | heq | hgt
    · rw [Fin.succAbove_of_castSucc_lt i.castSucc k (Fin.castSucc_lt_castSucc_iff.mpr hlt),
        Fin.succAbove_of_castSucc_lt i.succ k
          (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) i.castSucc_lt_succ)]
    · subst heq
      rw [Fin.succAbove_of_le_castSucc k.castSucc k le_rfl,
        Fin.succAbove_of_castSucc_lt k.succ k k.castSucc_lt_succ]
      exact hσ.symm
    · rw [Fin.succAbove_of_le_castSucc i.castSucc k (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
        Fin.succAbove_of_le_castSucc i.succ k (Fin.succ_le_castSucc_iff.mpr hgt)]
  change K.map (SimplexCategory.δ i.castSucc).op (K.map σ.op y) =
    K.map (SimplexCategory.δ i.succ).op (K.map σ.op y)
  have hcomp : ∀ (f : ⦋d⦌ ⟶ ⦋d + 1⦌),
      K.map f.op (K.map σ.op y) = K.map (f ≫ σ).op y := fun f ↦ by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rw [hcomp, hcomp, hδ]

/-- The monotone `d`-simplex of `Δ[1]` with `j` zeros followed by `d + 1 - j` ones. -/
private def stepInterval (d : ℕ) (j : Fin (d + 2)) : (Δ[1] : SSet.{u}) _⦋d⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun k : Fin (d + 1) ↦ if k.val < j.val then 0 else 1, by
      intro a b hab
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le 1
      · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) hb) ha
      · exact le_rfl⟩)

private theorem stepInterval_zero (d : ℕ) :
    stepInterval.{u} d 0 = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋1⦌ 1) := by
  apply stdSimplex.objEquiv.injective
  rw [stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext k
  simp

private theorem stepInterval_last (d : ℕ) :
    stepInterval.{u} d (Fin.last (d + 1)) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋1⦌ 0) := by
  apply stdSimplex.objEquiv.injective
  rw [stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext k
  change (if k.val < d + 1 then (0 : Fin 2) else 1).val = (0 : Fin 2).val
  have hk : k.val < d + 1 := k.isLt
  simp [hk]

private theorem δ_castSucc_stepInterval (d : ℕ) (i : Fin (d + 1)) :
    (Δ[1] : SSet.{u}).δ i.castSucc (stepInterval (d + 1) i.succ.castSucc) =
      stepInterval d i.castSucc := by
  apply stdSimplex.objEquiv.injective
  change (SimplexCategory.δ i.castSucc ≫
      stdSimplex.objEquiv (stepInterval.{u} (d + 1) i.succ.castSucc)) =
    stdSimplex.objEquiv (stepInterval.{u} d i.castSucc)
  rw [stepInterval, stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply SimplexCategory.Hom.ext
  ext k
  apply congrArg Fin.val
  change (if (i.castSucc.succAbove k).val < i.val + 1 then (0 : Fin 2) else 1) =
    if k.val < i.val then 0 else 1
  rcases lt_or_ge k i with hlt | hge
  · have h1 : (i.castSucc.succAbove k).val = k.val := by
      rw [Fin.succAbove_of_castSucc_lt i.castSucc k (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
      rfl
    have hk : k.val < i.val := hlt
    have hk' : k.val < i.val + 1 := Nat.lt_succ_of_lt hk
    simp [h1, hk, hk']
  · have h1 : (i.castSucc.succAbove k).val = k.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc i.castSucc k (Fin.castSucc_le_castSucc_iff.mpr hge)]
      rfl
    have hk : ¬ (k.val < i.val) := not_lt.mpr hge
    have hk' : ¬ (k.val + 1 < i.val + 1) := by omega
    simp [h1, hk, hk']

private theorem δ_succ_stepInterval (d : ℕ) (i : Fin (d + 1)) :
    (Δ[1] : SSet.{u}).δ i.succ (stepInterval (d + 1) i.succ.castSucc) =
      stepInterval d i.succ := by
  apply stdSimplex.objEquiv.injective
  change (SimplexCategory.δ i.succ ≫
      stdSimplex.objEquiv (stepInterval.{u} (d + 1) i.succ.castSucc)) =
    stdSimplex.objEquiv (stepInterval.{u} d i.succ)
  rw [stepInterval, stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply SimplexCategory.Hom.ext
  ext k
  apply congrArg Fin.val
  change (if (i.succ.succAbove k).val < i.val + 1 then (0 : Fin 2) else 1) =
    if k.val < i.val + 1 then 0 else 1
  rcases le_or_gt k i with hle | hgt
  · have h1 : (i.succ.succAbove k).val = k.val := by
      rw [Fin.succAbove_of_castSucc_lt i.succ k (Fin.castSucc_lt_succ_iff.mpr hle)]
      rfl
    have hk : k.val < i.val + 1 := Nat.lt_succ_of_le hle
    simp [h1, hk]
  · have h1 : (i.succ.succAbove k).val = k.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc i.succ k (Fin.succ_le_castSucc_iff.mpr hgt)]
      rfl
    have hk : ¬ (k.val < i.val + 1) := by omega
    have hk' : ¬ (k.val + 1 < i.val + 1) := by omega
    simp [h1, hk, hk']

/-- Any simplicial homotopy `H : X ⊗ Δ[1] ⟶ K` into a nonsingular simplicial set `K` whose
endpoint maps agree on all vertices has strictly equal endpoint maps.

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
theorem nonsingular_homotopy_eq_of_vertex_eq {X K : SSet.{u}} [K.Nonsingular]
    (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ K)
    (hv : ∀ x : X _⦋0⦌, (SSet.ι₀ ≫ H).app (op ⦋0⦌) x = (SSet.ι₁ ≫ H).app (op ⦋0⦌) x) :
    SSet.ι₀ ≫ H = SSet.ι₁ ≫ H := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  have hStep : ∀ i : Fin (d + 1),
      H.app (op ⦋d⦌) (x, stepInterval d i.castSucc) =
      H.app (op ⦋d⦌) (x, stepInterval d i.succ) := by
    intro i
    let p : (X ⊗ (Δ[1] : SSet.{u})) _⦋d + 1⦌ := (X.σ i x, stepInterval (d + 1) i.succ.castSucc)
    have hadj : K.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op (H.app (op ⦋d + 1⦌) p) =
        K.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op (H.app (op ⦋d + 1⦌) p) := by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      have hx0 : X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op (X.σ i x) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x := by
        change X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op
            (X.map (SimplexCategory.σ i).op x) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        have hcomp : SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc ≫ SimplexCategory.σ i =
            SimplexCategory.const ⦋0⦌ ⦋d⦌ i := by
          apply SimplexCategory.Hom.ext; ext a
          exact congrArg Fin.val (Fin.predAbove_castSucc_self i)
        rw [hcomp]
      have hx1 : X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op (X.σ i x) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x := by
        change X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op
            (X.map (SimplexCategory.σ i).op x) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        have hcomp : SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ ≫ SimplexCategory.σ i =
            SimplexCategory.const ⦋0⦌ ⦋d⦌ i := by
          apply SimplexCategory.Hom.ext; ext a
          exact congrArg Fin.val (Fin.predAbove_succ_self i)
        rw [hcomp]
      have ht0 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op
          (stepInterval (d + 1) i.succ.castSucc) =
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
        apply stdSimplex.objEquiv.injective
        change SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc ≫
            stdSimplex.objEquiv (stepInterval.{u} (d + 1) i.succ.castSucc) = _
        rw [stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext
        ext a
        apply congrArg Fin.val
        change (if i.val < i.val + 1 then (0 : Fin 2) else 1) = 0
        simp
      have ht1 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op
          (stepInterval (d + 1) i.succ.castSucc) =
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
        apply stdSimplex.objEquiv.injective
        change SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ ≫
            stdSimplex.objEquiv (stepInterval.{u} (d + 1) i.succ.castSucc) = _
        rw [stepInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext
        ext a
        apply congrArg Fin.val
        change (if i.val + 1 < i.val + 1 then (0 : Fin 2) else 1) = 1
        simp
      change H.app (op ⦋0⦌)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op (X.σ i x),
            (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.castSucc).op
              (stepInterval (d + 1) i.succ.castSucc)) =
        H.app (op ⦋0⦌)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op (X.σ i x),
            (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ i.succ).op
              (stepInterval (d + 1) i.succ.castSucc))
      rw [hx0, hx1, ht0, ht1]
      exact hv (X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)
    have hδ := nonsingular_δ_eq_of_adjacent_vertices_eq (H.app (op ⦋d + 1⦌) p) i hadj
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at hδ
    have hd0 : (X ⊗ (Δ[1] : SSet.{u})).δ i.castSucc p = (x, stepInterval d i.castSucc) := by
      refine Prod.ext ?_ (δ_castSucc_stepInterval d i)
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := i)) x
    have hd1 : (X ⊗ (Δ[1] : SSet.{u})).δ i.succ p = (x, stepInterval d i.succ) := by
      refine Prod.ext ?_ (δ_succ_stepInterval d i)
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := i)) x
    rwa [hd0, hd1] at hδ
  have hTel : ∀ (k : ℕ) (hk : k ≤ d + 1),
      H.app (op ⦋d⦌) (x, stepInterval d 0) =
      H.app (op ⦋d⦌) (x, stepInterval d ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hStep ⟨k, Nat.lt_of_succ_le hk⟩)
  have hEnd := hTel (d + 1) le_rfl
  change H.app (op ⦋d⦌) (x, stepInterval d 0) =
    H.app (op ⦋d⦌) (x, stepInterval d (Fin.last (d + 1))) at hEnd
  rw [stepInterval_zero, stepInterval_last] at hEnd
  exact hEnd.symm

/-- On vertices (0-simplices), the projection-followed-by-section endomorphism of `Q_p` is the
identity, because every nonempty subset of `[p]` collapses to the initial segment ending at its
maximum. -/
private theorem subdivisionQuotient_proj_section_vertex (p : ℕ)
    (q : (subdivisionCollapseQuotient.{u}.obj ⦋p⦌) _⦋0⦌) :
    (subdivisionQuotientProjection.app ⦋p⦌ ≫ SubdivisionCollapseQuotient.sectionMap p).app
      (op ⦋0⦌) q = q := by
  refine Quotient.inductionOn q (fun x ↦ ?_)
  change (SubdivisionCollapseQuotient.mk p).app (op ⦋0⦌) _ =
    (SubdivisionCollapseQuotient.mk p).app (op ⦋0⦌) x
  rw [SubdivisionCollapseQuotient.mk_eq_iff]
  let s : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (p + 1))) := x.obj 0
  let m : Fin (p + 1) := (s.finset.max' s.nonempty).down
  refine ⟨m, fun j ↦ ?_⟩
  have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  subst hj
  have hmax : ULift.up m ∈ s.finset := s.finset.max'_mem s.nonempty
  have hmem_init : ∀ k : Fin (p + 1),
      ULift.up k ∈ (SubdivisionCollapseQuotient.initialSegment p (ULift.up m)).finset ↔ k ≤ m := by
    intro k
    change ULift.up k ∈ Finset.univ.filter (· ≤ ULift.up m) ↔ k ≤ m
    rw [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨?_, hmax, fun k hk ↦ ?_⟩
  · change ULift.up m ∈ (SubdivisionCollapseQuotient.initialSegment p (ULift.up m)).finset
    exact (hmem_init m).mpr le_rfl
  · change ULift.up k ∈ (SubdivisionCollapseQuotient.initialSegment p (ULift.up m)).finset ↔
      ULift.up k ∈ s.finset
    rw [hmem_init k]
    refine ⟨fun hkm ↦ absurd hkm (not_le_of_gt hk), fun hks ↦ ?_⟩
    exact s.finset.le_max' (ULift.up k) hks

/-- For any nonsingular simplicial set `K` and ordinals `p, q`, precomposition with the product
of `Q`-projections `(p_p ⊗ₘ p_q)^*` is a bijection
`(Δ[p] ⊗ Δ[q] ⟶ K) ≃ (Q_p ⊗ Q_q ⟶ K)`.

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
theorem subdivisionQuotientProjection_tensor_precomp_bijective {K : SSet.{u}} [K.Nonsingular]
    (p q : ℕ) :
    Function.Bijective (fun f : (Δ[p] : SSet.{u}) ⊗ Δ[q] ⟶ K ↦
      (subdivisionQuotientProjection.app ⦋p⦌ ⊗ₘ subdivisionQuotientProjection.app ⦋q⦌) ≫ f) := by
  let proj := subdivisionQuotientProjection.{u}.app ⦋p⦌ ⊗ₘ subdivisionQuotientProjection.{u}.app ⦋q⦌
  let sec := SubdivisionCollapseQuotient.sectionMap.{u} p ⊗ₘ SubdivisionCollapseQuotient.sectionMap.{u} q
  have hsp : sec ≫ proj = 𝟙 _ := by
    dsimp only [sec, proj]
    rw [MonoidalCategory.tensorHom_comp_tensorHom, SubdivisionCollapseQuotient.sectionMap_projection,
      SubdivisionCollapseQuotient.sectionMap_projection, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_whiskerRight]
  constructor
  · intro f g hfg
    have := congrArg (sec ≫ ·) hfg
    dsimp only [proj] at hsp
    simpa only [← Category.assoc, hsp, Category.id_comp] using this
  · intro g
    refine ⟨sec ≫ g, ?_⟩
    let Qp : SSet.{u} := subdivisionCollapseQuotient.obj ⦋p⦌
    let Qq : SSet.{u} := subdivisionCollapseQuotient.obj ⦋q⦌
    let diagH : (Qp ⊗ Qq) ⊗ (Δ[1] : SSet.{u}) ⟶ Qp ⊗ Qq :=
      lift (((fst Qp Qq) ▷ (Δ[1] : SSet.{u})) ≫ SubdivisionCollapseQuotient.deformation p)
           (((snd Qp Qq) ▷ (Δ[1] : SSet.{u})) ≫ SubdivisionCollapseQuotient.deformation q)
    have h0 : SSet.ι₀ ≫ diagH = 𝟙 (Qp ⊗ Qq) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        have hnat : SSet.ι₀ ≫ (fst Qp Qq ▷ (Δ[1] : SSet.{u})) = fst Qp Qq ≫ SSet.ι₀ := by
          apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
        rw [← Category.assoc, hnat, Category.assoc, SubdivisionCollapseQuotient.deformation_zero]
        exact Category.comp_id (fst Qp Qq)
      · rw [Category.assoc, lift_snd, Category.id_comp]
        have hnat : SSet.ι₀ ≫ (snd Qp Qq ▷ (Δ[1] : SSet.{u})) = snd Qp Qq ≫ SSet.ι₀ := by
          apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
        rw [← Category.assoc, hnat, Category.assoc, SubdivisionCollapseQuotient.deformation_zero]
        exact Category.comp_id (snd Qp Qq)
    have h1 : SSet.ι₁ ≫ diagH = proj ≫ sec := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
        have hnat : SSet.ι₁ ≫ (fst Qp Qq ▷ (Δ[1] : SSet.{u})) = fst Qp Qq ≫ SSet.ι₁ := by
          apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
        rw [← Category.assoc, hnat, Category.assoc, SubdivisionCollapseQuotient.deformation_one]
        dsimp only [proj, sec]
        rw [MonoidalCategory.tensorHom_comp_tensorHom]
        exact (CartesianMonoidalCategory.tensorHom_fst _ _).symm
      · rw [Category.assoc, lift_snd]
        have hnat : SSet.ι₁ ≫ (snd Qp Qq ▷ (Δ[1] : SSet.{u})) = snd Qp Qq ≫ SSet.ι₁ := by
          apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
        rw [← Category.assoc, hnat, Category.assoc, SubdivisionCollapseQuotient.deformation_one]
        dsimp only [proj, sec]
        rw [MonoidalCategory.tensorHom_comp_tensorHom]
        exact (CartesianMonoidalCategory.tensorHom_snd _ _).symm
    have hEq := nonsingular_homotopy_eq_of_vertex_eq (diagH ≫ g) (by
      rintro ⟨a, b⟩
      rw [← Category.assoc, h0, Category.id_comp, ← Category.assoc, h1]
      apply congrArg (g.app (op ⦋0⦌))
      exact Prod.ext
        (subdivisionQuotient_proj_section_vertex p a).symm
        (subdivisionQuotient_proj_section_vertex q b).symm)
    rw [← Category.assoc, h0, Category.id_comp, ← Category.assoc, h1, Category.assoc] at hEq
    exact hEq.symm

/-! ### Part 3A: Double `Q`-realization adjunction and diagonal evaluation equivalence -/

/-- Swap the two simplicial indices of a bisimplicial set. -/
private def bisimplicialTranspose :
    (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  obj F :=
    { obj p :=
        { obj q := (F.obj q).obj p
          map β := (F.map β).app p
          map_id q := by rw [CategoryTheory.Functor.map_id]; rfl
          map_comp β₁ β₂ := by rw [CategoryTheory.Functor.map_comp]; rfl }
      map α :=
        { app q := (F.obj q).map α
          naturality _ _ β := ((F.map β).naturality α).symm }
      map_id p := by
        apply NatTrans.ext; funext q; exact (F.obj q).map_id p
      map_comp α₁ α₂ := by
        apply NatTrans.ext; funext q; exact (F.obj q).map_comp α₁ α₂ }
  map η :=
    { app p :=
        { app q := (η.app q).app p
          naturality _ _ β := NatTrans.congr_app (η.naturality β) p }
      naturality _ _ α := by
        apply NatTrans.ext; funext q; exact (η.app q).naturality α }
  map_id _ := rfl
  map_comp _ _ := rfl

private def bisimplicialTransposeInvolIso :
    bisimplicialTranspose.{u} ⋙ bisimplicialTranspose.{u} ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F ↦
    NatIso.ofComponents (fun p ↦
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun _ ↦ by
        apply NatTrans.ext; funext q
        rw [NatTrans.comp_app, NatTrans.comp_app]
        change (F.map _).app q ≫ 𝟙 _ = 𝟙 _ ≫ (F.map _).app q
        rw [Category.comp_id, Category.id_comp]))
    (fun _ ↦ by
      apply NatTrans.ext; funext p; apply NatTrans.ext; funext q
      rw [NatTrans.comp_app, NatTrans.comp_app]
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]; rfl)

private def bisimplicialTransposeEquiv :
    (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ≌ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  functor := bisimplicialTranspose
  inverse := bisimplicialTranspose
  unitIso := bisimplicialTransposeInvolIso.symm
  counitIso := bisimplicialTransposeInvolIso
  functor_unitIso_comp F := by
    apply NatTrans.ext; funext p; apply NatTrans.ext; funext q
    exact Category.comp_id _

private def bisimplicialDiagonalTransposeIso (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    bisimplicialDiagonal.obj (bisimplicialTranspose.obj F) ≅ bisimplicialDiagonal.obj F where
  hom :=
    { app n := 𝟙 _
      naturality n₁ n₂ γ := by
        rw [Category.comp_id, Category.id_comp]
        apply ConcreteCategory.hom_ext
        intro x
        exact (F.map γ).naturality_apply γ x }
  inv :=
    { app n := 𝟙 _
      naturality n₁ n₂ γ := by
        rw [Category.comp_id, Category.id_comp]
        apply ConcreteCategory.hom_ext
        intro x
        exact ((F.map γ).naturality_apply γ x).symm }
  hom_inv_id := by apply NatTrans.ext; funext n; exact Category.comp_id _
  inv_hom_id := by apply NatTrans.ext; funext n; exact Category.comp_id _

private theorem bisimplicialDiagonalTransposeIso_naturality
    {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G) :
    bisimplicialDiagonal.map (bisimplicialTranspose.map η) ≫
      (bisimplicialDiagonalTransposeIso G).hom =
    (bisimplicialDiagonalTransposeIso F).hom ≫ bisimplicialDiagonal.map η := by
  apply NatTrans.ext; funext n
  rw [NatTrans.comp_app, NatTrans.comp_app]
  change (η.app n).app n ≫ 𝟙 _ = 𝟙 _ ≫ (η.app n).app n
  rw [Category.comp_id, Category.id_comp]

private abbrev whQ : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  (CategoryTheory.Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} SSet.{u}).obj
    rightMappingRealization.{u}

private abbrev whU : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  (CategoryTheory.Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} SSet.{u}).obj
    (rightMappingSingular v)

private def whAdj : whQ.{u} ⊣ whU.{u} :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app F := CategoryTheory.Functor.whiskerLeft F coherentRightMappingAdjunction.unit
          naturality F G η := by
            apply NatTrans.ext; funext p
            exact coherentRightMappingAdjunction.unit.naturality (η.app p) }
      counit :=
        { app G := CategoryTheory.Functor.whiskerLeft G coherentRightMappingAdjunction.counit
          naturality F G η := by
            apply NatTrans.ext; funext p
            exact coherentRightMappingAdjunction.counit.naturality (η.app p) }
      left_triangle := by
        apply NatTrans.ext; funext F; apply NatTrans.ext; funext p
        exact coherentRightMappingAdjunction.left_triangle_components (F.obj p)
      right_triangle := by
        apply NatTrans.ext; funext G; apply NatTrans.ext; funext p
        exact coherentRightMappingAdjunction.right_triangle_components (G.obj p) }

/-- The simplicial set `d ↦ (A ⊗ Δ[d] ⟶ Z)` representing the internal hom `Z^A`. -/
private def homInto (A Z : SSet.{u}) : SSet.{u} where
  obj d := A ⊗ SSet.stdSimplex.obj d.unop ⟶ Z
  map {d₁ d₂} β := ↾fun g ↦ (A ◁ SSet.stdSimplex.map β.unop) ≫ g
  map_id d := by
    apply ConcreteCategory.hom_ext; intro g
    change (A ◁ SSet.stdSimplex.map (𝟙 d.unop)) ≫ g = g
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp β₁ β₂ := by
    apply ConcreteCategory.hom_ext; intro g
    change (A ◁ SSet.stdSimplex.map (β₂.unop ≫ β₁.unop)) ≫ g =
      (A ◁ SSet.stdSimplex.map β₂.unop) ≫ (A ◁ SSet.stdSimplex.map β₁.unop) ≫ g
    rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

private def homIntoMap {A₁ A₂ Z₁ Z₂ : SSet.{u}} (f : A₂ ⟶ A₁) (h : Z₁ ⟶ Z₂) :
    homInto A₁ Z₁ ⟶ homInto A₂ Z₂ where
  app d := ↾fun g ↦ (f ▷ SSet.stdSimplex.obj d.unop) ≫ g ≫ h
  naturality d₁ d₂ β := by
    apply ConcreteCategory.hom_ext; intro g
    change (f ▷ SSet.stdSimplex.obj d₂.unop) ≫ ((A₁ ◁ SSet.stdSimplex.map β.unop) ≫ g) ≫ h =
      (A₂ ◁ SSet.stdSimplex.map β.unop) ≫ (f ▷ SSet.stdSimplex.obj d₁.unop) ≫ g ≫ h
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.whisker_exchange, Category.assoc, Category.assoc]

/-- Tensor-hom bijection `(B ⟶ homInto A Z) ≃ (A ⊗ B ⟶ Z)`. -/
private def homIntoEquiv (A B Z : SSet.{u}) : (B ⟶ homInto A Z) ≃ (A ⊗ B ⟶ Z) where
  toFun g :=
    { app d := ↾fun p ↦ (g.app d p.2).app d (p.1, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))
      naturality d₁ d₂ α := by
        apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        have hnat : g.app d₂ (B.map α b) = (A ◁ SSet.stdSimplex.map α.unop) ≫ g.app d₁ b :=
          ConcreteCategory.congr_hom (g.naturality α) b
        change (g.app d₂ (B.map α b)).app d₂ (A.map α a, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d₂.unop)) =
          Z.map α ((g.app d₁ b).app d₁ (a, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d₁.unop)))
        rw [hnat]
        have h2 := (g.app d₁ b).naturality_apply α
          (show (A ⊗ SSet.stdSimplex.{u}.obj d₁.unop).obj d₁ from
            (a, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d₁.unop)))
        refine Eq.trans ?_ h2
        apply congrArg ((g.app d₁ b).app d₂)
        apply Prod.ext
        · rfl
        · apply SSet.stdSimplex.objEquiv.{u}.injective
          change SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.map α.unop).app d₂
              (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d₂.unop))) =
            SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj d₁.unop).map α
              (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d₁.unop)))
          rw [← SSet.stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply, Category.id_comp]
          change α.unop = α.unop ≫ 𝟙 d₁.unop
          exact (Category.comp_id _).symm }
  invFun f :=
    { app d := ↾fun b ↦ (A ◁ SSet.yonedaEquiv.symm b) ≫ f
      naturality d₁ d₂ α := by
        apply ConcreteCategory.hom_ext; intro b
        change (A ◁ SSet.yonedaEquiv.symm (B.map α b)) ≫ f =
          (A ◁ SSet.stdSimplex.map α.unop) ≫ (A ◁ SSet.yonedaEquiv.symm b) ≫ f
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        congr 2
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (by rw [← SSet.yonedaEquiv_naturality α.unop (SSet.yonedaEquiv.symm b),
          Equiv.apply_symm_apply]; rfl : B.map α b = SSet.yonedaEquiv _) }
  left_inv g := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro b
    apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨a, γ⟩
    let α : e.unop ⟶ d.unop := SSet.stdSimplex.objEquiv.{u} γ
    have hnat : g.app e (B.map α.op b) = (A ◁ SSet.stdSimplex.map α) ≫ g.app d b :=
      ConcreteCategory.congr_hom (g.naturality α.op) b
    change (g.app e (B.map α.op b)).app e (a, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 e.unop)) =
      (g.app d b).app e (a, γ)
    rw [hnat]
    change (g.app d b).app e (a, (SSet.stdSimplex.{u}.map α).app e (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 e.unop))) =
      (g.app d b).app e (a, γ)
    congr 2
    apply SSet.stdSimplex.objEquiv.{u}.injective
    rw [← SSet.stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply, Category.id_comp]
  right_inv f := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    change f.app d (a, (SSet.yonedaEquiv.symm b).app d (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))) =
      f.app d (a, b)
    congr 2
    exact SSet.yonedaEquiv.apply_symm_apply b

private theorem homIntoEquiv_precomp {A B₁ B₂ Z : SSet.{u}} (k : B₁ ⟶ B₂)
    (g : B₂ ⟶ homInto A Z) :
    homIntoEquiv A B₁ Z (k ≫ g) = (A ◁ k) ≫ homIntoEquiv A B₂ Z g := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl

private theorem homIntoEquiv_postcomp {A₁ A₂ B Z₁ Z₂ : SSet.{u}}
    (f : A₂ ⟶ A₁) (h : Z₁ ⟶ Z₂) (g : B ⟶ homInto A₁ Z₁) :
    homIntoEquiv A₂ B Z₂ (g ≫ homIntoMap f h) = (f ▷ B) ≫ homIntoEquiv A₁ B Z₁ g ≫ h := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl

/-- Transparent right adjoint to `bisimplicialDiagonal`, defined directly via `homInto`. -/
private def diagRight : SSet.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  obj K :=
    { obj m := homInto (SSet.stdSimplex.obj m.unop) K
      map α := homIntoMap (SSet.stdSimplex.map α.unop) (𝟙 K)
      map_id m := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro g
        change (SSet.stdSimplex.map (𝟙 m.unop) ▷ SSet.stdSimplex.obj d.unop) ≫ g ≫ 𝟙 K = g
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight,
          Category.id_comp, Category.comp_id]
      map_comp α₁ α₂ := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro g
        change (SSet.stdSimplex.map (α₂.unop ≫ α₁.unop) ▷ _) ≫ g ≫ 𝟙 K =
          (SSet.stdSimplex.map α₂.unop ▷ _) ≫ ((SSet.stdSimplex.map α₁.unop ▷ _) ≫ g ≫ 𝟙 K) ≫ 𝟙 K
        rw [CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight,
          Category.comp_id, Category.comp_id, Category.assoc] }
  map p :=
    { app m := homIntoMap (𝟙 (SSet.stdSimplex.obj m.unop)) p
      naturality m₁ m₂ α := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro g
        change (𝟙 _ ▷ _) ≫ ((SSet.stdSimplex.map α.unop ▷ _) ≫ g ≫ 𝟙 _) ≫ p =
          (SSet.stdSimplex.map α.unop ▷ _) ≫ ((𝟙 _ ▷ _) ≫ g ≫ p) ≫ 𝟙 _
        simp only [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id,
          Category.assoc] }
  map_id K := by
    apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro g
    change (𝟙 _ ▷ _) ≫ g ≫ 𝟙 K = g
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  map_comp p₁ p₂ := by
    apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro g
    change (𝟙 _ ▷ _) ≫ g ≫ (p₁ ≫ p₂) = (𝟙 _ ▷ _) ≫ ((𝟙 _ ▷ _) ≫ g ≫ p₁) ≫ p₂
    simp only [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]

private def diagRightHomEquiv_toFun (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (u : bisimplicialDiagonal.obj X ⟶ K) : X ⟶ diagRight.obj K where
  app m :=
    { app d := ↾fun x ↦
        { app q := ↾fun p ↦
            u.app q (((X.map (SSet.stdSimplex.objEquiv.{u} p.1).op).app q)
              ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} p.2).op x))
          naturality q₁ q₂ γ := by
            apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
            have hnat := u.naturality_apply γ
              (((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q₁)
                ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} b).op x))
            refine Eq.trans ?_ hnat
            apply congrArg (u.app q₂)
            have ha : (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj m.unop).map γ a)).op =
                (SSet.stdSimplex.objEquiv.{u} a).op ≫ γ := by
              have h1 : SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj m.unop).map γ a) =
                  γ.unop ≫ SSet.stdSimplex.objEquiv.{u} a := by
                apply SSet.stdSimplex.objEquiv.{u}.symm.injective
                rw [Equiv.symm_apply_apply]; rfl
              rw [h1, op_comp, Quiver.Hom.op_unop]
            have hb : (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj d.unop).map γ b)).op =
                (SSet.stdSimplex.objEquiv.{u} b).op ≫ γ := by
              have h1 : SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj d.unop).map γ b) =
                  γ.unop ≫ SSet.stdSimplex.objEquiv.{u} b := by
                apply SSet.stdSimplex.objEquiv.{u}.symm.injective
                rw [Equiv.symm_apply_apply]; rfl
              rw [h1, op_comp, Quiver.Hom.op_unop]
            change ((X.map (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj m.unop).map γ a)).op).app q₂)
              ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.obj d.unop).map γ b)).op x) =
              ((bisimplicialDiagonal.obj X).map γ)
                (((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q₁)
                  ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} b).op x))
            rw [ha, hb, X.map_comp, (X.obj m).map_comp]
            simp only [NatTrans.comp_app, types_comp_apply]
            rw [(X.map (SSet.stdSimplex.objEquiv.{u} a).op).naturality_apply γ]
            exact (X.map γ).naturality_apply γ _ }
      naturality d₁ d₂ β := by
        apply ConcreteCategory.hom_ext; intro x
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        have hb : SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.map β.unop).app q b) =
            SSet.stdSimplex.objEquiv.{u} b ≫ β.unop := by
          apply SSet.stdSimplex.objEquiv.{u}.symm.injective
          rw [Equiv.symm_apply_apply]; rfl
        change u.app q (((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q)
          ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} b).op ((X.obj m).map β x))) =
          u.app q (((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q)
            ((X.obj m).map (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.map β.unop).app q b)).op x))
        rw [hb, op_comp, (X.obj m).map_comp]; rfl }
  naturality m₁ m₂ α := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    have ha : SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.map α.unop).app q a) =
        SSet.stdSimplex.objEquiv.{u} a ≫ α.unop := by
      apply SSet.stdSimplex.objEquiv.{u}.symm.injective
      rw [Equiv.symm_apply_apply]; rfl
    change u.app q (((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q)
      ((X.obj m₂).map (SSet.stdSimplex.objEquiv.{u} b).op ((X.map α).app d x))) =
      u.app q (((X.map (SSet.stdSimplex.objEquiv.{u} ((SSet.stdSimplex.{u}.map α.unop).app q a)).op).app q)
        ((X.obj m₁).map (SSet.stdSimplex.objEquiv.{u} b).op x))
    rw [ha, op_comp, X.map_comp, Quiver.Hom.op_unop]
    simp only [NatTrans.comp_app, types_comp_apply]
    exact congrArg (fun z ↦ u.app q ((X.map (SSet.stdSimplex.objEquiv.{u} a).op).app q z))
      (((X.map α).naturality_apply (SSet.stdSimplex.objEquiv.{u} b).op x).symm)

private def diagRightHomEquiv_invFun (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (w : X ⟶ diagRight.obj K) : bisimplicialDiagonal.obj X ⟶ K where
  app n := ↾fun y ↦
    ((w.app n).app n y).app n
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop))
  naturality n₁ n₂ γ := by
    apply ConcreteCategory.hom_ext; intro y
    have h₁ : (w.app n₂).app n₂ ((X.map γ).app n₂ ((X.obj n₁).map γ y)) =
        (SSet.stdSimplex.{u}.map γ.unop ▷ SSet.stdSimplex.{u}.obj n₂.unop) ≫
          ((w.app n₁).app n₂ ((X.obj n₁).map γ y)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality γ) n₂)
        ((X.obj n₁).map γ y)
      change (w.app n₂).app n₂ ((X.map γ).app n₂ ((X.obj n₁).map γ y)) =
        (SSet.stdSimplex.{u}.map γ.unop ▷ SSet.stdSimplex.{u}.obj n₂.unop) ≫
          ((w.app n₁).app n₂ ((X.obj n₁).map γ y)) ≫ 𝟙 K at h
      simpa only [Category.comp_id] using h
    have h₂ : (w.app n₁).app n₂ ((X.obj n₁).map γ y) =
        (SSet.stdSimplex.{u}.obj n₁.unop ◁ SSet.stdSimplex.{u}.map γ.unop) ≫
          ((w.app n₁).app n₁ y) :=
      ConcreteCategory.congr_hom ((w.app n₁).naturality γ) y
    have hdiag : ((bisimplicialDiagonal.obj X).map γ) y =
        (X.map γ).app n₂ ((X.obj n₁).map γ y) :=
      ((X.map γ).naturality_apply γ y).symm
    change ((w.app n₂).app n₂ (((bisimplicialDiagonal.obj X).map γ) y)).app n₂
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₂.unop), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₂.unop)) =
      K.map γ (((w.app n₁).app n₁ y).app n₁
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₁.unop), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₁.unop)))
    rw [hdiag, h₁, h₂]
    have hnat := ((w.app n₁).app n₁ y).naturality_apply γ
      (show (SSet.stdSimplex.{u}.obj n₁.unop ⊗ SSet.stdSimplex.{u}.obj n₁.unop).obj n₁ from
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₁.unop), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n₁.unop)))
    refine Eq.trans ?_ hnat
    apply congrArg (((w.app n₁).app n₁ y).app n₂)
    apply Prod.ext
    · apply SSet.stdSimplex.objEquiv.{u}.injective
      change 𝟙 n₂.unop ≫ γ.unop = γ.unop ≫ 𝟙 n₁.unop
      rw [Category.id_comp, Category.comp_id]
    · apply SSet.stdSimplex.objEquiv.{u}.injective
      change 𝟙 n₂.unop ≫ γ.unop = γ.unop ≫ 𝟙 n₁.unop
      rw [Category.id_comp, Category.comp_id]

private theorem diagRightHomEquiv_left_inv (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (u : bisimplicialDiagonal.obj X ⟶ K) :
    diagRightHomEquiv_invFun X K (diagRightHomEquiv_toFun X K u) = u := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro y
  change u.app n (((X.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop))).op).app n)
    ((X.obj n).map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop))).op y)) = u.app n y
  rw [Equiv.apply_symm_apply, op_id, X.map_id, (X.obj n).map_id]; rfl

private theorem diagRightHomEquiv_right_inv (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (w : X ⟶ diagRight.obj K) :
    diagRightHomEquiv_toFun X K (diagRightHomEquiv_invFun X K w) = w := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; intro x
  apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  let α := SSet.stdSimplex.objEquiv.{u} a
  let β := SSet.stdSimplex.objEquiv.{u} b
  have h₁ : (w.app q).app q ((X.map α.op).app q ((X.obj m).map β.op x)) =
      (SSet.stdSimplex.{u}.map α ▷ SSet.stdSimplex.{u}.obj q.unop) ≫
        ((w.app m).app q ((X.obj m).map β.op x)) ≫ 𝟙 K :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality α.op) q)
      ((X.obj m).map β.op x)
  have h₂ : (w.app m).app q ((X.obj m).map β.op x) =
      (SSet.stdSimplex.{u}.obj m.unop ◁ SSet.stdSimplex.{u}.map β) ≫ (w.app m).app d x :=
    ConcreteCategory.congr_hom ((w.app m).naturality β.op) x
  change ((w.app q).app q ((X.map α.op).app q ((X.obj m).map β.op x))).app q
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 q.unop), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 q.unop)) =
    ((w.app m).app d x).app q (a, b)
  rw [h₁, Category.comp_id, h₂]
  change ((w.app m).app d x).app q
    ((SSet.stdSimplex.{u}.map α).app q (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 q.unop)),
     (SSet.stdSimplex.{u}.map β).app q (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 q.unop))) =
    ((w.app m).app d x).app q (a, b)
  congr 1; apply Prod.ext
  · apply SSet.stdSimplex.objEquiv.{u}.injective
    change 𝟙 q.unop ≫ α = α; exact Category.id_comp _
  · apply SSet.stdSimplex.objEquiv.{u}.injective
    change 𝟙 q.unop ≫ β = β; exact Category.id_comp _

private def diagRightAdj : bisimplicialDiagonal.{u} ⊣ diagRight.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X K :=
        { toFun := diagRightHomEquiv_toFun X K
          invFun := diagRightHomEquiv_invFun X K
          left_inv := diagRightHomEquiv_left_inv X K
          right_inv := diagRightHomEquiv_right_inv X K }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Apply `Q`-realization independently in both bisimplicial directions and take the diagonal. -/
private abbrev doubleQRealization : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  ((whQ.{u} ⋙ bisimplicialTranspose.{u}) ⋙ whQ.{u}) ⋙ bisimplicialDiagonal.{u}

/-- Right adjoint to `doubleQRealization`: apply `Q`-singular independently in both directions
to `diagRight`. -/
private abbrev doubleQSingular : SSet.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  diagRight.{u} ⋙ (whU.{u} ⋙ (bisimplicialTranspose.{u} ⋙ whU.{u}))

private def doubleQAdjunction : doubleQRealization.{u} ⊣ doubleQSingular.{u} :=
  ((whAdj.comp bisimplicialTransposeEquiv.toAdjunction).comp whAdj).comp diagRightAdj

private abbrev Q_c (p : SimplexCategory) : SSet.{u} :=
  (rightMappingCoherentWeight coherentRealization v).obj p

private abbrev Q_wt (p : SimplexCategory) : SSet.{u} :=
  subdivisionCollapseQuotient.{u}.obj p

/-- First-stage isomorphism identifying `(transpose (diagRight Z ⋙ U)).obj (op p)` with
`homInto (Q_c p) Z`. -/
private def doubleQMidIso (Z : SSet.{u}) (p : SimplexCategory) :
    (bisimplicialTranspose.obj (whU.obj (diagRight.obj Z))).obj (op p) ≅
      homInto (Q_c p) Z :=
  NatIso.ofComponents (fun d ↦
    ((rightMappingSingularSimplexEquiv v ((diagRight.obj Z).obj d) p).trans
      ((homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p) Z).trans
        (Iso.homCongr (β_ (Q_c p) (SSet.stdSimplex.obj d.unop)).symm (Iso.refl Z)))).toIso) (by
    intro d₁ d₂ β
    apply ConcreteCategory.hom_ext; intro x
    change ((β_ (Q_c p) (SSet.stdSimplex.obj d₂.unop)).hom ≫
        homIntoEquiv (SSet.stdSimplex.obj d₂.unop) (Q_c p) Z
          (x.down ≫ homIntoMap (SSet.stdSimplex.map β.unop) (𝟙 Z))) ≫ 𝟙 Z =
      (Q_c p ◁ SSet.stdSimplex.map β.unop) ≫
        ((β_ (Q_c p) (SSet.stdSimplex.obj d₁.unop)).hom ≫
          homIntoEquiv (SSet.stdSimplex.obj d₁.unop) (Q_c p) Z x.down) ≫ 𝟙 Z
    rw [Category.comp_id, Category.comp_id, homIntoEquiv_postcomp, Category.comp_id,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ homIntoEquiv (SSet.stdSimplex.obj d₁.unop) (Q_c p) Z x.down)
      (BraidedCategory.braiding_naturality_right (Q_c p) (SSet.stdSimplex.map β.unop)).symm)

private theorem doubleQMidIso_hom_app (Z : SSet.{u}) (p : SimplexCategory) (d : SimplexCategoryᵒᵖ)
    (x : ((bisimplicialTranspose.obj (whU.obj (diagRight.obj Z))).obj (op p)).obj d) :
    (doubleQMidIso Z p).hom.app d x =
      (β_ (Q_c p) (SSet.stdSimplex.obj d.unop)).hom ≫
        homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p) Z x.down := by
  change (β_ (Q_c p) (SSet.stdSimplex.obj d.unop)).hom ≫
    (homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p) Z x.down) ≫ 𝟙 Z = _
  rw [Category.comp_id]

private theorem doubleQMidIso_naturality_p (Z : SSet.{u}) {p₁ p₂ : SimplexCategory}
    (α : p₁ ⟶ p₂) :
    (bisimplicialTranspose.obj (whU.obj (diagRight.obj Z))).map α.op ≫
      (doubleQMidIso Z p₁).hom =
    (doubleQMidIso Z p₂).hom ≫ homIntoMap ((rightMappingCoherentWeight coherentRealization v).map α) (𝟙 Z) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    doubleQMidIso_hom_app, doubleQMidIso_hom_app]
  change (β_ (Q_c p₁) (SSet.stdSimplex.obj d.unop)).hom ≫
      homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p₁) Z
        ((rightMappingCoherentWeight coherentRealization v).map α ≫ x.down) =
    ((rightMappingCoherentWeight coherentRealization v).map α ▷ SSet.stdSimplex.obj d.unop) ≫
      ((β_ (Q_c p₂) (SSet.stdSimplex.obj d.unop)).hom ≫
        homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p₂) Z x.down) ≫ 𝟙 Z
  rw [homIntoEquiv_precomp, Category.comp_id, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p₂) Z x.down)
    (BraidedCategory.braiding_naturality_left
      ((rightMappingCoherentWeight coherentRealization v).map α) (SSet.stdSimplex.obj d.unop)).symm

private theorem doubleQMidIso_naturality_Z {Z₁ Z₂ : SSet.{u}} (h : Z₁ ⟶ Z₂)
    (p : SimplexCategory) :
    (bisimplicialTranspose.map (whU.map (diagRight.map h))).app (op p) ≫
      (doubleQMidIso Z₂ p).hom =
    (doubleQMidIso Z₁ p).hom ≫ homIntoMap (𝟙 (Q_c p)) h := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    doubleQMidIso_hom_app, doubleQMidIso_hom_app]
  change (β_ (Q_c p) (SSet.stdSimplex.obj d.unop)).hom ≫
      homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p) Z₂
        (x.down ≫ homIntoMap (𝟙 (SSet.stdSimplex.obj d.unop)) h) =
    (𝟙 (Q_c p) ▷ SSet.stdSimplex.obj d.unop) ≫
      ((β_ (Q_c p) (SSet.stdSimplex.obj d.unop)).hom ≫
        homIntoEquiv (SSet.stdSimplex.obj d.unop) (Q_c p) Z₁ x.down) ≫ h
  rw [homIntoEquiv_postcomp, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.id_comp, Category.assoc]

/-- Complete bidegree identification `(doubleQSingular.obj Z)(op p)(op q) ≃ (Q_wt p ⊗ Q_wt q ⟶ Z)`. -/
private def doubleQSingularEquiv (Z : SSet.{u}) (p q : SimplexCategory) :
    ((doubleQSingular.obj Z).obj (op p)).obj (op q) ≃ (Q_wt p ⊗ Q_wt q ⟶ Z) :=
  (rightMappingSingularSimplexEquiv v _ q).trans
    (((Iso.homCongr (Iso.refl (Q_c q)) (doubleQMidIso Z p)).trans
      (homIntoEquiv (Q_c p) (Q_c q) Z)).trans
      (Iso.homCongr (coherentRightMappingWeightIso.app p ⊗ᵢ coherentRightMappingWeightIso.app q)
        (Iso.refl Z)))

private theorem doubleQSingularEquiv_apply (Z : SSet.{u}) (p q : SimplexCategory)
    (x : ((doubleQSingular.obj Z).obj (op p)).obj (op q)) :
    doubleQSingularEquiv Z p q x =
      (coherentRightMappingWeightIso.inv.app p ⊗ₘ coherentRightMappingWeightIso.inv.app q) ≫
        homIntoEquiv (Q_c p) (Q_c q) Z (x.down ≫ (doubleQMidIso Z p).hom) := by
  change ((coherentRightMappingWeightIso.inv.app p ⊗ₘ coherentRightMappingWeightIso.inv.app q) ≫
      homIntoEquiv (Q_c p) (Q_c q) Z (𝟙 (Q_c q) ≫ x.down ≫ (doubleQMidIso Z p).hom)) ≫ 𝟙 Z = _
  rw [Category.id_comp, Category.comp_id]

private theorem doubleQSingularEquiv_naturality_p (Z : SSet.{u})
    {p₁ p₂ : SimplexCategory} (α : p₁ ⟶ p₂) (q : SimplexCategory)
    (x : ((doubleQSingular.obj Z).obj (op p₂)).obj (op q)) :
    doubleQSingularEquiv Z p₁ q (((doubleQSingular.obj Z).map α.op).app (op q) x) =
      (subdivisionCollapseQuotient.map α ▷ Q_wt q) ≫ doubleQSingularEquiv Z p₂ q x := by
  rw [doubleQSingularEquiv_apply, doubleQSingularEquiv_apply]
  change (coherentRightMappingWeightIso.inv.app p₁ ⊗ₘ coherentRightMappingWeightIso.inv.app q) ≫
      homIntoEquiv (Q_c p₁) (Q_c q) Z
        ((x.down ≫ (bisimplicialTranspose.obj (whU.obj (diagRight.obj Z))).map α.op) ≫
          (doubleQMidIso Z p₁).hom) = _
  rw [Category.assoc, doubleQMidIso_naturality_p, ← Category.assoc, homIntoEquiv_postcomp,
    Category.comp_id, ← Category.assoc, ← Category.assoc]
  congr 1
  have hnat : coherentRightMappingWeightIso.inv.app p₁ ≫
      (rightMappingCoherentWeight coherentRealization v).map α =
      subdivisionCollapseQuotient.map α ≫ coherentRightMappingWeightIso.inv.app p₂ :=
    (coherentRightMappingWeightIso.inv.naturality α).symm
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hnat]

private theorem doubleQSingularEquiv_naturality_q (Z : SSet.{u})
    (p : SimplexCategory) {q₁ q₂ : SimplexCategory} (β : q₁ ⟶ q₂)
    (x : ((doubleQSingular.obj Z).obj (op p)).obj (op q₂)) :
    doubleQSingularEquiv Z p q₁ (((doubleQSingular.obj Z).obj (op p)).map β.op x) =
      (Q_wt p ◁ subdivisionCollapseQuotient.map β) ≫ doubleQSingularEquiv Z p q₂ x := by
  rw [doubleQSingularEquiv_apply, doubleQSingularEquiv_apply]
  change (coherentRightMappingWeightIso.inv.app p ⊗ₘ coherentRightMappingWeightIso.inv.app q₁) ≫
      homIntoEquiv (Q_c p) (Q_c q₁) Z
        (((rightMappingCoherentWeight coherentRealization v).map β ≫ x.down) ≫
          (doubleQMidIso Z p).hom) = _
  rw [Category.assoc, homIntoEquiv_precomp, ← Category.assoc, ← Category.assoc]
  congr 1
  have hnat : coherentRightMappingWeightIso.inv.app q₁ ≫
      (rightMappingCoherentWeight coherentRealization v).map β =
      subdivisionCollapseQuotient.map β ≫ coherentRightMappingWeightIso.inv.app q₂ :=
    (coherentRightMappingWeightIso.inv.naturality β).symm
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hnat]

private theorem doubleQSingularEquiv_naturality_Z {Z₁ Z₂ : SSet.{u}} (h : Z₁ ⟶ Z₂)
    (p q : SimplexCategory) (x : ((doubleQSingular.obj Z₁).obj (op p)).obj (op q)) :
    doubleQSingularEquiv Z₂ p q (((doubleQSingular.map h).app (op p)).app (op q) x) =
      doubleQSingularEquiv Z₁ p q x ≫ h := by
  rw [doubleQSingularEquiv_apply, doubleQSingularEquiv_apply]
  change (coherentRightMappingWeightIso.inv.app p ⊗ₘ coherentRightMappingWeightIso.inv.app q) ≫
      homIntoEquiv (Q_c p) (Q_c q) Z₂
        ((x.down ≫ (bisimplicialTranspose.map (whU.map (diagRight.map h))).app (op p)) ≫
          (doubleQMidIso Z₂ p).hom) = _
  rw [Category.assoc, doubleQMidIso_naturality_Z, ← Category.assoc, homIntoEquiv_postcomp,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]

private theorem bisimplicialDiagonal_map_geometricWeakEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ m, simplicialGeometricWeakEquivalences (f.app m)) :
    simplicialGeometricWeakEquivalences (bisimplicialDiagonal.map f) := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory
  exact (weakEquivalence_iff _).1 (bisimplicialDiagonal_map_weakEquivalence f fun m ↦
    (weakEquivalence_iff _).2 (hf m))

private theorem simplicialGeometricWeakEquivalences_of_precomp
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : simplicialGeometricWeakEquivalences f)
    (hfg : simplicialGeometricWeakEquivalences (f ≫ g)) :
    simplicialGeometricWeakEquivalences g := by
  have hfIso : IsIso (toKanHomotopyCategory.map f) :=
    Localization.inverts toKanHomotopyCategory simplicialGeometricWeakEquivalences f hf
  have hfgIso : IsIso (toKanHomotopyCategory.map (f ≫ g)) :=
    Localization.inverts toKanHomotopyCategory simplicialGeometricWeakEquivalences (f ≫ g) hfg
  have hcompIso : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rwa [← toKanHomotopyCategory.map_comp]
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map g
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

/-- The projection from `doubleQRealization` to `bisimplicialDiagonal`. -/
private def doubleQProj (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    doubleQRealization.obj F ⟶ bisimplicialDiagonal.obj F :=
  bisimplicialDiagonal.map
    (CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj (whQ.obj F))
      coherentRightMappingProjection) ≫
    (bisimplicialDiagonalTransposeIso (whQ.obj F)).hom ≫
    bisimplicialDiagonal.map
      (CategoryTheory.Functor.whiskerLeft F coherentRightMappingProjection)

private theorem doubleQProj_weakEquivalence (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences (doubleQProj F) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (bisimplicialDiagonal_map_geometricWeakEquivalence _ fun _ ↦
      coherentRightMappingProjection_geometricWeakEquivalence _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (bisimplicialDiagonal_map_geometricWeakEquivalence _ fun _ ↦
        coherentRightMappingProjection_geometricWeakEquivalence _))

/-- Diagonal evaluation `bisimplicialDiagonal.obj (diagRight.obj K) ⟶ K` is a
geometric weak equivalence for every simplicial set `K`, as a retraction of the diagonal of the
rowwise simplicial homotopy equivalence `K ⟶ K^{Δ[p]}`.

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
private theorem diagEval_weakEquivalence (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (diagRightAdj.counit.app K) := by
  let constB : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
    { obj _ := K
      map _ := 𝟙 K
      map_id _ := rfl
      map_comp _ _ := (Category.comp_id _).symm }
  let ι : constB ⟶ diagRight.obj K :=
    { app p :=
        { app q := ↾fun k ↦ snd (SSet.stdSimplex.obj p.unop) (SSet.stdSimplex.obj q.unop) ≫
            SSet.yonedaEquiv.symm k
          naturality q₁ q₂ β := by
            apply ConcreteCategory.hom_ext; intro k
            change snd _ _ ≫ SSet.yonedaEquiv.symm (K.map β k) =
              (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map β.unop) ≫
                snd _ _ ≫ SSet.yonedaEquiv.symm k
            rw [← Category.assoc, whiskerLeft_snd, Category.assoc]
            congr 1
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact (by rw [← SSet.yonedaEquiv_naturality β.unop (SSet.yonedaEquiv.symm k),
              Equiv.apply_symm_apply]; rfl : K.map β k = SSet.yonedaEquiv _) }
      naturality p₁ p₂ α := by
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro k
        change snd _ _ ≫ SSet.yonedaEquiv.symm k =
          (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj q.unop) ≫
            (snd _ _ ≫ SSet.yonedaEquiv.symm k) ≫ 𝟙 K
        rw [Category.comp_id, ← Category.assoc, whiskerRight_snd] }
  have hRow : ∀ p : SimplexCategoryᵒᵖ,
      simplicialGeometricWeakEquivalences (ι.app p) := by
    intro p
    let r : (diagRight.obj K).obj p ⟶ K :=
      { app q := ↾fun g ↦
          ((SSet.stdSimplex.map (SimplexCategory.const q.unop p.unop 0) ⊗ₘ 𝟙 _) ≫ g).app q
            (stdSimplex.objEquiv.symm (𝟙 q.unop), stdSimplex.objEquiv.symm (𝟙 q.unop))
        naturality q₁ q₂ β := by
          apply ConcreteCategory.hom_ext; intro g
          change g.app q₂
              ((SSet.stdSimplex.map (SimplexCategory.const q₂.unop p.unop 0)).app q₂
                  (stdSimplex.objEquiv.symm (𝟙 q₂.unop)),
                (SSet.stdSimplex.map β.unop).app q₂ (stdSimplex.objEquiv.symm (𝟙 q₂.unop))) =
            K.map β (g.app q₁
              ((SSet.stdSimplex.map (SimplexCategory.const q₁.unop p.unop 0)).app q₁
                  (stdSimplex.objEquiv.symm (𝟙 q₁.unop)),
                stdSimplex.objEquiv.symm (𝟙 q₁.unop)))
          rw [← g.naturality_apply β]
          apply congrArg (g.app q₂)
          apply Prod.ext
          · apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; ext a; rfl
          · apply stdSimplex.objEquiv.injective
            change 𝟙 q₂.unop ≫ β.unop = β.unop ≫ 𝟙 q₁.unop
            rw [Category.id_comp, Category.comp_id] }
    have hιr : ι.app p ≫ r = 𝟙 K := by
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro k
      change (SSet.yonedaEquiv.symm k).app q (stdSimplex.objEquiv.symm (𝟙 q.unop)) = k
      exact SSet.yonedaEquiv.apply_symm_apply k
    let c : SSet.stdSimplex.{u}.obj p.unop ⊗ (Δ[1] : SSet.{u}) ⟶ SSet.stdSimplex.obj p.unop :=
      { app d := ↾fun z ↦
          stdSimplex.objEquiv.symm (SimplexCategory.mkHom
            ⟨fun k ↦ if (stdSimplex.objEquiv z.2).toOrderHom k = 0 then 0
                else (stdSimplex.objEquiv z.1).toOrderHom k, by
              intro a b hab
              dsimp only
              split_ifs with ha hb hb
              · exact le_rfl
              · exact Fin.zero_le _
              · exact absurd (le_antisymm (le_trans ((stdSimplex.objEquiv z.2).toOrderHom.monotone hab)
                  (le_of_eq hb)) (Fin.zero_le _)) ha
              · exact (stdSimplex.objEquiv z.1).toOrderHom.monotone hab⟩)
        naturality d₁ d₂ α := by
          apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k; rfl }
    let H : (diagRight.obj K).obj p ⊗ (Δ[1] : SSet.{u}) ⟶ (diagRight.obj K).obj p :=
      { app q := ↾fun z ↦
          lift ((SSet.stdSimplex.obj p.unop ◁ SSet.yonedaEquiv.symm z.2) ≫ c)
            (snd (SSet.stdSimplex.obj p.unop) (SSet.stdSimplex.obj q.unop)) ≫ z.1
        naturality q₁ q₂ β := by
          apply ConcreteCategory.hom_ext; rintro ⟨g, t⟩
          apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
          rfl }
    have hH0 : SSet.ι₀ ≫ H = r ≫ ι.app p := by
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro g
      apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
      have hconst : (stdSimplex.objEquiv ((SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 0))).app e b)).toOrderHom =
          (SimplexCategory.const e.unop ⦋1⦌ 0).toOrderHom := by
        ext k; rfl
      change g.app e (c.app e (a, (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 0))).app e b), b) =
        (SSet.yonedaEquiv.symm (r.app q g)).app e b
      have hc0 : c.app e (a, (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 0))).app e b) =
          stdSimplex.objEquiv.symm (SimplexCategory.const e.unop p.unop 0) := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
        change (if (stdSimplex.objEquiv ((SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 0))).app e b)).toOrderHom k = 0
            then (0 : Fin (p.unop.len + 1)) else (stdSimplex.objEquiv a).toOrderHom k).val = 0
        rw [hconst]; rfl
      rw [hc0]
      change g.app e (stdSimplex.objEquiv.symm (SimplexCategory.const e.unop p.unop 0), b) =
        K.map (stdSimplex.objEquiv b).op (g.app q
          ((SSet.stdSimplex.map (SimplexCategory.const q.unop p.unop 0)).app q (stdSimplex.objEquiv.symm (𝟙 q.unop)),
           stdSimplex.objEquiv.symm (𝟙 q.unop)))
      rw [← g.naturality_apply (stdSimplex.objEquiv b).op]
      apply congrArg (g.app e)
      apply Prod.ext
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k; rfl
      · apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv b = stdSimplex.objEquiv b ≫ 𝟙 q.unop
        exact (Category.comp_id _).symm
    have hH1 : SSet.ι₁ ≫ H = 𝟙 _ := by
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro g
      apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
      change g.app e (c.app e (a, (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 1))).app e b), b) =
        g.app e (a, b)
      congr 2
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
      have h1 : (stdSimplex.objEquiv ((SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 1))).app e b)).toOrderHom k = 1 := rfl
      change (if (stdSimplex.objEquiv ((SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ 1))).app e b)).toOrderHom k = 0
          then (0 : Fin (p.unop.len + 1)) else (stdSimplex.objEquiv a).toOrderHom k).val =
        ((stdSimplex.objEquiv a).toOrderHom k).val
      rw [h1]
      rfl
    have hRefl : SSet.Homotopy (ι.app p ≫ r) (𝟙 K) :=
      simplicialHomotopyOfCylinder (fst K (Δ[1] : SSet.{u}))
        (by rw [hιr]; apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro _; rfl)
        (by apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro _; rfl)
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      ⟨r, ⟨hRefl⟩, ⟨simplicialHomotopyOfCylinder H hH0 hH1⟩⟩
  have hDiag : simplicialGeometricWeakEquivalences (bisimplicialDiagonal.map ι) :=
    bisimplicialDiagonal_map_geometricWeakEquivalence ι hRow
  have hRetr : bisimplicialDiagonal.map ι ≫ diagRightAdj.counit.app K = 𝟙 K := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro k
    change (SSet.yonedaEquiv.symm k).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) = k
    exact SSet.yonedaEquiv.apply_symm_apply k
  exact simplicialGeometricWeakEquivalences_of_precomp (bisimplicialDiagonal.map ι)
    (diagRightAdj.counit.app K) hDiag (by rw [hRetr]; exact simplicialGeometricWeakEquivalences.id_mem K)

/-- Symmetry isomorphism `diagRight.obj K ≅ transpose (diagRight.obj K)`
induced by swapping the two standard-simplex factors. -/
private def diagRightSymm (K : SSet.{u}) :
    diagRight.obj K ≅ bisimplicialTranspose.obj (diagRight.obj K) where
  hom :=
    { app p :=
        { app q := ↾fun f ↦ (β_ (SSet.stdSimplex.obj q.unop) (SSet.stdSimplex.obj p.unop)).hom ≫ f
          naturality q₁ q₂ β := by
            apply ConcreteCategory.hom_ext; intro f
            change (β_ _ _).hom ≫ (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map β.unop) ≫ f =
              (SSet.stdSimplex.map β.unop ▷ SSet.stdSimplex.obj p.unop) ≫ ((β_ _ _).hom ≫ f) ≫ 𝟙 K
            rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
              BraidedCategory.braiding_naturality_left] }
      naturality p₁ p₂ α := by
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro f
        change (β_ _ _).hom ≫ (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj q.unop) ≫ f ≫ 𝟙 K =
          (SSet.stdSimplex.obj q.unop ◁ SSet.stdSimplex.map α.unop) ≫ (β_ _ _).hom ≫ f
        rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
          BraidedCategory.braiding_naturality_right] }
  inv :=
    { app p :=
        { app q := ↾fun f ↦ (β_ (SSet.stdSimplex.obj p.unop) (SSet.stdSimplex.obj q.unop)).hom ≫ f
          naturality q₁ q₂ β := by
            apply ConcreteCategory.hom_ext; intro f
            change (β_ _ _).hom ≫ (SSet.stdSimplex.map β.unop ▷ SSet.stdSimplex.obj p.unop) ≫ f ≫ 𝟙 K =
              (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map β.unop) ≫ (β_ _ _).hom ≫ f
            rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
              BraidedCategory.braiding_naturality_right] }
      naturality p₁ p₂ α := by
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro f
        change (β_ _ _).hom ≫ (SSet.stdSimplex.obj q.unop ◁ SSet.stdSimplex.map α.unop) ≫ f =
          (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj q.unop) ≫ ((β_ _ _).hom ≫ f) ≫ 𝟙 K
        rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
          BraidedCategory.braiding_naturality_left] }
  hom_inv_id := by
    apply NatTrans.ext; funext p; apply NatTrans.ext; funext q
    apply ConcreteCategory.hom_ext; intro f
    change (β_ _ _).hom ≫ (β_ _ _).hom ≫ f = f
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  inv_hom_id := by
    apply NatTrans.ext; funext p; apply NatTrans.ext; funext q
    apply ConcreteCategory.hom_ext; intro f
    change (β_ _ _).hom ≫ (β_ _ _).hom ≫ f = f
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private abbrev whM : 𝟭 (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⟶ whU.{u} where
  app F := CategoryTheory.Functor.whiskerLeft F
    (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection)
  naturality F G η := by
    apply NatTrans.ext; funext p
    exact (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).naturality
      (η.app p)

/-- The double-`Q` projection mate `diagRight.obj K ⟶ doubleQSingular.obj K`. -/
private def doubleQProjMate (K : SSet.{u}) :
    diagRight.obj K ⟶ doubleQSingular.obj K :=
  (diagRightSymm K).hom ≫
    bisimplicialTranspose.map (whM.app (diagRight.obj K)) ≫
    whM.app (bisimplicialTranspose.obj (whU.obj (diagRight.obj K)))

/-- Under `doubleQSingularEquiv`, `doubleQProjMate K` literally precomposes with
`subdivisionQuotientProjection.app p ⊗ₘ subdivisionQuotientProjection.app q`. -/
private theorem doubleQProjMate_eval (K : SSet.{u}) (p q : SimplexCategory)
    (f : ((diagRight.obj K).obj (op p)).obj (op q)) :
    doubleQSingularEquiv K p q (((doubleQProjMate K).app (op p)).app (op q) f) =
      (subdivisionQuotientProjection.app p ⊗ₘ subdivisionQuotientProjection.app q) ≫ f := by
  rw [doubleQSingularEquiv_apply]
  let pc := rightMappingCoherentWeightProjection coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves
  let B := diagRight.obj K
  let x₁ : ((bisimplicialTranspose.obj (whU.obj B)).obj (op p)).obj (op q) :=
    ((bisimplicialTranspose.map (whM.app B)).app (op p)).app (op q)
      (((diagRightSymm K).hom.app (op p)).app (op q) f)
  have hmate_q : (((doubleQProjMate K).app (op p)).app (op q) f).down =
      pc.app q ≫ SSet.yonedaEquiv.symm x₁ := by
    change rightMappingSingularSimplexEquiv v _ q
      (((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _).app (op q) x₁) = _
    rw [coherentRightMappingProjection_eq]
    exact rightMappingRealizationProjection_mate_app v coherentRealizationStdSimplexIso
      coherentRightMapping_preserves x₁
  have hx₁_mid : (doubleQMidIso K p).hom.app (op q) x₁ = (pc.app p ▷ SSet.stdSimplex.obj q) ≫ f := by
    rw [doubleQMidIso_hom_app]
    let f' : ((diagRight.obj K).obj (op q)).obj (op p) :=
      ((diagRightSymm K).hom.app (op p)).app (op q) f
    have hmate_p : x₁.down = pc.app p ≫ SSet.yonedaEquiv.symm f' := by
      change rightMappingSingularSimplexEquiv v _ p
        (((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _).app (op p) f') = _
      rw [coherentRightMappingProjection_eq]
      exact rightMappingRealizationProjection_mate_app v coherentRealizationStdSimplexIso
        coherentRightMapping_preserves f'
    rw [hmate_p, homIntoEquiv_precomp]
    have hyon : homIntoEquiv (SSet.stdSimplex.obj q) (SSet.stdSimplex.obj p) K
        (SSet.yonedaEquiv.symm f') =
        (β_ (SSet.stdSimplex.obj q) (SSet.stdSimplex.obj p)).hom ≫ f := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨b, a⟩
      have ha : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{u} a)).app d
          (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop)) = a := by
        apply SSet.stdSimplex.objEquiv.{u}.injective
        change 𝟙 d.unop ≫ SSet.stdSimplex.objEquiv.{u} a = SSet.stdSimplex.objEquiv.{u} a
        exact Category.id_comp _
      change f.app d ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{u} a)).app d
          (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop)), b) = f.app d (a, b)
      rw [ha]
    change (β_ (Q_c p) (SSet.stdSimplex.obj q)).hom ≫
        (SSet.stdSimplex.obj q ◁ pc.app p) ≫
          homIntoEquiv (SSet.stdSimplex.obj q) (SSet.stdSimplex.obj p) K (SSet.yonedaEquiv.symm f') = _
    rw [hyon, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f) (by
      rw [← BraidedCategory.braiding_naturality_left, Category.assoc,
        SymmetricCategory.symmetry, Category.comp_id])
  rw [hmate_q, Category.assoc, homIntoEquiv_precomp]
  have hyon₂ : homIntoEquiv (Q_c p) (SSet.stdSimplex.obj q) K
      (SSet.yonedaEquiv.symm x₁ ≫ (doubleQMidIso K p).hom) =
      (pc.app p ▷ SSet.stdSimplex.obj q) ≫ f := by
    have hcomp : SSet.yonedaEquiv.symm x₁ ≫ (doubleQMidIso K p).hom =
        SSet.yonedaEquiv.symm ((doubleQMidIso K p).hom.app (op q) x₁) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hcomp, hx₁_mid]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    have hb : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{u} b)).app d
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop)) = b := by
      apply SSet.stdSimplex.objEquiv.{u}.injective
      change 𝟙 d.unop ≫ SSet.stdSimplex.objEquiv.{u} b = SSet.stdSimplex.objEquiv.{u} b
      exact Category.id_comp _
    change f.app d ((pc.app p).app d a, (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{u} b)).app d
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))) = f.app d ((pc.app p).app d a, b)
    rw [hb]
  rw [hyon₂, ← Category.assoc, ← Category.assoc]
  congr 1
  have hWeightProj : ∀ r : SimplexCategory,
      coherentRightMappingWeightIso.{u}.inv.app r ≫ pc.app r =
        subdivisionQuotientProjection.app r := fun r ↦ by
    have h1 := coherentRightMappingProjection_generator (a := 𝟙 (SSet.stdSimplex.{u}.obj r))
    have h2 := rightMappingRealizationProjection_generator coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves (𝟙 (SSet.stdSimplex.{u}.obj r))
    rw [coherentRightMappingProjection_eq] at h1
    rw [h2, Category.comp_id, Category.comp_id] at h1
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro s
    refine Quotient.inductionOn s fun c ↦ ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋d⦌)) c
  rw [← hWeightProj p, ← hWeightProj q, ← MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.comp_id]

/-- Composing `doubleQRealization.map (doubleQProjMate K)` with the double-`Q` counit recovers
the double `Q`-projection followed by diagonal evaluation. -/
private theorem doubleQProjMate_counit (K : SSet.{u}) :
    doubleQRealization.map (doubleQProjMate K) ≫ doubleQAdjunction.counit.app K =
      doubleQProj (diagRight.obj K) ≫ diagRightAdj.counit.app K := by
  let B := diagRight.obj K
  let M₁ := bisimplicialTranspose.obj (whU.obj B)
  have hwh : ∀ F : SimplexCategoryᵒᵖ ⥤ SSet.{u},
      whQ.map (whM.app F) ≫ whAdj.counit.app F =
        CategoryTheory.Functor.whiskerLeft F coherentRightMappingProjection := fun F ↦ by
    apply NatTrans.ext; funext p
    exact projectionMate_counit coherentRightMappingAdjunction coherentRightMappingProjection (F.obj p)
  have hcounit : doubleQAdjunction.counit.app K =
      bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whAdj.counit.app M₁))) ≫
      bisimplicialDiagonal.map (whQ.map (bisimplicialTransposeInvolIso.hom.app (whU.obj B))) ≫
      bisimplicialDiagonal.map (whAdj.counit.app B) ≫
      diagRightAdj.counit.app K := by
    simp only [doubleQAdjunction, Adjunction.comp_counit_app, bisimplicialTransposeEquiv,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  rw [hcounit, doubleQProjMate]
  have hnat1 :
      whQ.map (bisimplicialTranspose.map (whM.app B)) ≫
        CategoryTheory.Functor.whiskerLeft M₁ coherentRightMappingProjection =
      CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B) coherentRightMappingProjection ≫
        bisimplicialTranspose.map (whM.app B) := by
    apply NatTrans.ext; funext p
    exact coherentRightMappingProjection.naturality _
  have hstep1 :
      bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (bisimplicialTranspose.map (whM.app B))))) ≫
        bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (whM.app M₁)))) ≫
        bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whAdj.counit.app M₁))) ≫
        bisimplicialDiagonal.map (whQ.map (bisimplicialTransposeInvolIso.hom.app (whU.obj B))) ≫
        bisimplicialDiagonal.map (whAdj.counit.app B) =
      bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft
        (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B))) coherentRightMappingProjection) ≫
      (bisimplicialDiagonalTransposeIso (whQ.obj (bisimplicialTranspose.obj B))).hom ≫
      bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B)
        coherentRightMappingProjection) ≫
      (bisimplicialDiagonalTransposeIso B).hom := by
    rw [← bisimplicialDiagonal.map_comp_assoc
        (whQ.map (bisimplicialTranspose.map (whQ.map (whM.app M₁)))),
      ← whQ.map_comp,
      ← bisimplicialTranspose.map_comp,
      hwh M₁]
    have hproj1 :
        whQ.map (bisimplicialTranspose.map (whQ.map (bisimplicialTranspose.map (whM.app B)))) ≫
          whQ.map (bisimplicialTranspose.map
            (CategoryTheory.Functor.whiskerLeft M₁ coherentRightMappingProjection)) =
        whQ.map (bisimplicialTranspose.map
          (CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B)
            coherentRightMappingProjection ≫ bisimplicialTranspose.map (whM.app B))) := by
      rw [← whQ.map_comp, ← bisimplicialTranspose.map_comp, hnat1]
    rw [← bisimplicialDiagonal.map_comp_assoc, hproj1]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hinv_nat :
        bisimplicialTranspose.map (bisimplicialTranspose.map (whM.app B)) ≫
          bisimplicialTransposeInvolIso.hom.app (whU.obj B) =
        bisimplicialTransposeInvolIso.hom.app B ≫ whM.app B :=
      bisimplicialTransposeInvolIso.hom.naturality (whM.app B)
    rw [← bisimplicialDiagonal.map_comp_assoc
        (whQ.map (bisimplicialTranspose.map (bisimplicialTranspose.map (whM.app B)))),
      ← whQ.map_comp, hinv_nat,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, ← bisimplicialDiagonal.map_comp
        (whQ.map (whM.app B)), hwh B]
    let q₁ := CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B)
      coherentRightMappingProjection
    let α : bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B)) ⟶ B :=
      bisimplicialTranspose.map q₁ ≫ bisimplicialTransposeInvolIso.hom.app B
    have hnatα : whQ.map α ≫ CategoryTheory.Functor.whiskerLeft B coherentRightMappingProjection =
        CategoryTheory.Functor.whiskerLeft
          (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B)))
          coherentRightMappingProjection ≫ α := by
      apply NatTrans.ext; funext p
      exact coherentRightMappingProjection.naturality (α.app p)
    calc
      bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map q₁)) ≫
          bisimplicialDiagonal.map (whQ.map (bisimplicialTransposeInvolIso.hom.app B)) ≫
          bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft B coherentRightMappingProjection)
          = bisimplicialDiagonal.map (whQ.map α ≫
              CategoryTheory.Functor.whiskerLeft B coherentRightMappingProjection) := by
            simp only [α, whQ.map_comp, bisimplicialDiagonal.map_comp, Category.assoc]
      _ = bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft
              (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B)))
              coherentRightMappingProjection) ≫
            bisimplicialDiagonal.map (bisimplicialTranspose.map q₁) ≫
            bisimplicialDiagonal.map (bisimplicialTransposeInvolIso.hom.app B) := by
            rw [hnatα]; simp only [α, bisimplicialDiagonal.map_comp]
      _ = bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft
              (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B)))
              coherentRightMappingProjection) ≫
            (bisimplicialDiagonalTransposeIso (whQ.obj (bisimplicialTranspose.obj B))).hom ≫
            bisimplicialDiagonal.map q₁ ≫
            (bisimplicialDiagonalTransposeIso (bisimplicialTranspose.obj B)).inv ≫
            bisimplicialDiagonal.map (bisimplicialTransposeInvolIso.hom.app B) := by
            have hnt' : bisimplicialDiagonal.map (bisimplicialTranspose.map q₁) =
                (bisimplicialDiagonalTransposeIso (whQ.obj (bisimplicialTranspose.obj B))).hom ≫
                  bisimplicialDiagonal.map q₁ ≫
                  (bisimplicialDiagonalTransposeIso (bisimplicialTranspose.obj B)).inv := by
              apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z; rfl
            rw [hnt']; simp only [Category.assoc]
      _ = _ := by
            have hinv' : (bisimplicialDiagonalTransposeIso (bisimplicialTranspose.obj B)).inv ≫
                bisimplicialDiagonal.map (bisimplicialTransposeInvolIso.hom.app B) =
                (bisimplicialDiagonalTransposeIso B).hom := by
              apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z; rfl
            rw [hinv']
  have hdiagSymm :
      bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom))) ≫
        bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft
          (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B))) coherentRightMappingProjection) ≫
        (bisimplicialDiagonalTransposeIso (whQ.obj (bisimplicialTranspose.obj B))).hom ≫
        bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B)
          coherentRightMappingProjection) =
      doubleQProj B ≫ bisimplicialDiagonal.map (diagRightSymm K).hom := by
    unfold doubleQProj
    rw [← bisimplicialDiagonal.map_comp_assoc]
    have ha : whQ.map (bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom)) ≫
        CategoryTheory.Functor.whiskerLeft
          (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B))) coherentRightMappingProjection =
        CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj (whQ.obj B)) coherentRightMappingProjection ≫
          bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom) := by
      apply NatTrans.ext; funext p; exact coherentRightMappingProjection.naturality _
    rw [ha, bisimplicialDiagonal.map_comp, Category.assoc,
      ← Category.assoc (bisimplicialDiagonal.map (bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom))),
      bisimplicialDiagonalTransposeIso_naturality, Category.assoc, Category.assoc, Category.assoc,
      ← bisimplicialDiagonal.map_comp, ← bisimplicialDiagonal.map_comp]
    congr 3
    apply NatTrans.ext; funext p; exact coherentRightMappingProjection.naturality _
  have hfinal :
      bisimplicialDiagonal.map (diagRightSymm K).hom ≫
        (bisimplicialDiagonalTransposeIso B).hom ≫ diagRightAdj.counit.app K =
      diagRightAdj.counit.app K := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro f
    rfl
  calc
    _ = bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom))) ≫
        (bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (bisimplicialTranspose.map (whM.app B))))) ≫
          bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (whM.app M₁)))) ≫
          bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whAdj.counit.app M₁))) ≫
          bisimplicialDiagonal.map (whQ.map (bisimplicialTransposeInvolIso.hom.app (whU.obj B))) ≫
          bisimplicialDiagonal.map (whAdj.counit.app B)) ≫
        diagRightAdj.counit.app K := by
          simp only [doubleQRealization, Functor.comp_map, CategoryTheory.Functor.map_comp,
            Category.assoc]
          rfl
    _ = (bisimplicialDiagonal.map (whQ.map (bisimplicialTranspose.map (whQ.map (diagRightSymm K).hom))) ≫
          bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft
            (bisimplicialTranspose.obj (whQ.obj (bisimplicialTranspose.obj B))) coherentRightMappingProjection) ≫
          (bisimplicialDiagonalTransposeIso (whQ.obj (bisimplicialTranspose.obj B))).hom ≫
          bisimplicialDiagonal.map (CategoryTheory.Functor.whiskerLeft (bisimplicialTranspose.obj B)
            coherentRightMappingProjection)) ≫
        (bisimplicialDiagonalTransposeIso B).hom ≫ diagRightAdj.counit.app K := by
          rw [hstep1]; simp only [Category.assoc]
    _ = doubleQProj B ≫ bisimplicialDiagonal.map (diagRightSymm K).hom ≫
          (bisimplicialDiagonalTransposeIso B).hom ≫ diagRightAdj.counit.app K := by
          rw [hdiagSymm, Category.assoc]
    _ = doubleQProj B ≫ diagRightAdj.counit.app K := by rw [hfinal]

/-- For every nonsingular simplicial set `K`, the counit of the double-`Q` adjunction
`doubleQRealization.obj (doubleQSingular.obj K) ⟶ K` is a geometric weak equivalence. -/
private theorem doubleQAdjunction_counit_weakEquivalence (K : SSet.{u}) [K.Nonsingular] :
    simplicialGeometricWeakEquivalences (doubleQAdjunction.counit.app K) := by
  have hIsoMate : IsIso (doubleQProjMate K) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨p⟩⟩
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨q⟩⟩
    rw [isIso_iff_bijective]
    have hbij := subdivisionQuotientProjection_tensor_precomp_bijective (K := K) p q
    have heq : (fun f : ((diagRight.obj K).obj (op ⦋p⦌)).obj (op ⦋q⦌) ↦
        doubleQSingularEquiv K ⦋p⦌ ⦋q⦌ (((doubleQProjMate K).app (op ⦋p⦌)).app (op ⦋q⦌) f)) =
        (fun f : (Δ[p] : SSet.{u}) ⊗ Δ[q] ⟶ K ↦
          (subdivisionQuotientProjection.app ⦋p⦌ ⊗ₘ subdivisionQuotientProjection.app ⦋q⦌) ≫ f) :=
      funext (doubleQProjMate_eval K ⦋p⦌ ⦋q⦌)
    rw [← heq] at hbij
    exact ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).bijective.of_comp_iff' _).mp hbij
  have hMap : simplicialGeometricWeakEquivalences (doubleQRealization.map (doubleQProjMate K)) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have hRhs : simplicialGeometricWeakEquivalences
      (doubleQProj (diagRight.obj K) ≫ diagRightAdj.counit.app K) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (doubleQProj_weakEquivalence _) (diagEval_weakEquivalence K)
  rw [← doubleQProjMate_counit] at hRhs
  exact simplicialGeometricWeakEquivalences_of_precomp _ _ hMap hRhs

/-! ### Part 3B: Two-block quotient identification and walking-arrow counit equivalence -/

private theorem eComp_eId_left {D : SmallSimplicialCategory.{u}} (x y : D) {d : ℕ}
    (f : (x ⟶[SSet.{u}] y) _⦋d⦌) :
    (eComp SSet.{u} x x y).app (op ⦋d⦌) ((eId SSet.{u} x).app (op ⦋d⦌) PUnit.unit, f) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (@EnrichedCategory.id_comp SSet.{u} _ _ D _ x y)
    (op ⦋d⦌)) f

private theorem eComp_eId_right {D : SmallSimplicialCategory.{u}} (x y : D) {d : ℕ}
    (f : (x ⟶[SSet.{u}] y) _⦋d⦌) :
    (eComp SSet.{u} x y y).app (op ⦋d⦌) (f, (eId SSet.{u} y).app (op ⦋d⦌) PUnit.unit) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (@EnrichedCategory.comp_id SSet.{u} _ _ D _ x y)
    (op ⦋d⦌)) f

/-- The `0`-simplex of `simplicialNerveFunctor.obj D` determined by an object `z : D`. -/
private def pointThickening {D : SmallSimplicialCategory.{u}} (z : D) :
    cosimplicialThickening.obj ⦋0⦌ ⟶ D where
  obj _ := z
  map _ _ := toUnit _ ≫ eId SSet.{u} z
  map_id a := by
    rw [← Category.assoc]
    have : eId SSet.{u} a ≫ toUnit (a ⟶[SSet.{u}] a) = 𝟙 _ := Subsingleton.elim _ _
    rw [this, Category.id_comp]
  map_comp _ _ _ := by
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩
    exact (eComp_eId_left z z ((eId SSet.{u} z).app (op ⦋d⦌) PUnit.unit)).symm

private theorem coherentNerveVertexEquiv_pointThickening {D : SmallSimplicialCategory.{u}} (z : D) :
    coherentNerveVertexEquiv D (pointThickening z) = z :=
  coherentNerveVertexEquiv_eval (pointThickening z)

private theorem pointThickening_eq_symm {D : SmallSimplicialCategory.{u}} (z : D) :
    pointThickening z = (coherentNerveVertexEquiv D).symm z :=
  (coherentNerveVertexEquiv D).injective (by
    rw [coherentNerveVertexEquiv_pointThickening, Equiv.apply_symm_apply])

private theorem pointThickening_comp {D E : SmallSimplicialCategory.{u}} (z : D) (H : D ⟶ E) :
    pointThickening z ≫ H = pointThickening (H.obj z) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  change (toUnit _ ≫ eId SSet.{u} z) ≫ H.map z z = toUnit _ ≫ eId SSet.{u} (H.obj z) ≫ 𝟙 _
  rw [Category.comp_id, Category.assoc, H.map_id z]

/-- The constant degenerate `m`-simplex of `simplicialNerveFunctor.obj D` at object `z : D`. -/
private def constThickening (m : SimplexCategory) {D : SmallSimplicialCategory.{u}} (z : D) :
    cosimplicialThickening.obj m ⟶ D :=
  cosimplicialThickening.map (SimplexCategory.const m ⦋0⦌ 0) ≫ pointThickening z

private theorem constThickening_obj (m : SimplexCategory) {D : SmallSimplicialCategory.{u}} (z : D)
    (i : cosimplicialThickening.obj m) : (constThickening m z).obj i = z := rfl

private theorem constThickening_map (m : SimplexCategory) {D : SmallSimplicialCategory.{u}} (z : D)
    (i j : cosimplicialThickening.obj m) :
    (constThickening m z).map i j = toUnit _ ≫ eId SSet.{u} z := by
  change ((cosimplicialThickening.map (SimplexCategory.const m ⦋0⦌ 0)).map i j) ≫
      toUnit _ ≫ eId SSet.{u} z = toUnit _ ≫ eId SSet.{u} z
  rw [← Category.assoc]
  exact congrArg (· ≫ eId SSet.{u} z) (Subsingleton.elim _ _)

private theorem constThickening_precomp {m₁ m₂ : SimplexCategory} (α : m₁ ⟶ m₂)
    {D : SmallSimplicialCategory.{u}} (z : D) :
    cosimplicialThickening.map α ≫ constThickening m₂ z = constThickening m₁ z := by
  rw [constThickening, constThickening, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  congr 2

private theorem constThickening_postcomp (m : SimplexCategory)
    {D E : SmallSimplicialCategory.{u}} (z : D) (H : D ⟶ E) :
    constThickening m z ≫ H = constThickening m (H.obj z) := by
  rw [constThickening, constThickening, Category.assoc, pointThickening_comp]

/-- Left block index `0..p` inside `Fin (p + q + 2)`. -/
private abbrev inlIdx (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 2) := ⟨i.val, by omega⟩

/-- Right block index `p+1..p+q+1` inside `Fin (p + q + 2)`. -/
private abbrev inrIdx (p q : ℕ) (j : Fin (q + 1)) : Fin (p + q + 2) := ⟨p + 1 + j.val, by omega⟩

private theorem inl'_apply (p q : ℕ) (i : Fin (p + 1)) :
    (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i = inlIdx p q i := by
  apply Fin.ext
  exact congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋p⦌ ⦋q⦌ i)

private theorem inr'_apply (p q : ℕ) (j : Fin (q + 1)) :
    (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j = inrIdx p q j := by
  apply Fin.ext
  exact congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋p⦌ ⦋q⦌ j)

/-- An enriched functor `C[Δ^{p+q+1}] ⟶ D` that is constant at `x` on the left block `{0..p}`
and constant at `y` on the right block `{p+1..p+q+1}`. -/
private def MixedFunctor (p q : ℕ) {D : SmallSimplicialCategory.{u}} (x y : D) : Type u :=
  { G : cosimplicialThickening.obj ⦋p + q + 1⦌ ⟶ D //
    cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ G =
      constThickening ⦋p⦌ x ∧
    cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ G =
      constThickening ⦋q⦌ y }

private theorem MixedFunctor.obj_inl {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) (i : Fin (p + 1)) :
    G.val.obj ⟨⟨inlIdx p q i⟩⟩ = x := by
  have h := congrArg (fun F : cosimplicialThickening.obj ⦋p⦌ ⟶ D ↦ F.obj ⟨⟨i⟩⟩) G.property.1
  change G.val.obj ⟨⟨(AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i⟩⟩ = x at h
  rwa [inl'_apply] at h

private theorem MixedFunctor.obj_inr {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) (j : Fin (q + 1)) :
    G.val.obj ⟨⟨inrIdx p q j⟩⟩ = y := by
  have h := congrArg (fun F : cosimplicialThickening.obj ⦋q⦌ ⟶ D ↦ F.obj ⟨⟨j⟩⟩) G.property.2
  change G.val.obj ⟨⟨(AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j⟩⟩ = y at h
  rwa [inr'_apply] at h

private theorem MixedFunctor.map_inl {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) (i₁ i₂ : Fin (p + 1)) :
    homMap G.val (G.obj_inl i₁) (G.obj_inl i₂) = toUnit _ ≫ eId SSet.{u} x := by
  let inl := AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌
  have h := homMap_comp (F := cosimplicialThickening.map inl) (G := G.val)
    (H := constThickening ⦋p⦌ x) G.property.1
    (a := ⟨⟨i₁⟩⟩) (b := ⟨⟨i₂⟩⟩) (c := ⟨⟨inlIdx p q i₁⟩⟩) (d := ⟨⟨inlIdx p q i₂⟩⟩)
    (s := x) (t := x)
    (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₁))
    (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₂))
    (G.obj_inl i₁) (G.obj_inl i₂) rfl rfl
  have hIso : IsIso (homMap (cosimplicialThickening.map inl)
      (a := ⟨⟨i₁⟩⟩) (b := ⟨⟨i₂⟩⟩) (c := ⟨⟨inlIdx p q i₁⟩⟩) (d := ⟨⟨inlIdx p q i₂⟩⟩)
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₁))
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₂))) := by
    unfold homMap
    have hOrd : Set.OrdConnected (Set.range inl.toOrderHom.uliftMap) := by
      constructor
      rintro _ ⟨⟨a⟩, rfl⟩ _ ⟨⟨b⟩, rfl⟩ ⟨z⟩ hz
      have hzb : z.val ≤ b.val := by
        have := hz.2; change z.val ≤ (inl.toOrderHom b).val at this
        rw [inl'_apply] at this; exact this
      have hb_lt : b.val < p + 1 := b.isLt
      refine ⟨⟨⟨z.val, by omega⟩⟩, congrArg ULift.up ?_⟩
      rw [inl'_apply]
    have hStrict : StrictMono inl.toOrderHom.uliftMap := by
      rintro ⟨a⟩ ⟨b⟩ hab
      change (inl.toOrderHom a).val < (inl.toOrderHom b).val
      rw [inl'_apply, inl'_apply]; exact hab
    have : IsIso ((cosimplicialThickening.map inl).map ⟨⟨i₁⟩⟩ ⟨⟨i₂⟩⟩) :=
      isIso_simplicialThickening_map inl.toOrderHom.uliftMap hStrict hOrd ⟨⟨i₁⟩⟩ ⟨⟨i₂⟩⟩
    exact IsIso.comp_isIso
  rw [← cancel_epi (homMap (cosimplicialThickening.map inl)
      (a := ⟨⟨i₁⟩⟩) (b := ⟨⟨i₂⟩⟩) (c := ⟨⟨inlIdx p q i₁⟩⟩) (d := ⟨⟨inlIdx p q i₂⟩⟩)
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₁))
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inl'_apply p q i₂))), h]
  change (constThickening ⦋p⦌ x).map ⟨⟨i₁⟩⟩ ⟨⟨i₂⟩⟩ ≫ 𝟙 _ = _
  rw [Category.comp_id, constThickening_map, ← Category.assoc]
  exact congrArg (· ≫ eId SSet.{u} x) (Subsingleton.elim _ _)

private theorem MixedFunctor.map_inr {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) (j₁ j₂ : Fin (q + 1)) :
    homMap G.val (G.obj_inr j₁) (G.obj_inr j₂) = toUnit _ ≫ eId SSet.{u} y := by
  let inr := AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌
  have h := homMap_comp (F := cosimplicialThickening.map inr) (G := G.val)
    (H := constThickening ⦋q⦌ y) G.property.2
    (a := ⟨⟨j₁⟩⟩) (b := ⟨⟨j₂⟩⟩) (c := ⟨⟨inrIdx p q j₁⟩⟩) (d := ⟨⟨inrIdx p q j₂⟩⟩)
    (s := y) (t := y)
    (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₁))
    (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₂))
    (G.obj_inr j₁) (G.obj_inr j₂) rfl rfl
  have hIso : IsIso (homMap (cosimplicialThickening.map inr)
      (a := ⟨⟨j₁⟩⟩) (b := ⟨⟨j₂⟩⟩) (c := ⟨⟨inrIdx p q j₁⟩⟩) (d := ⟨⟨inrIdx p q j₂⟩⟩)
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₁))
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₂))) := by
    unfold homMap
    have hOrd : Set.OrdConnected (Set.range inr.toOrderHom.uliftMap) := by
      constructor
      rintro _ ⟨⟨a⟩, rfl⟩ _ ⟨⟨b⟩, rfl⟩ ⟨z⟩ hz
      have hza : p + 1 + a.val ≤ z.val := by
        have := hz.1; change (inr.toOrderHom a).val ≤ z.val at this
        rw [inr'_apply] at this; exact this
      have hzb : z.val ≤ p + 1 + b.val := by
        have := hz.2; change z.val ≤ (inr.toOrderHom b).val at this
        rw [inr'_apply] at this; exact this
      have hb_lt : b.val < q + 1 := b.isLt
      refine ⟨⟨⟨z.val - (p + 1), by omega⟩⟩, congrArg ULift.up ?_⟩
      rw [inr'_apply]; apply Fin.ext; dsimp [inrIdx]; omega
    have hStrict : StrictMono inr.toOrderHom.uliftMap := by
      rintro ⟨a⟩ ⟨b⟩ hab
      change (inr.toOrderHom a).val < (inr.toOrderHom b).val
      rw [inr'_apply, inr'_apply]; dsimp [inrIdx]
      have : a.val < b.val := hab
      omega
    have : IsIso ((cosimplicialThickening.map inr).map ⟨⟨j₁⟩⟩ ⟨⟨j₂⟩⟩) :=
      isIso_simplicialThickening_map inr.toOrderHom.uliftMap hStrict hOrd ⟨⟨j₁⟩⟩ ⟨⟨j₂⟩⟩
    exact IsIso.comp_isIso
  rw [← cancel_epi (homMap (cosimplicialThickening.map inr)
      (a := ⟨⟨j₁⟩⟩) (b := ⟨⟨j₂⟩⟩) (c := ⟨⟨inrIdx p q j₁⟩⟩) (d := ⟨⟨inrIdx p q j₂⟩⟩)
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₁))
      (congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (inr'_apply p q j₂))), h]
  change (constThickening ⦋q⦌ y).map ⟨⟨j₁⟩⟩ ⟨⟨j₂⟩⟩ ≫ 𝟙 _ = _
  rw [Category.comp_id, constThickening_map, ← Category.assoc]
  exact congrArg (· ≫ eId SSet.{u} y) (Subsingleton.elim _ _)

/-- Given chains `S₀` in `sd Δ[p]` and `S₁` in `sd Δ[q]`, form the cross path chain in
`C[Δ^{p+q+1}](0, p+q+1)` adjoining `0` on the left and `p+q+1` on the right (with `S₁` reversed). -/
private def crossPathChain (p q d : ℕ)
    (S₀ : (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d⦌)
    (S₁ : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d⦌) :
    (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q 0)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q (Fin.last q)))) _⦋d⦌ :=
  SimplicialThickening.chainMk (fun t ↦
    { I := { z | (∃ i : Fin (p + 1), z = ULift.up (inlIdx p q i) ∧
          (i = 0 ∨ ULift.up i ∈ (S₀.obj t).finset)) ∨
        (∃ j : Fin (q + 1), z = ULift.up (inrIdx p q j) ∧
          (j = Fin.last q ∨ ULift.up j.rev ∈ (S₁.obj t).finset)) }
      left := Or.inl ⟨0, rfl, Or.inl rfl⟩
      right := Or.inr ⟨Fin.last q, rfl, Or.inl rfl⟩
      left_le := fun _ _ ↦ Fin.zero_le _
      le_right := fun z _ ↦ show z.down.val ≤ p + 1 + q by omega }) (by
    intro t₁ t₂ ht z hz
    rcases hz with ⟨i, rfl, hi | hi⟩ | ⟨j, rfl, hj | hj⟩
    · exact Or.inl ⟨i, rfl, Or.inl hi⟩
    · exact Or.inl ⟨i, rfl, Or.inr ((PartialOrder.NonemptyFiniteChains.le_iff _ _).mp
        (S₀.map (homOfLE ht)).le hi)⟩
    · exact Or.inr ⟨j, rfl, Or.inl hj⟩
    · exact Or.inr ⟨j, rfl, Or.inr ((PartialOrder.NonemptyFiniteChains.le_iff _ _).mp
        (S₁.map (homOfLE ht)).le hj)⟩)

private theorem crossPathChain_obj_I (p q d : ℕ)
    (S₀ : (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d⦌)
    (S₁ : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d⦌) (t : Fin (d + 1)) :
    ((crossPathChain p q d S₀ S₁).obj t).I =
      { z | (∃ i : Fin (p + 1), z = ULift.up (inlIdx p q i) ∧
            (i = 0 ∨ ULift.up i ∈ (S₀.obj t).finset)) ∨
          (∃ j : Fin (q + 1), z = ULift.up (inrIdx p q j) ∧
            (j = Fin.last q ∨ ULift.up j.rev ∈ (S₁.obj t).finset)) } :=
  congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)

/-- Extract the left-block chain in `sd Δ[p]` from a cross path chain `P` in `C[Δ^{p+q+1}](inl i, inr j)`. -/
private def leftBlockChain (p q d : ℕ) (i : Fin (p + 1)) (j : Fin (q + 1))
    (P : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌) :
    (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d⦌ :=
  letI : DecidablePred (fun _ : ULift.{u} (Fin (p + 1)) ↦ True) := fun _ ↦ isTrue trivial
  (show Monotone (fun t : Fin (d + 1) ↦
    ({ finset := by
         classical
         exact Finset.univ.filter (fun u : ULift.{u} (Fin (p + 1)) ↦
           ULift.up (inlIdx p q u.down) ∈ (P.obj t).I)
       nonempty := by
         classical
         exact ⟨ULift.up i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.obj t).left⟩⟩
       comparable := fun _ _ ↦ le_total _ _ } :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (p + 1))))) from by
    intro t₁ t₂ ht
    rw [PartialOrder.NonemptyFiniteChains.le_iff]
    intro u hu
    classical
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, SimplicialThickening.monotone_chain P ht hu.2⟩).functor

/-- Extract the reversed right-block chain in `sd Δ[q]` from a cross path chain `P` in
`C[Δ^{p+q+1}](inl i, inr j)`. -/
private def rightBlockChain (p q d : ℕ) (i : Fin (p + 1)) (j : Fin (q + 1))
    (P : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌) :
    (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d⦌ :=
  (show Monotone (fun t : Fin (d + 1) ↦
    ({ finset := by
         classical
         exact Finset.univ.filter (fun u : ULift.{u} (Fin (q + 1)) ↦
           ULift.up (inrIdx p q u.down.rev) ∈ (P.obj t).I)
       nonempty := by
         classical
         refine ⟨ULift.up j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
         simpa only [Fin.rev_rev] using (P.obj t).right
       comparable := fun _ _ ↦ le_total _ _ } :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (q + 1))))) from by
    intro t₁ t₂ ht
    rw [PartialOrder.NonemptyFiniteChains.le_iff]
    intro u hu
    classical
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, SimplicialThickening.monotone_chain P ht hu.2⟩).functor

private theorem mem_leftBlockChain_finset (p q d : ℕ) (i : Fin (p + 1)) (j : Fin (q + 1))
    (P : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌)
    (t : Fin (d + 1)) (k : Fin (p + 1)) :
    ULift.up k ∈ ((leftBlockChain p q d i j P).obj t).finset ↔
      ULift.up (inlIdx p q k) ∈ (P.obj t).I := by
  classical
  change ULift.up k ∈ Finset.univ.filter _ ↔ _
  simp

private theorem mem_rightBlockChain_finset (p q d : ℕ) (i : Fin (p + 1)) (j : Fin (q + 1))
    (P : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌)
    (t : Fin (d + 1)) (k : Fin (q + 1)) :
    ULift.up k ∈ ((rightBlockChain p q d i j P).obj t).finset ↔
      ULift.up (inrIdx p q k.rev) ∈ (P.obj t).I := by
  classical
  change ULift.up k ∈ Finset.univ.filter _ ↔ _
  simp

private theorem eq_comp_eqToHom_of_eqToHom_eq {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : X ⟶ Z}
    (hYW : Y = W) (hZW : Z = W) (hYZ : Y = Z) (h : f ≫ eqToHom hYW = g ≫ eqToHom hZW) :
    f ≫ eqToHom hYZ = g := by
  subst hYW hZW
  simpa using h

private theorem homMap_eComp {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {a b c : C} {x y z : D} (ha : F.obj a = x) (hb : F.obj b = y) (hc : F.obj c = z)
    {d : ℕ} (u : (a ⟶[SSet.{u}] b) _⦋d⦌) (w : (b ⟶[SSet.{u}] c) _⦋d⦌) :
    (homMap F ha hc).app (op ⦋d⦌) ((eComp SSet.{u} a b c).app (op ⦋d⦌) (u, w)) =
      (eComp SSet.{u} x y z).app (op ⦋d⦌)
        ((homMap F ha hb).app (op ⦋d⦌) u, (homMap F hb hc).app (op ⦋d⦌) w) := by
  cases ha; cases hb; cases hc
  have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) (op ⦋d⦌))
    (show ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) _⦋d⦌ from (u, w))
  dsimp only [homMap]
  simp only [eqToHom_refl, Category.comp_id]
  exact hcomp

/-- Composition with a path in the left block leaves a `MixedFunctor` invariant. -/
private theorem MixedFunctor.comp_left_id {p q d : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) {i₁ i₂ : Fin (p + 1)} {j : Fin (q + 1)}
    (A : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i₁)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i₂))) _⦋d⦌)
    (R : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i₂)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌) :
    (homMap G.val (G.obj_inl i₁) (G.obj_inr j)).app (op ⦋d⦌)
        ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (A, R)) =
      (homMap G.val (G.obj_inl i₂) (G.obj_inr j)).app (op ⦋d⦌) R := by
  rw [homMap_eComp G.val (G.obj_inl i₁) (G.obj_inl i₂) (G.obj_inr j) A R, G.map_inl i₁ i₂]
  exact eComp_eId_left x y ((homMap G.val (G.obj_inl i₂) (G.obj_inr j)).app (op ⦋d⦌) R)

/-- Composition with a path in the right block leaves a `MixedFunctor` invariant. -/
private theorem MixedFunctor.comp_right_id {p q d : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) {i : Fin (p + 1)} {j₁ j₂ : Fin (q + 1)}
    (L : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j₁))) _⦋d⦌)
    (B : (SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j₁)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j₂))) _⦋d⦌) :
    (homMap G.val (G.obj_inl i) (G.obj_inr j₂)).app (op ⦋d⦌)
        ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (L, B)) =
      (homMap G.val (G.obj_inl i) (G.obj_inr j₁)).app (op ⦋d⦌) L := by
  rw [homMap_eComp G.val (G.obj_inl i) (G.obj_inr j₁) (G.obj_inr j₂) L B, G.map_inr j₁ j₂]
  exact eComp_eId_right x y ((homMap G.val (G.obj_inl i) (G.obj_inr j₁)).app (op ⦋d⦌) L)

/-- Forward map `MixedFunctor p q x y → (Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y))`. -/
private def mixedFunctorToMap {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (G : MixedFunctor p q x y) :
    Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y) where
  app d := ↾fun pair ↦
    Quotient.liftOn₂ pair.1 pair.2
      (fun S₀ S₁ ↦ (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d
        (crossPathChain p q d.unop.len S₀ S₁)) (by
      rintro S₀ S₁ S₀' S₁' ⟨a, ha⟩ ⟨b, hb⟩
      have ha_lt : a.val < p + 1 := a.isLt
      have hb_lt : b.rev.val < q + 1 := b.rev.isLt
      -- Step 1: replace `S₀` by `S₀'` by splitting `crossPathChain` at `inlIdx p q a`.
      have hLeft : ∀ (T₁ : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d.unop.len⦌),
          (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d
            (crossPathChain p q d.unop.len S₀ T₁) =
          (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d
            (crossPathChain p q d.unop.len S₀' T₁) := fun T₁ ↦ by
        let splitA (X : (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d.unop.len⦌)
            (hX : ∀ t, ULift.up a ∈ (X.obj t).finset) :
            (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q 0)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inlIdx p q a))) _⦋d.unop.len⦌ :=
          SimplicialThickening.chainMk (fun t ↦
            { I := { z | z ∈ ((crossPathChain p q d.unop.len X T₁).obj t).I ∧ z.down ≤ inlIdx p q a }
              left := ⟨by rw [crossPathChain_obj_I]; exact Or.inl ⟨0, rfl, Or.inl rfl⟩, Fin.zero_le _⟩
              right := ⟨by rw [crossPathChain_obj_I]; exact Or.inl ⟨a, rfl, Or.inr (hX t)⟩, le_rfl⟩
              left_le := fun _ _ ↦ Fin.zero_le _
              le_right := fun _ hz ↦ hz.2 }) (fun t₁ t₂ ht z hz ↦
            ⟨SimplicialThickening.monotone_chain (crossPathChain p q d.unop.len X T₁) ht hz.1, hz.2⟩)
        let splitR (X : (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d.unop.len⦌)
            (hX : ∀ t, ULift.up a ∈ (X.obj t).finset) :
            (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q a)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inrIdx p q (Fin.last q)))) _⦋d.unop.len⦌ :=
          SimplicialThickening.chainMk (fun t ↦
            { I := { z | z ∈ ((crossPathChain p q d.unop.len X T₁).obj t).I ∧ inlIdx p q a ≤ z.down }
              left := ⟨by rw [crossPathChain_obj_I]; exact Or.inl ⟨a, rfl, Or.inr (hX t)⟩, le_rfl⟩
              right := ⟨by rw [crossPathChain_obj_I]; exact Or.inr ⟨Fin.last q, rfl, Or.inl rfl⟩,
                show a.val ≤ p + 1 + q by omega⟩
              left_le := fun _ hz ↦ hz.2
              le_right := fun z _ ↦ show z.down.val ≤ p + 1 + q by omega }) (fun t₁ t₂ ht z hz ↦
            ⟨SimplicialThickening.monotone_chain (crossPathChain p q d.unop.len X T₁) ht hz.1, hz.2⟩)
        have hcompEq (X : (SimplexCategory.sd.{u}.obj ⦋p⦌) _⦋d.unop.len⦌)
            (hX : ∀ t, ULift.up a ∈ (X.obj t).finset) :
            (eComp SSet.{u} _ _ _).app d (splitA X hX, splitR X hX) =
              crossPathChain p q d.unop.len X T₁ := by
          refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
            (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
          change (z ∈ ((splitA X hX).obj t).I ∨ z ∈ ((splitR X hX).obj t).I) ↔
            z ∈ ((crossPathChain p q d.unop.len X T₁).obj t).I
          simp only [splitA, splitR, SimplicialThickening.chainMk_obj, Set.mem_ofPred_eq]
          constructor
          · rintro (hz | hz) <;> exact hz.1
          · intro hz
            rcases le_total z.down (inlIdx p q a) with hle | hge
            · exact Or.inl ⟨hz, hle⟩
            · exact Or.inr ⟨hz, hge⟩
        have hReq : splitR S₀ (fun t ↦ (ha t).1) = splitR S₀' (fun t ↦ (ha t).2.1) := by
          refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
            (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
          simp only [splitR, SimplicialThickening.chainMk_obj, Set.mem_ofPred_eq]
          refine and_congr_left fun hza ↦ ?_
          rw [crossPathChain_obj_I, crossPathChain_obj_I]
          refine or_congr_left (exists_congr fun i ↦ and_congr_right fun hz ↦ ?_)
          subst hz
          have hai : a ≤ i := hza
          rcases hai.eq_or_lt with rfl | hlt
          · exact ⟨fun _ ↦ Or.inr (ha t).2.1, fun _ ↦ Or.inr (ha t).1⟩
          · have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hlt)
            simp [hi0, (ha t).2.2 i hlt]
        rw [← hcompEq S₀ (fun t ↦ (ha t).1), ← hcompEq S₀' (fun t ↦ (ha t).2.1),
          G.comp_left_id, G.comp_left_id, hReq]
      -- Step 2: replace `S₁` by `S₁'` by splitting `crossPathChain` at `inrIdx p q b.rev`.
      have hRight :
          (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d
            (crossPathChain p q d.unop.len S₀' S₁) =
          (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d
            (crossPathChain p q d.unop.len S₀' S₁') := by
        let splitL (Y : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d.unop.len⦌)
            (hY : ∀ t, ULift.up b ∈ (Y.obj t).finset) :
            (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q 0)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inrIdx p q b.rev))) _⦋d.unop.len⦌ :=
          SimplicialThickening.chainMk (fun t ↦
            { I := { z | z ∈ ((crossPathChain p q d.unop.len S₀' Y).obj t).I ∧ z.down ≤ inrIdx p q b.rev }
              left := ⟨by rw [crossPathChain_obj_I]; exact Or.inl ⟨0, rfl, Or.inl rfl⟩, Fin.zero_le _⟩
              right := ⟨by rw [crossPathChain_obj_I]
                           exact Or.inr ⟨b.rev, rfl, Or.inr (by simpa only [Fin.rev_rev] using hY t)⟩, le_rfl⟩
              left_le := fun _ _ ↦ Fin.zero_le _
              le_right := fun _ hz ↦ hz.2 }) (fun t₁ t₂ ht z hz ↦
            ⟨SimplicialThickening.monotone_chain (crossPathChain p q d.unop.len S₀' Y) ht hz.1, hz.2⟩)
        let splitB (Y : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d.unop.len⦌)
            (hY : ∀ t, ULift.up b ∈ (Y.obj t).finset) :
            (SimplicialThickening.mk (ULift.up.{u} (inrIdx p q b.rev)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inrIdx p q (Fin.last q)))) _⦋d.unop.len⦌ :=
          SimplicialThickening.chainMk (fun t ↦
            { I := { z | z ∈ ((crossPathChain p q d.unop.len S₀' Y).obj t).I ∧ inrIdx p q b.rev ≤ z.down }
              left := ⟨by rw [crossPathChain_obj_I]
                          exact Or.inr ⟨b.rev, rfl, Or.inr (by simpa only [Fin.rev_rev] using hY t)⟩, le_rfl⟩
              right := ⟨by rw [crossPathChain_obj_I]; exact Or.inr ⟨Fin.last q, rfl, Or.inl rfl⟩,
                show p + 1 + b.rev.val ≤ p + 1 + q by omega⟩
              left_le := fun _ hz ↦ hz.2
              le_right := fun z _ ↦ show z.down.val ≤ p + 1 + q by omega }) (fun t₁ t₂ ht z hz ↦
            ⟨SimplicialThickening.monotone_chain (crossPathChain p q d.unop.len S₀' Y) ht hz.1, hz.2⟩)
        have hcompEq (Y : (SimplexCategory.sd.{u}.obj ⦋q⦌) _⦋d.unop.len⦌)
            (hY : ∀ t, ULift.up b ∈ (Y.obj t).finset) :
            (eComp SSet.{u} _ _ _).app d (splitL Y hY, splitB Y hY) =
              crossPathChain p q d.unop.len S₀' Y := by
          refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
            (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
          change (z ∈ ((splitL Y hY).obj t).I ∨ z ∈ ((splitB Y hY).obj t).I) ↔
            z ∈ ((crossPathChain p q d.unop.len S₀' Y).obj t).I
          simp only [splitL, splitB, SimplicialThickening.chainMk_obj, Set.mem_ofPred_eq]
          constructor
          · rintro (hz | hz) <;> exact hz.1
          · intro hz
            rcases le_total z.down (inrIdx p q b.rev) with hle | hge
            · exact Or.inl ⟨hz, hle⟩
            · exact Or.inr ⟨hz, hge⟩
        have hLeq : splitL S₁ (fun t ↦ (hb t).1) = splitL S₁' (fun t ↦ (hb t).2.1) := by
          refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
            (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
          simp only [splitL, SimplicialThickening.chainMk_obj, Set.mem_ofPred_eq]
          refine and_congr_left fun hzb ↦ ?_
          rw [crossPathChain_obj_I, crossPathChain_obj_I]
          refine or_congr_right (exists_congr fun j ↦ and_congr_right fun hz ↦ ?_)
          subst hz
          have hjb : j ≤ b.rev := by
            change p + 1 + j.val ≤ p + 1 + b.rev.val at hzb
            exact Fin.le_iff_val_le_val.mpr (by omega)
          rcases hjb.eq_or_lt with rfl | hlt
          · refine ⟨fun _ ↦ Or.inr (by simpa only [Fin.rev_rev] using (hb t).2.1),
              fun _ ↦ Or.inr (by simpa only [Fin.rev_rev] using (hb t).1)⟩
          · have hjlast : j ≠ Fin.last q := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))
            have hblt : b < j.rev := by
              rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hlt
            simp [hjlast, (hb t).2.2 j.rev hblt]
        rw [← hcompEq S₁ (fun t ↦ (hb t).1), ← hcompEq S₁' (fun t ↦ (hb t).2.1),
          G.comp_right_id, G.comp_right_id, hLeq]
      exact (hLeft S₁).trans hRight)
  naturality d₁ d₂ α := by
    apply ConcreteCategory.hom_ext; rintro ⟨q₁, q₂⟩
    refine Quotient.inductionOn₂ q₁ q₂ fun S₀ S₁ ↦ ?_
    change (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d₂
        (crossPathChain p q d₂.unop.len _ _) =
      (x ⟶[SSet.{u}] y).map α
        ((homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app d₁
          (crossPathChain p q d₁.unop.len S₀ S₁))
    rw [← (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).naturality_apply α]
    congr 1
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
      (funext fun t ↦ SimplicialThickening.Path.ext ?_)
    rw [crossPathChain_obj_I]
    exact (crossPathChain_obj_I p q d₁.unop.len S₀ S₁ (α.unop.toOrderHom t)).symm

private theorem thickening_eq_of_val {n : ℕ} {a b : SimplicialThickening (ULift.{u} (Fin n))}
    (h : a.as.down.val = b.as.down.val) : a = b := by
  cases a with | mk a' => cases a' with | up a'' =>
  cases b with | mk b' => cases b' with | up b'' =>
  exact congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) (Fin.ext h)

/-- Inverse map `(Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y)) → MixedFunctor p q x y`. -/
private def mapToMixedFunctor {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (φ : Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y)) : MixedFunctor p q x y :=
  let objFun (k : SimplicialThickening (ULift.{u} (Fin (p + q + 2)))) : D :=
    if k.as.down.val ≤ p then x else y
  have hobj_l (i : Fin (p + 1)) : objFun ⟨⟨inlIdx p q i⟩⟩ = x := by
    dsimp only [objFun, inlIdx]; split_ifs with h <;> [rfl; omega]
  have hobj_r (j : Fin (q + 1)) : objFun ⟨⟨inrIdx p q j⟩⟩ = y := by
    dsimp only [objFun, inrIdx]; split_ifs with h <;> [omega; rfl]
  let crossMap (i : Fin (p + 1)) (j : Fin (q + 1)) :
      (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
        SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) ⟶ (x ⟶[SSet.{u}] y) :=
    { app d := ↾fun P ↦
        φ.app d
          ((SubdivisionCollapseQuotient.mk p).app d (leftBlockChain p q d.unop.len i j P),
           (SubdivisionCollapseQuotient.mk q).app d (rightBlockChain p q d.unop.len i j P))
      naturality d₁ d₂ α := by
        apply ConcreteCategory.hom_ext; intro P
        have hnat := φ.naturality_apply α
          (show (Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌).obj d₁ from
            ((SubdivisionCollapseQuotient.mk p).app d₁ (leftBlockChain p q d₁.unop.len i j P),
             (SubdivisionCollapseQuotient.mk q).app d₁ (rightBlockChain p q d₁.unop.len i j P)))
        refine Eq.trans ?_ hnat
        apply congrArg (φ.app d₂)
        apply Prod.ext
        · apply congrArg ((SubdivisionCollapseQuotient.mk p).app d₂)
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        · apply congrArg ((SubdivisionCollapseQuotient.mk q).app d₂)
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  let homFun (a b : SimplicialThickening (ULift.{u} (Fin (p + q + 2)))) :
      (a ⟶[SSet.{u}] b) ⟶ (objFun a ⟶[SSet.{u}] objFun b) :=
    if ha : a.as.down.val ≤ p then
      if hb : b.as.down.val ≤ p then
        toUnit _ ≫ eId SSet.{u} x ≫ eqToHom (by dsimp only [objFun]; simp [ha, hb])
      else
        let i : Fin (p + 1) := ⟨a.as.down.val, by omega⟩
        let j : Fin (q + 1) := ⟨b.as.down.val - (p + 1), by have := b.as.down.isLt; omega⟩
        have hia : a = ⟨⟨inlIdx p q i⟩⟩ := rfl
        have hjb : b = ⟨⟨inrIdx p q j⟩⟩ := by
          have hb_lt : b.as.down.val < p + q + 2 := b.as.down.isLt
          exact thickening_eq_of_val (by dsimp [inrIdx, j]; omega)
        eqToHom (by rw [hia, hjb]) ≫ crossMap i j ≫ eqToHom (by dsimp only [objFun]; simp [ha, hb])
    else
      if hb : b.as.down.val ≤ p then
        (simplicialThickening_isInitial_of_lt a b (show b.as.down.val < a.as.down.val by omega)).to _
      else
        toUnit _ ≫ eId SSet.{u} y ≫ eqToHom (by dsimp only [objFun]; simp [ha, hb])
  let G : cosimplicialThickening.obj ⦋p + q + 1⦌ ⟶ D :=
    { obj := objFun
      map := homFun
      map_id a := by
        dsimp only [homFun]
        by_cases ha : a.as.down.val ≤ p
        · simp only [ha, ↓reduceDIte, ← Category.assoc]
          have : eId SSet.{u} a ≫ toUnit (a ⟶[SSet.{u}] a) = 𝟙 _ := Subsingleton.elim _ _
          rw [this, Category.id_comp]
          dsimp only [objFun]; simp [ha]
        · simp only [ha, ↓reduceDIte, ← Category.assoc]
          have : eId SSet.{u} a ≫ toUnit (a ⟶[SSet.{u}] a) = 𝟙 _ := Subsingleton.elim _ _
          rw [this, Category.id_comp]
          dsimp only [objFun]; simp [ha]
      map_comp a b c := by
        apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨P₁, P₂⟩
        have hab : a.as.down.val ≤ b.as.down.val := by
          have h : a.as ≤ b.as := SimplicialThickening.Path.le (show SimplicialThickening.Path a.as b.as from P₁.obj 0)
          exact h
        have hbc : b.as.down.val ≤ c.as.down.val := by
          have h : b.as ≤ c.as := SimplicialThickening.Path.le (show SimplicialThickening.Path b.as c.as from P₂.obj 0)
          exact h
        have ha_lt : a.as.down.val < p + q + 2 := a.as.down.isLt
        have hb_lt : b.as.down.val < p + q + 2 := b.as.down.isLt
        have hc_lt : c.as.down.val < p + q + 2 := c.as.down.isLt
        by_cases ha : a.as.down.val ≤ p
        · by_cases hb : b.as.down.val ≤ p
          · by_cases hc : c.as.down.val ≤ p
            · -- (0, 0, 0)
              have h000 : ∀ (oa ob oc : D) (hoa : oa = x) (hob : ob = x) (hoc : oc = x)
                  (h1 : (x ⟶[SSet.{u}] x) = (oa ⟶[SSet.{u}] oc))
                  (h2 : (x ⟶[SSet.{u}] x) = (oa ⟶[SSet.{u}] ob))
                  (h3 : (x ⟶[SSet.{u}] x) = (ob ⟶[SSet.{u}] oc)),
                  (toUnit _ ≫ eId SSet.{u} x ≫ eqToHom h1).app (op ⦋d⦌)
                      ((eComp SSet.{u} a b c).app (op ⦋d⦌) (P₁, P₂)) =
                    (eComp SSet.{u} oa ob oc).app (op ⦋d⦌)
                      ((toUnit _ ≫ eId SSet.{u} x ≫ eqToHom h2).app (op ⦋d⦌) P₁,
                       (toUnit _ ≫ eId SSet.{u} x ≫ eqToHom h3).app (op ⦋d⦌) P₂) := by
                intro oa ob oc hoa hob hoc h1 h2 h3
                subst oa ob oc
                simp only [eqToHom_refl, Category.comp_id]
                exact (eComp_eId_left x x ((eId SSet.{u} x).app (op ⦋d⦌) PUnit.unit)).symm
              change (homFun a c).app (op ⦋d⦌) ((eComp SSet.{u} a b c).app (op ⦋d⦌) (P₁, P₂)) =
                (eComp SSet.{u} (objFun a) (objFun b) (objFun c)).app (op ⦋d⦌)
                  ((homFun a b).app (op ⦋d⦌) P₁, (homFun b c).app (op ⦋d⦌) P₂)
              dsimp only [homFun]
              simp only [ha, hb, hc, ↓reduceDIte]
              exact h000 (objFun a) (objFun b) (objFun c)
                (by simp [objFun, ha]) (by simp [objFun, hb]) (by simp [objFun, hc]) _ _ _
            · -- (0, 0, 1): collapse on left block at `b`
              obtain ⟨i₁, rfl⟩ : ∃ i₁ : Fin (p + 1), a = ⟨⟨inlIdx p q i₁⟩⟩ :=
                ⟨⟨a.as.down.val, by omega⟩, rfl⟩
              obtain ⟨i₂, rfl⟩ : ∃ i₂ : Fin (p + 1), b = ⟨⟨inlIdx p q i₂⟩⟩ :=
                ⟨⟨b.as.down.val, by omega⟩, rfl⟩
              obtain ⟨j, rfl⟩ : ∃ j : Fin (q + 1), c = ⟨⟨inrIdx p q j⟩⟩ :=
                ⟨⟨c.as.down.val - (p + 1), by omega⟩,
                  thickening_eq_of_val (by dsimp [inrIdx]; omega)⟩
              have ha' : (inlIdx p q i₁).val ≤ p := by dsimp [inlIdx]; omega
              have hb' : (inlIdx p q i₂).val ≤ p := by dsimp [inlIdx]; omega
              have hc' : ¬ (inrIdx p q j).val ≤ p := by dsimp [inrIdx]; omega
              have h001 : ∀ (oa ob oc : D) (hoa : oa = x) (hob : ob = x) (hoc : oc = y)
                  (h1 : (x ⟶[SSet.{u}] y) = (oa ⟶[SSet.{u}] oc))
                  (h2 : (x ⟶[SSet.{u}] x) = (oa ⟶[SSet.{u}] ob))
                  (h3 : (x ⟶[SSet.{u}] y) = (ob ⟶[SSet.{u}] oc))
                  (u₁ u₂ : (x ⟶[SSet.{u}] y) _⦋d⦌),
                  u₁ = u₂ →
                  (eqToHom h1).app (op ⦋d⦌) u₁ =
                    (eComp SSet.{u} oa ob oc).app (op ⦋d⦌)
                      ((toUnit _ ≫ eId SSet.{u} x ≫ eqToHom h2).app (op ⦋d⦌) P₁,
                       (eqToHom h3).app (op ⦋d⦌) u₂) := by
                intro oa ob oc hoa hob hoc h1 h2 h3 u₁ u₂ hu
                subst oa ob oc hu
                simp only [eqToHom_refl, Category.comp_id]
                exact (eComp_eId_left x y u₁).symm
              have hcrossEq : ∀ (i' : Fin (p + 1)) (j' : Fin (q + 1)) (hi' : i' = i₁) (hj' : j' = j)
                  (Q : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i₁)) ⟶[SSet.{u}]
                    SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌),
                  (eqToHom (by rw [hi', hj']) ≫ crossMap i' j').app (op ⦋d⦌) Q =
                    (crossMap i₁ j).app (op ⦋d⦌) Q := by
                rintro _ _ rfl rfl Q; simp
              have hcrossEq2 : ∀ (i' : Fin (p + 1)) (j' : Fin (q + 1)) (hi' : i' = i₂) (hj' : j' = j)
                  (Q : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i₂)) ⟶[SSet.{u}]
                    SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌),
                  (eqToHom (by rw [hi', hj']) ≫ crossMap i' j').app (op ⦋d⦌) Q =
                    (crossMap i₂ j).app (op ⦋d⦌) Q := by
                rintro _ _ rfl rfl Q; simp
              change (homFun _ _).app (op ⦋d⦌) ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂)) =
                (eComp SSet.{u} (objFun _) (objFun _) (objFun _)).app (op ⦋d⦌)
                  ((homFun _ _).app (op ⦋d⦌) P₁, (homFun _ _).app (op ⦋d⦌) P₂)
              dsimp only [homFun]
              simp only [ha', hb', hc', ↓reduceDIte]
              change (eqToHom _ : (x ⟶[SSet.{u}] y) ⟶ _).app (op ⦋d⦌) ((eqToHom _ ≫ crossMap _ _).app (op ⦋d⦌)
                  ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂))) =
                (eComp SSet.{u} (objFun _) (objFun _) (objFun _)).app (op ⦋d⦌)
                  ((toUnit _ ≫ eId SSet.{u} x ≫ eqToHom _).app (op ⦋d⦌) P₁,
                   (eqToHom _ : (x ⟶[SSet.{u}] y) ⟶ _).app (op ⦋d⦌) ((eqToHom _ ≫ crossMap _ _).app (op ⦋d⦌) P₂))
              refine h001 (objFun _) (objFun _) (objFun _) (hobj_l i₁) (hobj_l i₂) (hobj_r j)
                _ _ _ _ _ ?_
              rw [hcrossEq _ _ (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (p + 1) j.val)),
                hcrossEq2 _ _ (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (p + 1) j.val))]
              dsimp only [crossMap]
              apply congrArg (φ.app (op ⦋d⦌))
              apply Prod.ext
              · rw [SubdivisionCollapseQuotient.mk_eq_iff]
                refine ⟨i₂, fun t ↦ ?_⟩
                classical
                have hmem : ∀ k : Fin (p + 1),
                    ULift.up k ∈ ((leftBlockChain p q d i₁ j
                      ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂))).obj t).finset ↔
                    ULift.up (inlIdx p q k) ∈ (P₁.obj t).I ∨ ULift.up (inlIdx p q k) ∈ (P₂.obj t).I := by
                  intro k; simp [leftBlockChain, Finset.mem_filter]; rfl
                have hmem2 : ∀ k : Fin (p + 1),
                    ULift.up k ∈ ((leftBlockChain p q d i₂ j P₂).obj t).finset ↔
                    ULift.up (inlIdx p q k) ∈ (P₂.obj t).I := by
                  intro k; simp [leftBlockChain, Finset.mem_filter]
                refine ⟨(hmem i₂).mpr (Or.inr (P₂.obj t).left), (hmem2 i₂).mpr (P₂.obj t).left, fun k hk ↦ ?_⟩
                rw [hmem k, hmem2 k]
                refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) id, Or.inr⟩
                have hle := (P₁.obj t).le_right (ULift.up (inlIdx p q k)) h1
                change k.val ≤ i₂.val at hle
                exact absurd hle (not_le_of_gt hk)
              · apply congrArg ((SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌))
                refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
                apply PartialOrder.NonemptyFiniteChains.ext
                classical
                ext ⟨k⟩
                rw [mem_rightBlockChain_finset, mem_rightBlockChain_finset]
                change (ULift.up (inrIdx p q k.rev) ∈ (P₁.obj t).I ∨
                  ULift.up (inrIdx p q k.rev) ∈ (P₂.obj t).I) ↔
                  ULift.up (inrIdx p q k.rev) ∈ (P₂.obj t).I
                refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) id, Or.inr⟩
                have hle := (P₁.obj t).le_right (ULift.up (inrIdx p q k.rev)) h1
                change p + 1 + k.rev.val ≤ i₂.val at hle
                omega
          · -- (0, 1, 1): collapse on right block at `b`
            have hc : ¬ c.as.down.val ≤ p := by omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (p + 1), a = ⟨⟨inlIdx p q i⟩⟩ :=
              ⟨⟨a.as.down.val, by omega⟩, rfl⟩
            obtain ⟨j₁, rfl⟩ : ∃ j₁ : Fin (q + 1), b = ⟨⟨inrIdx p q j₁⟩⟩ :=
              ⟨⟨b.as.down.val - (p + 1), by omega⟩,
                thickening_eq_of_val (by dsimp [inrIdx]; omega)⟩
            obtain ⟨j₂, rfl⟩ : ∃ j₂ : Fin (q + 1), c = ⟨⟨inrIdx p q j₂⟩⟩ :=
              ⟨⟨c.as.down.val - (p + 1), by omega⟩,
                thickening_eq_of_val (by dsimp [inrIdx]; omega)⟩
            have ha' : (inlIdx p q i).val ≤ p := by dsimp [inlIdx]; omega
            have hb' : ¬ (inrIdx p q j₁).val ≤ p := by dsimp [inrIdx]; omega
            have hc' : ¬ (inrIdx p q j₂).val ≤ p := by dsimp [inrIdx]; omega
            have h011 : ∀ (oa ob oc : D) (hoa : oa = x) (hob : ob = y) (hoc : oc = y)
                (h1 : (x ⟶[SSet.{u}] y) = (oa ⟶[SSet.{u}] oc))
                (h2 : (x ⟶[SSet.{u}] y) = (oa ⟶[SSet.{u}] ob))
                (h3 : (y ⟶[SSet.{u}] y) = (ob ⟶[SSet.{u}] oc))
                (u₁ u₂ : (x ⟶[SSet.{u}] y) _⦋d⦌),
                u₁ = u₂ →
                (eqToHom h1).app (op ⦋d⦌) u₁ =
                  (eComp SSet.{u} oa ob oc).app (op ⦋d⦌)
                    ((eqToHom h2).app (op ⦋d⦌) u₂,
                     (toUnit _ ≫ eId SSet.{u} y ≫ eqToHom h3).app (op ⦋d⦌) P₂) := by
              intro oa ob oc hoa hob hoc h1 h2 h3 u₁ u₂ hu
              subst oa ob oc hu
              simp only [eqToHom_refl, Category.comp_id]
              exact (eComp_eId_right x y u₁).symm
            have hcrossEq : ∀ (i' : Fin (p + 1)) (j' : Fin (q + 1)) (hi' : i' = i) (hj' : j' = j₂)
                (Q : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
                  SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j₂))) _⦋d⦌),
                (eqToHom (by rw [hi', hj']) ≫ crossMap i' j').app (op ⦋d⦌) Q =
                  (crossMap i j₂).app (op ⦋d⦌) Q := by
              rintro _ _ rfl rfl Q; simp
            have hcrossEq1 : ∀ (i' : Fin (p + 1)) (j' : Fin (q + 1)) (hi' : i' = i) (hj' : j' = j₁)
                (Q : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
                  SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j₁))) _⦋d⦌),
                (eqToHom (by rw [hi', hj']) ≫ crossMap i' j').app (op ⦋d⦌) Q =
                  (crossMap i j₁).app (op ⦋d⦌) Q := by
              rintro _ _ rfl rfl Q; simp
            change (homFun _ _).app (op ⦋d⦌) ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂)) =
              (eComp SSet.{u} (objFun _) (objFun _) (objFun _)).app (op ⦋d⦌)
                ((homFun _ _).app (op ⦋d⦌) P₁, (homFun _ _).app (op ⦋d⦌) P₂)
            dsimp only [homFun]
            simp only [ha', hb', hc', ↓reduceDIte]
            change (eqToHom _ : (x ⟶[SSet.{u}] y) ⟶ _).app (op ⦋d⦌) ((eqToHom _ ≫ crossMap _ _).app (op ⦋d⦌)
                ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂))) =
              (eComp SSet.{u} (objFun _) (objFun _) (objFun _)).app (op ⦋d⦌)
                ((eqToHom _ : (x ⟶[SSet.{u}] y) ⟶ _).app (op ⦋d⦌) ((eqToHom _ ≫ crossMap _ _).app (op ⦋d⦌) P₁),
                 (toUnit _ ≫ eId SSet.{u} y ≫ eqToHom _).app (op ⦋d⦌) P₂)
            refine h011 (objFun _) (objFun _) (objFun _) (hobj_l i) (hobj_r j₁) (hobj_r j₂)
              _ _ _ _ _ ?_
            rw [hcrossEq _ _ (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (p + 1) j₂.val)),
              hcrossEq1 _ _ (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (p + 1) j₁.val))]
            dsimp only [crossMap]
            apply congrArg (φ.app (op ⦋d⦌))
            apply Prod.ext
            · apply congrArg ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌))
              refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              apply PartialOrder.NonemptyFiniteChains.ext
              classical
              ext ⟨k⟩
              rw [mem_leftBlockChain_finset, mem_leftBlockChain_finset]
              change (ULift.up (inlIdx p q k) ∈ (P₁.obj t).I ∨
                ULift.up (inlIdx p q k) ∈ (P₂.obj t).I) ↔
                ULift.up (inlIdx p q k) ∈ (P₁.obj t).I
              refine ⟨fun h ↦ h.elim id (fun h2 ↦ ?_), Or.inl⟩
              have hle := (P₂.obj t).left_le (ULift.up (inlIdx p q k)) h2
              change p + 1 + j₁.val ≤ k.val at hle
              have hk_lt : k.val < p + 1 := k.isLt
              omega
            · rw [SubdivisionCollapseQuotient.mk_eq_iff]
              refine ⟨j₁.rev, fun t ↦ ?_⟩
              classical
              have hmem : ∀ k : Fin (q + 1),
                  ULift.up k ∈ ((rightBlockChain p q d i j₂
                    ((eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P₁, P₂))).obj t).finset ↔
                  ULift.up (inrIdx p q k.rev) ∈ (P₁.obj t).I ∨ ULift.up (inrIdx p q k.rev) ∈ (P₂.obj t).I := by
                intro k; simp [rightBlockChain, Finset.mem_filter]; rfl
              have hmem1 : ∀ k : Fin (q + 1),
                  ULift.up k ∈ ((rightBlockChain p q d i j₁ P₁).obj t).finset ↔
                  ULift.up (inrIdx p q k.rev) ∈ (P₁.obj t).I := by
                intro k; simp [rightBlockChain, Finset.mem_filter]
              refine ⟨(hmem j₁.rev).mpr (Or.inl (by simpa only [Fin.rev_rev] using (P₁.obj t).right)),
                (hmem1 j₁.rev).mpr (by simpa only [Fin.rev_rev] using (P₁.obj t).right), fun k hk ↦ ?_⟩
              rw [hmem k, hmem1 k]
              refine ⟨fun h ↦ h.elim id (fun h2 ↦ ?_), Or.inl⟩
              have hle := (P₂.obj t).left_le (ULift.up (inrIdx p q k.rev)) h2
              change p + 1 + j₁.val ≤ p + 1 + k.rev.val at hle
              have hk' : j₁ ≤ k.rev := Fin.le_iff_val_le_val.mpr (by omega)
              have : k ≤ j₁.rev := by rw [← Fin.rev_le_rev, Fin.rev_rev]; exact hk'
              exact absurd this (not_le_of_gt hk)
        · -- (1, 1, 1)
          have hb : ¬ b.as.down.val ≤ p := by omega
          have hc : ¬ c.as.down.val ≤ p := by omega
          have h111 : ∀ (oa ob oc : D) (hoa : oa = y) (hob : ob = y) (hoc : oc = y)
              (h1 : (y ⟶[SSet.{u}] y) = (oa ⟶[SSet.{u}] oc))
              (h2 : (y ⟶[SSet.{u}] y) = (oa ⟶[SSet.{u}] ob))
              (h3 : (y ⟶[SSet.{u}] y) = (ob ⟶[SSet.{u}] oc)),
              (toUnit _ ≫ eId SSet.{u} y ≫ eqToHom h1).app (op ⦋d⦌)
                  ((eComp SSet.{u} a b c).app (op ⦋d⦌) (P₁, P₂)) =
                (eComp SSet.{u} oa ob oc).app (op ⦋d⦌)
                  ((toUnit _ ≫ eId SSet.{u} y ≫ eqToHom h2).app (op ⦋d⦌) P₁,
                   (toUnit _ ≫ eId SSet.{u} y ≫ eqToHom h3).app (op ⦋d⦌) P₂) := by
            intro oa ob oc hoa hob hoc h1 h2 h3
            subst oa ob oc
            simp only [eqToHom_refl, Category.comp_id]
            exact (eComp_eId_left y y ((eId SSet.{u} y).app (op ⦋d⦌) PUnit.unit)).symm
          change (homFun a c).app (op ⦋d⦌) ((eComp SSet.{u} a b c).app (op ⦋d⦌) (P₁, P₂)) =
            (eComp SSet.{u} (objFun a) (objFun b) (objFun c)).app (op ⦋d⦌)
              ((homFun a b).app (op ⦋d⦌) P₁, (homFun b c).app (op ⦋d⦌) P₂)
          dsimp only [homFun]
          simp only [ha, hb, hc, ↓reduceDIte]
          exact h111 (objFun a) (objFun b) (objFun c)
            (by simp [objFun, ha]) (by simp [objFun, hb]) (by simp [objFun, hc]) _ _ _ }
  ⟨G,
    by
      refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ ↦ ?_) (fun ⟨⟨i₁⟩⟩ ⟨⟨i₂⟩⟩ ↦ ?_)
      · change objFun ⟨⟨(AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i⟩⟩ = x
        rw [inl'_apply]; exact hobj_l i
      · have h1 : (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i₁ = inlIdx p q i₁ := inl'_apply p q i₁
        have h2 : (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i₂ = inlIdx p q i₂ := inl'_apply p q i₂
        have ha : ((cosimplicialThickening.{u}.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌)).obj ⟨⟨i₁⟩⟩).as.down.val ≤ p := by
          change ((AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i₁).val ≤ p
          rw [h1]; dsimp [inlIdx]; omega
        have hb : ((cosimplicialThickening.{u}.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌)).obj ⟨⟨i₂⟩⟩).as.down.val ≤ p := by
          change ((AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i₂).val ≤ p
          rw [h2]; dsimp [inlIdx]; omega
        change (((cosimplicialThickening.map _).map _ _) ≫ homFun _ _) ≫ eqToHom _ =
          (constThickening ⦋p⦌ x).map _ _
        rw [constThickening_map]
        dsimp only [homFun]
        simp only [ha, hb, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc]
        exact congrArg (· ≫ eId SSet.{u} x) (Subsingleton.elim _ _),
    by
      refine EnrichedFunctor.ext _ (fun ⟨⟨j⟩⟩ ↦ ?_) (fun ⟨⟨j₁⟩⟩ ⟨⟨j₂⟩⟩ ↦ ?_)
      · change objFun ⟨⟨(AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j⟩⟩ = y
        rw [inr'_apply]; exact hobj_r j
      · have h1 : (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j₁ = inrIdx p q j₁ := inr'_apply p q j₁
        have h2 : (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j₂ = inrIdx p q j₂ := inr'_apply p q j₂
        have ha : ¬ ((cosimplicialThickening.{u}.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌)).obj ⟨⟨j₁⟩⟩).as.down.val ≤ p := by
          change ¬ ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j₁).val ≤ p
          rw [h1]; dsimp [inrIdx]; omega
        have hb : ¬ ((cosimplicialThickening.{u}.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌)).obj ⟨⟨j₂⟩⟩).as.down.val ≤ p := by
          change ¬ ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j₂).val ≤ p
          rw [h2]; dsimp [inrIdx]; omega
        change (((cosimplicialThickening.map _).map _ _) ≫ homFun _ _) ≫ eqToHom _ =
          (constThickening ⦋q⦌ y).map _ _
        rw [constThickening_map]
        dsimp only [homFun]
        simp only [ha, hb, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc]
        exact congrArg (· ≫ eId SSet.{u} y) (Subsingleton.elim _ _)⟩

private theorem mapToMixedFunctor_map_cross {p q : ℕ} {D : SmallSimplicialCategory.{u}} {x y : D}
    (φ : Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y)) (i : Fin (p + 1)) (j : Fin (q + 1)) {d : ℕ}
    (P : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) _⦋d⦌) :
    (homMap (mapToMixedFunctor φ).val ((mapToMixedFunctor φ).obj_inl i)
        ((mapToMixedFunctor φ).obj_inr j)).app (op ⦋d⦌) P =
      φ.app (op ⦋d⦌)
        ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌) (leftBlockChain p q d i j P),
         (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌) (rightBlockChain p q d i j P)) := by
  have hi : (inlIdx p q i).val ≤ p := by dsimp [inlIdx]; omega
  have hj : ¬ (inrIdx p q j).val ≤ p := by dsimp [inrIdx]; omega
  dsimp only [homMap, mapToMixedFunctor]
  simp only [hi, hj, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hcast : ∀ (i' : Fin (p + 1)) (j' : Fin (q + 1)) (hi' : i' = i) (hj' : j' = j),
      φ.app (op ⦋d⦌)
        ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌)
          (leftBlockChain p q d i' j'
            ((eqToHom (by rw [hi', hj']) :
              (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
                SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) ⟶
              (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i')) ⟶[SSet.{u}]
                SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j')))).app (op ⦋d⦌) P)),
         (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌)
          (rightBlockChain p q d i' j'
            ((eqToHom (by rw [hi', hj']) :
              (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i)) ⟶[SSet.{u}]
                SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j))) ⟶
              (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i')) ⟶[SSet.{u}]
                SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j')))).app (op ⦋d⦌) P))) =
      φ.app (op ⦋d⦌)
        ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌) (leftBlockChain p q d i j P),
         (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌) (rightBlockChain p q d i j P)) := by
    rintro _ _ rfl rfl; simp
  exact hcast _ _ (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (p + 1) j.val))

/-- The two-block quotient bijection
`MixedFunctor p q x y ≃ (Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y))`. -/
private def mixedFunctorEquiv (p q : ℕ) {D : SmallSimplicialCategory.{u}} (x y : D) :
    MixedFunctor p q x y ≃ (Q_wt ⦋p⦌ ⊗ Q_wt ⦋q⦌ ⟶ (x ⟶[SSet.{u}] y)) where
  toFun := mixedFunctorToMap
  invFun := mapToMixedFunctor
  left_inv G := by
    apply Subtype.ext
    refine EnrichedFunctor.ext _ (fun ⟨⟨k⟩⟩ ↦ ?_) (fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ↦ ?_)
    · have hk_lt : k.val < p + q + 2 := k.isLt
      by_cases hk : k.val ≤ p
      · change (if k.val ≤ p then x else y) = G.val.obj ⟨⟨k⟩⟩
        simp only [hk, ↓reduceIte]
        have : k = inlIdx p q ⟨k.val, by omega⟩ := rfl
        rw [this, G.obj_inl]
      · change (if k.val ≤ p then x else y) = G.val.obj ⟨⟨k⟩⟩
        simp only [hk, ↓reduceIte]
        have : k = inrIdx p q ⟨k.val - (p + 1), by omega⟩ := by apply Fin.ext; dsimp [inrIdx]; omega
        rw [this, G.obj_inr]
    · have ha_lt : a.val < p + q + 2 := a.isLt
      have hb_lt : b.val < p + q + 2 := b.isLt
      by_cases ha : a.val ≤ p
      · by_cases hb : b.val ≤ p
        · obtain ⟨i₁, rfl⟩ : ∃ i₁ : Fin (p + 1), a = inlIdx p q i₁ := ⟨⟨a.val, by omega⟩, rfl⟩
          obtain ⟨i₂, rfl⟩ : ∃ i₂ : Fin (p + 1), b = inlIdx p q i₂ := ⟨⟨b.val, by omega⟩, rfl⟩
          have h1 := (mapToMixedFunctor (mixedFunctorToMap G)).map_inl i₁ i₂
          have h2 := G.map_inl i₁ i₂
          unfold homMap at h1 h2
          exact eq_comp_eqToHom_of_eqToHom_eq _ _ _ (h1.trans h2.symm)
        · obtain ⟨i, rfl⟩ : ∃ i : Fin (p + 1), a = inlIdx p q i := ⟨⟨a.val, by omega⟩, rfl⟩
          obtain ⟨j, rfl⟩ : ∃ j : Fin (q + 1), b = inrIdx p q j :=
            ⟨⟨b.val - (p + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
          apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro P
          -- Show `crossPathChain (leftBlockChain P) (rightBlockChain P) = A_left ≫ P ≫ B_right`
          let Aleft : (SimplicialThickening.mk (ULift.up.{u} (inlIdx p q 0)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inlIdx p q i))) _⦋d⦌ :=
            SimplicialThickening.chainMk (fun _ ↦
              thickeningEndpointPath (ULift.up (inlIdx p q 0)) (ULift.up (inlIdx p q i)) (Fin.zero_le _))
              (fun _ _ _ ↦ le_rfl)
          let Bright : (SimplicialThickening.mk (ULift.up.{u} (inrIdx p q j)) ⟶[SSet.{u}]
              SimplicialThickening.mk (ULift.up.{u} (inrIdx p q (Fin.last q)))) _⦋d⦌ :=
            SimplicialThickening.chainMk (fun _ ↦
              thickeningEndpointPath (ULift.up (inrIdx p q j)) (ULift.up (inrIdx p q (Fin.last q)))
                (show p + 1 + j.val ≤ p + 1 + q by have := j.isLt; omega))
              (fun _ _ _ ↦ le_rfl)
          have hCross : crossPathChain p q d (leftBlockChain p q d i j P) (rightBlockChain p q d i j P) =
              (eComp SSet.{u} _ _ _).app (op ⦋d⦌)
                (Aleft, (eComp SSet.{u} _ _ _).app (op ⦋d⦌) (P, Bright)) := by
            refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
              (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun ⟨z⟩ ↦ ?_))
            classical
            have hz_lt : z.val < p + q + 2 := z.isLt
            rw [crossPathChain_obj_I]
            change ((∃ i' : Fin (p + 1), ULift.up z = ULift.up (inlIdx p q i') ∧
                (i' = 0 ∨ ULift.up i' ∈ ((leftBlockChain p q d i j P).obj t).finset)) ∨
              (∃ j' : Fin (q + 1), ULift.up z = ULift.up (inrIdx p q j') ∧
                (j' = Fin.last q ∨ ULift.up j'.rev ∈ ((rightBlockChain p q d i j P).obj t).finset))) ↔
              ULift.up z ∈ (Aleft.obj t).I ∨ (ULift.up z ∈ (P.obj t).I ∨ ULift.up z ∈ (Bright.obj t).I)
            simp only [Aleft, Bright, SimplicialThickening.chainMk_obj, thickeningEndpointPath,
              Set.mem_insert_iff, Set.mem_singleton_iff, mem_leftBlockChain_finset,
              mem_rightBlockChain_finset, Fin.rev_rev]
            constructor
            · rintro (⟨i', h1, rfl | h2⟩ | ⟨j', h1, rfl | h2⟩)
              · exact Or.inl (Or.inl h1)
              · rw [h1]; exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inr h1))
              · rw [h1]; exact Or.inr (Or.inl h2)
            · rintro ((h0 | hi) | (hP | (hj | hq)))
              · exact Or.inl ⟨0, h0, Or.inl rfl⟩
              · rw [hi]; exact Or.inl ⟨i, rfl, Or.inr (P.obj t).left⟩
              · by_cases hz : z.val ≤ p
                · have hze : z = inlIdx p q ⟨z.val, by omega⟩ := rfl
                  rw [hze] at hP ⊢
                  exact Or.inl ⟨⟨z.val, by omega⟩, rfl, Or.inr hP⟩
                · have hze : z = inrIdx p q ⟨z.val - (p + 1), by omega⟩ := by
                    apply Fin.ext; dsimp [inrIdx]; omega
                  rw [hze] at hP ⊢
                  exact Or.inr ⟨⟨z.val - (p + 1), by omega⟩, rfl, Or.inr hP⟩
              · rw [hj]; exact Or.inr ⟨j, rfl, Or.inr (P.obj t).right⟩
              · exact Or.inr ⟨Fin.last q, hq, Or.inl rfl⟩
          have hVal :=
            (congrArg ((homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q))).app (op ⦋d⦌)) hCross).trans
              ((G.comp_left_id Aleft _).trans (G.comp_right_id P Bright))
          have hLhs := mapToMixedFunctor_map_cross (mixedFunctorToMap G) i j P
          have hLhs' : (homMap (mapToMixedFunctor (mixedFunctorToMap G)).val
              ((mapToMixedFunctor (mixedFunctorToMap G)).obj_inl i)
              ((mapToMixedFunctor (mixedFunctorToMap G)).obj_inr j)).app (op ⦋d⦌) P =
            (homMap G.val (G.obj_inl i) (G.obj_inr j)).app (op ⦋d⦌) P :=
            hLhs.trans hVal
          have htrans : ∀ (s₁ t₁ s₂ t₂ : D) (hs₁ : s₁ = x) (ht₁ : t₁ = y)
              (hs₂ : s₂ = x) (ht₂ : t₂ = y)
              (w₁ : (s₁ ⟶[SSet.{u}] t₁) _⦋d⦌) (w₂ : (s₂ ⟶[SSet.{u}] t₂) _⦋d⦌),
              (eqToHom (by rw [hs₁, ht₁]) : (s₁ ⟶[SSet.{u}] t₁) ⟶ (x ⟶[SSet.{u}] y)).app (op ⦋d⦌) w₁ =
                (eqToHom (by rw [hs₂, ht₂]) : (s₂ ⟶[SSet.{u}] t₂) ⟶ (x ⟶[SSet.{u}] y)).app (op ⦋d⦌) w₂ →
              (eqToHom (by rw [hs₁, ht₁, hs₂, ht₂]) : (s₁ ⟶[SSet.{u}] t₁) ⟶ (s₂ ⟶[SSet.{u}] t₂)).app (op ⦋d⦌) w₁ =
                w₂ := by
            intro s₁ t₁ s₂ t₂ hs₁ ht₁ hs₂ ht₂ w₁ w₂ hw
            subst s₁ t₁ s₂ t₂; simpa using hw
          exact htrans _ _ _ _
            ((mapToMixedFunctor (mixedFunctorToMap G)).obj_inl i)
            ((mapToMixedFunctor (mixedFunctorToMap G)).obj_inr j)
            (G.obj_inl i) (G.obj_inr j) _ _ hLhs'
      · by_cases hb : b.val ≤ p
        · exact (simplicialThickening_isInitial_of_lt
            (⟨⟨a⟩⟩ : cosimplicialThickening.obj ⦋p + q + 1⦌) ⟨⟨b⟩⟩
            (show b.val < a.val by omega)).hom_ext _ _
        · obtain ⟨j₁, rfl⟩ : ∃ j₁ : Fin (q + 1), a = inrIdx p q j₁ :=
            ⟨⟨a.val - (p + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
          obtain ⟨j₂, rfl⟩ : ∃ j₂ : Fin (q + 1), b = inrIdx p q j₂ :=
            ⟨⟨b.val - (p + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
          have h1 := (mapToMixedFunctor (mixedFunctorToMap G)).map_inr j₁ j₂
          have h2 := G.map_inr j₁ j₂
          unfold homMap at h1 h2
          exact eq_comp_eqToHom_of_eqToHom_eq _ _ _ (h1.trans h2.symm)
  right_inv φ := by
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨q₁, q₂⟩
    refine Quotient.inductionOn₂ q₁ q₂ fun S₀ S₁ ↦ ?_
    refine (mapToMixedFunctor_map_cross φ 0 (Fin.last q) (crossPathChain p q d S₀ S₁)).trans ?_
    change φ.app (op ⦋d⦌)
      ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌)
        (leftBlockChain p q d 0 (Fin.last q) (crossPathChain p q d S₀ S₁)),
       (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌)
        (rightBlockChain p q d 0 (Fin.last q) (crossPathChain p q d S₀ S₁))) =
      φ.app (op ⦋d⦌)
        ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌) S₀,
         (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌) S₁)
    apply congrArg (φ.app (op ⦋d⦌))
    apply Prod.ext
    · rw [SubdivisionCollapseQuotient.mk_eq_iff]
      obtain ⟨⟨a⟩, ha⟩ := (S₀.obj 0).nonempty
      refine ⟨a, fun t ↦ ?_⟩
      classical
      have hat : ULift.up a ∈ (S₀.obj t).finset :=
        (PartialOrder.NonemptyFiniteChains.le_iff _ _).mp (S₀.map (homOfLE (Fin.zero_le t))).le ha
      have hmem : ∀ k : Fin (p + 1),
          ULift.up k ∈ ((leftBlockChain p q d 0 (Fin.last q) (crossPathChain p q d S₀ S₁)).obj t).finset ↔
          k = 0 ∨ ULift.up k ∈ (S₀.obj t).finset := by
        intro k
        rw [mem_leftBlockChain_finset, crossPathChain_obj_I]
        constructor
        · rintro (⟨i, hi, h⟩ | ⟨j, hj, _⟩)
          · have hval : (inlIdx p q k).val = (inlIdx p q i).val :=
              congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hi
            have hki : k = i := Fin.ext hval
            rwa [hki]
          · have : k.val = p + 1 + j.val := congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hj
            have := k.isLt; omega
        · intro h; exact Or.inl ⟨k, rfl, h⟩
      refine ⟨(hmem a).mpr (Or.inr hat), hat, fun k hk ↦ ?_⟩
      rw [hmem k]
      have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hk)
      simp [hk0]
    · rw [SubdivisionCollapseQuotient.mk_eq_iff]
      obtain ⟨⟨b⟩, hb⟩ := (S₁.obj 0).nonempty
      refine ⟨b, fun t ↦ ?_⟩
      classical
      have hbt : ULift.up b ∈ (S₁.obj t).finset :=
        (PartialOrder.NonemptyFiniteChains.le_iff _ _).mp (S₁.map (homOfLE (Fin.zero_le t))).le hb
      have hmem : ∀ k : Fin (q + 1),
          ULift.up k ∈ ((rightBlockChain p q d 0 (Fin.last q) (crossPathChain p q d S₀ S₁)).obj t).finset ↔
          k = 0 ∨ ULift.up k ∈ (S₁.obj t).finset := by
        intro k
        rw [mem_rightBlockChain_finset, crossPathChain_obj_I]
        constructor
        · rintro (⟨i, hi, _⟩ | ⟨j, hj, h⟩)
          · have : p + 1 + k.rev.val = i.val := congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hi
            have := i.isLt; omega
          · have hval : (inrIdx p q k.rev).val = (inrIdx p q j).val :=
              congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hj
            have hkj : k.rev = j := Fin.ext (Nat.add_left_cancel hval)
            rw [← hkj, Fin.rev_rev] at h
            rcases h with hlast | hmem'
            · left; rw [← Fin.rev_rev k, hlast]; exact Fin.rev_last q
            · exact Or.inr hmem'
        · intro h
          refine Or.inr ⟨k.rev, rfl, ?_⟩
          rcases h with rfl | hmem'
          · exact Or.inl (Fin.rev_zero q)
          · exact Or.inr (by simpa only [Fin.rev_rev] using hmem')
      refine ⟨(hmem b).mpr (Or.inr hbt), hbt, fun k hk ↦ ?_⟩
      rw [hmem k]
      have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le b) hk)
      simp [hk0]

/-- Naturality of `mixedFunctorEquiv` under postcomposition by any enriched functor `H : D ⟶ E`. -/
private theorem mixedFunctorEquiv_postcomp {p q : ℕ} {D E : SmallSimplicialCategory.{u}}
    {x y : D} (G : MixedFunctor p q x y) (H : D ⟶ E) :
    mixedFunctorEquiv p q (H.obj x) (H.obj y)
      ⟨G.val ≫ H,
        by rw [← Category.assoc, G.property.1, constThickening_postcomp],
        by rw [← Category.assoc, G.property.2, constThickening_postcomp]⟩ =
      mixedFunctorEquiv p q x y G ≫ H.map x y := by
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨q₁, q₂⟩
  refine Quotient.inductionOn₂ q₁ q₂ fun S₀ S₁ ↦ ?_
  change (homMap (G.val ≫ H) (congrArg H.obj (G.obj_inl 0))
        (congrArg H.obj (G.obj_inr (Fin.last q)))).app (op ⦋d⦌) (crossPathChain p q d S₀ S₁) =
    (homMap G.val (G.obj_inl 0) (G.obj_inr (Fin.last q)) ≫ H.map x y).app (op ⦋d⦌)
      (crossPathChain p q d S₀ S₁)
  have h := homMap_comp (F := G.val) (G := H) (H := G.val ≫ H) rfl
    (G.obj_inl 0) (G.obj_inr (Fin.last q)) rfl rfl
    (congrArg H.obj (G.obj_inl 0)) (congrArg H.obj (G.obj_inr (Fin.last q)))
  rw [← h]; simp [homMap]

/-- Combine `α : ⦋p'⦌ ⟶ ⦋p⦌` and `SimplexCategory.rev.map β : ⦋q'⦌ ⟶ ⦋q⦌` on the joined simplex. -/
private abbrev mixedOp {p' q' p q : ℕ} (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌) :
    ⦋p' + q' + 1⦌ ⟶ ⦋p + q + 1⦌ :=
  AugmentedSimplexCategory.tensorHomOf α (SimplexCategory.rev.map β)

private theorem mixedOp_inl {p' q' p q : ℕ} (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌) :
    AugmentedSimplexCategory.inl' ⦋p'⦌ ⦋q'⦌ ≫ mixedOp α β =
      α ≫ AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌ :=
  AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋p'⦌) (y₁ := .of ⦋p⦌)
    (x₂ := .of ⦋q'⦌) (y₂ := .of ⦋q⦌) α (SimplexCategory.rev.map β)

private theorem mixedOp_inr {p' q' p q : ℕ} (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌) :
    AugmentedSimplexCategory.inr' ⦋p'⦌ ⦋q'⦌ ≫ mixedOp α β =
      SimplexCategory.rev.map β ≫ AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌ :=
  AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋p'⦌) (y₁ := .of ⦋p⦌)
    (x₂ := .of ⦋q'⦌) (y₂ := .of ⦋q⦌) α (SimplexCategory.rev.map β)

/-- Precompose a `MixedFunctor` along `mixedOp α β`. -/
private def MixedFunctor.precomp {p' q' p q : ℕ} (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌)
    {D : SmallSimplicialCategory.{u}} {x y : D} (G : MixedFunctor p q x y) :
    MixedFunctor p' q' x y :=
  ⟨cosimplicialThickening.map (mixedOp α β) ≫ G.val,
    by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, mixedOp_inl,
        CategoryTheory.Functor.map_comp, Category.assoc, G.property.1, constThickening_precomp],
    by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, mixedOp_inr,
        CategoryTheory.Functor.map_comp, Category.assoc, G.property.2]
      exact constThickening_precomp (m₁ := ⦋q'⦌) (m₂ := ⦋q⦌) (SimplexCategory.rev.map β) y⟩

private theorem mem_cosimplicialThickening_homMap_I {m n d : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {a b : SimplicialThickening (ULift.{u} (Fin (m + 1)))}
    {c d' : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (ha : (cosimplicialThickening.{u}.map f).obj a = c)
    (hb : (cosimplicialThickening.{u}.map f).obj b = d')
    (P : (a ⟶[SSet.{u}] b) _⦋d⦌) (t : Fin (d + 1)) (z' : Fin (n + 1)) :
    ULift.up.{u} z' ∈ (((homMap (cosimplicialThickening.{u}.map f) ha hb).app (op ⦋d⦌) P).obj t).I ↔
      ∃ z : ULift.{u} (Fin (m + 1)), z ∈ (P.obj t).I ∧
        ULift.up.{u} (f.toOrderHom z.down) = ULift.up.{u} z' := by
  subst ha hb
  simp only [homMap, eqToHom_refl, Category.comp_id]
  change ULift.up.{u} z' ∈ f.toOrderHom.uliftMap '' (P.obj t).I ↔ _
  simp only [Set.mem_image]
  rfl

/-- Precomposition naturality of `mixedFunctorEquiv` along `(α, β)` (using `SimplexCategory.rev.map β`
on the second block). -/
private theorem mixedFunctorEquiv_precomp {p' q' p q : ℕ} (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌)
    {D : SmallSimplicialCategory.{u}} {x y : D} (G : MixedFunctor p q x y) :
    mixedFunctorEquiv p' q' x y (G.precomp α β) =
      (subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫
        mixedFunctorEquiv p q x y G := by
  have hlen_p' : ⦋p'⦌.len = p' := rfl
  have hlen_q' : ⦋q'⦌.len = q' := rfl
  have hlen_p : ⦋p⦌.len = p := rfl
  have hlen_q : ⦋q⦌.len = q := rfl
  have hlen_pq' : ⦋p' + q' + 1⦌.len = p' + q' + 1 := rfl
  have hlen_pq : ⦋p + q + 1⦌.len = p + q + 1 := rfl
  let φ := mixedFunctorEquiv p q x y G
  have hG : G = mapToMixedFunctor φ := ((mixedFunctorEquiv p q x y).left_inv G).symm
  suffices h : (mapToMixedFunctor φ).precomp α β =
      mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ) by
    have hEq : G.precomp α β = (mapToMixedFunctor φ).precomp α β :=
      congrArg (MixedFunctor.precomp α β) hG
    exact (congrArg (mixedFunctorEquiv p' q' x y) (hEq.trans h)).trans
      ((mixedFunctorEquiv p' q' x y).right_inv _)
  apply Subtype.ext
  refine EnrichedFunctor.ext _ (fun ⟨⟨k⟩⟩ ↦ ?_) (fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ↦ ?_)
  · have hk_lt : k.val < p' + q' + 2 := k.isLt
    by_cases hk : k.val ≤ p'
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (p' + 1), k = inlIdx p' q' i := ⟨⟨k.val, by omega⟩, rfl⟩
      exact (((mapToMixedFunctor φ).precomp α β).obj_inl i).trans
        ((mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ)).obj_inl i).symm
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (q' + 1), k = inrIdx p' q' j :=
        ⟨⟨k.val - (p' + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
      exact (((mapToMixedFunctor φ).precomp α β).obj_inr j).trans
        ((mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ)).obj_inr j).symm
  · have ha_lt : a.val < p' + q' + 2 := a.isLt
    have hb_lt : b.val < p' + q' + 2 := b.isLt
    by_cases ha : a.val ≤ p'
    · by_cases hb : b.val ≤ p'
      · obtain ⟨i₁, rfl⟩ : ∃ i₁ : Fin (p' + 1), a = inlIdx p' q' i₁ := ⟨⟨a.val, by omega⟩, rfl⟩
        obtain ⟨i₂, rfl⟩ : ∃ i₂ : Fin (p' + 1), b = inlIdx p' q' i₂ := ⟨⟨b.val, by omega⟩, rfl⟩
        have h1 := ((mapToMixedFunctor φ).precomp α β).map_inl i₁ i₂
        have h2 := (mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ)).map_inl i₁ i₂
        unfold homMap at h1 h2
        exact eq_comp_eqToHom_of_eqToHom_eq _ _ _ (h1.trans h2.symm)
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (p' + 1), a = inlIdx p' q' i := ⟨⟨a.val, by omega⟩, rfl⟩
        obtain ⟨j, rfl⟩ : ∃ j : Fin (q' + 1), b = inrIdx p' q' j :=
          ⟨⟨b.val - (p' + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
        have hm_a : (mixedOp α β).toOrderHom (inlIdx p' q' i) = inlIdx p q (α.toOrderHom i) := by
          rw [← inl'_apply]
          have := congrArg (fun f : ⦋p'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom i) (mixedOp_inl α β)
          exact this.trans (inl'_apply p q _)
        have hm_b : (mixedOp α β).toOrderHom (inrIdx p' q' j) =
            inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j) := by
          rw [← inr'_apply]
          have := congrArg (fun f : ⦋q'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom j) (mixedOp_inr α β)
          exact this.trans (inr'_apply p q _)
        have hm_a_th : (cosimplicialThickening.map (mixedOp α β)).obj ⟨⟨inlIdx p' q' i⟩⟩ =
            ⟨⟨inlIdx p q (α.toOrderHom i)⟩⟩ :=
          congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) hm_a
        have hm_b_th : (cosimplicialThickening.map (mixedOp α β)).obj ⟨⟨inrIdx p' q' j⟩⟩ =
            ⟨⟨inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j)⟩⟩ :=
          congrArg (fun k ↦ SimplicialThickening.mk (ULift.up k)) hm_b
        let G₁ := (mapToMixedFunctor φ).precomp α β
        let G₂ := mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ)
        suffices hCross : homMap G₁.val (G₁.obj_inl i) (G₁.obj_inr j) =
            homMap G₂.val (G₂.obj_inl i) (G₂.obj_inr j) by
          unfold homMap at hCross
          exact eq_comp_eqToHom_of_eqToHom_eq _ _ _ hCross
        have hcomp := homMap_comp (F := cosimplicialThickening.map (mixedOp α β))
          (G := (mapToMixedFunctor φ).val) (H := G₁.val) rfl
          hm_a_th hm_b_th
          ((mapToMixedFunctor φ).obj_inl (α.toOrderHom i))
          ((mapToMixedFunctor φ).obj_inr ((SimplexCategory.rev.map β).toOrderHom j))
          (G₁.obj_inl i) (G₁.obj_inr j)
        apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro P
        let Q := (homMap (cosimplicialThickening.map (mixedOp α β)) hm_a_th hm_b_th).app (op ⦋d⦌) P
        have hL := (congrArg (fun f : _ ⟶ (x ⟶[SSet.{u}] y) ↦ f.app (op ⦋d⦌) P) hcomp.symm).trans
          (mapToMixedFunctor_map_cross φ (α.toOrderHom i) ((SimplexCategory.rev.map β).toOrderHom j) Q)
        have hR := mapToMixedFunctor_map_cross
          ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ) i j P
        refine hL.trans (Eq.trans ?_ hR.symm)
        change φ.app (op ⦋d⦌)
            ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌)
              (leftBlockChain p q d (α.toOrderHom i) ((SimplexCategory.rev.map β).toOrderHom j) Q),
             (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌)
              (rightBlockChain p q d (α.toOrderHom i) ((SimplexCategory.rev.map β).toOrderHom j) Q)) =
          φ.app (op ⦋d⦌)
            ((subdivisionCollapseQuotient.map α).app (op ⦋d⦌)
              ((SubdivisionCollapseQuotient.mk p').app (op ⦋d⦌) (leftBlockChain p' q' d i j P)),
             (subdivisionCollapseQuotient.map β).app (op ⦋d⦌)
              ((SubdivisionCollapseQuotient.mk q').app (op ⦋d⦌) (rightBlockChain p' q' d i j P)))
        apply congrArg (φ.app (op ⦋d⦌))
        apply Prod.ext
        · change (SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌) _ =
            (SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌)
              ((SimplexCategory.sd.map α).app (op ⦋d⦌) (leftBlockChain p' q' d i j P))
          apply congrArg ((SubdivisionCollapseQuotient.mk p).app (op ⦋d⦌))
          refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          apply PartialOrder.NonemptyFiniteChains.ext
          classical
          ext ⟨k⟩
          rw [mem_leftBlockChain_finset, mem_cosimplicialThickening_homMap_I]
          change (∃ z : ULift.{u} (Fin (p' + q' + 2)), z ∈ (P.obj t).I ∧
              ULift.up ((mixedOp α β).toOrderHom z.down) = ULift.up (inlIdx p q k)) ↔
            ULift.up k ∈ (((leftBlockChain p' q' d i j P).obj t).map α.toOrderHom.uliftMap).finset
          rw [PartialOrder.NonemptyFiniteChains.mem_map_iff]
          constructor
          · rintro ⟨⟨z⟩, hzP, hzEq⟩
            have hz_lt : z.val < p' + q' + 2 := z.isLt
            by_cases hz : z.val ≤ p'
            · let i' : Fin (p' + 1) := ⟨z.val, by omega⟩
              have hze : z = inlIdx p' q' i' := rfl
              rw [hze] at hzP hzEq
              refine ⟨ULift.up i', (mem_leftBlockChain_finset p' q' d i j P t i').mpr hzP, ?_⟩
              have hm' : (mixedOp α β).toOrderHom (inlIdx p' q' i') = inlIdx p q (α.toOrderHom i') := by
                rw [← inl'_apply]
                exact (congrArg (fun f : ⦋p'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom i') (mixedOp_inl α β)).trans
                  (inl'_apply p q _)
              have hval : (inlIdx p q (α.toOrderHom i')).val = (inlIdx p q k).val := by
                rw [← hm']
                exact congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hzEq
              exact congrArg ULift.up (Fin.ext hval)
            · let j' : Fin (q' + 1) := ⟨z.val - (p' + 1), by omega⟩
              have hze : z = inrIdx p' q' j' := by apply Fin.ext; dsimp [inrIdx, j']; omega
              rw [hze] at hzEq
              have hm' : (mixedOp α β).toOrderHom (inrIdx p' q' j') =
                  inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j') := by
                rw [← inr'_apply]
                exact (congrArg (fun f : ⦋q'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom j') (mixedOp_inr α β)).trans
                  (inr'_apply p q _)
              have hval : (inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j')).val = (inlIdx p q k).val := by
                rw [← hm']
                exact congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hzEq
              dsimp [inrIdx, inlIdx] at hval
              have := k.isLt; omega
          · rintro ⟨⟨i'⟩, hi', hik⟩
            rw [mem_leftBlockChain_finset] at hi'
            have hki : α.toOrderHom i' = k := congrArg ULift.down hik
            have hm' : (mixedOp α β).toOrderHom (inlIdx p' q' i') = inlIdx p q k := by
              rw [← hki, ← inl'_apply]
              exact (congrArg (fun f : ⦋p'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom i') (mixedOp_inl α β)).trans
                (inl'_apply p q _)
            exact ⟨ULift.up (inlIdx p' q' i'), hi', congrArg ULift.up hm'⟩
        · change (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌) _ =
            (SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌)
              ((SimplexCategory.sd.map β).app (op ⦋d⦌) (rightBlockChain p' q' d i j P))
          apply congrArg ((SubdivisionCollapseQuotient.mk q).app (op ⦋d⦌))
          refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          apply PartialOrder.NonemptyFiniteChains.ext
          classical
          ext ⟨k⟩
          rw [mem_rightBlockChain_finset, mem_cosimplicialThickening_homMap_I]
          change (∃ z : ULift.{u} (Fin (p' + q' + 2)), z ∈ (P.obj t).I ∧
              ULift.up ((mixedOp α β).toOrderHom z.down) = ULift.up (inrIdx p q k.rev)) ↔
            ULift.up k ∈ (((rightBlockChain p' q' d i j P).obj t).map β.toOrderHom.uliftMap).finset
          rw [PartialOrder.NonemptyFiniteChains.mem_map_iff]
          constructor
          · rintro ⟨⟨z⟩, hzP, hzEq⟩
            have hz_lt : z.val < p' + q' + 2 := z.isLt
            by_cases hz : z.val ≤ p'
            · let i' : Fin (p' + 1) := ⟨z.val, by omega⟩
              have hze : z = inlIdx p' q' i' := rfl
              rw [hze] at hzEq
              have hm' : (mixedOp α β).toOrderHom (inlIdx p' q' i') = inlIdx p q (α.toOrderHom i') := by
                rw [← inl'_apply]
                exact (congrArg (fun f : ⦋p'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom i') (mixedOp_inl α β)).trans
                  (inl'_apply p q _)
              have hval : (inlIdx p q (α.toOrderHom i')).val = (inrIdx p q k.rev).val := by
                rw [← hm']
                exact congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hzEq
              dsimp [inrIdx, inlIdx] at hval
              have := (α.toOrderHom i').isLt; omega
            · let j' : Fin (q' + 1) := ⟨z.val - (p' + 1), by omega⟩
              have hze : z = inrIdx p' q' j' := by apply Fin.ext; dsimp [inrIdx, j']; omega
              rw [hze] at hzP hzEq
              refine ⟨ULift.up j'.rev, (mem_rightBlockChain_finset p' q' d i j P t j'.rev).mpr
                (by simpa only [Fin.rev_rev] using hzP), ?_⟩
              have hm' : (mixedOp α β).toOrderHom (inrIdx p' q' j') =
                  inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j') := by
                rw [← inr'_apply]
                exact (congrArg (fun f : ⦋q'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom j') (mixedOp_inr α β)).trans
                  (inr'_apply p q _)
              have hval : (inrIdx p q ((SimplexCategory.rev.map β).toOrderHom j')).val =
                  (inrIdx p q k.rev).val := by
                rw [← hm']
                exact congrArg (fun u : ULift.{u} (Fin (p + q + 2)) ↦ u.down.val) hzEq
              have hrev : (SimplexCategory.rev.map β).toOrderHom j' = k.rev :=
                Fin.ext (Nat.add_left_cancel hval)
              rw [SimplexCategory.rev_map_apply] at hrev
              exact congrArg ULift.up (Fin.rev_injective hrev)
          · rintro ⟨⟨j'⟩, hj', hjk⟩
            rw [mem_rightBlockChain_finset] at hj'
            have hkj : β.toOrderHom j' = k := congrArg ULift.down hjk
            have hrev_val : ((SimplexCategory.rev.map β).toOrderHom j'.rev).val =
                (β.toOrderHom j').rev.val := by
              rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
              rfl
            have hm' : (mixedOp α β).toOrderHom (inrIdx p' q' j'.rev) = inrIdx p q k.rev := by
              rw [← hkj, ← inr'_apply]
              have h1 := (congrArg (fun f : ⦋q'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom j'.rev) (mixedOp_inr α β)).trans
                (inr'_apply p q _)
              exact h1.trans (congrArg (inrIdx p q) (Fin.ext hrev_val))
            exact ⟨ULift.up (inrIdx p' q' j'.rev), hj', congrArg ULift.up hm'⟩
    · by_cases hb : b.val ≤ p'
      · exact (simplicialThickening_isInitial_of_lt
          (⟨⟨a⟩⟩ : cosimplicialThickening.obj ⦋p' + q' + 1⦌) ⟨⟨b⟩⟩
          (show b.val < a.val by omega)).hom_ext _ _
      · obtain ⟨j₁, rfl⟩ : ∃ j₁ : Fin (q' + 1), a = inrIdx p' q' j₁ :=
          ⟨⟨a.val - (p' + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
        obtain ⟨j₂, rfl⟩ : ∃ j₂ : Fin (q' + 1), b = inrIdx p' q' j₂ :=
          ⟨⟨b.val - (p' + 1), by omega⟩, Fin.ext (by dsimp [inrIdx]; omega)⟩
        have h1 := ((mapToMixedFunctor φ).precomp α β).map_inr j₁ j₂
        have h2 := (mapToMixedFunctor ((subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫ φ)).map_inr j₁ j₂
        unfold homMap at h1 h2
        exact eq_comp_eqToHom_of_eqToHom_eq _ _ _ (h1.trans h2.symm)

/-- Every `n`-simplex of `N(W(K))` has a monotone object assignment `.source ≤ .target`, hence is
either pure `.source`, pure `.target`, or uniquely a mixed `(p, q)`-simplex with `p + q + 1 = n`. -/
private theorem walkingNerve_obj_monotone {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) (hi : σ.obj ⟨⟨i⟩⟩ = .target) :
    σ.obj ⟨⟨j⟩⟩ = .target := by
  cases hj : σ.obj ⟨⟨j⟩⟩
  · exfalso
    let p : (SimplicialThickening.mk (ULift.up.{u} i) ⟶[SSet.{u}]
        SimplicialThickening.mk (ULift.up.{u} j)) _⦋0⦌ :=
      ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up i) (ULift.up j) hij)
    exact ((homMap σ hi hj).app (op ⦋0⦌) p).property
  · rfl

/-- Any simplex of `N(W(K))` whose vertices are all `.source` is the constant degenerate simplex. -/
private theorem walkingNerve_eq_const_source {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌)
    (h : ∀ i : Fin (n + 1), σ.obj ⟨⟨i⟩⟩ = .source) :
    σ = constThickening ⦋n⦌ (D := walkingSimplicialArrow.obj K) .source := by
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ ↦ h i) (fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ↦ ?_)
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro _
  exact Subsingleton.elim (α := PUnit) _ _

/-- Any simplex of `N(W(K))` whose vertices are all `.target` is the constant degenerate simplex. -/
private theorem walkingNerve_eq_const_target {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌)
    (h : ∀ i : Fin (n + 1), σ.obj ⟨⟨i⟩⟩ = .target) :
    σ = constThickening ⦋n⦌ (D := walkingSimplicialArrow.obj K) .target := by
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ ↦ h i) (fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ↦ ?_)
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro _
  exact Subsingleton.elim (α := PUnit) _ _

/-- Any mixed `(p, q)`-simplex of `N(W(K))` automatically lies in `MixedFunctor p q .source .target`. -/
private theorem walkingNerve_isMixed {K : SSet.{u}} {p q : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋p + q + 1⦌)
    (hL : ∀ i : Fin (p + 1), σ.obj ⟨⟨inlIdx p q i⟩⟩ = .source)
    (hR : ∀ j : Fin (q + 1), σ.obj ⟨⟨inrIdx p q j⟩⟩ = .target) :
    cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ σ =
      constThickening ⦋p⦌ (D := walkingSimplicialArrow.obj K) .source ∧
    cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ σ =
      constThickening ⦋q⦌ (D := walkingSimplicialArrow.obj K) .target :=
  ⟨walkingNerve_eq_const_source _ (fun i ↦ by
      change σ.obj ⟨⟨(AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i⟩⟩ = .source
      rw [inl'_apply]; exact hL i),
   walkingNerve_eq_const_target _ (fun j ↦ by
      change σ.obj ⟨⟨(AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j⟩⟩ = .target
      rw [inr'_apply]; exact hR j)⟩

/-- Count the number of `.source` vertices in an `n`-simplex of `N(W(K))`. -/
private def countSources {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun i ↦ σ.obj ⟨⟨i⟩⟩ = SimplicialWalkingArrow.source)).card

private theorem countSources_le {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌) :
    countSources σ ≤ n + 1 := by
  classical
  unfold countSources
  exact (Finset.card_le_univ _).trans (by simp)

private theorem card_fin_filter_lt (n k : ℕ) (hk : k ≤ n + 1) :
    (Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k)).card = k := by
  have hEq : (Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k)).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun (a₁ : Fin (n + 1)) _ (a₂ : Fin (n + 1)) _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  simpa using hEq

private theorem walkingNerve_obj_eq_source_iff {K : SSet.{u}} {n : ℕ}
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌) (i : Fin (n + 1)) :
    σ.obj ⟨⟨i⟩⟩ = SimplicialWalkingArrow.source ↔ i.val < countSources σ := by
  classical
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun j ↦ σ.obj ⟨⟨j⟩⟩ = SimplicialWalkingArrow.source)
  have hS_eq : S.card = countSources σ := by
    unfold countSources
    congr 1
  have hdown : ∀ a b : Fin (n + 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    cases ha : σ.obj ⟨⟨a⟩⟩
    · rfl
    · exfalso
      have := walkingNerve_obj_monotone σ hab ha
      rw [hb.2] at this; cases this
  have hS : S = Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < S.card) := by
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hm : S = Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < m.val + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hj ↦ Nat.lt_succ_of_le (S.le_max' j hj), fun hj ↦ ?_⟩
        exact hdown j m (Nat.le_of_lt_succ hj) (S.max'_mem hne)
      have hmc : S.card = m.val + 1 := by
        rw [hm, card_fin_filter_lt n (m.val + 1) m.isLt]
      rw [hmc]; exact hm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      ext j; simp
  have hi : i ∈ S ↔ i.val < S.card := by
    conv_lhs => rw [hS]
    simp
  rw [← hS_eq]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi

private theorem eqToHom_toOrderHom_val {m n : ℕ} (h : m = n) (k : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom k).val = k.val := by
  subst h; rfl

/-- Apply a marked simplicial map `N(W(K)) ⟶ N(D)` to a mixed `(p, q)`-simplex. -/
private def mapWalkingMixed {K : SSet.{u}} {D : SmallSimplicialCategory.{u}} {x y : D}
    (f : { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y })
    {p q : ℕ} (G : MixedFunctor p q (D := walkingSimplicialArrow.obj K)
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target) :
    MixedFunctor p q x y :=
  ⟨f.val.app (op ⦋p + q + 1⦌) G.val,
    by
      have hnat := ConcreteCategory.congr_hom
        (f.val.naturality (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).op) G.val
      change f.val.app (op ⦋p⦌) (cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ G.val) =
        cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ f.val.app _ G.val at hnat
      have hnat2 := ConcreteCategory.congr_hom
        (f.val.naturality (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0).op)
        (pointThickening (D := walkingSimplicialArrow.obj K) SimplicialWalkingArrow.source)
      change f.val.app (op ⦋p⦌) (constThickening ⦋p⦌ SimplicialWalkingArrow.source) =
        cosimplicialThickening.map (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0) ≫
          f.val.app (op ⦋0⦌) (pointThickening SimplicialWalkingArrow.source) at hnat2
      exact hnat.symm.trans ((congrArg (f.val.app (op ⦋p⦌)) G.property.1).trans
        (hnat2.trans (congrArg (cosimplicialThickening.map (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0) ≫ ·) f.property.1))),
    by
      have hnat := ConcreteCategory.congr_hom
        (f.val.naturality (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).op) G.val
      change f.val.app (op ⦋q⦌) (cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ G.val) =
        cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ f.val.app _ G.val at hnat
      have hnat2 := ConcreteCategory.congr_hom
        (f.val.naturality (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op)
        (pointThickening (D := walkingSimplicialArrow.obj K) SimplicialWalkingArrow.target)
      change f.val.app (op ⦋q⦌) (constThickening ⦋q⦌ SimplicialWalkingArrow.target) =
        cosimplicialThickening.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) ≫
          f.val.app (op ⦋0⦌) (pointThickening SimplicialWalkingArrow.target) at hnat2
      exact hnat.symm.trans ((congrArg (f.val.app (op ⦋q⦌)) G.property.2).trans
        (hnat2.trans (congrArg (cosimplicialThickening.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) ≫ ·) f.property.2)))⟩

/-- Forward direction of `nerveWalkingHomEquiv`. -/
private def nerveWalkingToFun (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D)
    (f : { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y }) :
    doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y) where
  app p :=
    { app q := ↾fun s ↦
        (doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q.unop).symm
          (mixedFunctorEquiv p.unop.len q.unop.len x y
            (mapWalkingMixed f
              ((mixedFunctorEquiv p.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
                (doubleQSingularEquiv K p.unop q.unop s))))
      naturality q₁ q₂ β := by
        apply ConcreteCategory.hom_ext; intro s
        apply (doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₂.unop).injective
        let G := (mixedFunctorEquiv p.unop.len q₁.unop.len (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
            (doubleQSingularEquiv K p.unop q₁.unop s)
        have hPre := mixedFunctorEquiv_precomp (𝟙 p.unop) β.unop G
        have hEqG : (mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
            SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
            (doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s)) =
            G.precomp (𝟙 p.unop) β.unop := by
          apply (mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
            SimplicialWalkingArrow.source SimplicialWalkingArrow.target).injective
          have h1 : (mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target)
              ((mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
                (doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s))) =
              doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s) :=
            Equiv.apply_symm_apply _ _
          have h2 : doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s) =
              (Q_wt p.unop ◁ subdivisionCollapseQuotient.map β.unop) ≫ doubleQSingularEquiv K p.unop q₁.unop s :=
            doubleQSingularEquiv_naturality_q K p.unop β.unop s
          have h3 : (Q_wt p.unop ◁ subdivisionCollapseQuotient.map β.unop) ≫
              doubleQSingularEquiv K p.unop q₁.unop s =
              (subdivisionCollapseQuotient.map (𝟙 p.unop) ⊗ₘ subdivisionCollapseQuotient.map β.unop) ≫
                mixedFunctorEquiv p.unop.len q₁.unop.len (D := walkingSimplicialArrow.obj K)
                  SimplicialWalkingArrow.source SimplicialWalkingArrow.target G := by
            rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom]
            exact congrArg (Q_wt p.unop ◁ subdivisionCollapseQuotient.map β.unop ≫ ·)
              (Equiv.apply_symm_apply _ _).symm
          exact h1.trans (h2.trans (h3.trans hPre.symm))
        have hnat := ConcreteCategory.congr_hom
          (f.val.naturality (mixedOp (𝟙 p.unop) β.unop).op) G.val
        have hPre2 := mixedFunctorEquiv_precomp (𝟙 p.unop) β.unop (mapWalkingMixed f G)
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at hPre2
        have hEqM : mapWalkingMixed f
            ((mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
              (doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s))) =
            (mapWalkingMixed f G).precomp (𝟙 p.unop) β.unop :=
          Subtype.ext ((congrArg (f.val.app _) (congrArg Subtype.val hEqG)).trans hnat)
        have hLhs : doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₂.unop
            ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₂.unop).symm
              (mixedFunctorEquiv p.unop.len q₂.unop.len x y
                (mapWalkingMixed f
                  ((mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
                    SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
                    (doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s)))))) =
            mixedFunctorEquiv p.unop.len q₂.unop.len x y
              (mapWalkingMixed f
                ((mixedFunctorEquiv p.unop.len q₂.unop.len (D := walkingSimplicialArrow.obj K)
                  SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
                  (doubleQSingularEquiv K p.unop q₂.unop (((doubleQSingular.obj K).obj p).map β s)))) :=
          (doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₂.unop).apply_symm_apply _
        have hRhs := (doubleQSingularEquiv_naturality_q (x ⟶[SSet.{u}] y) p.unop β.unop
            ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₁.unop).symm
              (mixedFunctorEquiv p.unop.len q₁.unop.len x y (mapWalkingMixed f G)))).trans
          (congrArg (Q_wt p.unop ◁ subdivisionCollapseQuotient.map β.unop ≫ ·)
            ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p.unop q₁.unop).apply_symm_apply _))
        exact hLhs.trans ((congrArg (mixedFunctorEquiv p.unop.len q₂.unop.len x y) hEqM).trans
          (hPre2.trans hRhs.symm)) }
  naturality p₁ p₂ α := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro s
    apply (doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₂.unop q.unop).injective
    let G := (mixedFunctorEquiv p₁.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
        (doubleQSingularEquiv K p₁.unop q.unop s)
    have hPre := mixedFunctorEquiv_precomp α.unop (𝟙 q.unop) G
    have hEqG : (mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
        (doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s)) =
        G.precomp α.unop (𝟙 q.unop) := by
      apply (mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target).injective
      have h1 : (mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source SimplicialWalkingArrow.target)
          ((mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
            SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
            (doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s))) =
          doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s) :=
        Equiv.apply_symm_apply _ _
      have h2 : doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s) =
          (subdivisionCollapseQuotient.map α.unop ▷ Q_wt q.unop) ≫ doubleQSingularEquiv K p₁.unop q.unop s :=
        doubleQSingularEquiv_naturality_p K α.unop q.unop s
      have h3 : (subdivisionCollapseQuotient.map α.unop ▷ Q_wt q.unop) ≫
          doubleQSingularEquiv K p₁.unop q.unop s =
          (subdivisionCollapseQuotient.map α.unop ⊗ₘ subdivisionCollapseQuotient.map (𝟙 q.unop)) ≫
            mixedFunctorEquiv p₁.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target G := by
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id]
        exact congrArg (subdivisionCollapseQuotient.map α.unop ▷ Q_wt q.unop ≫ ·)
          (Equiv.apply_symm_apply _ _).symm
      exact h1.trans (h2.trans (h3.trans hPre.symm))
    have hnat := ConcreteCategory.congr_hom
      (f.val.naturality (mixedOp α.unop (𝟙 q.unop)).op) G.val
    have hPre2 := mixedFunctorEquiv_precomp α.unop (𝟙 q.unop) (mapWalkingMixed f G)
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at hPre2
    have hEqM : mapWalkingMixed f
        ((mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
          (doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s))) =
        (mapWalkingMixed f G).precomp α.unop (𝟙 q.unop) :=
      Subtype.ext ((congrArg (f.val.app _) (congrArg Subtype.val hEqG)).trans hnat)
    have hLhs : doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₂.unop q.unop
        ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₂.unop q.unop).symm
          (mixedFunctorEquiv p₂.unop.len q.unop.len x y
            (mapWalkingMixed f
              ((mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
                (doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s)))))) =
        mixedFunctorEquiv p₂.unop.len q.unop.len x y
          (mapWalkingMixed f
            ((mixedFunctorEquiv p₂.unop.len q.unop.len (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
              (doubleQSingularEquiv K p₂.unop q.unop (((doubleQSingular.obj K).map α).app q s)))) :=
      (doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₂.unop q.unop).apply_symm_apply _
    have hRhs := (doubleQSingularEquiv_naturality_p (x ⟶[SSet.{u}] y) α.unop q.unop
        ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₁.unop q.unop).symm
          (mixedFunctorEquiv p₁.unop.len q.unop.len x y (mapWalkingMixed f G)))).trans
      (congrArg (subdivisionCollapseQuotient.map α.unop ▷ Q_wt q.unop ≫ ·)
        ((doubleQSingularEquiv (x ⟶[SSet.{u}] y) p₁.unop q.unop).apply_symm_apply _))
    exact hLhs.trans ((congrArg (mixedFunctorEquiv p₂.unop.len q.unop.len x y) hEqM).trans
      (hPre2.trans hRhs.symm))

private theorem doubleQSingularEquiv_nerveWalkingToFun (K : SSet.{u})
    {D : SmallSimplicialCategory.{u}} (x y : D)
    (f : { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y })
    (p q : ℕ) (s : ((doubleQSingular.obj K).obj (op ⦋p⦌)).obj (op ⦋q⦌)) :
    doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌
      (((nerveWalkingToFun K x y f).app (op ⦋p⦌)).app (op ⦋q⦌) s) =
    mixedFunctorEquiv p q x y (mapWalkingMixed f
      ((mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
        (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌ s))) :=
  (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌).apply_symm_apply _

/-- Simplex-level action of `nerveWalkingInvFun`. -/
private def evalWalkingSimplex (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D)
    (Φ : doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y)) (n : ℕ)
    (σ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n⦌) :
    (simplicialNerveFunctor.obj D) _⦋n⦌ :=
  if h0 : countSources σ = 0 then
    constThickening ⦋n⦌ y
  else if hn : countSources σ = n + 1 then
    constThickening ⦋n⦌ x
  else
    let p := countSources σ - 1
    let q := n - countSources σ
    have hlen : p + q + 1 = n := by
      have := countSources_le σ; omega
    let σ' : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋p + q + 1⦌ :=
      (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)).map
        (eqToHom (congrArg SimplexCategory.mk hlen)).op σ
    have hMixed : cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ σ' =
          constThickening ⦋p⦌ (D := walkingSimplicialArrow.obj K) .source ∧
        cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ σ' =
          constThickening ⦋q⦌ (D := walkingSimplicialArrow.obj K) .target :=
      walkingNerve_isMixed σ'
        (fun i ↦ by
          change σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inlIdx p q i)⟩⟩ =
            SimplicialWalkingArrow.source
          rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen]
          have := i.isLt; dsimp [inlIdx]; omega)
        (fun j ↦ by
          cases h : σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inrIdx p q j)⟩⟩
          · exfalso
            rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen] at h
            dsimp [inrIdx] at h; omega
          · exact h)
    let s : ((doubleQSingular.obj K).obj (op ⦋p⦌)).obj (op ⦋q⦌) :=
      (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
        (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source SimplicialWalkingArrow.target ⟨σ', hMixed⟩)
    let G : MixedFunctor p q x y :=
      (mixedFunctorEquiv p q x y).symm
        (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌ ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌) s))
    (simplicialNerveFunctor.obj D).map (eqToHom (congrArg SimplexCategory.mk hlen.symm)).op G.val

private theorem evalWalkingSimplex_mixed (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D)
    (Φ : doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y)) (p q : ℕ)
    (G : MixedFunctor p q (D := walkingSimplicialArrow.obj K)
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target) :
    evalWalkingSimplex K x y Φ (p + q + 1) G.val =
      ((mixedFunctorEquiv p q x y).symm
        (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌
          ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌)
            ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
              (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target G))))).val := by
  classical
  have hc : countSources G.val = p + 1 := by
    have hS : Finset.univ.filter (fun i : Fin (p + q + 2) ↦ G.val.obj ⟨⟨i⟩⟩ = SimplicialWalkingArrow.source) =
        Finset.univ.filter (fun i : Fin (p + q + 2) ↦ i.val < p + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi_lt : i.val < p + q + 2 := i.isLt
      by_cases hi : i.val ≤ p
      · have : i = inlIdx p q ⟨i.val, by omega⟩ := rfl
        rw [this, G.obj_inl]; simp [hi]
      · have : i = inrIdx p q ⟨i.val - (p + 1), by omega⟩ := by
          apply Fin.ext; dsimp [inrIdx]; omega
        rw [this, G.obj_inr]; simp [show ¬ (p + 1 + (i.val - (p + 1)) < p + 1) by omega]
    have hS_eq : (Finset.univ.filter (fun i : Fin (p + q + 2) ↦
        G.val.obj ⟨⟨i⟩⟩ = SimplicialWalkingArrow.source)).card = countSources G.val := by
      unfold countSources; congr 1
    rw [← hS_eq, hS]
    exact card_fin_filter_lt (p + q + 1) (p + 1) (by omega)
  have h0 : ¬ countSources G.val = 0 := by omega
  have hn : ¬ countSources G.val = p + q + 1 + 1 := by omega
  have hp : countSources G.val - 1 = p := by omega
  have hq : p + q + 1 - countSources G.val = q := by omega
  dsimp only [evalWalkingSimplex]
  simp only [h0, hn, ↓reduceDIte]
  have hGeq : ∀ (p₁ q₁ : ℕ) (hp' : p₁ = p) (hq' : q₁ = q)
      (hl : p₁ + q₁ + 1 = p + q + 1) (hm : _),
      (simplicialNerveFunctor.obj D).map (eqToHom (congrArg SimplexCategory.mk hl.symm)).op
        ((mixedFunctorEquiv p₁ q₁ x y).symm
          (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p₁⦌ ⦋q₁⦌
            ((Φ.app (op ⦋p₁⦌)).app (op ⦋q₁⦌)
              ((doubleQSingularEquiv K ⦋p₁⦌ ⦋q₁⦌).symm
                (mixedFunctorEquiv p₁ q₁ (D := walkingSimplicialArrow.obj K)
                  SimplicialWalkingArrow.source SimplicialWalkingArrow.target
                  ⟨(simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)).map
                    (eqToHom (congrArg SimplexCategory.mk hl)).op G.val, hm⟩))))).val =
      ((mixedFunctorEquiv p q x y).symm
        (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌
          ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌)
            ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
              (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target G))))).val := by
    rintro _ _ rfl rfl hl hm
    simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hGeq (countSources G.val - 1) (p + q + 1 - countSources G.val) hp hq (by omega) _

private theorem evalWalkingSimplex_naturality_mixed (K : SSet.{u}) {D : SmallSimplicialCategory.{u}}
    (x y : D) (Φ : doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y))
    {p q m : ℕ} (G : MixedFunctor p q (D := walkingSimplicialArrow.obj K)
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target)
    (θ' : ⦋m⦌ ⟶ ⦋p + q + 1⦌) :
    evalWalkingSimplex K x y Φ m (cosimplicialThickening.map θ' ≫ G.val) =
      cosimplicialThickening.map θ' ≫ evalWalkingSimplex K x y Φ (p + q + 1) G.val := by
  let H : MixedFunctor p q x y :=
    (mixedFunctorEquiv p q x y).symm
      (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌
        ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌)
          ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
            (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target G))))
  rw [evalWalkingSimplex_mixed K x y Φ p q G]
  have hlen_pq : ⦋p + q + 1⦌.len = p + q + 1 := rfl
  have hlen_m : ⦋m⦌.len = m := rfl
  by_cases hθ0 : countSources (cosimplicialThickening.map θ' ≫ G.val) = 0
  · let β : ⦋m⦌ ⟶ ⦋q⦌ := SimplexCategory.mkHom
      ⟨fun k ↦ ⟨(θ'.toOrderHom k).val - (p + 1), by
        have := (θ'.toOrderHom k).isLt; omega⟩, by
        intro a b hab
        exact Nat.sub_le_sub_right (θ'.toOrderHom.monotone hab) _⟩
    have hfac : θ' = β ≫ AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌ := by
      apply SimplexCategory.Hom.ext; ext k
      rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inr'_apply]
      have hk : ¬ (θ'.toOrderHom k).val ≤ p := by
        intro hle
        have hsrc : (cosimplicialThickening.map θ' ≫ G.val).obj ⟨⟨k⟩⟩ =
            SimplicialWalkingArrow.source := by
          have : θ'.toOrderHom k = inlIdx p q ⟨(θ'.toOrderHom k).val, by omega⟩ := rfl
          change G.val.obj ⟨⟨θ'.toOrderHom k⟩⟩ = SimplicialWalkingArrow.source
          rw [this]; exact G.obj_inl _
        rw [walkingNerve_obj_eq_source_iff, hθ0] at hsrc; omega
      dsimp [inrIdx, β]; omega
    dsimp only [evalWalkingSimplex]; simp only [hθ0, ↓reduceDIte]
    rw [hfac, CategoryTheory.Functor.map_comp, Category.assoc, H.property.2,
      constThickening_precomp]
  · by_cases hθm : countSources (cosimplicialThickening.map θ' ≫ G.val) = m + 1
    · let α : ⦋m⦌ ⟶ ⦋p⦌ := SimplexCategory.mkHom
        ⟨fun k ↦ ⟨(θ'.toOrderHom k).val, by
          have hsrc : (cosimplicialThickening.map θ' ≫ G.val).obj ⟨⟨k⟩⟩ =
              SimplicialWalkingArrow.source :=
            (walkingNerve_obj_eq_source_iff _ k).mpr (by have := k.isLt; omega)
          by_contra hgt
          have hlt : (θ'.toOrderHom k).val < p + q + 2 := (θ'.toOrderHom k).isLt
          have : θ'.toOrderHom k = inrIdx p q ⟨(θ'.toOrderHom k).val - (p + 1), by omega⟩ := by
            apply Fin.ext; dsimp [inrIdx]; omega
          change G.val.obj ⟨⟨θ'.toOrderHom k⟩⟩ = SimplicialWalkingArrow.source at hsrc
          rw [this, G.obj_inr] at hsrc; cases hsrc⟩,
         fun a b hab ↦ θ'.toOrderHom.monotone hab⟩
      have hfac : θ' = α ≫ AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌ := by
        apply SimplexCategory.Hom.ext; ext k
        rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_apply]
        rfl
      dsimp only [evalWalkingSimplex]; simp only [hθm, Nat.succ_ne_zero, ↓reduceDIte]
      rw [hfac, CategoryTheory.Functor.map_comp, Category.assoc, H.property.1,
        constThickening_precomp]
    · let p' := countSources (cosimplicialThickening.map θ' ≫ G.val) - 1
      let q' := m - countSources (cosimplicialThickening.map θ' ≫ G.val)
      have hm' : p' + q' + 1 = m := by
        have := countSources_le (cosimplicialThickening.map θ' ≫ G.val); omega
      have hlen_p' : ⦋p'⦌.len = p' := rfl
      have hlen_q' : ⦋q'⦌.len = q' := rfl
      have hlen_pq' : ⦋p' + q' + 1⦌.len = p' + q' + 1 := rfl
      let α : ⦋p'⦌ ⟶ ⦋p⦌ := SimplexCategory.mkHom
        ⟨fun i ↦ ⟨(θ'.toOrderHom ⟨i.val, by have := i.isLt; omega⟩).val, by
          have hsrc : (cosimplicialThickening.map θ' ≫ G.val).obj
              ⟨⟨⟨i.val, by have := i.isLt; omega⟩⟩⟩ = SimplicialWalkingArrow.source :=
            (walkingNerve_obj_eq_source_iff _ _).mpr (by have := i.isLt; dsimp only; omega)
          by_contra hgt
          have hlt : (θ'.toOrderHom ⟨i.val, by have := i.isLt; omega⟩).val < p + q + 2 :=
            (θ'.toOrderHom _).isLt
          have : θ'.toOrderHom ⟨i.val, by have := i.isLt; omega⟩ =
              inrIdx p q ⟨(θ'.toOrderHom ⟨i.val, by have := i.isLt; omega⟩).val - (p + 1), by omega⟩ := by
            apply Fin.ext; dsimp [inrIdx]; omega
          change G.val.obj ⟨⟨θ'.toOrderHom ⟨i.val, by have := i.isLt; omega⟩⟩⟩ =
            SimplicialWalkingArrow.source at hsrc
          rw [this, G.obj_inr] at hsrc; cases hsrc⟩,
         fun a b hab ↦ θ'.toOrderHom.monotone
           (show (⟨a.val, by have := a.isLt; omega⟩ : Fin (⦋m⦌.len + 1)) ≤
             ⟨b.val, by have := b.isLt; omega⟩ from hab)⟩
      let βrev : ⦋q'⦌ ⟶ ⦋q⦌ := SimplexCategory.mkHom
        ⟨fun j ↦ ⟨(θ'.toOrderHom ⟨p' + 1 + j.val, by have := j.isLt; omega⟩).val - (p + 1), by
          have := (θ'.toOrderHom ⟨p' + 1 + j.val, by have := j.isLt; omega⟩).isLt; omega⟩,
         fun a b hab ↦ Nat.sub_le_sub_right
           (θ'.toOrderHom.monotone (show (⟨p' + 1 + a.val, by have := a.isLt; omega⟩ : Fin (⦋m⦌.len + 1)) ≤
             ⟨p' + 1 + b.val, by have := b.isLt; omega⟩ by
               change p' + 1 + a.val ≤ p' + 1 + b.val; omega)) _⟩
      let β : ⦋q'⦌ ⟶ ⦋q⦌ := SimplexCategory.rev.map βrev
      have hfac : eqToHom (congrArg SimplexCategory.mk hm') ≫ θ' = mixedOp α β := by
        apply SimplexCategory.Hom.ext; ext k
        have hk_lt : k.val < p' + q' + 2 := k.isLt
        have hβ : SimplexCategory.rev.map β = βrev := SimplexCategory.rev_map_rev_map βrev
        rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
        by_cases hk : k.val ≤ p'
        · have hke : k = inlIdx p' q' ⟨k.val, by omega⟩ := rfl
          have hR := congrArg (fun f : ⦋p'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom ⟨k.val, by omega⟩)
            (mixedOp_inl α β)
          have heqk : (eqToHom (congrArg SimplexCategory.mk hm')).toOrderHom k =
              ⟨k.val, by omega⟩ := Fin.ext (eqToHom_toOrderHom_val hm' k)
          conv_lhs => rw [heqk]
          conv_rhs => rw [hke, ← inl'_apply]
          change (θ'.toOrderHom ⟨k.val, by omega⟩).val =
            ((AugmentedSimplexCategory.inl' ⦋p'⦌ ⦋q'⦌ ≫ mixedOp α β).toOrderHom ⟨k.val, by omega⟩).val
          rw [hR, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, inl'_apply]
          rfl
        · let jk : Fin (q' + 1) := ⟨k.val - (p' + 1), by omega⟩
          have hke : k = inrIdx p' q' jk := by
            apply Fin.ext; dsimp [inrIdx, jk]; omega
          have hR := congrArg (fun f : ⦋q'⦌ ⟶ ⦋p + q + 1⦌ ↦ f.toOrderHom jk) (mixedOp_inr α β)
          have heqk : (eqToHom (congrArg SimplexCategory.mk hm')).toOrderHom k =
              ⟨p' + 1 + jk.val, by dsimp [jk]; omega⟩ :=
            Fin.ext ((eqToHom_toOrderHom_val hm' k).trans (by dsimp [jk]; omega))
          conv_lhs => rw [heqk]
          conv_rhs => rw [hke, ← inr'_apply]
          change (θ'.toOrderHom ⟨p' + 1 + jk.val, by dsimp [jk]; omega⟩).val =
            ((AugmentedSimplexCategory.inr' ⦋p'⦌ ⦋q'⦌ ≫ mixedOp α β).toOrderHom jk).val
          rw [hR, hβ, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
          have hinr : ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom (βrev.toOrderHom jk)).val =
              (inrIdx p q (βrev.toOrderHom jk)).val :=
            congrArg Fin.val (inr'_apply p q (βrev.toOrderHom jk))
          refine Eq.trans ?_ hinr.symm
          let idx : Fin (⦋m⦌.len + 1) := ⟨p' + 1 + jk.val, by dsimp [jk]; omega⟩
          have hge : ¬ (θ'.toOrderHom idx).val ≤ p := by
            intro hle
            have hsrc : (cosimplicialThickening.map θ' ≫ G.val).obj ⟨⟨idx⟩⟩ =
                SimplicialWalkingArrow.source := by
              have : θ'.toOrderHom idx = inlIdx p q ⟨(θ'.toOrderHom idx).val, by omega⟩ := rfl
              change G.val.obj ⟨⟨θ'.toOrderHom idx⟩⟩ = SimplicialWalkingArrow.source
              rw [this]; exact G.obj_inl _
            rw [walkingNerve_obj_eq_source_iff] at hsrc
            change p' + 1 + jk.val < countSources (cosimplicialThickening.map θ' ≫ G.val) at hsrc
            dsimp only [p'] at hsrc; omega
          change (θ'.toOrderHom idx).val = p + 1 + ((θ'.toOrderHom idx).val - (p + 1))
          omega
      let G' : MixedFunctor p' q' (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source SimplicialWalkingArrow.target := G.precomp α β
      have hNatΦ :
          doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p'⦌ ⦋q'⦌
            ((Φ.app (op ⦋p'⦌)).app (op ⦋q'⦌)
              ((doubleQSingularEquiv K ⦋p'⦌ ⦋q'⦌).symm
                (mixedFunctorEquiv p' q' (D := walkingSimplicialArrow.obj K)
                  SimplicialWalkingArrow.source SimplicialWalkingArrow.target G'))) =
          (subdivisionCollapseQuotient.map α ⊗ₘ subdivisionCollapseQuotient.map β) ≫
            doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌
              ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌)
                ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
                  (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
                    SimplicialWalkingArrow.source SimplicialWalkingArrow.target G))) := by
        let s := (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
          (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
            SimplicialWalkingArrow.source SimplicialWalkingArrow.target G)
        have hs' : (doubleQSingularEquiv K ⦋p'⦌ ⦋q'⦌).symm
              (mixedFunctorEquiv p' q' (D := walkingSimplicialArrow.obj K)
                SimplicialWalkingArrow.source SimplicialWalkingArrow.target G') =
            ((doubleQSingular.obj K).obj (op ⦋p'⦌)).map β.op (((doubleQSingular.obj K).map α.op).app (op ⦋q⦌) s) := by
          apply (doubleQSingularEquiv K ⦋p'⦌ ⦋q'⦌).injective
          rw [Equiv.apply_symm_apply, doubleQSingularEquiv_naturality_q,
            doubleQSingularEquiv_naturality_p, Equiv.apply_symm_apply,
            ← Category.assoc, ← MonoidalCategory.tensorHom_def',
            mixedFunctorEquiv_precomp α β G]
        rw [hs']
        have hqnat := ConcreteCategory.congr_hom ((Φ.app (op ⦋p'⦌)).naturality β.op)
          (((doubleQSingular.obj K).map α.op).app (op ⦋q⦌) s)
        have hpnat := ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality α.op) (op ⦋q⦌)) s
        have hstep1 : (((Φ.app (op ⦋p'⦌)).app (op ⦋q'⦌))
              (((doubleQSingular.obj K).obj (op ⦋p'⦌)).map β.op
                (((doubleQSingular.obj K).map α.op).app (op ⦋q⦌) s))) =
            ((doubleQSingular.obj (x ⟶[SSet.{u}] y)).obj (op ⦋p'⦌)).map β.op
              (((doubleQSingular.obj (x ⟶[SSet.{u}] y)).map α.op).app (op ⦋q⦌)
                ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌) s)) :=
          hqnat.trans
            (congrArg (((doubleQSingular.obj (x ⟶[SSet.{u}] y)).obj (op ⦋p'⦌)).map β.op) hpnat)
        refine (congrArg (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p'⦌ ⦋q'⦌) hstep1).trans ?_
        rw [doubleQSingularEquiv_naturality_q, doubleQSingularEquiv_naturality_p,
          ← Category.assoc, ← MonoidalCategory.tensorHom_def']
      have hPreH : (mixedFunctorEquiv p' q' x y).symm
            (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p'⦌ ⦋q'⦌
              ((Φ.app (op ⦋p'⦌)).app (op ⦋q'⦌)
                ((doubleQSingularEquiv K ⦋p'⦌ ⦋q'⦌).symm
                  (mixedFunctorEquiv p' q' (D := walkingSimplicialArrow.obj K)
                    SimplicialWalkingArrow.source SimplicialWalkingArrow.target G')))) =
          H.precomp α β := by
        apply (mixedFunctorEquiv p' q' x y).injective
        rw [Equiv.apply_symm_apply, mixedFunctorEquiv_precomp α β H, hNatΦ]
        simp only [H, Equiv.apply_symm_apply]
      have hEvalG' : evalWalkingSimplex K x y Φ m (cosimplicialThickening.map θ' ≫ G.val) =
          cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hm'.symm)) ≫
            evalWalkingSimplex K x y Φ (p' + q' + 1) G'.val := by
        have hθ'eq : cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hm')) ≫
            (cosimplicialThickening.map θ' ≫ G.val) = G'.val := by
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hfac]
          rfl
        have h1 : ∀ (m₁ : ℕ) (hm₁ : p' + q' + 1 = m₁)
            (ρ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋m₁⦌)
            (hρ : cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hm₁)) ≫ ρ = G'.val),
            evalWalkingSimplex K x y Φ m₁ ρ =
              cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hm₁.symm)) ≫
                evalWalkingSimplex K x y Φ (p' + q' + 1) G'.val := by
          rintro _ rfl ρ hρ
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hρ ⊢
          rw [hρ]
        exact h1 m hm' _ hθ'eq
      rw [hEvalG', evalWalkingSimplex_mixed K x y Φ p' q' G', congrArg Subtype.val hPreH]
      change cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hm'.symm)) ≫
          (cosimplicialThickening.map (mixedOp α β) ≫ H.val) =
        cosimplicialThickening.map θ' ≫ H.val
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← hfac,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Inverse direction of `nerveWalkingHomEquiv`. -/
private def nerveWalkingInvFun (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D)
    (Φ : doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y)) :
    { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y } :=
  ⟨{ app n := ↾evalWalkingSimplex K x y Φ n.unop.len
     naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ θ ↦ by
      classical
      apply ConcreteCategory.hom_ext; intro σ
      change evalWalkingSimplex K x y Φ m (cosimplicialThickening.map θ.unop ≫ σ) =
        cosimplicialThickening.map θ.unop ≫ evalWalkingSimplex K x y Φ n σ
      by_cases h0 : countSources σ = 0
      · have hσ : ∀ i : Fin (n + 1), σ.obj ⟨⟨i⟩⟩ = .target := fun i ↦ by
          cases h : σ.obj ⟨⟨i⟩⟩
          · exfalso; rw [walkingNerve_obj_eq_source_iff, h0] at h; omega
          · rfl
        have hθ0 : countSources (cosimplicialThickening.map θ.unop ≫ σ) = 0 := by
          unfold countSources
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; change σ.obj ⟨⟨θ.unop.toOrderHom i⟩⟩ ≠ SimplicialWalkingArrow.source
          rw [hσ]; intro h; cases h
        dsimp only [evalWalkingSimplex]; simp only [h0, hθ0, ↓reduceDIte]
        exact (constThickening_precomp θ.unop y).symm
      · by_cases hn : countSources σ = n + 1
        · have hσ : ∀ i : Fin (n + 1), σ.obj ⟨⟨i⟩⟩ = SimplicialWalkingArrow.source := fun i ↦
            (walkingNerve_obj_eq_source_iff σ i).mpr (by have := i.isLt; omega)
          have hθn : countSources (cosimplicialThickening.map θ.unop ≫ σ) = m + 1 := by
            unfold countSources
            exact (congrArg Finset.card (Finset.filter_true_of_mem
              (fun i _ ↦ hσ (θ.unop.toOrderHom i)))).trans (by simp)
          dsimp only [evalWalkingSimplex]; simp only [hn, hθn, Nat.succ_ne_zero, ↓reduceDIte]
          exact (constThickening_precomp θ.unop x).symm
        · let p := countSources σ - 1
          let q := n - countSources σ
          have hlen : p + q + 1 = n := by have := countSources_le σ; omega
          let τ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋p + q + 1⦌ :=
            (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)).map
              (eqToHom (congrArg SimplexCategory.mk hlen)).op σ
          have hτMixed : cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ τ =
                constThickening ⦋p⦌ (D := walkingSimplicialArrow.obj K) .source ∧
              cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ τ =
                constThickening ⦋q⦌ (D := walkingSimplicialArrow.obj K) .target :=
            walkingNerve_isMixed τ
              (fun i ↦ by
                change σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inlIdx p q i)⟩⟩ =
                  SimplicialWalkingArrow.source
                rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen]
                have := i.isLt; dsimp [inlIdx]; omega)
              (fun j ↦ by
                cases h : σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inrIdx p q j)⟩⟩
                · exfalso
                  rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen] at h
                  dsimp [inrIdx] at h; omega
                · exact h)
          have hθ := evalWalkingSimplex_naturality_mixed K x y Φ ⟨τ, hτMixed⟩
            (θ.unop ≫ eqToHom (congrArg SimplexCategory.mk hlen.symm))
          have hTrans : ∀ (n' : ℕ) (hn' : p + q + 1 = n')
              (σ' : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n'⦌)
              (θ' : ⦋m⦌ ⟶ ⦋n'⦌),
              evalWalkingSimplex K x y Φ m
                (cosimplicialThickening.map (θ' ≫ eqToHom (congrArg SimplexCategory.mk hn'.symm)) ≫
                  cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hn')) ≫ σ') =
              cosimplicialThickening.map (θ' ≫ eqToHom (congrArg SimplexCategory.mk hn'.symm)) ≫
                evalWalkingSimplex K x y Φ (p + q + 1)
                  (cosimplicialThickening.map (eqToHom (congrArg SimplexCategory.mk hn')) ≫ σ') →
              evalWalkingSimplex K x y Φ m (cosimplicialThickening.map θ' ≫ σ') =
                cosimplicialThickening.map θ' ≫ evalWalkingSimplex K x y Φ n' σ' := by
            rintro _ rfl σ' θ' h
            simp only [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_id,
              Category.id_comp] at h
            exact h
          exact hTrans n hlen σ θ.unop hθ },
    by
      classical
      have h1 : countSources (pointThickening (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.source) = 1 := by
        unfold countSources
        exact (congrArg Finset.card (Finset.filter_true_of_mem (fun _ _ ↦ rfl))).trans (by simp)
      change evalWalkingSimplex K x y Φ 0 (pointThickening SimplicialWalkingArrow.source) =
        pointThickening x
      dsimp only [evalWalkingSimplex]; simp only [h1, Nat.succ_ne_zero, ↓reduceDIte]
      rw [constThickening, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.id_comp],
    by
      classical
      have h0 : countSources (pointThickening (D := walkingSimplicialArrow.obj K)
          SimplicialWalkingArrow.target) = 0 := by
        unfold countSources
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _ h; cases h
      change evalWalkingSimplex K x y Φ 0 (pointThickening SimplicialWalkingArrow.target) =
        pointThickening y
      dsimp only [evalWalkingSimplex]; simp only [h0, ↓reduceDIte]
      rw [constThickening, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.id_comp]⟩

/-- Marked simplicial maps `N(W(K)) ⟶ N(D)` sending the `.source`/`.target` vertices to `x, y`
are naturally classified by bisimplicial maps `doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet] y)`. -/
private def nerveWalkingHomEquiv (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D) :
    { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y } ≃
    (doubleQSingular.obj K ⟶ doubleQSingular.obj (x ⟶[SSet.{u}] y)) where
  toFun := nerveWalkingToFun K x y
  invFun := nerveWalkingInvFun K x y
  left_inv f := by
    apply Subtype.ext
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro σ
    change evalWalkingSimplex K x y (nerveWalkingToFun K x y f) n σ = f.val.app (op ⦋n⦌) σ
    by_cases h0 : countSources σ = 0
    · have hσ : σ = constThickening ⦋n⦌ (D := walkingSimplicialArrow.obj K) .target :=
        walkingNerve_eq_const_target σ (fun i ↦ by
          cases h : σ.obj ⟨⟨i⟩⟩
          · exfalso; rw [walkingNerve_obj_eq_source_iff, h0] at h; omega
          · rfl)
      have hnat := ConcreteCategory.congr_hom
        (f.val.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
        (pointThickening (D := walkingSimplicialArrow.obj K) .target)
      change f.val.app (op ⦋n⦌) (constThickening ⦋n⦌ .target) =
        cosimplicialThickening.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
          f.val.app (op ⦋0⦌) (pointThickening .target) at hnat
      dsimp only [evalWalkingSimplex]; simp only [h0, ↓reduceDIte]
      rw [hσ, hnat, f.property.2]; rfl
    · by_cases hn : countSources σ = n + 1
      · have hσ : σ = constThickening ⦋n⦌ (D := walkingSimplicialArrow.obj K) .source :=
          walkingNerve_eq_const_source σ (fun i ↦
            (walkingNerve_obj_eq_source_iff σ i).mpr (by have := i.isLt; omega))
        have hnat := ConcreteCategory.congr_hom
          (f.val.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
          (pointThickening (D := walkingSimplicialArrow.obj K) .source)
        change f.val.app (op ⦋n⦌) (constThickening ⦋n⦌ .source) =
          cosimplicialThickening.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
            f.val.app (op ⦋0⦌) (pointThickening .source) at hnat
        dsimp only [evalWalkingSimplex]; simp only [hn, Nat.succ_ne_zero, ↓reduceDIte]
        rw [hσ, hnat, f.property.1]; rfl
      · let p := countSources σ - 1
        let q := n - countSources σ
        have hlen : p + q + 1 = n := by have := countSources_le σ; omega
        let τ : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋p + q + 1⦌ :=
          (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)).map
            (eqToHom (congrArg SimplexCategory.mk hlen)).op σ
        have hτMixed : cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ τ =
              constThickening ⦋p⦌ (D := walkingSimplicialArrow.obj K) SimplicialWalkingArrow.source ∧
            cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ τ =
              constThickening ⦋q⦌ (D := walkingSimplicialArrow.obj K) SimplicialWalkingArrow.target :=
          walkingNerve_isMixed τ
            (fun i ↦ by
              change σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inlIdx p q i)⟩⟩ =
                SimplicialWalkingArrow.source
              rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen]
              have := i.isLt; dsimp [inlIdx]; omega)
            (fun j ↦ by
              cases h : σ.obj ⟨⟨(eqToHom (congrArg SimplexCategory.mk hlen)).toOrderHom (inrIdx p q j)⟩⟩
              · exfalso
                rw [walkingNerve_obj_eq_source_iff, eqToHom_toOrderHom_val hlen] at h
                dsimp [inrIdx] at h; omega
              · exact h)
        have hMix : evalWalkingSimplex K x y (nerveWalkingToFun K x y f) (p + q + 1) τ =
            f.val.app (op ⦋p + q + 1⦌) τ := by
          have h1 := evalWalkingSimplex_mixed K x y (nerveWalkingToFun K x y f) p q ⟨τ, hτMixed⟩
          refine h1.trans ?_
          rw [doubleQSingularEquiv_nerveWalkingToFun]
          have h3 : (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
              SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
              ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌) ((doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
                (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
                  SimplicialWalkingArrow.source SimplicialWalkingArrow.target ⟨τ, hτMixed⟩))) =
              ⟨τ, hτMixed⟩ := by
            rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [Equiv.symm_apply_apply]
          exact congrArg (f.val.app (op ⦋p + q + 1⦌)) (congrArg Subtype.val h3)
        have hStep : evalWalkingSimplex K x y (nerveWalkingToFun K x y f) n σ =
            (simplicialNerveFunctor.obj D).map (eqToHom (congrArg SimplexCategory.mk hlen.symm)).op
              (evalWalkingSimplex K x y (nerveWalkingToFun K x y f) (p + q + 1) τ) := by
          have hTrans : ∀ (g : ∀ k, (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋k⦌ →
                (simplicialNerveFunctor.obj D) _⦋k⦌)
              (n' : ℕ) (hn' : p + q + 1 = n')
              (σ' : (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) _⦋n'⦌),
              g n' σ' =
                (simplicialNerveFunctor.obj D).map (eqToHom (congrArg SimplexCategory.mk hn'.symm)).op
                  (g (p + q + 1)
                    ((simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)).map
                      (eqToHom (congrArg SimplexCategory.mk hn')).op σ')) := by
            rintro g _ rfl σ'
            simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
          exact hTrans (evalWalkingSimplex K x y (nerveWalkingToFun K x y f)) n hlen σ
        rw [hStep, hMix]
        have hnat : f.val.app (op ⦋p + q + 1⦌) τ =
            (simplicialNerveFunctor.obj D).map (eqToHom (congrArg SimplexCategory.mk hlen)).op
              (f.val.app (op ⦋n⦌) σ) :=
          ConcreteCategory.congr_hom
            (f.val.naturality (eqToHom (congrArg SimplexCategory.mk hlen)).op) σ
        refine (congrArg ((simplicialNerveFunctor.obj D).map
          (eqToHom (congrArg SimplexCategory.mk hlen.symm)).op) hnat).trans ?_
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
  right_inv Φ := by
    apply NatTrans.ext; funext p; obtain ⟨⟨p⟩⟩ := p
    apply NatTrans.ext; funext q; obtain ⟨⟨q⟩⟩ := q
    apply ConcreteCategory.hom_ext; intro s
    let G : MixedFunctor p q (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target :=
      (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
        (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌ s)
    apply (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌).injective
    rw [doubleQSingularEquiv_nerveWalkingToFun]
    have hVal : (mapWalkingMixed (nerveWalkingInvFun K x y Φ) G).val =
        ((mixedFunctorEquiv p q x y).symm
          (doubleQSingularEquiv (x ⟶[SSet.{u}] y) ⦋p⦌ ⦋q⦌ ((Φ.app (op ⦋p⦌)).app (op ⦋q⦌) s))).val := by
      change evalWalkingSimplex K x y Φ (p + q + 1) G.val = _
      rw [evalWalkingSimplex_mixed K x y Φ p q G]
      simp only [G, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact (congrArg (mixedFunctorEquiv p q x y) (Subtype.ext hVal)).trans
      ((mixedFunctorEquiv p q x y).apply_symm_apply _)

/-- Naturality of `nerveWalkingHomEquiv` under postcomposition by `H : D ⟶ E`. -/
private theorem nerveWalkingHomEquiv_postcomp (K : SSet.{u}) {D E : SmallSimplicialCategory.{u}}
    {x y : D} (H : D ⟶ E)
    (f : { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶ simplicialNerveFunctor.obj D //
      f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
      f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y }) :
    nerveWalkingHomEquiv K (H.obj x) (H.obj y)
      ⟨f.val ≫ simplicialNerveFunctor.map H,
        by
          change f.val.app (op ⦋0⦌) (pointThickening .source) ≫ H = pointThickening (H.obj x)
          rw [f.property.1, pointThickening_comp],
        by
          change f.val.app (op ⦋0⦌) (pointThickening .target) ≫ H = pointThickening (H.obj y)
          rw [f.property.2, pointThickening_comp]⟩ =
      nerveWalkingHomEquiv K x y f ≫ doubleQSingular.map (H.map x y) := by
  apply NatTrans.ext; funext p; obtain ⟨⟨p⟩⟩ := p
  apply NatTrans.ext; funext q; obtain ⟨⟨q⟩⟩ := q
  apply ConcreteCategory.hom_ext; intro s
  apply (doubleQSingularEquiv (H.obj x ⟶[SSet.{u}] H.obj y) ⦋p⦌ ⦋q⦌).injective
  let G := (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
    SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
      (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌ s)
  have hL := doubleQSingularEquiv_nerveWalkingToFun K (H.obj x) (H.obj y)
    ⟨f.val ≫ simplicialNerveFunctor.map H,
      by
        change f.val.app (op ⦋0⦌) (pointThickening .source) ≫ H = pointThickening (H.obj x)
        rw [f.property.1, pointThickening_comp],
      by
        change f.val.app (op ⦋0⦌) (pointThickening .target) ≫ H = pointThickening (H.obj y)
        rw [f.property.2, pointThickening_comp]⟩ p q s
  have hR := (doubleQSingularEquiv_naturality_Z (H.map x y) ⦋p⦌ ⦋q⦌
      (((nerveWalkingToFun K x y f).app (op ⦋p⦌)).app (op ⦋q⦌) s)).trans
    (congrArg (· ≫ H.map x y) (doubleQSingularEquiv_nerveWalkingToFun K x y f p q s))
  exact hL.trans ((mixedFunctorEquiv_postcomp (mapWalkingMixed f G) H).trans hR.symm)

/-- On the identity map `𝟙 (N(W(K)))`, `nerveWalkingHomEquiv` produces `𝟙 (doubleQSingular.obj K)`. -/
private theorem nerveWalkingHomEquiv_id (K : SSet.{u}) :
    nerveWalkingHomEquiv K (D := walkingSimplicialArrow.obj K) .source .target
      ⟨𝟙 _, rfl, rfl⟩ = 𝟙 (doubleQSingular.obj K) := by
  apply NatTrans.ext; funext p; obtain ⟨⟨p⟩⟩ := p
  apply NatTrans.ext; funext q; obtain ⟨⟨q⟩⟩ := q
  apply ConcreteCategory.hom_ext; intro s
  change (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌).symm
    (mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target
      ((mixedFunctorEquiv p q (D := walkingSimplicialArrow.obj K)
        SimplicialWalkingArrow.source SimplicialWalkingArrow.target).symm
          (doubleQSingularEquiv K ⦋p⦌ ⦋q⦌ s))) = s
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Combined Yoneda classification of marked enriched functors out of `C[N(W(K))]`:
they are naturally in bijection with marked enriched functors out of
`W(doubleQRealization.obj (doubleQSingular.obj K))`. -/
private def markedWalkingCounitEquiv (K : SSet.{u}) {D : SmallSimplicialCategory.{u}} (x y : D) :
    MarkedEnrichedFunctor
        (A := coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)))
        (vertexOf (pointThickening .source)) (vertexOf (pointThickening .target)) x y ≃
    MarkedEnrichedFunctor
        (A := walkingSimplicialArrow.obj (doubleQRealization.obj (doubleQSingular.obj K)))
        .source .target x y :=
  let T := simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)
  let e₁ : MarkedEnrichedFunctor (A := coherentRealization.obj T)
      (vertexOf (pointThickening .source)) (vertexOf (pointThickening .target)) x y ≃
      { f : T ⟶ simplicialNerveFunctor.obj D //
        f.app (op ⦋0⦌) (pointThickening .source) = pointThickening x ∧
        f.app (op ⦋0⦌) (pointThickening .target) = pointThickening y } :=
    { toFun F :=
        ⟨coherentRealizationAdjunction.homEquiv T D F.val,
          by
            apply (coherentNerveVertexEquiv D).injective
            rw [coherentNerveVertexEquiv_pointThickening, coherentNerveVertexEquiv_apply]
            have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
              (coherentRealizationAdjunction.homEquiv T D F.val)
              (a := pointThickening .source) rfl
            rw [Equiv.symm_apply_apply] at h
            exact h.symm.trans F.property.1,
          by
            apply (coherentNerveVertexEquiv D).injective
            rw [coherentNerveVertexEquiv_pointThickening, coherentNerveVertexEquiv_apply]
            have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
              (coherentRealizationAdjunction.homEquiv T D F.val)
              (a := pointThickening .target) rfl
            rw [Equiv.symm_apply_apply] at h
            exact h.symm.trans F.property.2⟩
      invFun f :=
        ⟨(coherentRealizationAdjunction.homEquiv T D).symm f.val,
          by
            have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
              f.val f.property.1
            rw [← coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_pointThickening] at h
            exact h,
          by
            have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
              f.val f.property.2
            rw [← coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_pointThickening] at h
            exact h⟩
      left_inv F := Subtype.ext ((coherentRealizationAdjunction.homEquiv T D).left_inv F.val)
      right_inv f := Subtype.ext ((coherentRealizationAdjunction.homEquiv T D).right_inv f.val) }
  e₁.trans ((nerveWalkingHomEquiv K x y).trans
    (((doubleQAdjunction.homEquiv (doubleQSingular.obj K) (x ⟶[SSet.{u}] y)).symm).trans
      (SimplicialWalkingArrow.markedFunctorEquiv
        (doubleQRealization.obj (doubleQSingular.obj K)) x y).symm))

private theorem markedWalkingCounitEquiv_postcomp (K : SSet.{u})
    {D E : SmallSimplicialCategory.{u}} {x y : D} (H : D ⟶ E)
    (F : MarkedEnrichedFunctor
        (A := coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)))
        (vertexOf (pointThickening .source)) (vertexOf (pointThickening .target)) x y) :
    (markedWalkingCounitEquiv K (H.obj x) (H.obj y)
      ⟨F.val ≫ H, congrArg H.obj F.property.1, congrArg H.obj F.property.2⟩).val =
    (markedWalkingCounitEquiv K x y F).val ≫ H := by
  let L := doubleQRealization.obj (doubleQSingular.obj K)
  let G := markedWalkingCounitEquiv K x y F
  let G' : MarkedEnrichedFunctor (A := walkingSimplicialArrow.obj L) .source .target
      (H.obj x) (H.obj y) := ⟨G.val ≫ H, congrArg H.obj G.property.1, congrArg H.obj G.property.2⟩
  suffices h : markedWalkingCounitEquiv K (H.obj x) (H.obj y)
      ⟨F.val ≫ H, congrArg H.obj F.property.1, congrArg H.obj F.property.2⟩ = G' from
    congrArg Subtype.val h
  apply (SimplicialWalkingArrow.markedFunctorEquiv L (H.obj x) (H.obj y)).injective
  have hf0 : (coherentRealizationAdjunction.homEquiv _ _ F.val).app (op ⦋0⦌)
      (pointThickening SimplicialWalkingArrow.source) = pointThickening x := by
    apply (coherentNerveVertexEquiv D).injective
    rw [coherentNerveVertexEquiv_pointThickening, coherentNerveVertexEquiv_apply]
    have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
      (coherentRealizationAdjunction.homEquiv _ _ F.val)
      (a := pointThickening SimplicialWalkingArrow.source) rfl
    rw [Equiv.symm_apply_apply] at h
    exact h.symm.trans F.property.1
  have hf1 : (coherentRealizationAdjunction.homEquiv _ _ F.val).app (op ⦋0⦌)
      (pointThickening SimplicialWalkingArrow.target) = pointThickening y := by
    apply (coherentNerveVertexEquiv D).injective
    rw [coherentNerveVertexEquiv_pointThickening, coherentNerveVertexEquiv_apply]
    have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
      (coherentRealizationAdjunction.homEquiv _ _ F.val)
      (a := pointThickening SimplicialWalkingArrow.target) rfl
    rw [Equiv.symm_apply_apply] at h
    exact h.symm.trans F.property.2
  have hLhs : SimplicialWalkingArrow.markedFunctorEquiv L (H.obj x) (H.obj y)
      (markedWalkingCounitEquiv K (H.obj x) (H.obj y)
        ⟨F.val ≫ H, congrArg H.obj F.property.1, congrArg H.obj F.property.2⟩) =
      (doubleQAdjunction.homEquiv (doubleQSingular.obj K) (H.obj x ⟶[SSet.{u}] H.obj y)).symm
        (nerveWalkingHomEquiv K (H.obj x) (H.obj y)
          ⟨coherentRealizationAdjunction.homEquiv _ _ F.val ≫ simplicialNerveFunctor.map H,
            by
              change (coherentRealizationAdjunction.homEquiv _ _ F.val).app (op ⦋0⦌)
                (pointThickening SimplicialWalkingArrow.source) ≫ H = pointThickening (H.obj x)
              rw [hf0, pointThickening_comp],
            by
              change (coherentRealizationAdjunction.homEquiv _ _ F.val).app (op ⦋0⦌)
                (pointThickening SimplicialWalkingArrow.target) ≫ H = pointThickening (H.obj y)
              rw [hf1, pointThickening_comp]⟩) :=
    ((SimplicialWalkingArrow.markedFunctorEquiv L (H.obj x) (H.obj y)).apply_symm_apply _).trans
      (congrArg ((doubleQAdjunction.homEquiv (doubleQSingular.obj K) (H.obj x ⟶[SSet.{u}] H.obj y)).symm)
        (congrArg (nerveWalkingHomEquiv K (H.obj x) (H.obj y))
          (Subtype.ext (coherentRealizationAdjunction.homEquiv_naturality_right F.val H))))
  have hRhs : SimplicialWalkingArrow.markedFunctorEquiv L (H.obj x) (H.obj y) G' =
      (SimplicialWalkingArrow.markedFunctorEquiv L x y G) ≫ H.map x y := by
    rw [SimplicialWalkingArrow.markedFunctorEquiv_apply,
      SimplicialWalkingArrow.markedFunctorEquiv_apply]
    have hcomp := homMap_comp (F := G.val) (G := H) (H := G.val ≫ H) rfl
      G.property.1 G.property.2 rfl rfl (congrArg H.obj G.property.1) (congrArg H.obj G.property.2)
    rw [← hcomp]; simp [homMap]
  have hGeq : SimplicialWalkingArrow.markedFunctorEquiv L x y G =
      (doubleQAdjunction.homEquiv (doubleQSingular.obj K) (x ⟶[SSet.{u}] y)).symm
        (nerveWalkingHomEquiv K x y ⟨coherentRealizationAdjunction.homEquiv _ _ F.val, hf0, hf1⟩) :=
    (SimplicialWalkingArrow.markedFunctorEquiv L x y).apply_symm_apply _
  exact hLhs.trans
    ((congrArg ((doubleQAdjunction.homEquiv (doubleQSingular.obj K) (H.obj x ⟶[SSet.{u}] H.obj y)).symm)
        (nerveWalkingHomEquiv_postcomp K H ⟨coherentRealizationAdjunction.homEquiv _ _ F.val, hf0, hf1⟩)).trans
      ((doubleQAdjunction.homEquiv_naturality_right_symm _ _).trans
        ((congrArg (· ≫ H.map x y) hGeq.symm).trans hRhs.symm)))

private theorem markedWalkingCounitEquiv_val_congr (K : SSet.{u}) {D : SmallSimplicialCategory.{u}}
    {s₁ t₁ s₂ t₂ : D} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (F : coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) ⟶ D)
    (hF₁ : F.obj (vertexOf (pointThickening SimplicialWalkingArrow.source)) = s₁)
    (hF₂ : F.obj (vertexOf (pointThickening SimplicialWalkingArrow.target)) = t₁) :
    (markedWalkingCounitEquiv K s₁ t₁ ⟨F, hF₁, hF₂⟩).val =
      (markedWalkingCounitEquiv K s₂ t₂ ⟨F, hF₁.trans hs, hF₂.trans ht⟩).val := by
  subst hs ht; rfl

/-- For every simplicial set `K` (without any fibrancy or nonsingularity assumption), the
coherent realization `C[N(W(K))]` is strictly isomorphic to the walking-arrow simplicial category
`W(doubleQRealization.obj (doubleQSingular.obj K))`, and under this isomorphism the actual
enriched counit `C[N(W(K))] ⟶ W(K)` corresponds to `W(doubleQAdjunction.counit.app K)`. -/
private def coherentNerveWalkingIso (K : SSet.{u}) :
    coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K)) ≅
      walkingSimplicialArrow.obj (doubleQRealization.obj (doubleQSingular.obj K)) :=
  let L := doubleQRealization.obj (doubleQSingular.obj K)
  let C₀ := coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K))
  let a : C₀ := vertexOf (pointThickening SimplicialWalkingArrow.source)
  let b : C₀ := vertexOf (pointThickening SimplicialWalkingArrow.target)
  let sL : walkingSimplicialArrow.obj L := SimplicialWalkingArrow.source
  let tL : walkingSimplicialArrow.obj L := SimplicialWalkingArrow.target
  let idL : MarkedEnrichedFunctor (A := walkingSimplicialArrow.obj L) (C := walkingSimplicialArrow.obj L)
      sL tL sL tL := ⟨𝟙 (walkingSimplicialArrow.obj L), rfl, rfl⟩
  let idC : MarkedEnrichedFunctor (A := C₀) (C := C₀) a b a b := ⟨𝟙 C₀, rfl, rfl⟩
  let F := (markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL).symm idL
  let G := markedWalkingCounitEquiv K (D := C₀) a b idC
  let fHom : C₀ ⟶ walkingSimplicialArrow.obj L := F.val
  let gHom : walkingSimplicialArrow.obj L ⟶ C₀ := G.val
  { hom := fHom
    inv := gHom
    hom_inv_id := by
      have h1 : (markedWalkingCounitEquiv K (D := C₀) a b
          ⟨fHom ≫ gHom, (congrArg gHom.obj F.property.1).trans G.property.1,
            (congrArg gHom.obj F.property.2).trans G.property.2⟩).val = gHom := by
        have hpost := markedWalkingCounitEquiv_postcomp K gHom F
        have hcongr := markedWalkingCounitEquiv_val_congr K G.property.1 G.property.2
          (fHom ≫ gHom) (congrArg gHom.obj F.property.1) (congrArg gHom.obj F.property.2)
        have hF : ((markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL F).val :
            walkingSimplicialArrow.obj L ⟶ walkingSimplicialArrow.obj L) =
            𝟙 (walkingSimplicialArrow.obj L) :=
          congrArg Subtype.val ((markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL).apply_symm_apply idL)
        refine hcongr.symm.trans (hpost.trans ?_)
        change ((markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL F).val :
            walkingSimplicialArrow.obj L ⟶ walkingSimplicialArrow.obj L) ≫ gHom = gHom
        rw [hF, Category.id_comp]
      have h2 : markedWalkingCounitEquiv K (D := C₀) a b
          ⟨fHom ≫ gHom, (congrArg gHom.obj F.property.1).trans G.property.1,
            (congrArg gHom.obj F.property.2).trans G.property.2⟩ =
          markedWalkingCounitEquiv K (D := C₀) a b idC := Subtype.ext h1
      exact congrArg Subtype.val ((markedWalkingCounitEquiv K (D := C₀) a b).injective h2)
    inv_hom_id := by
      have hGF : gHom ≫ fHom =
          ((markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL F).val :
            walkingSimplicialArrow.obj L ⟶ walkingSimplicialArrow.obj L) := by
        have hpost := markedWalkingCounitEquiv_postcomp K fHom idC
        have hIdF : (⟨𝟙 C₀ ≫ fHom, congrArg fHom.obj rfl, congrArg fHom.obj rfl⟩ :
            MarkedEnrichedFunctor (A := C₀) (C := walkingSimplicialArrow.obj L) a b
              (fHom.obj a) (fHom.obj b)) =
            ⟨fHom, rfl, rfl⟩ := Subtype.ext (Category.id_comp _)
        rw [hIdF] at hpost
        have hcongr := markedWalkingCounitEquiv_val_congr K F.property.1 F.property.2 fHom rfl rfl
        exact hpost.symm.trans hcongr
      rw [hGF]
      exact congrArg Subtype.val ((markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj L) sL tL).apply_symm_apply idL) }

private theorem coherentNerveWalkingIso_inv_comp_counit (K : SSet.{u}) :
    (coherentNerveWalkingIso K).inv ≫
      coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K) =
    walkingSimplicialArrow.map (doubleQAdjunction.counit.app K) := by
  let L := doubleQRealization.obj (doubleQSingular.obj K)
  let C₀ := coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K))
  let a : C₀ := vertexOf (pointThickening SimplicialWalkingArrow.source)
  let b : C₀ := vertexOf (pointThickening SimplicialWalkingArrow.target)
  let sK : walkingSimplicialArrow.obj K := SimplicialWalkingArrow.source
  let tK : walkingSimplicialArrow.obj K := SimplicialWalkingArrow.target
  let sL : walkingSimplicialArrow.obj L := SimplicialWalkingArrow.source
  let tL : walkingSimplicialArrow.obj L := SimplicialWalkingArrow.target
  let c : C₀ ⟶ walkingSimplicialArrow.obj K :=
    coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)
  have hc_s : c.obj a = sK := by
    rw [← coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_pointThickening]
  have hc_t : c.obj b = tK := by
    rw [← coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_pointThickening]
  have hpost := markedWalkingCounitEquiv_postcomp K c
    (⟨𝟙 C₀, rfl, rfl⟩ : MarkedEnrichedFunctor (A := C₀) (C := C₀) a b a b)
  have hIdc : (⟨𝟙 C₀ ≫ c, congrArg c.obj rfl, congrArg c.obj rfl⟩ :
      MarkedEnrichedFunctor (A := C₀) (C := walkingSimplicialArrow.obj K) a b (c.obj a) (c.obj b)) =
      ⟨c, rfl, rfl⟩ := Subtype.ext (Category.id_comp c)
  rw [hIdc] at hpost
  change (markedWalkingCounitEquiv K (D := C₀) a b ⟨𝟙 C₀, rfl, rfl⟩).val ≫ c = _
  rw [← hpost, markedWalkingCounitEquiv_val_congr K hc_s hc_t c rfl rfl]
  let M : MarkedEnrichedFunctor (A := walkingSimplicialArrow.obj L) (C := walkingSimplicialArrow.obj K)
      sL tL sK tK :=
    markedWalkingCounitEquiv K (D := walkingSimplicialArrow.obj K) sK tK ⟨c, hc_s, hc_t⟩
  have hM : M = ⟨walkingSimplicialArrow.map (doubleQAdjunction.counit.app K), rfl, rfl⟩ := by
    apply (SimplicialWalkingArrow.markedFunctorEquiv L (C := walkingSimplicialArrow.obj K) sK tK).injective
    have hLhs : SimplicialWalkingArrow.markedFunctorEquiv L (C := walkingSimplicialArrow.obj K) sK tK M =
        doubleQAdjunction.counit.app K := by
      have hAdj : coherentRealizationAdjunction.homEquiv _ _ c = 𝟙 _ := by
        apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
        rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
          Category.id_comp]
      let fC : { f : simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) ⟶
            simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K) //
          f.app (op ⦋0⦌) (pointThickening .source) = pointThickening sK ∧
          f.app (op ⦋0⦌) (pointThickening .target) = pointThickening tK } :=
        ⟨coherentRealizationAdjunction.homEquiv _ _ c, by rw [hAdj]; rfl, by rw [hAdj]; rfl⟩
      have h1 : SimplicialWalkingArrow.markedFunctorEquiv L (C := walkingSimplicialArrow.obj K) sK tK M =
          (doubleQAdjunction.homEquiv (doubleQSingular.obj K) (sK ⟶[SSet.{u}] tK)).symm
            (nerveWalkingHomEquiv K (D := walkingSimplicialArrow.obj K) sK tK fC) :=
        (SimplicialWalkingArrow.markedFunctorEquiv L (C := walkingSimplicialArrow.obj K) sK tK).apply_symm_apply _
      refine h1.trans ?_
      have hN : nerveWalkingHomEquiv K (D := walkingSimplicialArrow.obj K) sK tK fC =
          𝟙 (doubleQSingular.obj K) := by
        have hfC : fC = ⟨𝟙 _, rfl, rfl⟩ := Subtype.ext hAdj
        exact (congrArg (nerveWalkingHomEquiv K (D := walkingSimplicialArrow.obj K) sK tK) hfC).trans
          (nerveWalkingHomEquiv_id K)
      refine (congrArg ((doubleQAdjunction.homEquiv (doubleQSingular.obj K) (sK ⟶[SSet.{u}] tK)).symm) hN).trans ?_
      rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    have hRhs : SimplicialWalkingArrow.markedFunctorEquiv L (C := walkingSimplicialArrow.obj K) sK tK
        ⟨walkingSimplicialArrow.map (doubleQAdjunction.counit.app K), rfl, rfl⟩ =
        doubleQAdjunction.counit.app K := by
      rw [SimplicialWalkingArrow.markedFunctorEquiv_apply]
      exact Category.comp_id _
    exact hLhs.trans hRhs.symm
  exact congrArg Subtype.val hM

private theorem isIso_enrichedIso_map {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) (a b : C) :
    IsIso (e.hom.map a b) := by
  have ha : e.inv.obj (e.hom.obj a) = a := congrArg (fun F ↦ F.obj a) e.hom_inv_id
  have hb : e.inv.obj (e.hom.obj b) = b := congrArg (fun F ↦ F.obj b) e.hom_inv_id
  refine ⟨e.inv.map (e.hom.obj a) (e.hom.obj b) ≫ eqToHom (by rw [ha, hb]), ?_, ?_⟩
  · have h := homMap_comp (F := e.hom) (G := e.inv) (H := 𝟙 C) e.hom_inv_id
      (a := a) (b := b) (c := e.hom.obj a) (d := e.hom.obj b) (s := a) (t := b)
      rfl rfl ha hb rfl rfl
    simp only [homMap, eqToHom_refl, Category.comp_id] at h
    exact h
  · have h := homMap_comp (F := e.inv) (G := e.hom) (H := 𝟙 D) e.inv_hom_id
      (a := e.hom.obj a) (b := e.hom.obj b) (c := a) (d := b)
      (s := e.hom.obj a) (t := e.hom.obj b)
      ha hb rfl rfl rfl rfl
    simp only [homMap, eqToHom_refl, Category.comp_id] at h
    exact h

private theorem eq_comp_map {A B C : SmallSimplicialCategory.{u}} {F : A ⟶ B} {G : B ⟶ C}
    {H : A ⟶ C} (h : H = F ≫ G) (a b : A) :
    H.map a b = F.map a b ≫ G.map (F.obj a) (F.obj b) ≫
      eqToHom (by rw [h]; rfl) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- Toward HTT Warning 1.2.3.3 (nonsingular walking-arrow case): for every nonsingular simplicial
set `K` (without any Kan or inner-fibrancy assumption, including empty `K`, `∂Δ[2]`, and `Λ[2, 1]`),
the actual enriched counit `C[N(W(K))] ⟶ W(K)` is a geometric weak equivalence on every hom object.

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
theorem coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence (K : SSet.{u})
    [K.Nonsingular]
    (a b : coherentRealization.obj (simplicialNerveFunctor.obj (walkingSimplicialArrow.obj K))) :
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)).map a b) := by
  let e := coherentNerveWalkingIso K
  let c := coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)
  let w := walkingSimplicialArrow.map (doubleQAdjunction.counit.app K)
  have hfac : c = e.hom ≫ w := by
    dsimp only [c, e, w]
    rw [← coherentNerveWalkingIso_inv_comp_counit K, Iso.hom_inv_id_assoc]
  have hIsoHom : IsIso (e.hom.map a b) := isIso_enrichedIso_map e a b
  rw [eq_comp_map hfac a b]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ ?_
      (simplicialGeometricWeakEquivalences.of_isIso _))
  cases ha : e.hom.obj a <;> cases hb : e.hom.obj b
  · exact simplicialGeometricWeakEquivalences.id_mem _
  · exact doubleQAdjunction_counit_weakEquivalence K
  · exact simplicialGeometricWeakEquivalences.id_mem _
  · exact simplicialGeometricWeakEquivalences.id_mem _

/-- Forward-hom specialization of `coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence`
between the realized `.source` and `.target` vertices. -/
theorem coherentNerveCounit_walkingSimplicialArrow_forward_geometricWeakEquivalence
    (K : SSet.{u}) [K.Nonsingular] :
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)).map
        (vertexOf ((coherentNerveVertexEquiv (walkingSimplicialArrow.obj K)).symm .source))
        (vertexOf ((coherentNerveVertexEquiv (walkingSimplicialArrow.obj K)).symm .target))) :=
  coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence K _ _

/-- Toward HTT Warning 1.2.3.3 (nonsingular walking-arrow case): for every nonsingular simplicial
set `K` (without any Kan or inner-fibrancy assumption, including empty `K`, `∂Δ[2]`, and `Λ[2, 1]`),
the actual enriched coherent nerve counit `C[N(W(K))] ⟶ W(K)` is a geometric equivalence
(DK-equivalence in the sense of HTT Definition 1.1.4.4).

Following `@Yonoha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8041649540. -/
theorem coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence (K : SSet.{u})
    [K.Nonsingular] :
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  refine ⟨fun a b ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _
      (coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence K a b), ⟨fun c ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := (coherentNerveVertexEquiv (walkingSimplicialArrow.obj K)).surjective c
  refine ⟨SimplicialComponents.of.{u} (vertexOf x), ⟨eqToIso ?_⟩⟩
  rw [← hx, coherentNerveVertexEquiv_apply]
  rfl


end

end HigherToposTheory
