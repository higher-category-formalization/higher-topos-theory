module

public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter6.SlicePullbackSquares

import HigherToposTheory.Chapter6.CechMonomorphism
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# The tautological arrow of a slice

Let `U` be an object of `X`. Every object `a` of the slice `X_{/U}` has a unique arrow to the final
object `1_U`. The functor `tautologicalArrow : X_{/U} ⟶ Fun(Δ¹, X_{/U})` chooses these arrows
coherently. Its source is the identity functor, its target is the constant functor at `1_U`, and its
image in `X` takes `a` to the structure arrow `a ⟶ U`. It is constructed from the associativity of
the simplicial join.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint simplicialJoinAssociator
  simplicialJoinAssociator_naturality simplicialJoinInl_comp_associator
  simplicialJoinMapInr_comp_associator simplicialJoinMapInl_comp_associator)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

private def assoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ⟶ simplicialJoin X (simplicialJoin Y Z) :=
  (simplicialJoinAssociator X Y Z).hom

private theorem inl_assoc (X Y Z : SSet.{u}) : simplicialJoinInl (simplicialJoin X Y) Z ≫
    assoc X Y Z = simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  simplicialJoinInl_comp_associator X Y Z

private theorem mapInr_assoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ assoc X Y Z =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  simplicialJoinMapInr_comp_associator X Y Z

private theorem mapInl_assoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ assoc X Y Z =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  simplicialJoinMapInl_comp_associator X Y Z

private theorem inr_assoc (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ assoc X Y Z =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  have h := simplicialJoinInr_naturality (simplicialJoinInr X Y) (𝟙 Z)
  rw [Category.id_comp] at h
  rw [← h, Category.assoc, mapInr_assoc]

variable {X : SSet.{u}} (U : X _⦋0⦌)

/-- The slice over `U`. -/
abbrev sliceOver : SSet.{u} :=
  simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ X)

/-- The object `id : U ⟶ U` of the slice over `U`. -/
abbrev sliceOne : (sliceOver U) _⦋0⦌ :=
  overcategoryVertex (Edge.id U)

/-- The projection of the slice over `U`. -/
abbrev sliceProj : sliceOver U ⟶ X :=
  simplicialOvercategoryProjection (SSet.const U)

private abbrev join0 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private def tautCone : simplicialJoin (sliceOver U) Δ[0] ⟶ X :=
  (simplicialOvercategoryHomEquiv _ _ (𝟙 (sliceOver U))).val

private theorem inr_tautCone : simplicialJoinInr _ _ ≫ tautCone U = SSet.const U :=
  (simplicialOvercategoryHomEquiv _ _ (𝟙 (sliceOver U))).property

private theorem homEquiv_eq {Y : SSet.{u}} (x : Y ⟶ sliceOver U) :
    (simplicialOvercategoryHomEquiv _ _ x).val =
      simplicialJoinBifunctor.map (x ×ₘ 𝟙 Δ[0]) ≫ tautCone U := by
  rw [tautCone, ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]

private theorem homEquiv_sliceOne :
    (simplicialOvercategoryHomEquiv _ _ (SSet.const (sliceOne U) : (Δ[0] : SSet.{u}) ⟶ _)).val =
      SSet.const U := by
  rw [← SSet.yonedaEquiv_symm_zero (sliceOne U), ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have hid : SSet.yonedaEquiv.symm (Edge.id U).edge = SSet.const U := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) U,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [hid, SSet.comp_const]

/-- The cone `(X_{/U} ⋆ Δ⁰) ⋆ Δ⁰ ⟶ X_{/U} ⋆ Δ⁰ ⟶ X`. -/
private def doubleCone : simplicialJoin (simplicialJoin (sliceOver U) Δ[0]) Δ[0] ⟶ X :=
  assoc _ _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ join0) ≫ tautCone U

private theorem inr_doubleCone : simplicialJoinInr _ _ ≫ doubleCone U = SSet.const U := by
  rw [doubleCone, ← Category.assoc, inr_assoc, Category.assoc,
    ← Category.assoc (simplicialJoinInr (sliceOver U) _), simplicialJoinInr_naturality,
    Category.assoc, inr_tautCone, SSet.comp_const, SSet.comp_const]

private theorem join0_eq (f : (Δ[0] : SSet.{u}) ⟶ simplicialJoin Δ[0] Δ[0]) :
    f ≫ join0 = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem inl_doubleCone : simplicialJoinInl _ _ ≫ doubleCone U = tautCone U := by
  rw [doubleCone, ← Category.assoc, inl_assoc, ← Category.assoc,
    ← Functor.map_comp, prod_comp, join0_eq, Category.comp_id]
  exact (congrArg (· ≫ tautCone U) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)

private theorem mapInl_doubleCone :
    simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ doubleCone U = tautCone U := by
  rw [doubleCone, ← Category.assoc, mapInl_assoc, ← Category.assoc,
    ← Functor.map_comp, prod_comp, join0_eq, Category.comp_id]
  exact (congrArg (· ≫ tautCone U) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)

private theorem mapInr_doubleCone :
    simplicialJoinBifunctor.map (simplicialJoinInr _ _ ×ₘ 𝟙 _) ≫ doubleCone U = SSet.const U := by
  rw [doubleCone, ← Category.assoc, mapInr_assoc, ← Category.assoc,
    simplicialJoinInr_naturality, Category.assoc, inr_tautCone, SSet.comp_const]

/-- The cone in `X_{/U}` from the identity functor to the object `id : U ⟶ U`. -/
private def finalCone : simplicialJoin (sliceOver U) Δ[0] ⟶ sliceOver U :=
  (simplicialOvercategoryHomEquiv _ _).symm ⟨doubleCone U, inr_doubleCone U⟩

private theorem homEquiv_finalCone :
    (simplicialOvercategoryHomEquiv _ _ (finalCone U)).val = doubleCone U := by
  rw [finalCone, Equiv.apply_symm_apply]

private theorem inr_finalCone :
    simplicialJoinInr _ _ ≫ finalCone U = SSet.const (sliceOne U) := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, homEquiv_finalCone, homEquiv_sliceOne,
    mapInr_doubleCone]

private theorem inl_finalCone : simplicialJoinInl _ _ ≫ finalCone U = 𝟙 _ := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, homEquiv_finalCone, mapInl_doubleCone]
  rfl

private theorem finalCone_projection : finalCone U ≫ sliceProj U = tautCone U := by
  rw [simplicialOvercategoryProjection_homEquiv, homEquiv_finalCone, inl_doubleCone]

private theorem uncurry_overcategoryArrow {C Y : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C)
    (x : Y ⟶ simplicialOvercategory p) :
    uncurry (x ≫ overcategoryArrow p) =
      lift (lift (snd (Δ[1] : SSet.{u}) Y) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) Y) ≫ fatJoinCylinderComparison Y Δ[0] ≫
          (simplicialOvercategoryHomEquiv p Y x).val := by
  have h := fatOvercategoryFixedTargetIso_hom_fst p (x ≫ fatOvercategoryComparison p)
  rw [fatOvercategoryHomEquiv_comparison, fatJoinCylinder_comparison_assoc] at h
  rw [← h]
  simp only [overcategoryArrow, overcategoryToFixedTargetArrowFiber, Category.assoc]

private theorem overcategoryArrow_target {C : SSet.{u}} (z : C _⦋0⦌) :
    overcategoryArrow (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ≫ arrowEndpoint C 1 =
      SSet.const z := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The morphisms `V ⟶ 1` of the slice over `U`, where `1` is the final object `id : U ⟶ U`, as a
functor from the slice to its arrows. -/
def tautologicalArrow : sliceOver U ⟶ (ihom (Δ[1] : SSet.{u})).obj (sliceOver U) :=
  (simplicialOvercategoryHomEquiv (SSet.const (sliceOne U)) _).symm
    ⟨finalCone U, inr_finalCone U⟩ ≫ overcategoryArrow _

theorem tautologicalArrow_source :
    tautologicalArrow U ≫ arrowEndpoint (sliceOver U) 0 = 𝟙 _ := by
  rw [tautologicalArrow, Category.assoc, overcategoryArrow_source,
    simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, inl_finalCone]

theorem tautologicalArrow_target :
    tautologicalArrow U ≫ arrowEndpoint (sliceOver U) 1 = SSet.const (sliceOne U) := by
  rw [tautologicalArrow, Category.assoc, overcategoryArrow_target, SSet.comp_const]

/-- The projection takes `V ⟶ 1` to the structure morphism of `V`. -/
theorem tautologicalArrow_projection :
    tautologicalArrow U ≫ (ihom (Δ[1] : SSet.{u})).map (sliceProj U) =
      overcategoryArrow (SSet.const U) := by
  apply uncurry_injective
  rw [uncurry_natural_right, tautologicalArrow, uncurry_overcategoryArrow, Equiv.apply_symm_apply,
    Category.assoc, Category.assoc, finalCone_projection]
  exact ((congrArg uncurry (Category.id_comp _)).symm.trans
    (uncurry_overcategoryArrow (SSet.const U) (𝟙 (sliceOver U)))).symm

/-- The structure morphisms of the images of the objects of a slice under a functor. -/
theorem pointSliceMap_overcategoryArrow {Y : SSet.{u}} (F : X ⟶ Y) :
    pointSliceMap F U ≫ overcategoryArrow (SSet.const (F.app (op ⦋0⦌) U)) =
      overcategoryArrow (SSet.const U) ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  apply uncurry_injective
  have h := simplicialOvercategoryHomEquiv_change (SSet.const U) (𝟙 (Δ[0] : SSet.{u})) F
    (by rw [Category.id_comp, SSet.const_comp]) (𝟙 (sliceOver U))
  have h' : (simplicialOvercategoryHomEquiv _ _ (pointSliceMap F U)).val =
      (simplicialOvercategoryHomEquiv _ _ (𝟙 (sliceOver U))).val ≫ F := by
    rw [← prod_id, CategoryTheory.Functor.map_id] at h
    exact ((congrArg (fun x ↦ (simplicialOvercategoryHomEquiv _ _ x).val)
      (Category.id_comp (pointSliceMap F U))).symm.trans h).trans (Category.id_comp _)
  rw [uncurry_natural_right, uncurry_overcategoryArrow, h',
    ← Category.id_comp (overcategoryArrow (SSet.const U)), uncurry_overcategoryArrow,
    Category.assoc, Category.assoc]

end SliceClassification

end

end HigherToposTheory
