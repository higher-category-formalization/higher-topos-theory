module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.GroupTheory.Finiteness

import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid
import Mathlib.Basic.Finite.Sigma

/-!
# Finite generation of realized fundamental groups

Finitely many simplicial edges generate the group at a vertex. The comparison through the
singular-realization unit transfers finite generation to the geometric realization.
-/

public section

open CategoryTheory SSet Simplicial
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For a fixed vertex, finitely many simplicial edges generate its group of
endomorphisms after choosing routes to their endpoints. -/
private theorem fg_simplicialEnd (K : SSet.{u}) [Finite (K _⦋1⦌)] (b : K _⦋0⦌) :
    Group.FG (End (SSet.FundamentalGroupoid.mk b)) := by
  classical
  have recovery : Function.LeftInverse (K.δ (n := 0) 0) (K.σ (n := 0) 0) := by
    intro x
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_self' K (n := 0) (j := 0) (i := 0) (by decide)) x
  let : Finite (K _⦋0⦌) := Finite.of_injective (K.σ 0) recovery.injective
  let root := SSet.FundamentalGroupoid.mk b
  let route (x : K.FundamentalGroupoid) (hx : Nonempty (root ⟶ x)) : root ⟶ x :=
    if h : x = root then eqToHom h.symm else Classical.choice hx
  let based {x y : K.FundamentalGroupoid} (f : x ⟶ y)
      (hx : Nonempty (root ⟶ x)) (hy : Nonempty (root ⟶ y)) : End root :=
    End.of (route x hx ≫ f ≫ CategoryTheory.inv (route y hy))
  let edgeFinite (x y : K _⦋0⦌) : Finite (SSet.Edge x y) :=
    Finite.of_injective SSet.Edge.edge (fun _ _ h => SSet.Edge.ext h)
  let generator : (Σ (x : K _⦋0⦌) (y : K _⦋0⦌), SSet.Edge x y) → End root :=
    fun ⟨x, y, e⟩ =>
      if hx : Nonempty (root ⟶ SSet.FundamentalGroupoid.mk x) then
        based (SSet.FundamentalGroupoid.homMk e) hx
          (show Nonempty (root ⟶ SSet.FundamentalGroupoid.mk y) from
            ⟨route _ hx ≫ SSet.FundamentalGroupoid.homMk e⟩)
      else 1
  let H := Subgroup.closure (Set.range generator)
  have membership {x y : K.FundamentalGroupoid} (f : x ⟶ y) :
      ∀ (hx : Nonempty (root ⟶ x)) (hy : Nonempty (root ⟶ y)), based f hx hy ∈ H := by
    induction f using SSet.FundamentalGroupoid.hom_rec with
    | homMk e =>
      intro hx hy
      exact Subgroup.subset_closure ⟨⟨_, _, e⟩, dite_eq_left hx⟩
    | inv f ih =>
      intro hx hy
      have e : based (CategoryTheory.inv f) hx hy = (based f hy hx)⁻¹ := by
        apply End.homEquiv.injective
        change route _ hx ≫ CategoryTheory.inv f ≫ CategoryTheory.inv (route _ hy) =
          Groupoid.inv (route _ hy ≫ f ≫ CategoryTheory.inv (route _ hx))
        simp [IsIso.inv_comp, Category.assoc]
      rw [e]
      exact H.inv_mem (ih hy hx)
    | comp f g ihf ihg =>
      intro hx hz
      let hy : Nonempty (root ⟶ _) := ⟨route _ hx ≫ f⟩
      have e : based (f ≫ g) hx hz = based g hy hz * based f hx hy := by
        apply End.homEquiv.injective
        change route _ hx ≫ (f ≫ g) ≫ CategoryTheory.inv (route _ hz) =
          (route _ hx ≫ f ≫ CategoryTheory.inv (route _ hy)) ≫
            route _ hy ≫ g ≫ CategoryTheory.inv (route _ hz)
        simp [Category.assoc]
      rw [e]
      exact H.mul_mem (ihg hy hz) (ihf hx hy)
  refine Group.fg_iff.mpr ⟨Set.range generator, top_unique ?_, Set.finite_range generator⟩
  intro a _
  have rootRoute (h : Nonempty (root ⟶ root)) : route root h = 𝟙 root := by
    simp [route]
  change a ∈ H
  simpa only [based, rootRoute, IsIso.inv_id, Category.id_comp, Category.comp_id] using
    membership (x := root) (y := root) a.asHom ⟨𝟙 root⟩ ⟨𝟙 root⟩

variable (K : SSet.{u}) in

/-- The actual unit followed by the existing comparisons. -/
private noncomputable def comparison :
    K.FundamentalGroupoid ⥤ _root_.FundamentalGroupoid (SSet.toTop.obj K) :=
  haveI : (TopCat.toSSet.obj (SSet.toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (SSet.toTop.obj K)
  SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app K) ⋙
    fromFundamentalGroupoid (TopCat.toSSet.obj (SSet.toTop.obj K)) ⋙
    FundamentalGroupoidTower.singularHomotopyCategoryToFundamentalGroupoid (SSet.toTop.obj K)

variable (K : SSet.{u}) in
/-- Transfer of the based vertex group along the actual unit. -/
private noncomputable def endMulEquiv (b : K _⦋0⦌) :
    End (SSet.FundamentalGroupoid.mk b) ≃*
      _root_.FundamentalGroup (SSet.toTop.obj K) (realizedVertex b) := by
  letI := isEquivalence_mapFundamentalGroupoid_singularRealizationUnit K
  letI : (TopCat.toSSet.obj (SSet.toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (SSet.toTop.obj K)
  let hF : (comparison K).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful
      (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app K))).comp
        ((Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid
          (TopCat.toSSet.obj (SSet.toTop.obj K))).symm).fullyFaithfulFunctor.comp
          ((Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid
            (SSet.toTop.obj K))).fullyFaithfulFunctor))
  exact hF.mulEquivEnd (SSet.FundamentalGroupoid.mk b)

variable (K : SSet.{u}) in
private theorem surjective_realizedEndHom (b : K _⦋0⦌) :
    Function.Surjective (show End (SSet.FundamentalGroupoid.mk b) →*
      _root_.FundamentalGroup (SSet.toTop.obj K) (realizedVertex b) from
      (comparison K).mapEnd (SSet.FundamentalGroupoid.mk b)) :=
  (endMulEquiv K b).surjective

/-- The realized fundamental group of a finite simplicial set is finitely generated
at each vertex. -/
theorem fg_realizedFundamentalGroup (K : SSet.{u}) [K.Finite] (a : K _⦋0⦌) :
    Group.FG (FundamentalGroup (toTop.obj K) (realizedVertex a)) := by
  let := fg_simplicialEnd K a
  exact Group.fg_of_surjective (surjective_realizedEndHom K a)
end HigherToposTheory
