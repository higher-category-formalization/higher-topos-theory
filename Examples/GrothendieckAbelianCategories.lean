module

public import HigherToposTheory.Chapter7.GrothendieckAbelianCategories
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Examples for HTT Example 7.3.4.3

* The nerve of the category of sheaves of abelian groups on a small site is presentable, and
  filtered colimits in it are left exact.
* The category of finite-dimensional vector spaces over a field is abelian, but its nerve is not
  presentable: a coproduct `X` of countably many lines would contain infinitely many linearly
  independent vectors. So this category is not a Grothendieck abelian category.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)

universe u

namespace HigherToposTheory.Examples.GrothendieckAbelianCategories

/-- The ∞-category of sheaves of abelian groups on a small site is presentable and filtered
colimits in it are left exact. -/
theorem nerve_sheaves {S : Type u} [SmallCategory S] (J : GrothendieckTopology S) :
    (IsIndAccessible.{u} (nerve (Sheaf J AddCommGrpCat.{u})) ∧
      AdmitsSmallColimits.{u, u + 1} (nerve (Sheaf J AddCommGrpCat.{u}))) ∧
        FilteredColimitsAreLeftExact.{u + 1, u} (nerve (Sheaf J AddCommGrpCat.{u})) :=
  (isGrothendieckAbelian_iff_nerve_largeCategory _).1 inferInstance

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces does not have countable coproducts. -/
theorem not_hasColimitsOfSize_finiteDimensional :
    ¬ HasColimitsOfSize.{u, u} (FGModuleCat.{u} k) := by
  intro _
  let L : FGModuleCat.{u} k := FGModuleCat.of k k
  let X : FGModuleCat.{u} k := ∐ fun _ : ULift.{u} ℕ ↦ L
  let v (i : ULift.{u} ℕ) : X := (Sigma.ι (fun _ : ULift.{u} ℕ ↦ L) i).hom.hom (1 : k)
  let p (j : ULift.{u} ℕ) : X ⟶ L :=
    Sigma.desc fun i ↦ if i = j then 𝟙 L else 0
  have hp (i j : ULift.{u} ℕ) : (p j).hom.hom (v i) = if i = j then (1 : k) else 0 := by
    have h : Sigma.ι (fun _ : ULift.{u} ℕ ↦ L) i ≫ p j = if i = j then 𝟙 L else 0 :=
      Sigma.ι_comp_desc _ _
    refine (congrArg (fun f : L ⟶ L ↦ f.hom.hom (1 : k)) h).trans ?_
    split_ifs <;> rfl
  have hv : LinearIndependent k v := .of_pairwise_dual_eq_zero_one v (fun j ↦ (p j).hom.hom)
    (fun i j hij ↦ (hp j i).trans (ite_eq_right hij.symm))
    (fun i ↦ (hp i i).trans (ite_eq_left rfl))
  exact Infinite.not_finite (α := ULift.{u} ℕ) hv.finite

/-- The nerve of the category of finite-dimensional vector spaces is not presentable. -/
theorem not_isPresentableQuasicategory_nerve_finiteDimensional :
    ¬ IsPresentableQuasicategory.{u, u + 1} (nerve (FGModuleCat.{u} k)) := fun h ↦
  not_hasColimitsOfSize_finiteDimensional k
    (admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize.1 h.2)

/-- The category of finite-dimensional vector spaces is not a Grothendieck abelian category. -/
theorem not_isGrothendieckAbelian_finiteDimensional :
    ¬ IsGrothendieckAbelian.{u} (FGModuleCat.{u} k) := fun h ↦
  not_isPresentableQuasicategory_nerve_finiteDimensional k
    ((isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve_largeCategory _).1 h).1

end HigherToposTheory.Examples.GrothendieckAbelianCategories
