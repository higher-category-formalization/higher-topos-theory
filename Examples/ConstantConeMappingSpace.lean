module

import HigherToposTheory.Chapter4.ConstantConeMappingSpace
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
A diagram on two points in an ordinary one-object groupoid admits a cone
class with different legs, represented by the identity and the swap.
-/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ConstantConeMappingSpaceExamples

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev Shape := Point ⨿ Point
private abbrev G := SingleObj (Equiv.Perm Bool)
private abbrev star := SingleObj.star (Equiv.Perm Bool)
private abbrev x : (nerve G) _⦋0⦌ := nerveEquiv.symm star

private def coneLeg (g : star ⟶ star) : Point ⟶ cylinderMappingFiber x x :=
  SSet.const ((cylinderMappingFiberVertexEquiv x x).symm (nerve.edgeMk g))

private def twoLegs : Shape ⟶ cylinderMappingFiber x x :=
  coprod.desc (coneLeg (𝟙 star)) (coneLeg (Equiv.swap false true))

private theorem distinctLegs :
    coprod.inl ≫ twoLegs ≠ coprod.inr ≫ twoLegs := by
  rw [twoLegs, coprod.inl_desc, coprod.inr_desc]
  intro h
  have he := congrArg SSet.yonedaEquiv h
  simp only [coneLeg, SSet.yonedaEquiv_const, EmbeddingLike.apply_eq_iff_eq] at he
  have hg := congrArg (nerve.homEquiv (C := G)) he
  simp only [nerve.homEquiv_edgeMk] at hg
  have hfalse := congrArg (fun f : Equiv.Perm Bool ↦ f false) hg
  simp [SingleObj.id_as_one] at hfalse

/-- Both evaluations of the representative are retained by the classification. -/
example :
    ∃ a, constantConeClassesEquiv (K := Shape) x x a = toKanHomotopyCategory.map twoLegs ∧
      coprod.inl ≫ twoLegs ≠ coprod.inr ≫ twoLegs :=
  ⟨(constantConeClassesEquiv x x).symm (toKanHomotopyCategory.map twoLegs),
    Equiv.apply_symm_apply _ _, distinctLegs⟩

end

end ConstantConeMappingSpaceExamples
