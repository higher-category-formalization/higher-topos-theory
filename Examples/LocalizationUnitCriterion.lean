module

import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! The endofunctor of the walking arrow that sends both vertices to its final
vertex is reflective. The witness uses its actual unit from the identity. -/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace LocalizationUnitCriterionExamples

noncomputable section

private abbrev walkingArrow : SSet.{0} := Δ[1]

local notation "I" => walkingArrow
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private instance : walkingArrow.Quasicategory := quasicategory_stdSimplex 1

private abbrev finalReflection : I ⟶ I := SSet.const (iv 1)

private def unitCylinder : I ⊗ I ⟶ I where
  app _ := ↾fun p ↦
    let a := (stdSimplex.objEquiv p.1).toOrderHom
    let b := (stdSimplex.objEquiv p.2).toOrderHom
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      { toFun := fun j ↦ max (a j) (b j)
        monotone' := fun _ _ h ↦ max_le_max (a.monotone h) (b.monotone h) })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply stdSimplex.ext
    intro j
    rfl

private def finalUnit : LocalizationUnit finalReflection where
  h := unitCylinder
  h₀ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    apply stdSimplex.ext
    intro j
    change max (stdSimplex.objEquiv p j) (0 : Fin 2) = stdSimplex.objEquiv p j
    exact max_eq_left (Fin.zero_le _)
  h₁ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    apply stdSimplex.ext
    intro j
    change max (stdSimplex.objEquiv p j) (1 : Fin 2) = 1
    exact max_eq_right (Fin.le_last _)
  rel := ((SSet.Subcomplex.isInitialBot (X := I)).isInitialObj (tensorRight I)).hom_ext _ _

private theorem finalReflection_ne_id : finalReflection ≠ 𝟙 I := by
  intro eq
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) (iv 0)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg stdSimplex.obj₀Equiv h)

private theorem finalEdge_eq_id (e : Edge (iv 1 : I _⦋0⦌) (iv 1)) : e = Edge.id _ := by
  apply Edge.ext
  apply stdSimplex.ext
  intro j
  fin_cases j
  · exact congrArg (fun p : I _⦋0⦌ ↦ p 0) (e.src_eq.trans (Edge.id (iv 1 : I _⦋0⦌)).src_eq.symm)
  · exact congrArg (fun p : I _⦋0⦌ ↦ p 0) (e.tgt_eq.trans (Edge.id (iv 1 : I _⦋0⦌)).tgt_eq.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem finalUnit_whiskerings : finalUnit.HasInvertibleWhiskerings := by
  intro x
  have h : IsIso (HomotopyCategory.homMk (Edge.id (iv 1 : I _⦋0⦌))) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  rw [finalEdge_eq_id ((finalUnit.app x).map finalReflection),
    finalEdge_eq_id (finalUnit.app (finalReflection.app (op ⦋0⦌) x))]
  exact ⟨h, h⟩

/-- The nonidentity constant-final endofunctor is a reflector to its essential image. -/
example : finalReflection ≠ 𝟙 I ∧
    IsQuasicategoryLeftAdjoint (toEssentialImage finalReflection)
      (essentialImageSubcategory finalReflection).ι := by
  have h : (∃ η : LocalizationUnit finalReflection, η.HasInvertibleWhiskerings) ↔
      IsQuasicategoryLeftAdjoint (toEssentialImage finalReflection)
        (essentialImageSubcategory finalReflection).ι :=
    (localizationUnitCriterion finalReflection).out 3 2
  exact ⟨finalReflection_ne_id, h.1 ⟨finalUnit, finalUnit_whiskerings⟩⟩

end

end LocalizationUnitCriterionExamples
