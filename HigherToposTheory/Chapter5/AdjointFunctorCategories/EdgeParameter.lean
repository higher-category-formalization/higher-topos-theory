module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.AdjointFunctorCategories

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def quadLow : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 3 then 1 else 0, by decide⟩

private def quadHigh : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩

private def twistedEdge (q : ⦋3⦌ ⟶ ⦋1⦌) :
    (T (Δ[1] : SSet.{u})) _⦋1⦌ :=
  SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm q)

private def twistedVertex (q : ⦋1⦌ ⟶ ⦋1⦌) :
    (T (Δ[1] : SSet.{u})) _⦋0⦌ :=
  SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm q)

private theorem endpoints_low :
    (T (Δ[1] : SSet.{u})).δ 1 (twistedEdge quadLow) =
      twistedVertex (SimplexCategory.const _ _ 0) ∧
    (T (Δ[1] : SSet.{u})).δ 0 (twistedEdge quadLow) =
      twistedVertex (𝟙 ⦋1⦌) := by
  constructor
  all_goals
    apply SSet.opObjEquiv.injective
    apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide

private theorem endpoints_high :
    (T (Δ[1] : SSet.{u})).δ 1 (twistedEdge quadHigh) =
      twistedVertex (SimplexCategory.const _ _ 1) ∧
    (T (Δ[1] : SSet.{u})).δ 0 (twistedEdge quadHigh) =
      twistedVertex (𝟙 ⦋1⦌) := by
  constructor
  all_goals
    apply SSet.opObjEquiv.injective
    apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide

def fromFirstIdentity : (Δ[1] : SSet.{u}) ⟶ T (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (twistedEdge quadLow)

def fromSecondIdentity : (Δ[1] : SSet.{u}) ⟶ T (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (twistedEdge quadHigh)

theorem fromFirstIdentity_projects :
    fromFirstIdentity.{u} ≫ src (Δ[1] : SSet.{u}) =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ∧
    fromFirstIdentity.{u} ≫ tgt (Δ[1] : SSet.{u}) = 𝟙 _ := by
  constructor
  all_goals
    apply SSet.yonedaEquiv.injective
  · apply SSet.opObjEquiv.injective
    apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide
  · apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide

theorem fromSecondIdentity_projects :
    fromSecondIdentity.{u} ≫ src (Δ[1] : SSet.{u}) = (stdSimplex.opIso ⦋1⦌).inv ∧
    fromSecondIdentity.{u} ≫ tgt (Δ[1] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  constructor
  all_goals
    apply SSet.yonedaEquiv.injective
  · apply SSet.opObjEquiv.injective
    apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide
  · apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide

theorem legs_agree_at_long_edge :
    stdSimplex.δ (0 : Fin 2) ≫ fromFirstIdentity.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ fromSecondIdentity.{u} := by
  apply SSet.yonedaEquiv.injective
  simp only [fromFirstIdentity, fromSecondIdentity, SSet.yonedaEquiv_comp]
  exact endpoints_low.2.trans endpoints_high.2.symm

def unitSquare {C D : SSet.{u}} (p : Families C D (Δ[1] : SSet.{u}))
    (leg : (Δ[1] : SSet.{u}) ⟶ T (Δ[1] : SSet.{u})) :
    (C ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  ((C ◁ leg) ▷ (Δ[1] : SSet.{u})) ≫ p.unitFamily.h

/-- The two actual squares from a paired edge use the very same unit over
the long edge of the parameter. -/
theorem unitSquares_agree {C D : SSet.{u}} (p : Families C D (Δ[1] : SSet.{u})) :
    ((C ◁ stdSimplex.δ (0 : Fin 2)) ▷ (Δ[1] : SSet.{u})) ≫
        unitSquare p fromFirstIdentity =
      ((C ◁ stdSimplex.δ (0 : Fin 2)) ▷ (Δ[1] : SSet.{u})) ≫
        unitSquare p fromSecondIdentity := by
  unfold unitSquare
  simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
    legs_agree_at_long_edge]

end

end HigherToposTheory.AdjointFunctorCategories
