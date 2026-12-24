module

import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

/-! Import test for the group structure on the homotopy groups of an object of an ∞-topos. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial MonObj

universe u

/-- The sections of `πₙ₊₁(x)` over `x` form a group with neutral element `b`. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {x : X _⦋0⦌}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {n : ℕ} {k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup (n + 1) k b) :
    ∃ _ : Group (HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ HomotopyCategory.mk t),
      homMk b = 1 := by
  obtain ⟨q, κ, h, hlim, -⟩ := id hb
  obtain ⟨G, -, -, -, hη⟩ := hb.exists_grpObj hX h.inr_comp_target hlim
  exact ⟨inferInstance, hη⟩

/-- Every map to `x ^ Sⁿ⁺¹ ⟶ x` in the slice is given by an element of a simplicial homotopy
group, compatibly with the group structures. -/
example {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    letI := sphereEvaluationGrpObj hq hlim
    Nonempty (SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d) ≃*
      (HomotopyCategory.mk d ⟶
        HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))) :=
  letI := sphereEvaluationGrpObj hq hlim
  ⟨MulEquiv.mk' (sphereEvaluationEquiv d hq hlim) fun a b ↦ by
    simpa only [sphereEvaluationEquiv_apply] using sphereEvaluationHom_mul hq hlim a b⟩

example : List Lean.Name := [
  ``IsInfinityTopos.existsUnique_grpObj_zeroTruncation,
  ``IsInfinityTopos.isCommMonObj_sphereHomotopyGroup,
  ``IsSphereHomotopyGroup.exists_grpObj_discreteObjectsCategory,
  ``existsUnique_grpObj_isMonHom]
