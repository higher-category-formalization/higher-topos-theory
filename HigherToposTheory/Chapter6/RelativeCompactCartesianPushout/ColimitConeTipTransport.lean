module

import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.MinimalInnerFibrations

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Move the tip of the original colimit cone along the supplied equivalence,
while retaining a pointwise equivalence at every stage. -/
private theorem exists_colimitCone_at_equivalent_tip
    {J X : SSet.{u}} [X.Quasicategory]
    (c : simplicialRightCone J ⟶ X) (hc : IsColimitDiagram c)
    (e : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) (he : IsEquivalenceCylinder e)
    (h₀ : SSet.ι₀ ≫ e = simplicialRightConePoint.app J ≫ c) :
    ∃ c' : simplicialRightCone J ⟶ X, IsColimitDiagram c' ∧
      simplicialRightConePoint.app J ≫ c' = SSet.ι₁ ≫ e ∧
      ∀ t : (simplicialRightCone J) _⦋0⦌, Nonempty
        (HomotopyCategory.mk (c.app (op ⦋0⦌) t) ≅ HomotopyCategory.mk (c'.app (op ⦋0⦌) t)) := by
  let p := simplicialRightConePoint.app J
  let : Mono p := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨E, hE₀, hEbase, hEinv⟩ := exists_equivalenceCylinder_extension_of_mono p c e
    h₀ ((isIso_homMk_iff_nonempty_invStruct _).1 he)
  let c' := SSet.ι₁ ≫ E
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  refine ⟨c', (colimitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸ hc), ?_, ?_⟩
  · dsimp only [c']
    rw [← SSet.ι₁_comp_assoc, hEbase]
  · intro t
    let a := Edge.mk' (cylinderEdge E t)
    let : IsIso (HomotopyCategory.homMk a) := (isEquivalenceCylinder_iff E).1 hE t
    rw [← hE₀]
    have hs := cylinderEdge_src E t
    have ht := cylinderEdge_tgt E t
    change Nonempty (HomotopyCategory.mk _ ≅ HomotopyCategory.mk ((SSet.ι₁ ≫ E).app (op ⦋0⦌) t))
    rw [← hs, ← ht]
    exact ⟨asIso (HomotopyCategory.homMk a)⟩


end
end HigherToposTheory.RelativeCompactCartesianPushout
