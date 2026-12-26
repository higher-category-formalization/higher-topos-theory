module

import HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder

/-!
A nontrivial deck transformation moves a lift over the far endpoint of the
interval in the mapping cylinder of the near-vertex inclusion.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialCoverMappingCylinder

open simplicialCover

noncomputable section

private abbrev C₂ := Equiv.Perm (Fin 2)

private def near : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private def classifying : (Δ[1] : SSet.{0}) ⟶ BG C₂ :=
  SSet.const (nerveEquiv.symm (SingleObj.star C₂))

private def farLift : (simplicialCover classifying) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm 1, 1)

/-- The actual target summand contains two distinct deck translates of the selected lift. -/
theorem swap_moves_far_lift :
    (cylInr (map near classifying) ≫
      mappingCylinderDeck near classifying (Equiv.swap (0 : Fin 2) 1)).app (op ⦋0⦌) farLift ≠
      (cylInr (map near classifying)).app (op ⦋0⦌) farLift := by
  intro h
  have hp := congrArg (fun v ↦
    ((cylProj (map near classifying)).app (op ⦋0⦌) v).2) h
  rw [cylInr_mappingCylinderDeck] at hp
  have h₁ : mulLeft classifying (Equiv.swap (0 : Fin 2) 1) ≫
      cylInr (map near classifying) ≫ cylProj (map near classifying) =
      mulLeft classifying (Equiv.swap (0 : Fin 2) 1) := by
    rw [cylInr_comp_proj, Category.comp_id]
  have hleft := congrArg (fun k : simplicialCover classifying ⟶ simplicialCover classifying ↦
    (k.app (op ⦋0⦌) farLift).2) h₁
  have hright := congrArg (fun k : simplicialCover classifying ⟶ simplicialCover classifying ↦
    (k.app (op ⦋0⦌) farLift).2) (cylInr_comp_proj (map near classifying))
  have he : Equiv.swap (0 : Fin 2) 1 * (1 : C₂) = 1 := hleft.symm.trans (hp.trans hright)
  exact (by decide : Equiv.swap (0 : Fin 2) 1 * (1 : C₂) ≠ 1) he

/-- The two distinct lifts above the far endpoint project to the same vertex of the
actual original mapping cylinder. -/
theorem swap_preserves_far_vertex :
    (cylInr (map near classifying) ≫
      mappingCylinderDeck near classifying (Equiv.swap (0 : Fin 2) 1) ≫
      mappingCylinderProjection near classifying).app (op ⦋0⦌) farLift =
      (cylInr (map near classifying) ≫
        mappingCylinderProjection near classifying).app (op ⦋0⦌) farLift := by
  have h :
      cylInr (map near classifying) ≫
        mappingCylinderDeck near classifying (Equiv.swap (0 : Fin 2) 1) ≫
        mappingCylinderProjection near classifying =
        cylInr (map near classifying) ≫ mappingCylinderProjection near classifying := by
    rw [← Category.assoc, cylInr_mappingCylinderDeck, Category.assoc,
      cylInr_mappingCylinderProjection, ← Category.assoc, mulLeft_projection]
  exact congrArg (fun k ↦ k.app (op ⦋0⦌) farLift) h

end

end HigherToposTheory.Examples.SimplicialCoverMappingCylinder
