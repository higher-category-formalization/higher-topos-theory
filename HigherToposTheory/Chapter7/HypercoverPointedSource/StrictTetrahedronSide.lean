module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictSidePath
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! A tetrahedron whose specified face is strict contributes a constant
side of the exact endpoint square, including the two whiskered sides. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def tetrahedronSideIndices : Fin 4 → Fin 2 × Fin 2 :=
  ![(0, 1), (0, 0), (1, 0), (1, 1)]

/-- Strictness of a literal face makes its own side of the actual
tetrahedral square constant, with the native choice of whiskering. -/
private theorem nativeTetrahedronSide_constant_of_strict
    (t : (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1}) (i : Fin 4)
    (c : ComposableArrows KanCat.{u + 1} 2)
    (hc : SSet.yonedaEquiv (stdSimplex.δ i ≫ t) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) c) :
    let B := (boundary 3).ι ≫ t ≫ nativeNerveChart.{u}
    let k := tetrahedronSideIndices i
    ∃ p, coherentNerveTetrahedronSide B k.1 k.2 = SSet.const p := by
  let B := (boundary 3).ι ≫ t ≫ nativeNerveChart.{u}
  have hB : boundary.ι i ≫ B = (stdSimplex.δ i ≫ t) ≫ nativeNerveChart.{u} := by
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, Category.assoc]
  have h : ∃ a, tetraTrianglePath B i = SSet.const a := by
    obtain ⟨p, hp⟩ := nativeNerveChart_trianglePath_constant (stdSimplex.δ i ≫ t) c hc
    have hf : ∃ a, coherentNerveTrianglePath (boundary.ι i ≫ B) = SSet.const a := by
      rw [hB]
      exact ⟨p, hp⟩
    obtain ⟨a, ha⟩ := hf
    unfold tetraTrianglePath tetraFaceMap
    rw [← Category.assoc]
    change ∃ b, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ _ = SSet.const b
    rw [ha, SSet.const_comp]
    exact ⟨_, rfl⟩
  change ∃ p, coherentNerveTetrahedronSide B (tetrahedronSideIndices i).1 (tetrahedronSideIndices i).2 =
    SSet.const p
  fin_cases i
  · exact tetraSide_precompose_constant B h
  · exact h
  · exact h
  · exact tetraSide_postcompose_constant B h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
