module

import HigherToposTheory.Chapter7.WielandOpBase
import Mathlib.Algebra.Homology.Homotopy

/-!
# The four-output differential on the standard interval

Compare the degree-one boundary with Mathlib's null-homotopic chain map.
The identity edge sees both source faces, whereas a vertex sees only the
target differential. Neither computation requires naturality.
-/

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp
noncomputable section

private def edge : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private def generator : Exchange.R ⟶ (K.obj ⦋1⦌).X 1 :=
  (Δ[1]).ιNormalizedChainComplex edge

private def vertex (j : Fin 2) : Exchange.R ⟶ (K.obj ⦋1⦌).X 0 :=
  (Δ[1]).ιNormalizedChainComplex ((Δ[1]).δ j edge)

private def intervalHom (h : Raw 1) (i j : ℕ) (r : (ComplexShape.down ℕ).Rel j i) :
    (K.obj ⦋1⦌).X i ⟶ (T ⦋1⦌).X j :=
  h ⦋1⦌ i ≫ ((T ⦋1⦌).XIsoOfEq ((Nat.add_comm 1 i).trans r)).hom

example (h : Raw 1) (j : Fin 2) :
    vertex j ≫ bd h ⦋1⦌ 0 =
      vertex j ≫ (Homotopy.nullHomotopicMap' (intervalHom h)).f 0 := by
  rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
    (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (by simp [ComplexShape.down_Rel])]
  simp [bd, lower, intervalHom]

example (h : Raw 1) :
    generator ≫ bd h ⦋1⦌ 1 =
      generator ≫ (Homotopy.nullHomotopicMap' (intervalHom h)).f 1 := by
  rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
    (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
  simp [bd, lower, intervalHom, add_comm]

-- In characteristic two the two endpoints contribute with the same sign.
example (h : Raw 1) :
    generator ≫ bd h ⦋1⦌ 1 =
      generator ≫ h ⦋1⦌ 1 ≫ (T ⦋1⦌).d 2 1 +
      (vertex 0 ≫ h ⦋1⦌ 0 + vertex 1 ≫ h ⦋1⦌ 0) := by
  have faces : generator ≫ (K.obj ⦋1⦌).d 1 0 = vertex 0 + vertex 1 := by
    change (Δ[1]).ιNormalizedChainComplex edge ≫
      ((Δ[1]).normalizedChainComplex Exchange.R).d 1 0 = _
    rw [SSet.ιNormalizedChainComplex_d, Fin.sum_univ_two]
    simp [vertex, ZModModule.neg_eq_self]
    rfl
  simp only [bd, lower, Preadditive.comp_add, ← Category.assoc, faces,
    Preadditive.add_comp]
  simp

end
end HigherToposTheory.WielandTower.FourOp
