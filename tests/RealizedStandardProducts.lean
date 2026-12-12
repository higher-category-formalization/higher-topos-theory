import HigherToposTheory
import Mathlib.Tactic.NormNum

open CategoryTheory MonoidalCategory SSet Simplicial Convexity HigherToposTheory
open CartesianMonoidalCategory (prodComparison fst snd)

universe u

namespace RealizedStandardProductsTests
noncomputable section

example (n : ℕ) : IsIso (prodComparison toTop (Δ[0] : SSet.{u}) Δ[n]) :=
  isIso_prodComparison_stdSimplex 0 n

example (p q : ℕ) (z : |(Δ[p] ⊗ Δ[q] : SSet.{u})|) :
    (realizedStandardProductHomeo p q).symm
      (toTop.map (fst _ _) z, toTop.map (snd _ _) z) = z := by
  rw [← realizedStandardProductHomeo_apply, Homeomorph.symm_apply_apply]

private def diag : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  prodStdSimplex.objEquiv.symm ⟨fun i ↦ (i, i), fun _ _ h ↦ ⟨h, h⟩⟩

-- Tied cuts in the square, including its two endpoints.
example (w : StdSimplex ℝ (Fin 2)) :
    (realizedStandardProductHomeo.{u} 1 1).symm
      (⦋1⦌.toTopHomeo.symm w, ⦋1⦌.toTopHomeo.symm w) = realizationPoint diag w := by
  apply (realizedStandardProductHomeo 1 1).injective
  rw [Homeomorph.apply_symm_apply]
  have h := prodComparison_realizationPoint diag.{u} w
  change (_, _) = (w.map id, w.map id) at h
  rw [StdSimplex.map_id] at h
  exact Prod.ext (⦋1⦌.toTopHomeo.symm_apply_eq.mpr (Prod.mk.inj h).1.symm)
    (⦋1⦌.toTopHomeo.symm_apply_eq.mpr (Prod.mk.inj h).2.symm)

-- The two triangles meet on the diagonal. The weight on the extra vertex is zero.
private def midpoint (n : ℕ) : StdSimplex ℝ (Fin (n + 1)) :=
  .duple 0 (Fin.last n) (s := 1/2) (t := 1/2) (by norm_num) (by norm_num) (by norm_num)

example (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌)
    (h : (Δ[1] ⊗ Δ[1]).δ 1 x = diag) :
    realizationPoint x (midpoint 2) = realizationPoint diag (midpoint 1) := by
  rw [← h]
  change _ = realizationPoint ((Δ[1] ⊗ Δ[1]).map (SimplexCategory.δ 1).op x) _
  rw [realizationPoint_map]
  congr 1
  simp only [midpoint, StdSimplex.map_duple]
  rfl

#print axioms HigherToposTheory.compactSpace_realization
#print axioms HigherToposTheory.isIso_prodComparison_stdSimplex
#print axioms HigherToposTheory.realizedStandardProductHomeo_apply

end
end RealizedStandardProductsTests
