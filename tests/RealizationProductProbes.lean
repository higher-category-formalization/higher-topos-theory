import HigherToposTheory

open CategoryTheory MonoidalCategory SSet Simplicial Convexity HigherToposTheory
open CartesianMonoidalCategory (prodComparison fst snd)

universe u
namespace RealizationProductProbesTests
noncomputable section

private abbrev square : SSet.{u} := Δ[1] ⊗ Δ[1]

example : IsIso (prodComparison toTop Δ[3] square.{u}) :=
  isIso_prodComparison_stdSimplex_left 3 _

-- A nonconstant compact Hausdorff probe in universe zero, mapped diagonally
-- into each square, in any simplicial-set universe.
private def diagonal : C(StdSimplex ℝ (Fin 2), |square.{u}|) :=
  ⟨fun w ↦ (realizedStandardProductHomeo 1 1).symm
    (⦋1⦌.toTopHomeo.symm w, ⦋1⦌.toTopHomeo.symm w),
    (realizedStandardProductHomeo 1 1).symm.continuous.comp
      (⦋1⦌.toTopHomeo.symm.continuous.prodMk ⦋1⦌.toTopHomeo.symm.continuous)⟩

example : ∃ h : C(StdSimplex ℝ (Fin 2), |(square.{u} ⊗ square)|),
    (∀ t, (toTop.map (fst _ _) (h t), toTop.map (snd _ _) (h t)) =
      (diagonal t, diagonal t)) ∧ h (.single 0) ≠ h (.single 1) := by
  have : T2Space (StdSimplex ℝ (Fin 2)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  obtain ⟨h, he, _⟩ := existsUnique_realizationProduct_probe diagonal.{u} diagonal
  refine ⟨h, he, fun e ↦ ?_⟩
  have eq := he (.single 0)
  rw [e, he] at eq
  have hd := (realizedStandardProductHomeo.{u} 1 1).symm.injective (Prod.mk.inj eq).1
  exact (by decide : (1 : Fin 2) ≠ 0) (StdSimplex.single_injective
    (⦋1⦌.toTopHomeo.symm.injective (Prod.mk.inj hd).1))

-- The inverse on points agrees with the established homeomorphism for standards.
example (p q : ℕ) (a : |(Δ[p] : SSet.{u})|) (b : |(Δ[q] : SSet.{u})|) :
    (realizationProductEquiv Δ[p] Δ[q]).symm (a, b) =
      (realizedStandardProductHomeo p q).symm (a, b) := by
  apply (realizationProductEquiv Δ[p] Δ[q]).symm_apply_eq.mpr
  rw [realizationProductEquiv_apply, ← realizedStandardProductHomeo_apply,
    Homeomorph.apply_symm_apply]

#print axioms HigherToposTheory.isIso_prodComparison_stdSimplex_left
#print axioms HigherToposTheory.bijective_prodComparison_probe
#print axioms HigherToposTheory.existsUnique_realizationProduct_probe

end
end RealizationProductProbesTests
