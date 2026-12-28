module

public import HigherToposTheory.Chapter7.WielandExchangePrism
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Left translation and the ordinary prism operator

We adapt the component and alternating sum arguments of
`Chapter5.SimplicialCoverHomotopyLift` to the permutation prism with mod-two coefficients.
-/

public section
open CategoryTheory MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Exchange

/-- Left translation commutes with each simplex of the prism decomposition. -/
theorem combinatorial (g : S) {n : ℕ} (i : Fin (n + 1)) :
    (L g).app _ ≫ prism.toSimplicialObjectHomotopy.h i =
      prism.toSimplicialObjectHomotopy.h i ≫ (L g).app _ := by
  ext x : 3
  let p := (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1
  change ((SSet.yonedaEquiv.symm ((L g).app _ x) ▷ Δ[1] ≫ prism.h).app _ p) =
    (((SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ prism.h) ≫ L g).app _ p)
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    equivariant, ← Category.assoc]

/-- The prism homotopy on ordinary chains is equivariant in every pair of degrees. -/
theorem ordinary (g : S) (i j : ℕ) :
    (chainComplexMap (L g) R).f i ≫ (prism.chainComplexMap R).hom i j =
      (prism.chainComplexMap R).hom i j ≫ (chainComplexMap (L g) R).f j := by
  let F := Limits.sigmaConst.obj R
  let K := prism.toSimplicialObjectHomotopy.whiskerRight F
  change F.map ((L g).app _) ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom K i j =
    SimplicialObject.Homotopy.ToChainHomotopy.hom K i j ≫ F.map ((L g).app _)
  by_cases hij : i + 1 = j
  · subst j
    simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
      Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, combinatorial]
  · simp [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero K i j hij]

end HigherToposTheory.WielandTower.Exchange
