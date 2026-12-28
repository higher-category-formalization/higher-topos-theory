module

public import HigherToposTheory.Chapter7.DisjointEtaleChartValueLiftPoints
public import Examples.DisjointEtaleChartMappingSwap

/-! The genuine scheme swap still moves both labeled chart coordinates
after passing to the literal universe-lifted section values. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- Both original labels move at both vertices of the actual swap edge in
the receiving space classifier. -/
theorem chartLiftedSectionComparison_swap (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    let b := twoSummandSwapTest L
    let y := b.app (op ⦋0⦌) k
    let d := spaces.ofKan (discreteKan Two.{u})
    ∃ h : y = d,
      ∀ i : Two.{u},
        let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
          (default : GeometricPointEtale.base L)))
        let m := chartSectionMappingEvaluation Two.{u} b k
        let t := eqToHom (congrArg HomotopyCategory.mk h)
        let s (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y) :=
          chartLiftedPointEquiv _ (chartMappingClassPointAction Two.{u} y m f) ≫
            chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫
            chartValueLiftFunctor.{u}.map t
        s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) =
            chartLiftedPointEquiv d (homMk (spacesEdgeOfHom
              (ObjectProperty.homMk (discreteKanPoint j) : onePointSpace.{u} ⟶ discreteKan Two.{u}))) ∧
          s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ≠
            s (eqToHom (congrArg HomotopyCategory.mk h.symm)) := by
  obtain ⟨h, hs⟩ := chartSectionMappingComparison_swap L k
  refine ⟨h, fun i ↦ ?_⟩
  dsimp only
  simp only [← Category.assoc, ← chartLiftedPointEquiv_comp]
  simpa only [Category.assoc] using
    ⟨congrArg (chartLiftedPointEquiv _) (hs i).1,
      fun he ↦ (hs i).2 ((chartLiftedPointEquiv _).injective he)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
