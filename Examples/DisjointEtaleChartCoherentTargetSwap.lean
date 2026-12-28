module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
public import Examples.DisjointEtaleChartValueLiftSwap

/-! The original chart adjunction class, followed by the coherent
target comparison, evaluates on both moving scheme labels. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- Both original labels move at both vertices of the actual swap edge in
the receiving space classifier. -/
theorem chartCoherentLiftedUnit_swap (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    let b := twoSummandSwapTest L
    let y := b.app (op ⦋0⦌) k
    let d := spaces.ofKan (discreteKan Two.{u})
    ∃ h : y = d,
      ∀ i : Two.{u},
        let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
          (default : GeometricPointEtale.base L)))
        let t := eqToHom (congrArg HomotopyCategory.mk h)
        let s (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y) :=
          chartCoherentLiftedUnitPoint Two.{u} b k f ≫
            chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫
            chartValueLiftFunctor.{u}.map t
        s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) =
            chartLiftedPointEquiv d (homMk (spacesEdgeOfHom
              (ObjectProperty.homMk (discreteKanPoint j) : onePointSpace.{u} ⟶ discreteKan Two.{u}))) ∧
          s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ≠
            s (eqToHom (congrArg HomotopyCategory.mk h.symm)) := by
  obtain ⟨h, hs⟩ := chartLiftedSectionComparison_swap L k
  refine ⟨h, fun i ↦ ?_⟩
  dsimp only
  simp only [chartCoherentLiftedUnitPoint_evaluation]
  exact hs i

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
