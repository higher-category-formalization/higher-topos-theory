module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaMate
public import Examples.DisjointEtaleChartValueLiftSwap

/-! The labeled scheme swap through the literal small Yoneda source,
the original chart unit, and the literal lifted section model. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- At either test vertex, the original swap point in the small Yoneda
family moves each label after evaluation in the actual lifted sections. -/
theorem chartSmallYonedaSectionPoint_swap (L : Type u) [Field L]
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
          chartSmallYonedaSectionPoint Two.{u} y (chartSmallYonedaDiscretePoint Two.{u} y f) ≫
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
  simp only [chartSmallYonedaSectionPoint_evaluation Two.{u} (twoSummandSwapTest L) k]
  exact hs i

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
