module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
public import HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaProLegs

/-! Read the actual coherent chart cylinder, followed by the coherent
target comparison, on the fixed labeled Pro(S) comparison. -/

public noncomputable section

open CategoryTheory Opposite SSet
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "F" => mapHomotopyCategory spacesToProSpaces

/-- On the original corepresented classes, the coherent target composite
gives the point previously read through the small Yoneda source. -/
theorem chartCoherentLiftedUnitPoint_smallYoneda (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    let y := b.app (op ⦋0⦌) k
    chartCoherentLiftedUnitPoint I b k f =
      chartSmallYonedaSectionPoint I y (chartSmallYonedaDiscretePoint I y f) :=
  (chartCoherentLiftedUnitPoint_evaluation I b k f).trans
    (chartSmallYonedaSectionPoint_evaluation I b k f).symm

/-- The fixed Pro(S) comparison after represented precomposition reads
as the original labeled leg of the coherent composite, evaluated on the
same test family and its prescribed finite discrete vertex. -/
theorem chartLabeledIsoShape_coherentUnit_readback {I : Type u} (i : I)
    {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (h : b.app (op ⦋0⦌) k = spaces.ofKan (discreteKan I))
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan I))) :
    chartProLegReadback ((F).map f ≫ (chartLabeledIsoShape I).hom) i =
      chartCoherentLiftedUnitPoint I b k (f ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i (b.app (op ⦋0⦌) k)) ≫
        chartValueLiftFunctor.{u}.map (eqToHom (congrArg HomotopyCategory.mk h)) := by
  rw [chartProLegReadback_map, chartCoherentLiftedUnitPoint_smallYoneda, ← Category.assoc,
    chartSmallYonedaSectionPoint_coordinate i b k, ← chartLiftedPointEquiv_comp]
  simp only [chartDiscretePointLeg, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- In the fixed represented model, the coherent composite evaluated
on the identity test determines the Pro(S) comparison by its original legs. -/
theorem chartCoherentLiftedUnitProLegs_unique (I : Type u)
    (g : HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ⟶
      HomotopyCategory.mk (toposShape (chartSections I)))
    (h : ∀ i : I,
      let y := spaces.ofKan (discreteKan I)
      chartProLegReadback g i =
        chartCoherentLiftedUnitPoint I (𝟙 spaces.{u}) y (𝟙 (HomotopyCategory.mk y)) ≫
          chartValueLiftFunctor.{u}.map (chartSectionProjection i y)) :
    g = (chartLabeledIsoShape I).hom := by
  apply chartSmallYonedaProLegs_unique I g
  intro i
  have hi := h i
  dsimp only at hi
  rw [chartCoherentLiftedUnitPoint_smallYoneda] at hi
  exact hi

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
