module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscreteAugmentation
import HigherToposTheory.Chapter7.DisjointGeometricEtaleSite

/-! The scheme that exchanges the two open geometric summands moves the legs
of the discrete chart coproduct. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable (L : Type u) [Field L]

set_option backward.isDefEq.respectTransparency false in
theorem twoSummandSwap_movesDiscreteCoproductLeg (i : Two.{u}) :
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    (colimitConeLeg (chartDiscreteCoproduct Two.{u}) (chartCoproductVertex j)).edge ≠
      (colimitConeLeg (chartDiscreteCoproduct Two.{u}) (chartCoproductVertex i)).edge := by
  let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
    (default : GeometricPointEtale.base L)))
  change (colimitConeLeg _ (chartCoproductVertex j)).edge ≠
    (colimitConeLeg _ (chartCoproductVertex i)).edge
  rw [chartDiscreteCoproduct_leg, chartDiscreteCoproduct_leg]
  intro h
  let point (k : Two.{u}) : onePointSpace.{u} ⟶ discreteKan Two.{u} :=
    ObjectProperty.homMk (discreteKanPoint k)
  have he : spacesEdgeOfHom (point j) = spacesEdgeOfHom (point i) := by
    ext
    exact h
  have hh := congrArg spacesHom he
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hh
  exact swap_moves_component L i (congrArg (fun f : onePointSpace.{u} ⟶ discreteKan Two.{u} ↦
    f.hom.app (op ⦋0⦌) PUnit.unit) hh)

/-- On two copies of the same separably closed spectrum, the finite discrete
shape computes the original bounded apex and the actual swap moves its chart legs. -/
theorem twoSummandSwap_boundedDiscreteComparison [IsSepClosed L] (i : Two.{u}) :
    Nonempty (HomotopyCategory.mk (ToposShape.spacesToProSpaces.app (op ⦋0⦌)
        (spaces.ofKan (discreteKan Two.{u}))) ≅
      HomotopyCategory.mk (boundedProVertex (smallAffineTopology (twoFields L))
        (smallAffineTerminal (twoFields L)))) ∧
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    (colimitConeLeg (chartDiscreteCoproduct Two.{u}) (chartCoproductVertex j)).edge ≠
      (colimitConeLeg (chartDiscreteCoproduct Two.{u}) (chartCoproductVertex i)).edge :=
  ⟨⟨chartDiscreteIsoBounded (twoFields L)⟩, twoSummandSwap_movesDiscreteCoproductLeg L i⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
