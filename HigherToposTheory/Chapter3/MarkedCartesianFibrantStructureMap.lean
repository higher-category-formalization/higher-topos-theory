module

public import HigherToposTheory.Chapter3.CartesianFibrantNaturalMarking
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A fibrant object of the Cartesian marked slice model structure
has the marked-anodyne lifting property on its original structure map. -/
private theorem markedAnodyne_rlp_of_cartesianModelFibrant {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (X : MarkedSSetOver S) [IsFibrant X] :
    markedAnodyne.rlp X.hom := by
  apply IsCartesianFibrant.rlp_markedAnodyne
  intro A B i hi hwi a
  let Z := Over.mk (𝟙 (sharp.obj S))
  let k : X ⟶ Z := Over.mkIdTerminal.from X
  have hki : Fibration k := (isFibrant_iff_of_isTerminal k Over.mkIdTerminal).1 inferInstance
  let : Fibration k := hki
  have h : trivialCofibrations (MarkedSSetOver S) i := ⟨hC.symm ▸ hi, hW.symm ▸ hwi⟩
  have hl : HasLiftingProperty i k := hasLiftingProperty_of_wfs i k h (mem_fibrations k)
  let s : CommSq a i k (Over.mkIdTerminal.from B) := ⟨Over.mkIdTerminal.hom_ext _ _⟩
  let : HasLiftingProperty i k := hl
  exact ⟨s.lift, s.fac_left⟩

end
end HigherToposTheory.MarkedSSet
