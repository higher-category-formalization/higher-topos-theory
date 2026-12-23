module

public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev markedPointSlice := MarkedSSetOver (Δ[0] : SSet.{u})

private def markedPointSliceEquivalence : MarkedSSet.{u} ≌ markedPointSlice.{u} :=
  (Over.equivalenceOfIsTerminal isTerminalSharpPoint).symm

variable [ModelCategory (MarkedSSetOver (Δ[0] : SSet.{u}))]

/-- Transport the actual Cartesian model at the terminal base to
marked simplicial sets. The transported generators are the underlying
marked arrows of the actual slice generators. -/
theorem exists_absoluteMarkedModelCategory_of_pointSlice
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[0] : SSet.{u})) = cofibrationsOver (Δ[0] : SSet.{u}))
    (hW : weakEquivalences (MarkedSSetOver (Δ[0] : SSet.{u})) = cartesianEquivalences (Δ[0] : SSet.{u}))
    (J : MorphismProperty (MarkedSSetOver (Δ[0] : SSet.{u}))) [IsSmall.{u} J]
    (hJ : trivialCofibrations (MarkedSSetOver (Δ[0] : SSet.{u})) = weakSaturation.{u} J) :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u} ∧
      ∃ (J' : MorphismProperty MarkedSSet.{u}) (_ : IsSmall.{u} J'), J'.rlp = fibrations MarkedSSet.{u} := by
  let e := markedPointSliceEquivalence.{u}
  let FC := (fibrations markedPointSlice.{u}).inverseImage e.functor
  let : CategoryWithCofibrations MarkedSSet.{u} := ⟨MarkedSSet.cofibrations⟩
  let : CategoryWithWeakEquivalences MarkedSSet.{u} := ⟨absoluteCartesianEquivalences⟩
  let : CategoryWithFibrations MarkedSSet.{u} := ⟨FC⟩
  have hC' : HomotopicalAlgebra.cofibrations MarkedSSet.{u} =
      (HomotopicalAlgebra.cofibrations markedPointSlice.{u}).inverseImage e.functor := by
    rw [hC]
    rfl
  have hW' : weakEquivalences MarkedSSet.{u} = (weakEquivalences markedPointSlice.{u}).inverseImage e.functor := by
    rw [hW]
    rfl
  let M := ModelCategory.transport e hC' rfl hW'
  let forget := Over.forget (sharp.obj (Δ[0] : SSet.{u}))
  let : forget.IsEquivalence := inferInstanceAs (e.inverse.IsEquivalence)
  let J' := ofHoms (fun j : J.toSet ↦ j.val.hom.left)
  let : IsSmall.{u} J' := isSmall_ofHoms _
  have hJF : J.rlp = fibrations markedPointSlice.{u} := by
    rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
  have hR : J'.rlp = FC := by
    ext X Y f
    change J'.rlp f ↔ fibrations markedPointSlice.{u} (overPointFunctor.map f)
    rw [← hJF]
    constructor
    · intro hf U V j hj
      let k : J.toSet := ⟨Arrow.mk j, hj⟩
      have hj' : J' j.left := ofHoms.mk k
      exact (forget.hasLiftingProperty_iff_of_isEquivalence j (overPointFunctor.map f)).1 (hf _ hj')
    · intro hf U V j hj
      rcases hj with ⟨k⟩
      exact (forget.hasLiftingProperty_iff_of_isEquivalence k.val.hom (overPointFunctor.map f)).2
        (hf _ k.property)
  exact ⟨M, rfl, rfl, J', inferInstance, hR⟩

open MarkedSimplicialPresheafDiagram

/-- The terminal-slice Cartesian model and its small generating family
give the exact projective marked model for every original label. -/
theorem exists_projectiveMarkedDiagramModelCategory_of_pointSlice
    [IsLocallyPresentable.{u} MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[0] : SSet.{u})) =
      cofibrationsOver (Δ[0] : SSet.{u}))
    (hW : weakEquivalences (MarkedSSetOver (Δ[0] : SSet.{u})) =
      cartesianEquivalences (Δ[0] : SSet.{u}))
    (J : MorphismProperty (MarkedSSetOver (Δ[0] : SSet.{u}))) [IsSmall.{u} J]
    (hJ : trivialCofibrations (MarkedSSetOver (Δ[0] : SSet.{u})) = weakSaturation.{u} J)
    (B : SmallSimplicialCategory.{u}) :
    ∃ M : ModelCategory (MarkedSimplicialPresheafDiagram B), letI := M
      HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B ∧
      weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B ∧
      fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B := by
  obtain ⟨M, hC', hW', J', hSmall, hJ'⟩ := exists_absoluteMarkedModelCategory_of_pointSlice hC hW J hJ
  let := M
  let := hSmall
  exact exists_projectiveMarkedDiagramModelCategory_of_absolute hC' hW' J' hJ'

end

end HigherToposTheory.MarkedSSet
