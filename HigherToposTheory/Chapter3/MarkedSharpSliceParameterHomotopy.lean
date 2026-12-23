module

public import HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
public import HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
public import HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
import all HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
import all HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {S : SSet.{u}} (X Y : MarkedSSetOver S)

private def sharpSliceParameterEquiv (K : SSet.{u}) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃ ((markedSharpSliceParameter X).obj K ⟶ Y) :=
  (sharpMapOverEquiv K X Y).trans (sliceHomEquiv ((markedSharpSliceParameter X).obj K) Y)

private theorem sharpSliceParameterEquiv_natural {K L : SSet.{u}} (k : K ⟶ L)
    (a : L ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpSliceParameterEquiv X Y K (k ≫ a) =
      (markedSharpSliceParameter X).map k ≫ sharpSliceParameterEquiv X Y L a :=
  Over.OverMorphism.ext (sharpMapOverEquiv_comp k a)

/-- A homotopy between actual sharp mapping parameters is exactly
equality of the corresponding marked slice maps in the Cartesian
model localization. -/
private theorem sharpSliceParameterHomotopy_iff_localized
    [ModelCategory (MarkedSSetOver S)] [IsFibrant Y]
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hAll : ∀ Z : MarkedSSetOver S, IsCofibrant Z)
    (K : SSet.{u}) (a b : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    Nonempty (SSet.Homotopy a b) ↔
    (weakEquivalences (MarkedSSetOver S)).Q.map (sharpSliceParameterEquiv X Y K a) =
      (weakEquivalences (MarkedSSetOver S)).Q.map (sharpSliceParameterEquiv X Y K b) := by
  let T := markedSharpSliceParameter X
  let E := sharpSliceParameterEquiv X Y
  let : PreservesColimitsOfShape (Discrete WalkingPair) MarkedSSet.sharp.{u} := sharp_preservesColimitsOfShape
  let : PreservesColimits (markedAttachmentProductByParameter X) :=
    markedAttachmentProductByParameter_preservesColimits X
  let : PreservesColimitsOfShape (Discrete WalkingPair) T := inferInstance
  let : IsCofibrant (T.obj K) := hAll _
  have hc {K L : SSet.{u}} (g : K ⟶ L) (hg : Mono g) : cofibrations (MarkedSSetOver S) (T.map g) := by
    have hw : MarkedSSet.cofibrations (MarkedSSet.sharp.map g) := (MarkedSSet.cofibrations_iff _).2 hg
    exact hC.symm ▸ whiskerRight_cofibrations (MarkedSSet.sharp.map g) hw X.left
  have hp : WeakEquivalence (T.map (fst K Δ[1])) :=
    (weakEquivalence_iff _).2 (hW.symm ▸ cartesianEquivalence_markedSharpSliceProjection K X)
  let : (parameterCylinder T K hp).IsGood := parameterCylinder_isGood T hc K hp
  exact (parameterHomotopy_iff_leftHomotopy T E (fun k z ↦ sharpSliceParameterEquiv_natural X Y k z) K hp a b).trans
    (LeftHomotopyRel.iff_map_eq (weakEquivalences (MarkedSSetOver S)).Q _ _)

end
end HigherToposTheory
