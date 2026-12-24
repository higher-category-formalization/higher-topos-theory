module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.MarkedSharpSliceParameterHomotopy
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing

section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem hasLiftingProperty_of_parameterEquiv {C D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) {Y Z : C} {U V : D} (g : Y ⟶ Z) (f : U ⟶ V)
    (E : ∀ K, (K ⟶ Y) ≃ (P.obj K ⟶ U))
    (F : ∀ K, (K ⟶ Z) ≃ (P.obj K ⟶ V))
    {K L : C} (j : K ⟶ L)
    (hE : ∀ a : L ⟶ Y, E K (j ≫ a) = P.map j ≫ E L a)
    (hF : ∀ b : L ⟶ Z, F K (j ≫ b) = P.map j ≫ F L b)
    (h₀ : ∀ a : K ⟶ Y, F K (a ≫ g) = E K a ≫ f)
    (h₁ : ∀ a : L ⟶ Y, F L (a ≫ g) = E L a ≫ f)
    (h : HasLiftingProperty (P.map j) f) :
    HasLiftingProperty j g := by
  refine ⟨fun {a b} s ↦ ?_⟩
  let d : CommSq (E K a) (P.map j) f (F L b) :=
    ⟨(h₀ a).symm.trans ((congrArg (F K) s.w).trans (hF b))⟩
  obtain ⟨lift⟩ := (h.sq_hasLift d).exists_lift
  let l := (E L).symm lift.l
  have hl : E L l = lift.l := Equiv.apply_symm_apply _ _
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (E K).injective
    exact (hE l).trans ((congrArg (P.map j ≫ ·) hl).trans lift.fac_left)
  · apply (F L).injective
    exact (h₁ l).trans ((congrArg (· ≫ f) hl).trans lift.fac_right)

variable {S : SSet.{u}} (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S} (f : Y ⟶ Z)

private theorem sharpSliceParameterEquiv_postcomp {K : SSet.{u}}
    (a : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpSliceParameterEquiv X Z K (a ≫ sharpMapOverPostcomp X f) =
      sharpSliceParameterEquiv X Y K a ≫ f :=
  Over.OverMorphism.ext (sharpMapOverEquiv_postcomp X f a)

private theorem sharpSlicePointMap_postcomp (a : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpSlicePointMap X Z (a ≫ sharpMapOverPostcomp X f) = sharpSlicePointMap X Y a ≫ f := by
  rw [sharpSlicePointMap_eq, sharpSlicePointMap_eq, sharpSliceParameterEquiv_postcomp, Category.assoc]

/-- Postcomposition by an actual trivial fibration in the marked slice
has the right lifting property against every simplicial monomorphism. -/
private theorem rlp_monomorphisms_sharpMapOverPostcomp
    [ModelCategory (MarkedSSetOver S)]
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hf : trivialFibrations (MarkedSSetOver S) f) :
    (monomorphisms SSet.{u}).rlp (sharpMapOverPostcomp X f) := by
  intro K L j hj
  let P := markedSharpSliceParameter X
  let : Mono j := hj
  have hc : MarkedSSet.cofibrations (sharp.map j) := (MarkedSSet.cofibrations_iff _).2 inferInstance
  have hP : cofibrations (MarkedSSetOver S) (P.map j) :=
    hC.symm ▸ whiskerRight_cofibrations (sharp.map j) hc X.left
  let E := sharpSliceParameterEquiv X Y
  let F := sharpSliceParameterEquiv X Z
  have h : HasLiftingProperty (P.map j) f := hasLiftingProperty_of_wfs _ _ hP hf
  exact hasLiftingProperty_of_parameterEquiv P (sharpMapOverPostcomp X f) f E F j
    (sharpSliceParameterEquiv_natural X Y j) (sharpSliceParameterEquiv_natural X Z j)
    (sharpSliceParameterEquiv_postcomp X f) (sharpSliceParameterEquiv_postcomp X f) h

private theorem fibration_sharpMapOverPostcomp_of_trivialFibration
    [ModelCategory (MarkedSSetOver S)]
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hf : trivialFibrations (MarkedSSetOver S) f) :
    Fibration (sharpMapOverPostcomp X f) := by
  have h := rlp_monomorphisms_sharpMapOverPostcomp X f hC hf
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)

end
end HigherToposTheory
