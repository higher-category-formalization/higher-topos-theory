module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

local instance (B : SmallSimplicialCategory.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram B) :=
  hasLimitsOfShape_of_markedValues

private abbrev pointSt (A : MarkedSSet.{u}) := (st basePoint).obj (pointProbe.obj A)

private def pointParameterComparison (A : MarkedSSet.{u}) :
    pointSt A ⟶ constant A :=
  pointEval.preimage (pointStraighteningIso.hom.app A ≫ markedPointStraighteningComparison A)

private theorem absolute_pointParameterComparison_component (A : MarkedSSet.{u})
    (b : coherentRealization.obj basePoint) :
    absoluteCartesianEquivalences (component (pointParameterComparison A) b) := by
  rw [pointObject_unique b]
  change absoluteCartesianEquivalences (pointEval.map (pointParameterComparison A))
  rw [pointParameterComparison, Functor.map_preimage]
  exact absoluteCartesianEquivalences.comp_mem _ _ (absolute_mem_of_iso _)
    (markedPointStraighteningComparison_cartesianEquivalence A)

/-- The constant marked diagram supplied by a parameter over the point. -/
def markedConstantParameter (S : SSet.{u}) (A : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (coherentRealization.obj S) :=
  (restrict (collapse S)).obj (constant A)

private def markedConstantParameterValueIso (A : MarkedSSet.{u}) (b : coherentRealization.obj S) :
    (markedConstantParameter S A).value b ≅ A :=
  (restrictionEvaluationIso (collapse S) b).app (constant A)

private abbrev parameterComparison (A : MarkedSSet.{u}) :=
  (restrict (collapse S)).map (pointParameterComparison A)

private theorem absolute_parameterComparison_component (A : MarkedSSet.{u})
    (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences (component (parameterComparison (S := S) A) b) := by
  let e := restrictionEvaluationIso (collapse S) b
  let f := pointParameterComparison A
  exact (iff_of_square absoluteCartesianEquivalences (absolute_mem_of_iso (e.hom.app _))
    (absolute_mem_of_iso (e.hom.app _)) (e.hom.naturality f)).2
    (absolute_pointParameterComparison_component A ((collapse S).obj b))

/-- The tensor comparison to the product of the constant marked parameter
and the actual straightening, induced by the two projections. -/
def markedStraighteningTensorComparison (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))).obj
      ((markedAttachmentProduct A).obj X)) ⟶
      markedConstantParameter S A ⨯ ((coherentMarkedStraighteningFunctor (𝟙 _)).obj X) :=
  Limits.prod.lift (first A X ≫ parameterComparison A) ((st S).map (second A X))

private def markedParameterProdValueIso (A : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) (b : coherentRealization.obj S) :
    (markedConstantParameter S A ⨯ F).value b ≅ (markedConstantParameter S A).value b ⊗ F.value b := by
  let : PreservesLimits (evaluate b) := (freeMarkedEvaluationAdjunction b).rightAdjoint_preservesLimits
  exact IsLimit.conePointUniqueUpToIso
    (isLimitOfHasBinaryProductOfPreservesLimit (evaluate b) (markedConstantParameter S A) F)
    (tensorProductIsBinaryProduct _ _)

private theorem markedParameterProdValueIso_fst (A : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) (b : coherentRealization.obj S) :
    (markedParameterProdValueIso A F b).hom ≫ fst _ _ =
    (evaluate b).map (Limits.prod.fst : markedConstantParameter S A ⨯ F ⟶ _) :=
  by
    let : PreservesLimits (evaluate b) := (freeMarkedEvaluationAdjunction b).rightAdjoint_preservesLimits
    exact IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitOfHasBinaryProductOfPreservesLimit (evaluate b) (markedConstantParameter S A) F)
      (tensorProductIsBinaryProduct _ _) (⟨WalkingPair.left⟩ : Discrete WalkingPair)

private theorem markedParameterProdValueIso_snd (A : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) (b : coherentRealization.obj S) :
    (markedParameterProdValueIso A F b).hom ≫ snd _ _ =
    (evaluate b).map (Limits.prod.snd : markedConstantParameter S A ⨯ F ⟶ _) :=
  by
    let : PreservesLimits (evaluate b) := (freeMarkedEvaluationAdjunction b).rightAdjoint_preservesLimits
    exact IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitOfHasBinaryProductOfPreservesLimit (evaluate b) (markedConstantParameter S A) F)
      (tensorProductIsBinaryProduct _ _) (⟨WalkingPair.right⟩ : Discrete WalkingPair)

private theorem markedStraighteningTensorComparison_component (A : MarkedSSet.{u})
    (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    component (markedStraighteningTensorComparison A X) b ≫
      (markedParameterProdValueIso A ((st S).obj X) b).hom =
      markedStraighteningAttachmentProductComparison A X b ≫
        (component (parameterComparison (S := S) A) b ▷ ((st S).obj X).value b) := by
  let p := markedStraighteningTensorComparison A X
  let E := evaluate b
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, markedParameterProdValueIso_fst]
    change E.map p ≫ E.map Limits.prod.fst = _
    rw [← E.map_comp]
    have h : p ≫ Limits.prod.fst = first A X ≫ parameterComparison A := Limits.prod.lift_fst _ _
    rw [h, E.map_comp, Category.assoc, whiskerRight_fst, ← Category.assoc]
    change _ = (lift _ _ ≫ fst _ _) ≫ _
    rw [lift_fst]
    rfl
  · rw [Category.assoc, markedParameterProdValueIso_snd]
    change E.map p ≫ E.map Limits.prod.snd = _
    rw [← E.map_comp]
    have h : p ≫ Limits.prod.snd = (st S).map (second A X) := Limits.prod.lift_snd _ _
    rw [h, Category.assoc]
    let U := ((restrict (collapse S)).obj (pointSt A)).value b
    let V := ((restrict (collapse S)).obj (constant A)).value b
    let Z := ((st S).obj X).value b
    let q : U ⟶ V := component (parameterComparison (S := S) A) b
    let c := ((st S).obj ((markedAttachmentProduct A).obj X)).value b
    let k : c ⟶ U ⊗ Z := markedStraighteningAttachmentProductComparison A X b
    let t : c ⟶ Z := E.map ((st S).map (second A X))
    change t = k ≫ (q ▷ Z ≫ snd V Z)
    calc
      t = k ≫ snd U Z := (lift_snd _ _).symm
      _ = k ≫ (q ▷ Z ≫ snd V Z) :=
        congrArg (fun s : U ⊗ Z ⟶ Z ↦ k ≫ s) (whiskerRight_snd q Z).symm

/-- HTT Corollary 3.2.1.15 for the original marked diagram comparison,
with the diagram tensor represented by its product with the constant parameter. -/
theorem projectiveWeakEquivalences_markedStraighteningTensorComparison
    (K : SSet.{u}) (X : MarkedSSetOver S) :
    projectiveWeakEquivalences (coherentRealization.obj S)
      (markedStraighteningTensorComparison (sharp.obj K) X) := by
  intro b
  let A := sharp.obj K
  let W := absoluteCartesianEquivalences.{u}
  let e := markedParameterProdValueIso A ((st S).obj X) b
  have h₁ : W (markedStraighteningAttachmentProductComparison A X b) :=
    absoluteCartesianEquivalences_markedStraighteningSharpParameter K X b
  have h₂ : W (component (parameterComparison (S := S) A) b ▷ ((st S).obj X).value b) :=
    absolute_whiskerRight_parameter _ (absolute_parameterComparison_component A b) _
  exact W.of_postcomp _ _ (absolute_mem_of_iso e.hom)
    ((markedStraighteningTensorComparison_component A X b).symm ▸ W.comp_mem _ _ h₁ h₂)

end

end HigherToposTheory
