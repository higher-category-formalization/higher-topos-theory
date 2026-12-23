module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

private def fatBarIdentityValueUnderlying :
    (F.value x).obj ⟶ markedBarHorizontalEvaluation F x (op ⦋0⦌) where
  app d := ↾fun a ↦ (Functor.const (Fin 1)).obj
    ⟨a, MarkedBarEvaluationFiber.identityFactorization F x d a⟩
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    let T := markedBarEvaluationDegreeMap F x k
    let P := markedBarEvaluationIdentity F x d
    let Q := markedBarEvaluationIdentity F x e
    let Z := F.diagram.presheaf.value x
    let U := (typeToCat.map (Z.map k)).toFunctor
    have h : U ⋙ Q = P ⋙ T :=
      congrArg Cat.Hom.toFunctor ((markedBarEvaluationCategoryIdentity F x).naturality k)
    let v : Discrete (Z.obj d) := Discrete.mk a
    let G := (Functor.const (Fin 1)).obj v
    change G ⋙ U ⋙ Q = (G ⋙ P) ⋙ T
    exact congrArg (G ⋙ ·) h

/-- The original marked identity factorization as the distinguished
vertex in horizontal degree zero. -/
def fatBarIdentityValue : F.value x ⟶ markedBarHorizontalEvaluationMarked F x (op ⦋0⦌) where
  hom := fatBarIdentityValueUnderlying F x
  map_mem {e} he := by
    change SSet.yonedaEquiv.symm
        (horizontalFinalFactorization F x (op ⦋0⦌) (e ≫ fatBarIdentityValueUnderlying F x)).2.value ∈
      F.marked (horizontalFinalFactorization F x (op ⦋0⦌) (e ≫ fatBarIdentityValueUnderlying F x)).2.label
    unfold horizontalFinalFactorization
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ∈ (F.value x).marked
    rwa [Equiv.symm_apply_apply]

private theorem fatBarIdentityValue_augmentation :
    fatBarIdentityValue F x ≫ markedBarHorizontalAugmentationValueMarked F x (op ⦋0⦌) =
      𝟙 (F.value x) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  rfl

private def fatBarZeroWeight : F.value x ⟶ MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) where
  hom := {
    app _ := ↾fun _ ↦ SSet.stdSimplex.objMk (OrderHom.const _ 0)
    naturality _ _ _ := rfl }
  map_mem _ := trivial

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
