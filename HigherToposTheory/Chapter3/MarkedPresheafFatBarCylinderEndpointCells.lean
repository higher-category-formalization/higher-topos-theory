module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinder
public import HigherToposTheory.Chapter3.MarkedPresheafBarSharpContraction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderWeight
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependChain
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarIdentityCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarSharpContraction
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  (q : SemiSimplexCategory)

private def fatBarTail : q ⟶ succObj q :=
  SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb (q.len + 1))

private def fatBarHead : ⦋0⦌ₛ ⟶ succObj q :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ ↦ 0)
    (fun a b h ↦ by
      have hb := b.isLt
      change b.val < 1 at hb
      change a.val < b.val at h
      omega))

private theorem fatBarPrependValue_tail :
    fatBarPrependValue F x q ≫ cellDegreeMap F x (fatBarTail q) = 𝟙 (cellDegree F x q) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change (fatBarPrependChain F x a).δ₀ = a
  exact ComposableArrows.precomp_δ₀ _ _

private theorem fatBarPrependValue_head :
    fatBarPrependValue F x q ≫ cellDegreeMap F x (fatBarHead q) =
      markedBarHorizontalAugmentationValueMarked F x (op ⦋q.len⦌) ≫ fatBarIdentityValue F x := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let a' : hChain F x (op ⦋q.len⦌) d := a
  let b := (⟨(a'.obj 0).1, MarkedBarEvaluationFiber.identityFactorization F x d (a'.obj 0).1⟩ :
    MarkedBarEvaluationCategory F x d)
  let t : ComposableArrows (MarkedBarEvaluationCategory F x d) 0 :=
    (SimplexCategory.toCat.map (SemiSimplexCategory.toSimplexCategory.map (fatBarHead q))).toFunctor ⋙
      fatBarPrependChain F x a'
  change t = (Functor.const (Fin 1)).obj b
  have h : ∀ i, t.obj i = b := fun _ ↦ rfl
  refine CategoryTheory.Functor.ext h (fun i j f ↦ ?_)
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst i
  subst j
  rw [show f = 𝟙 0 from Subsingleton.elim _ _, t.map_id]
  exact ((congrArg (eqToHom (h 0) ≫ ·) (Category.id_comp (eqToHom (h 0).symm))).trans
    (eqToHom_trans (h 0) (h 0).symm)).symm

private def fatBarCellZeroWeight :
    cellWeight q ⊗ cellDegree F x q ⟶ cellWeight ⦋0⦌ₛ :=
  snd _ _ ≫ markedBarHorizontalAugmentationValueMarked F x (op ⦋q.len⦌) ≫ fatBarZeroWeight F x

private theorem fatBarCylinderParameterAndValue_endpoint_one :
    sharpIntervalVertex (cellWeight q ⊗ cellDegree F x q) 1 ≫ fatBarCylinderParameterAndValue F x q q =
      (cellWeight q ◁ fatBarPrependValue F x q) ≫ cellWeightMap (fatBarTail q) ▷ cellDegree F x (succObj q) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a⟩
  let s : (Δ[1] : SSet.{u}).obj d := SSet.stdSimplex.objMk (OrderHom.const _ 1)
  change (fatBarCylinderParameter s t, fatBarPrependChain F x a) =
    ((cellWeightMap (fatBarTail q)).hom.app d t, fatBarPrependChain F x a)
  rfl

private theorem fatBarCylinderParameterAndValue_endpoint_zero :
    sharpIntervalVertex (cellWeight q ⊗ cellDegree F x q) 0 ≫ fatBarCylinderParameterAndValue F x q q =
      lift (fatBarCellZeroWeight F x q) (snd _ _ ≫ fatBarPrependValue F x q) ≫
        cellWeightMap (fatBarHead q) ▷ cellDegree F x (succObj q) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a⟩
  let s : (Δ[1] : SSet.{u}).obj d := SSet.stdSimplex.objMk (OrderHom.const _ 0)
  change (fatBarCylinderParameter s t, fatBarPrependChain F x a) =
    (SSet.stdSimplex.objMk (OrderHom.const _ 0), fatBarPrependChain F x a)
  rfl

private theorem sharpIntervalVertex_naturality {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    f ≫ sharpIntervalVertex Y i = sharpIntervalVertex X i ≫ fatBarInterval ◁ f := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
