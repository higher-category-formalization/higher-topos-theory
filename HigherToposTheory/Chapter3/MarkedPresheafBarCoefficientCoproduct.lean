module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarPointwiseChains

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B) (n : ℕ)

/-- Evaluate the original free bar degree by its marked coproduct of
coefficient chains and include each summand in the original horizontal bar. -/
def markedBarCoefficientComparison :
    (∐ markedEvaluatedBarChain F x n) ⟶ markedBarHorizontalEvaluationMarked F x (op ⦋n⦌) :=
  Sigma.desc (markedBarCoefficientInclusion F x n)

private def coefficientEvaluationFunctor (d : SimplexCategoryᵒᵖ) : MarkedSSet.{u} ⥤ Type u :=
  MarkedSSet.forget.{u} ⋙ (CategoryTheory.evaluation _ _).obj d

private instance : MarkedSSet.forget.{u}.IsLeftAdjoint := MarkedSSet.sharpAdjunction.isLeftAdjoint

private instance (d : SimplexCategoryᵒᵖ) : PreservesColimits (coefficientEvaluationFunctor.{u} d) := by
  unfold coefficientEvaluationFunctor
  infer_instance

private def coefficientCoproductEvaluationIso (d : SimplexCategoryᵒᵖ) :
    (coefficientEvaluationFunctor d).obj (∐ markedEvaluatedBarChain F x n) ≅
      Σ b : Fin (n + 1) → B, (markedEvaluatedBarChain F x n b).obj.obj d :=
  (PreservesCoproduct.iso _ _).trans (Types.coproductIso _)

private theorem coefficientCoproductEvaluationIso_inv_ι (d : SimplexCategoryᵒᵖ)
    (b : Fin (n + 1) → B) :
    (↾fun a ↦ ⟨b, a⟩ : (markedEvaluatedBarChain F x n b).obj.obj d ⟶ _) ≫
        (coefficientCoproductEvaluationIso F x n d).inv =
      (coefficientEvaluationFunctor d).map (Sigma.ι (markedEvaluatedBarChain F x n) b) := by
  let E := coefficientEvaluationFunctor.{u} d
  let A := markedEvaluatedBarChain F x n
  let c := Types.coproductIso (fun b ↦ E.obj (A b))
  change (↾fun a ↦ ⟨b, a⟩ : E.obj (A b) ⟶ _) ≫ c.inv ≫ (PreservesCoproduct.iso E A).inv =
    E.map (Sigma.ι A b)
  let j : E.obj (A b) ⟶ (Σ b : Fin (n + 1) → B, E.obj (A b)) := ↾fun a ↦ ⟨b, a⟩
  have h : j ≫ c.inv = Sigma.ι (fun b ↦ E.obj (A b)) b :=
    Types.coproductIso_mk_comp_inv (fun b ↦ E.obj (A b)) b
  calc
    _ = (j ≫ c.inv) ≫ (PreservesCoproduct.iso E A).inv := (Category.assoc _ _ _).symm
    _ = Sigma.ι (fun b ↦ E.obj (A b)) b ≫ (PreservesCoproduct.iso E A).inv :=
      congrArg (· ≫ (PreservesCoproduct.iso E A).inv) h
    _ = E.map (Sigma.ι A b) := ι_comp_sigmaComparison E A b

private theorem coefficientCoproductComparison_eval (d : SimplexCategoryᵒᵖ)
    (b : Fin (n + 1) → B) (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    (markedBarCoefficientComparison F x n).hom.app d ((coefficientCoproductEvaluationIso F x n d).inv ⟨b, a⟩) =
      (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation := by
  let E := coefficientEvaluationFunctor.{u} d
  let j : E.obj (markedEvaluatedBarChain F x n b) ⟶
      (Σ b : Fin (n + 1) → B, E.obj (markedEvaluatedBarChain F x n b)) := ↾fun a ↦ ⟨b, a⟩
  let q := markedBarCoefficientComparison F x n
  let h := markedBarCoefficientInclusion F x n b
  have w : (j ≫ (coefficientCoproductEvaluationIso F x n d).inv) ≫ E.map q = E.map h := by
    exact (congrArg (· ≫ E.map q) (coefficientCoproductEvaluationIso_inv_ι F x n d b)).trans
      ((E.map_comp _ q).symm.trans
        (congrArg E.map (Sigma.ι_comp_desc (markedBarCoefficientInclusion F x n) b)))
  exact ConcreteCategory.congr_hom w a

private theorem markedBarCoefficientComparison_hom_isIso :
    IsIso (markedBarCoefficientComparison F x n).hom := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  let E := coefficientEvaluationFunctor.{u} d
  let c := coefficientCoproductEvaluationIso F x n d
  let e := (markedBarEvaluationNativeChainEquiv (F := F) (x := x) (d := d) (n := n)).trans
    (markedBarNativeChainCoefficientEquiv d n F x)
  have h : c.inv ≫ (markedBarCoefficientComparison F x n).hom.app d = e.symm.toIso.hom := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, a⟩
    change (markedBarCoefficientComparison F x n).hom.app d (c.inv ⟨b, a⟩) = e.symm ⟨b, a⟩
    rw [coefficientCoproductComparison_eval]
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change markedBarNativeChainCoefficientEquiv d n F x
      (markedBarNativeChainOfEvaluation (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation) = ⟨b, a⟩
    rw [MarkedBarNativeChain.ofEvaluation_toEvaluation]
    exact markedBarNativeChainOfCoefficient_decode d n F x b a
  have : IsIso (c.inv ≫ (markedBarCoefficientComparison F x n).hom.app d) :=
    h.symm ▸ inferInstanceAs (IsIso e.symm.toIso.hom)
  exact IsIso.of_isIso_comp_left c.inv _

/-- The actual marked comparison with the free evaluated degree is an
isomorphism on underlying simplicial sets. -/
def markedBarCoefficientComparisonUnderlyingIso :
    (∐ markedEvaluatedBarChain F x n).obj ≅ (markedBarHorizontalEvaluationMarked F x (op ⦋n⦌)).obj := by
  let := markedBarCoefficientComparison_hom_isIso F x n
  exact asIso (markedBarCoefficientComparison F x n).hom


private theorem markedBarCoefficientInclusion_image {d : SimplexCategoryᵒᵖ}
    (a : (markedBarHorizontalEvaluation F x (op ⦋n⦌)).obj d) :
    ∃ (b : Fin (n + 1) → B) (u : (markedEvaluatedBarChain F x n b).obj.obj d),
      (markedBarCoefficientInclusion F x n b).hom.app d u = a := by
  let g := (markedBarEvaluationNativeChainEquiv (F := F) (x := x) (d := d) (n := n)).trans
    (markedBarNativeChainCoefficientEquiv d n F x)
  let t := g a
  refine ⟨t.1, t.2, ?_⟩
  let c := markedBarNativeChainOfCoefficient d n F x t.1 t.2
  change c.toEvaluation = a
  apply g.injective
  change markedBarNativeChainCoefficientEquiv d n F x
    (markedBarNativeChainOfEvaluation c.toEvaluation) = t
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation]
  exact markedBarNativeChainOfCoefficient_decode d n F x t.1 t.2

private theorem markedBarCoefficientComparison_preservesMarkedInverse
    (e : (Δ[1] : SSet.{u}) ⟶ (markedBarHorizontalEvaluationMarked F x (op ⦋n⦌)).obj)
    (he : e ∈ (markedBarHorizontalEvaluationMarked F x (op ⦋n⦌)).marked) :
    e ≫ (markedBarCoefficientComparisonUnderlyingIso F x n).inv ∈
      (∐ markedEvaluatedBarChain F x n).marked := by
  let c := markedBarCoefficientComparisonUnderlyingIso F x n
  let q := markedBarCoefficientComparison F x n
  obtain ⟨b, a, h⟩ := markedBarCoefficientInclusion_image F x n (SSet.yonedaEquiv e)
  let g := markedBarCoefficientInclusion F x n b
  let j := Sigma.ι (markedEvaluatedBarChain F x n) b
  let e' : (Δ[1] : SSet.{u}) ⟶ (markedEvaluatedBarChain F x n b).obj := SSet.yonedaEquiv.symm a
  have h' : e' ≫ g.hom = e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change g.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm a)) = SSet.yonedaEquiv e
    rw [Equiv.apply_symm_apply]
    exact h
  have hh : e' ∈ (markedEvaluatedBarChain F x n b).marked := by
    apply (markedBarCoefficientInclusion_mem_iff F x n b e').1
    change e' ≫ g.hom ∈ _
    rw [h']
    exact he
  have w : e ≫ c.inv = e' ≫ j.hom := by
    apply (cancel_mono c.hom).1
    rw [Category.assoc, c.inv_hom_id, Category.comp_id, Category.assoc]
    change e = e' ≫ j.hom ≫ q.hom
    have hc := congrArg MarkedSSet.Hom.hom (Sigma.ι_comp_desc (markedBarCoefficientInclusion F x n) b)
    change (j ≫ q).hom = g.hom at hc
    rw [MarkedSSet.comp_hom] at hc
    exact h'.symm.trans (congrArg (e' ≫ ·) hc.symm)
  exact w.symm ▸ j.map_mem hh

/-- The original evaluated horizontal bar degree is the marked coproduct
of the actual marked free coefficients. -/
def markedBarCoefficientComparisonIso :
    (∐ markedEvaluatedBarChain F x n) ≅ markedBarHorizontalEvaluationMarked F x (op ⦋n⦌) where
  hom := markedBarCoefficientComparison F x n
  inv := ⟨(markedBarCoefficientComparisonUnderlyingIso F x n).inv,
    fun he ↦ markedBarCoefficientComparison_preservesMarkedInverse F x n _ he⟩
  hom_inv_id := MarkedSSet.hom_ext (markedBarCoefficientComparisonUnderlyingIso F x n).hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext (markedBarCoefficientComparisonUnderlyingIso F x n).inv_hom_id

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
