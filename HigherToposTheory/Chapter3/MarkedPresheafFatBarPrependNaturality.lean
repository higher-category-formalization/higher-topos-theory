module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependChain
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependChain
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderWeight
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  {d : SimplexCategoryᵒᵖ} {n : ℕ}

local notation "C" => MarkedBarEvaluationCategory F x d

private theorem fatBarPrependChain_label_zero_succ (a : ComposableArrows C n) (i : Fin (n + 1)) :
    let := homCategoryAtDegree B d
    (barEvaluationLabels F x d).map ((fatBarPrependChain F x a).map (homOfLE (Fin.zero_le i.succ))) =
      (a.obj i).2.arrow := by
  let E := barEvaluationLabels F x d
  let S := markedBarEvaluationContract F x d
  let N := markedBarEvaluationCounit F x d
  let := homCategoryAtDegree B d
  let k := homOfLE (Fin.zero_le i)
  have h := congrArg E.map (fatBarPrependChain_map_zero_succ F x a i)
  rw [E.map_comp, E.map_comp, eqToHom_map] at h
  change _ ≫ eqToHom rfl = E.map (N.app a.left) ≫ E.map (a.map k) at h
  simp only [eqToHom_refl, Category.comp_id] at h
  have hn := congrArg E.map (N.naturality (a.map k))
  rw [E.map_comp, E.map_comp] at hn
  change E.map (S.map (a.map k)) ≫ E.map (N.app (a.obj i)) =
    E.map (N.app a.left) ≫ E.map (a.map k) at hn
  have hS : E.map (S.map (a.map k)) = 𝟙 x :=
    barEvaluationContractMap_label F x d (a.map k)
  rw [hS] at hn
  exact h.trans (hn.symm.trans (Category.id_comp (E.map (N.app (a.obj i)))))

private abbrev onOrdinal {p q : SemiSimplexCategory} (k : p ⟶ q) :=
  (SimplexCategory.toCat.map (SemiSimplexCategory.toSimplexCategory.map k)).toFunctor

private theorem onOrdinal_obj {p q : SemiSimplexCategory} (k : p ⟶ q) (i : Fin (p.len + 1)) :
    (onOrdinal k).obj i = SemiSimplexCategory.homEquiv k i := rfl

private theorem fatBarPrependChain_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q)
    (a : ComposableArrows C q.len) :
    fatBarPrependChain F x (onOrdinal k ⋙ a) =
      onOrdinal (fatBarPrependOperator k) ⋙ fatBarPrependChain F x a := by
  let b : ComposableArrows C p.len := onOrdinal k ⋙ a
  let L := fatBarPrependChain F x b
  let R := onOrdinal (fatBarPrependOperator k) ⋙ fatBarPrependChain F x a
  let j : Fin (q.len + 1) := SemiSimplexCategory.homEquiv k 0
  have hj : (a.obj j).1 = (a.obj 0).1 :=
    (horizontalEvaluationIndex_eq F x (a.map (homOfLE (Fin.zero_le j)))).symm
  have h : ∀ i, L.obj i = R.obj i := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change (markedBarEvaluationContract F x d).obj (a.obj j) =
        (markedBarEvaluationContract F x d).obj (a.obj 0)
      change (⟨(a.obj j).1, MarkedBarEvaluationFiber.identityFactorization F x d (a.obj j).1⟩ : C) =
        ⟨(a.obj 0).1, MarkedBarEvaluationFiber.identityFactorization F x d (a.obj 0).1⟩
      exact congrArg (fun z ↦ (⟨z, MarkedBarEvaluationFiber.identityFactorization F x d z⟩ : C)) hj
    | succ i =>
      change (a.obj (SemiSimplexCategory.homEquiv k i)) =
        (fatBarPrependChain F x a).obj (SemiSimplexCategory.homEquiv (fatBarPrependOperator k) i.succ)
      rw [fatBarPrependOperator_succ, fatBarPrependChain_obj_succ]
  change L = R
  refine CategoryTheory.Functor.ext h (fun i j f ↦ ?_)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      rw [show f = 𝟙 0 from Subsingleton.elim _ _, L.map_id, R.map_id]
      exact ((congrArg (eqToHom (h 0) ≫ ·) (Category.id_comp (eqToHom (h 0).symm))).trans
        (eqToHom_trans (h 0) (h 0).symm)).symm
    | succ j =>
      rcases j with ⟨j, hj⟩
      let j' : Fin (p.len + 1) := ⟨j, hj⟩
      let f' := homOfLE (Fin.zero_le j'.succ)
      have hf : f = f' := Subsingleton.elim _ _
      subst f
      let E := barEvaluationLabels F x d
      let := homCategoryAtDegree B d
      apply E.map_injective
      rw [E.map_comp, E.map_comp, eqToHom_map, eqToHom_map]
      change E.map (L.map f') = eqToHom rfl ≫ E.map (R.map f') ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hL := fatBarPrependChain_label_zero_succ F x b j'
      have hR := fatBarPrependChain_label_zero_succ F x a (SemiSimplexCategory.homEquiv k j')
      exact hL.trans hR.symm
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_le_of_gt (Fin.succ_pos i) (leOfHom f)).elim
    | succ j =>
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      change a.map _ = eqToHom rfl ≫ a.map _ ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- Prepending the initial factorization on a restricted horizontal
simplex agrees with restricting the prepended chain along the extended
injective operator. -/
theorem fatBarPrependValue_naturality {p q : SemiSimplexCategory} (k : p ⟶ q) :
    markedBarHorizontalEvaluationMapMarked F x (SemiSimplexCategory.toSimplexCategory.map k).op ≫
      fatBarPrependValue F x p =
    fatBarPrependValue F x q ≫ markedBarHorizontalEvaluationMapMarked F x
      (SemiSimplexCategory.toSimplexCategory.map (fatBarPrependOperator k)).op := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  exact fatBarPrependChain_horizontal F x k a

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
