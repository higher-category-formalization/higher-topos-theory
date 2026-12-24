module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderWeight
public import HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderWeight
import all HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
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
  {d e : SimplexCategoryᵒᵖ} {n : ℕ}

local notation "C" => MarkedBarEvaluationCategory F x d

/-- Insert the original identity factorization using the original
degreewise bar counit. -/
def fatBarPrependChain (a : ComposableArrows C n) : ComposableArrows C (n + 1) :=
  a.precomp ((markedBarEvaluationCounit F x d).app a.left)

private theorem fatBarPrependChain_obj_zero (a : ComposableArrows C n) :
    (fatBarPrependChain F x a).obj 0 = (markedBarEvaluationContract F x d).obj a.left := rfl

private theorem fatBarPrependChain_obj_succ (a : ComposableArrows C n) (i : Fin (n + 1)) :
    (fatBarPrependChain F x a).obj i.succ = a.obj i := by
  cases i
  rfl

private theorem fatBarPrependChain_map_zero_succ (a : ComposableArrows C n) (i : Fin (n + 1)) :
    (fatBarPrependChain F x a).map (homOfLE (Fin.zero_le i.succ)) ≫
      eqToHom (fatBarPrependChain_obj_succ F x a i) =
    (markedBarEvaluationCounit F x d).app a.left ≫ a.map (homOfLE (Fin.zero_le i)) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero =>
    change (markedBarEvaluationCounit F x d).app a.left ≫ eqToHom rfl =
      (markedBarEvaluationCounit F x d).app a.left ≫ a.map (𝟙 (0 : Fin (n + 1)))
    simp only [eqToHom_refl, Category.comp_id]
    exact ((congrArg ((markedBarEvaluationCounit F x d).app a.left ≫ ·) (a.map_id 0)).trans
      (Category.comp_id _)).symm
  | succ i =>
    change ((markedBarEvaluationCounit F x d).app a.left ≫ a.map _) ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]

private theorem fatBarPrependChain_map_succ_succ (a : ComposableArrows C n)
    {i j : Fin (n + 1)} (k : i.succ ⟶ j.succ) :
    (fatBarPrependChain F x a).map k ≫ eqToHom (fatBarPrependChain_obj_succ F x a j) =
      eqToHom (fatBarPrependChain_obj_succ F x a i) ≫ a.map (homOfLE (Fin.succ_le_succ_iff.mp (leOfHom k))) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change a.map _ ≫ eqToHom rfl = eqToHom rfl ≫ a.map _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem fatBarPrependChain_vertical (k : d ⟶ e) (a : ComposableArrows C n) :
    fatBarPrependChain F x a ⋙ markedBarEvaluationDegreeMap F x k =
      fatBarPrependChain F x (a ⋙ markedBarEvaluationDegreeMap F x k) := by
  let T := markedBarEvaluationDegreeMap F x k
  let a' : ComposableArrows (MarkedBarEvaluationCategory F x e) n := a ⋙ T
  let S := markedBarEvaluationContract F x d
  let S' := markedBarEvaluationContract F x e
  let N := markedBarEvaluationCounit F x d
  let N' := markedBarEvaluationCounit F x e
  let h0 : T.obj (S.obj a.left) = S'.obj a'.left :=
    CategoryTheory.Functor.congr_obj (markedBarEvaluationContract_naturality F x k) a.left
  have h : ∀ i,
      (fatBarPrependChain F x a ⋙ T).obj i = (fatBarPrependChain F x a').obj i := by
    intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i =>
      rw [Functor.comp_obj, fatBarPrependChain_obj_succ, fatBarPrependChain_obj_succ]
      rfl
  refine CategoryTheory.Functor.ext h (fun i j f ↦ ?_)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      let L := fatBarPrependChain F x a ⋙ T
      let R := fatBarPrependChain F x a'
      change L.map f = eqToHom (h 0) ≫ R.map f ≫ eqToHom (h 0).symm
      rw [show f = 𝟙 0 from Subsingleton.elim _ _, L.map_id, R.map_id]
      exact ((congrArg (eqToHom (h 0) ≫ ·) (Category.id_comp (eqToHom (h 0).symm))).trans
        (eqToHom_trans (h 0) (h 0).symm)).symm
    | succ j =>
      have hf : f = homOfLE (Fin.zero_le j.succ) := Subsingleton.elim _ _
      subst f
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
        change T.map (N.app a.left) = eqToHom h0 ≫ N'.app a'.left ≫ eqToHom rfl
        rw [eqToHom_refl, Category.comp_id]
        exact markedBarEvaluationCounit_naturality_app F x k a.left
      | succ j =>
        change T.map (N.app a.left ≫ a.map _) =
          eqToHom h0 ≫ (N'.app a'.left ≫ T.map (a.map _)) ≫ eqToHom rfl
        rw [eqToHom_refl, Category.comp_id, T.map_comp, ← Category.assoc]
        exact congrArg (· ≫ T.map (a.map _)) (markedBarEvaluationCounit_naturality_app F x k a.left)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_le_of_gt (Fin.succ_pos i) (leOfHom f)).elim
    | succ j =>
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      change T.map (a.map _) = eqToHom rfl ≫ T.map (a.map _) ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The marked extra degeneracy of the actual evaluated bar prepends
the identity factorization, leaving the final marked coefficient fixed. -/
def fatBarPrependValue (q : SemiSimplexCategory) :
    markedBarHorizontalEvaluationMarked F x (op ⦋q.len⦌) ⟶
      markedBarHorizontalEvaluationMarked F x (op ⦋q.len + 1⦌) where
  hom := {
    app _ := ↾fun a ↦ fatBarPrependChain F x a
    naturality _ _ k := by
      apply ConcreteCategory.hom_ext
      intro a
      exact (fatBarPrependChain_vertical F x k a).symm }
  map_mem {e} he := by
    let a : hChain F x (op ⦋q.len⦌) (op ⦋1⦌) := SSet.yonedaEquiv e
    change SSet.yonedaEquiv.symm (horizontalFinalFactorization F x (op ⦋q.len + 1⦌) _).2.value ∈
      F.marked (horizontalFinalFactorization F x (op ⦋q.len + 1⦌) _).2.label
    unfold horizontalFinalFactorization
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm ((fatBarPrependChain F x a).obj (Fin.last (q.len + 1))).2.value ∈
      F.marked ((fatBarPrependChain F x a).obj (Fin.last (q.len + 1))).2.label
    rw [← Fin.succ_last, fatBarPrependChain_obj_succ]
    exact he

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
