module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  (d : SimplexCategoryᵒᵖ) (n : ℕ)

/-- A chain of original label simplices, with its original first arrow
out of the evaluation label and its original final coefficient value. -/
abbrev MarkedBarNativeChain :=
  Σ a : ComposableArrows (degreeCat B d) n,
    ((x ⟶[SSet.{u}] a.obj 0).obj d) × ((F.diagram.presheaf.value (a.obj (Fin.last n))).obj d)

variable {F x d n}

/-- Evaluating a chain remembers the original labels with its first arrow
and its last value. -/
def markedBarNativeChainOfEvaluation
    (a : ComposableArrows (MarkedBarEvaluationCategory F x d) n) : MarkedBarNativeChain F x d n :=
  ⟨a ⋙ barEvaluationLabels F x d, (a.obj 0).2.arrow, (a.obj (Fin.last n)).2.value⟩

namespace MarkedBarNativeChain

variable (a : MarkedBarNativeChain F x d n)

/-- The original label arrow between any two positions of the chain. -/
abbrev mapLE (i j : Fin (n + 1)) (h : i ≤ j) :
    ((show B from a.1.obj i) ⟶[SSet.{u}] (show B from a.1.obj j)).obj d :=
  a.1.map (homOfLE h)

private theorem mapLE_comp (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k) :
    barLabelComp (a.mapLE i j h) (a.mapLE j k h') = a.mapLE i k (h.trans h') :=
  (a.1.map_comp (homOfLE h) (homOfLE h')).symm.trans
    (congrArg a.1.map (Subsingleton.elim _ _))

/-- The resulting evaluated simplex is obtained by the original actions. -/
def augmentationValue : (F.diagram.presheaf.value x).obj d :=
  barValueAct F a.2.1 (barValueAct F (a.mapLE 0 (Fin.last n) (Fin.zero_le _)) a.2.2)

private def factorization (i : Fin (n + 1)) :
    MarkedBarEvaluationFiber F x d a.augmentationValue where
  label := a.1.obj i
  arrow := barLabelComp a.2.1 (a.mapLE 0 i (Fin.zero_le i))
  value := barValueAct F (a.mapLE i (Fin.last n) (Fin.le_last i)) a.2.2
  augmentation := by
    rw [MarkedBarEvaluationFiber.barAct_comp, ← MarkedBarEvaluationFiber.barAct_comp
      (a.mapLE 0 i (Fin.zero_le i)) (a.mapLE i (Fin.last n) (Fin.le_last i)), mapLE_comp]
    rfl

private def factorizationMap {i j : Fin (n + 1)} (h : i ≤ j) :
    a.factorization i ⟶ a.factorization j :=
  ⟨a.mapLE i j h, by
    change barLabelComp (barLabelComp a.2.1 (a.mapLE 0 i (Fin.zero_le i))) (a.mapLE i j h) =
      barLabelComp a.2.1 (a.mapLE 0 j (Fin.zero_le j))
    exact (@Category.assoc B (homCategoryAtDegree B d) x (a.1.obj 0) (a.1.obj i) (a.1.obj j)
      a.2.1 (a.mapLE 0 i (Fin.zero_le i)) (a.mapLE i j h)).trans
        (congrArg (barLabelComp a.2.1) (a.mapLE_comp 0 i j (Fin.zero_le i) h)),
  by
    change barValueAct F (a.mapLE i j h)
        (barValueAct F (a.mapLE j (Fin.last n) (Fin.le_last j)) a.2.2) =
      barValueAct F (a.mapLE i (Fin.last n) (Fin.le_last i)) a.2.2
    rw [← MarkedBarEvaluationFiber.barAct_comp, mapLE_comp]⟩

private def factorizationChain :
    ComposableArrows (MarkedBarEvaluationFiber F x d a.augmentationValue) n where
  obj := a.factorization
  map f := a.factorizationMap (leOfHom f)
  map_id i := by
    apply Subtype.ext
    exact a.1.map_id i
  map_comp f g := by
    apply Subtype.ext
    exact a.1.map_comp f g

/-- Assemble a chain of original factorizations from its first arrow,
original label chain, and final coefficient. -/
def toEvaluation :
    ComposableArrows (MarkedBarEvaluationCategory F x d) n :=
  a.factorizationChain ⋙ Sigma.incl a.augmentationValue

/-- The label chain of the natural assembly is the original one. -/
theorem toEvaluation_labels :
    a.toEvaluation ⋙ barEvaluationLabels F x d = a.1 := by
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun _ _ _ ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl


/-- The original coefficient at each endpoint is recovered from the
assembled evaluation chain. -/
theorem ofEvaluation_toEvaluation :
    markedBarNativeChainOfEvaluation a.toEvaluation = a := by
  refine Sigma.ext a.toEvaluation_labels ?_
  change HEq ((barLabelComp a.2.1 (a.mapLE 0 0 (Fin.zero_le _)),
    barValueAct F (a.mapLE (Fin.last n) (Fin.last n) (Fin.le_last _)) a.2.2)) a.2
  apply heq_of_eq
  apply Prod.ext
  · have h : a.mapLE 0 0 (Fin.zero_le _) = (eId SSet.{u} (show B from a.1.obj 0)).app d PUnit.unit :=
      (congrArg a.1.map (Subsingleton.elim (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) (𝟙 _))).trans
        (a.1.map_id _)
    change barLabelComp a.2.1 (a.mapLE 0 0 (Fin.zero_le _)) = a.2.1
    rw [h]
    exact @Category.comp_id B (homCategoryAtDegree B d) x (a.1.obj 0) a.2.1
  · let j := Fin.last n
    have h : a.mapLE j j (Fin.le_last _) = (eId SSet.{u} (show B from a.1.obj j)).app d PUnit.unit :=
      (congrArg a.1.map (Subsingleton.elim (homOfLE (Fin.le_last j)) (𝟙 _))).trans (a.1.map_id _)
    change barValueAct F (a.mapLE j j (Fin.le_last _)) a.2.2 = a.2.2
    rw [h]
    exact MarkedBarEvaluationFiber.barAct_id _ _


end MarkedBarNativeChain


private theorem evaluationArrowConditions {a b : MarkedBarEvaluationCategory F x d} (f : a ⟶ b) :
    let g : (a.2.label ⟶[SSet.{u}] b.2.label).obj d := (barEvaluationLabels F x d).map f
    a.1 = b.1 ∧ barLabelComp a.2.arrow g = b.2.arrow ∧ barValueAct F g b.2.value = a.2.value := by
  change Sigma.SigmaHom a b at f
  cases f with
  | mk f => exact ⟨rfl, f.property.1, f.property.2⟩

/-- The original chain of factorizations is determined by its initial
arrow, label chain and final value. -/
theorem markedBarNativeChain_toEvaluation_ofEvaluation
    (a : ComposableArrows (MarkedBarEvaluationCategory F x d) n) :
    (markedBarNativeChainOfEvaluation a).toEvaluation = a := by
  let c := markedBarNativeChainOfEvaluation a
  let j := Fin.last n
  have h₀ : c.augmentationValue = (a.obj 0).1 := by
    have h := (evaluationArrowConditions (a.map (homOfLE (Fin.zero_le j)))).2.2
    change barValueAct F (c.mapLE 0 j (Fin.zero_le j)) c.2.2 = (a.obj 0).2.value at h
    change barValueAct F (a.obj 0).2.arrow (barValueAct F (c.mapLE 0 j (Fin.zero_le j)) c.2.2) =
      (a.obj 0).1
    exact (congrArg (barValueAct F (a.obj 0).2.arrow) h).trans (a.obj 0).2.augmentation
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro i
    have h := evaluationArrowConditions (a.map (homOfLE (Fin.zero_le i)))
    have k := evaluationArrowConditions (a.map (homOfLE (Fin.le_last i)))
    refine barEvaluationObject_ext F x (h₀.trans h.1) rfl ?_ ?_
    · exact heq_of_eq h.2.1
    · exact heq_of_eq k.2.2
  · intro i k f
    let := homCategoryAtDegree B d
    let p : (a.obj i).2.label ⟶ (a.obj k).2.label :=
      (barEvaluationLabels F x d).map (X := c.toEvaluation.obj i) (Y := c.toEvaluation.obj k)
        (c.toEvaluation.map f)
    let q : (a.obj i).2.label ⟶ (a.obj k).2.label := (barEvaluationLabels F x d).map (a.map f)
    change p = 𝟙 (a.obj i).2.label ≫ q ≫ 𝟙 (a.obj k).2.label
    have h : p = q := congrArg c.1.map (Subsingleton.elim (homOfLE (leOfHom f)) f)
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An original evaluated bar simplex is exactly a chain of original
enriched arrows with a first arrow and final value. -/
def markedBarEvaluationNativeChainEquiv :
    ComposableArrows (MarkedBarEvaluationCategory F x d) n ≃ MarkedBarNativeChain F x d n where
  toFun := markedBarNativeChainOfEvaluation
  invFun := MarkedBarNativeChain.toEvaluation
  left_inv := markedBarNativeChain_toEvaluation_ofEvaluation
  right_inv := MarkedBarNativeChain.ofEvaluation_toEvaluation

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
