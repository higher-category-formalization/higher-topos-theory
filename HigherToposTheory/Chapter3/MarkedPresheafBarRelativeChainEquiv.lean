module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (n : ℕ)

/-- The relative evaluation category, with all original evaluated
simplices and the chosen intermediate labels. -/
abbrev MarkedBarRelativeCategory :=
  Σ v : (F.diagram.presheaf.value x).obj d, MarkedBarRelativeFactorization i F x d v

/-- Forget the relative connector and coefficient while retaining the
actual arrow of the smaller label category. -/
def markedBarRelativeLabels : MarkedBarRelativeCategory i F x d ⥤ degreeCat B d :=
  Sigma.desc fun _ ↦ {
    obj a := a.label
    map {a b} f := (show MarkedBarRelativeFactorization.Hom a b from f).val
    map_id _ := rfl
    map_comp _ _ := rfl }

private instance : (markedBarRelativeLabels i F x d).Faithful where
  map_injective {a b} f g h := by
    change Sigma.SigmaHom a b at f g
    cases f with
    | mk f =>
      cases g with
      | mk g => exact congrArg Sigma.SigmaHom.mk (Subtype.ext h)

variable {i F x d n}

private def markedBarRelativeOfEvaluation
    (a : ComposableArrows (MarkedBarRelativeCategory i F x d) n) : MarkedBarRelativeChain i F x d n :=
  ⟨a ⋙ markedBarRelativeLabels i F x d, (a.obj 0).2.connector, (a.obj (Fin.last n)).2.coefficient⟩

namespace MarkedBarRelativeChain

variable (a : MarkedBarRelativeChain i F x d n)

/-- Assemble the original relative evaluation chain and its
computed augmentation simplex. -/
def toRelativeCategory : ComposableArrows (MarkedBarRelativeCategory i F x d) n :=
  a.toRelativeEvaluation ⋙ Sigma.incl a.toFull.augmentationValue

private theorem toRelativeCategory_labels : a.toRelativeCategory ⋙ markedBarRelativeLabels i F x d = a.1 := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun r s f ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

private theorem ofEvaluation_toRelativeCategory : markedBarRelativeOfEvaluation a.toRelativeCategory = a := by
  refine Sigma.ext a.toRelativeCategory_labels ?_
  change HEq ((barLabelComp a.2.1 (a.toFull.mapLE 0 0 (Fin.zero_le _)),
    barValueAct F (a.toFull.mapLE (Fin.last n) (Fin.last n) (Fin.le_last _)) a.2.2)) a.2
  exact (Sigma.ext_iff.mp a.toFull.ofEvaluation_toEvaluation).2

end MarkedBarRelativeChain

private theorem relativeArrowConditions {a b : MarkedBarRelativeCategory i F x d} (f : a ⟶ b) :
    let g : (a.2.label ⟶[SSet.{u}] b.2.label).obj d := (markedBarRelativeLabels i F x d).map f
    let g' := (i.map a.2.label b.2.label).app d g
    a.1 = b.1 ∧ barLabelComp a.2.connector g' = b.2.connector ∧
      barValueAct F g' b.2.coefficient = a.2.coefficient := by
  change Sigma.SigmaHom a b at f
  cases f with
  | mk f => exact ⟨rfl, f.property.1, f.property.2⟩

private theorem relativeFactorization_heq {v w : (F.diagram.presheaf.value x).obj d} (e : v = w)
    {a : MarkedBarRelativeFactorization i F x d v} {b : MarkedBarRelativeFactorization i F x d w}
    (h₁ : a.label = b.label) (h₂ : a.connector ≍ b.connector) (h₃ : a.coefficient ≍ b.coefficient) :
    a ≍ b := by
  cases e
  exact heq_of_eq (MarkedBarRelativeFactorization.ext h₁ h₂ h₃)

private theorem markedBarRelativeOfEvaluation_inverse
    (a : ComposableArrows (MarkedBarRelativeCategory i F x d) n) :
    (markedBarRelativeOfEvaluation a).toRelativeCategory = a := by
  let c := markedBarRelativeOfEvaluation a
  let j := Fin.last n
  have h₀ : c.toFull.augmentationValue = (a.obj 0).1 := by
    have h := (relativeArrowConditions (a.map (homOfLE (Fin.zero_le j)))).2.2
    change barValueAct F (c.toFull.mapLE 0 j (Fin.zero_le j)) c.2.2 = (a.obj 0).2.coefficient at h
    change barValueAct F (a.obj 0).2.connector (barValueAct F (c.toFull.mapLE 0 j (Fin.zero_le j)) c.2.2) =
      (a.obj 0).1
    exact (congrArg (barValueAct F (a.obj 0).2.connector) h).trans (a.obj 0).2.augmentation
  have h : ∀ r, c.toRelativeCategory.obj r = a.obj r := by
    intro r
    have hr := relativeArrowConditions (a.map (homOfLE (Fin.zero_le r)))
    have ht := relativeArrowConditions (a.map (homOfLE (Fin.le_last r)))
    let e := h₀.trans hr.1
    apply Sigma.ext e
    exact relativeFactorization_heq e rfl (heq_of_eq hr.2.1) (heq_of_eq ht.2.2)
  refine CategoryTheory.Functor.ext h (fun r s f ↦ ?_)
  let E := markedBarRelativeLabels i F x d
  let := homCategoryAtDegree B d
  apply E.map_injective
  rw [E.map_comp, E.map_comp, eqToHom_map, eqToHom_map]
  change E.map (c.toRelativeCategory.map f) =
    𝟙 (a.obj r).2.label ≫ E.map (a.map f) ≫ 𝟙 (a.obj s).2.label
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Chains in the extended relative evaluation are determined exactly
by the original smaller label word, with an unrestricted first connector
and its original last coefficient. -/
def markedBarRelativeChainEquiv :
    ComposableArrows (MarkedBarRelativeCategory i F x d) n ≃ MarkedBarRelativeChain i F x d n where
  toFun := markedBarRelativeOfEvaluation
  invFun := MarkedBarRelativeChain.toRelativeCategory
  left_inv := markedBarRelativeOfEvaluation_inverse
  right_inv a := a.ofEvaluation_toRelativeCategory

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
