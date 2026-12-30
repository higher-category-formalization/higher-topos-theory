module

import HigherToposTheory.Chapter4.WeakExponentialLimit
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
A moving interval in the printed poset, with a literal evaluation into the
top vertex. The index originates in universe zero and is realized in
universe two. The arrow shrinks both ends of the interval.
-/

open CategoryTheory Limits Opposite OrderDual SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open scoped Simplicial

noncomputable section

private abbrev A := Raised.{0,2} (Fin 4)
private abbrev B := nerve (Index A)
private abbrev C := nerve A
private abbrev K := nerve Aᵒᵖ

private def moving : (twistedArrow K) _⦋1⦌ where
  obj (i : Fin 4) := op (ULift.up i.rev)
  map {i j} f := (homOfLE (show (ULift.up j.rev : A) ≤ ULift.up i.rev from
    Fin.rev_le_rev.2 (leOfHom f))).op

private def interval (a b : Fin 4) (h : b ≤ a) : Index A :=
  ⟨(toDual (ULift.up a), ULift.up b), h⟩

/-- The right-fibration index sends the same edge from `(3,0)` to `(2,1)`. -/
example :
    (twistedIndexIso A).hom.app (op ⦋1⦌) moving =
      ComposableArrows.mk₁ (X₀ := interval 3 0 (by decide)) (X₁ := interval 2 1 (by decide))
        (homOfLE ⟨by decide, by decide⟩) := by
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  apply Subtype.ext
  rw [twistedIndexIso_hom_app_obj]
  fin_cases i <;> rfl

private def originalEvaluation : Cocone (second (A := A)) where
  pt := ⊤
  ι :=
    { app := fun a ↦ homOfLE (le_top : a.val.2 ≤ ⊤)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def x : C _⦋0⦌ := nerveEquiv.symm (⊤ : A)

private def e : B ⟶ PointSlice x :=
  evaluationSlice x (nerveCoconeDiagram originalEvaluation) (by
    rw [nerveCoconeDiagram_inr]
    exact SSet.yonedaEquiv_symm_zero x)

private theorem e_source : e ≫ sliceSource x = nerveMap (second (A := A)) :=
  (evaluationSlice_source _ _ _).trans (nerveCoconeDiagram_inl originalEvaluation)

/-- The evaluation has a coherent inverse transport even on this moving index. -/
example : Nonempty (EvaluationTransport x
    (SSet.Edge.id (diagramVertex (nerveMap (second (A := A))))) e) := by
  apply exists_evaluationTransport _ _ _ e_source
  intro a
  rw [SSet.Edge.map_id, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- The transported endpoint has the exact twisted-arrow mapping-space end. -/
example : (Δ[0] : SSet.{2}) ⟶
    MappingEnd (twistedArrowTarget K ≫ (nerveOpIso Aᵒᵖ).inv ≫ nerveMap
      (show (Aᵒᵖ)ᵒᵖ ⥤ A from (opOpEquivalence A).functor))
      (SSet.const (opObjEquiv.symm x)) := by
  have h : (twistedIndexIso A).hom ≫ nerveMap (second (A := A)) =
      twistedArrowTarget K ≫ (nerveOpIso Aᵒᵖ).inv ≫ nerveMap ((opOpEquivalence A).functor) := by
    apply (cancel_epi (twistedIndexIso A).inv).1
    rw [Iso.inv_hom_id_assoc, twistedIndexIso_inv_target_assoc, Iso.hom_inv_id_assoc]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    rfl
  rw [← h]
  exact evaluationEnd x e e_source

private def input : ModelDiagram (Fin 4) (Fin 4) where
  X := 3
  Y := 𝟭 _
  Z := (Functor.const _).obj 3
  P := second
  fst :=
    { app := fun a ↦ homOfLE (Fin.le_last a.val.2)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  snd := 𝟙 _
  eval :=
    { app := fun a ↦ homOfLE (Fin.le_last a.val.2)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def inputCocone := Cocone.whisker (lowerIndex.{0,2} (A := Fin 4)) input.evaluationCocone

/-- The realized evaluation on the moving interval's second vertex carries the
arrow from the original label `1` to the original target `3`. -/
example :
    SSet.yonedaEquiv (ordinaryNerveCoconeLeg (interval 2 1 (by decide)) ≫
      realizeCocone.{0,0,2} inputCocone (𝟙 (ModelNerve.{0,0,2} (Fin 4)))) =
      ComposableArrows.mk₁ (AsSmall.up.map (homOfLE (show (1 : Fin 4) ≤ 3 by decide))) := by
  rw [realizeCocone_leg]
  rfl

end
