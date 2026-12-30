module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentMate
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.EdgeParameter
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialFamily

/-!
# Paired units along a family of exponent arrows

For a family of arrows `h : U ⊗ Δ[1] ⟶ C`, use the two legs of the
subdivided interval in the twisted parameter of the original paired unit.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.IntervalCorrespondence
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C U V : SSet.{u}}

/-- Product comparison into the opposite twisted-arrow construction. -/
def twistedPair (U V : SSet.{u}) : T U ⊗ T V ⟶ T (U ⊗ V) where
  app _ := ↾fun p ↦ opObjEquiv.symm (opObjEquiv p.1, opObjEquiv p.2)
  naturality _ _ _ := rfl

local notation "I" => Δ[1]

variable (h : U ⊗ I ⟶ C) (leg : (Δ[1] : SSet.{u}) ⟶ T I)

/-- Restrict the twisted parameter of `h` along a leg of the subdivided interval. -/
def exponentLeg : T U ⊗ I ⟶ T C :=
  (T U ◁ leg) ≫ twistedPair U I ≫ Tmap h

/-- Read the opposite of the arrow family with the interval oriented
from the opposite of the target to the opposite of the source. -/
def reversedArrow : U.op ⊗ I ⟶ C.op :=
  (U.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
    inv (CartesianMonoidalCategory.prodComparison opFunctor U I) ≫ opFunctor.map h

private theorem opPair (U V : SSet.{u}) :
    inv (CartesianMonoidalCategory.prodComparison opFunctor U V) =
      (show U.op ⊗ V.op ⟶ (U ⊗ V).op from
        { app := fun _ ↦ ↾fun p ↦ opObjEquiv.symm (opObjEquiv p.1, opObjEquiv p.2)
          naturality := fun _ _ _ ↦ rfl }) := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison opFunctor U V), IsIso.inv_hom_id]
  rfl

theorem exponentLeg_first_tgt :
    exponentLeg h fromFirstIdentity ≫ tgt C = (tgt U ▷ I) ≫ h := by
  rw [exponentLeg, Category.assoc, Category.assoc, tgt_naturality]
  have e : twistedPair U I ≫ tgt (U ⊗ I) = tgt U ⊗ₘ tgt I := rfl
  rw [← Category.assoc (twistedPair _ _), e, tensorHom_def',
    ← Category.assoc (T U ◁ _), ← MonoidalCategory.whiskerLeft_comp_assoc,
    fromFirstIdentity_projects.2, MonoidalCategory.whiskerLeft_id, Category.id_comp]

theorem exponentLeg_second_src :
    exponentLeg h fromSecondIdentity ≫ src C = (src U ▷ I) ≫ reversedArrow h := by
  rw [exponentLeg, Category.assoc, Category.assoc, src_naturality]
  have e : twistedPair U I ≫ src (U ⊗ I) =
      (src U ⊗ₘ src I) ≫ inv (CartesianMonoidalCategory.prodComparison opFunctor U I) := by
    rw [opPair]; rfl
  rw [← Category.assoc (twistedPair _ _), e, tensorHom_def',
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    fromSecondIdentity_projects.1, reversedArrow]
  rfl

theorem exponentLeg_second_tgt :
    exponentLeg h fromSecondIdentity ≫ tgt C =
      fst (T U) I ≫ tgt U ≫ intervalFace U 1 ≫ h := by
  rw [exponentLeg, Category.assoc, Category.assoc, tgt_naturality]
  have e : twistedPair U I ≫ tgt (U ⊗ I) = tgt U ⊗ₘ tgt I := rfl
  rw [← Category.assoc (twistedPair _ _), e, tensorHom_def',
    ← Category.assoc (T U ◁ _), ← MonoidalCategory.whiskerLeft_comp_assoc,
    fromSecondIdentity_projects.2, ← Category.assoc (tgt U), ← Category.assoc]
  congr 1

private theorem opposite_const (V : SSet.{u}) (v : C _⦋0⦌) :
    opFunctor.map (SSet.const v : V ⟶ C) = SSet.const (opObjEquiv.symm v) := by
  ext1 n
  apply ConcreteCategory.hom_ext
  intro p
  rfl

theorem exponentLeg_first_src :
    exponentLeg h fromFirstIdentity ≫ src C =
      fst (T U) I ≫ src U ≫ opFunctor.map (intervalFace U 0 ≫ h) := by
  rw [exponentLeg, Category.assoc, Category.assoc, src_naturality]
  have e : twistedPair U I ≫ src (U ⊗ I) =
      (src U ⊗ₘ src I) ≫ inv (CartesianMonoidalCategory.prodComparison opFunctor U I) := by
    rw [opPair]; rfl
  rw [← Category.assoc (twistedPair _ _), e, tensorHom_def',
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    fromFirstIdentity_projects.1, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison opFunctor U I),
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
    CartesianMonoidalCategory.prodComparison]
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, ← Functor.map_comp,
    opposite_const, SSet.comp_const]

theorem exponentLeg_agree :
    intervalFace (T U) 1 ≫ exponentLeg h fromFirstIdentity =
      intervalFace (T U) 1 ≫ exponentLeg h fromSecondIdentity := by
  have e := legs_agree_at_long_edge.{u}
  rw [stdSimplex.δ_zero_eq_const] at e
  have w (l : I ⟶ T I) : intervalFace (T U) 1 ≫ (T U ◁ l) =
      lift (𝟙 (T U)) (stdSimplex.isTerminalObj₀.from (T U) ≫
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ l) := by
    simp [intervalFace, SSet.comp_const]
  simp only [exponentLeg, ← Category.assoc, w, e]

private theorem Tmap_const (V : SSet.{u}) (v : C _⦋0⦌) :
    Tmap (SSet.const v : V ⟶ C) = stdSimplex.isTerminalObj₀.from (T V) ≫
      twistedPoint ≫ Tmap (SSet.yonedaEquiv.symm v) := by
  have e : (SSet.const v : V ⟶ C) = stdSimplex.isTerminalObj₀.from V ≫
      SSet.yonedaEquiv.symm v := by
    rw [← SSet.yonedaEquiv_const (X := C) v, Equiv.symm_apply_apply, SSet.comp_const,
      SSet.yonedaEquiv_const]
  rw [e, Tmap_comp, ← Category.assoc]
  congr 1

private theorem exponentLeg_zero (i : Fin 2)
    (hl : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ leg =
      twistedPoint ≫ Tmap (SSet.const (stdSimplex.obj₀Equiv.symm i))) :
    intervalFace (T U) 0 ≫ exponentLeg h leg = Tmap (intervalFace U i ≫ h) := by
  have e : intervalFace (T U) 0 ≫ (T U ◁ leg) =
      lift (𝟙 (T U)) (Tmap (SSet.const (stdSimplex.obj₀Equiv.symm i) : U ⟶ I)) := by
    rw [Tmap_const, show SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ I) by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const], ← hl]
    simp [intervalFace, SSet.comp_const]
  rw [exponentLeg, ← Category.assoc, e, Tmap_comp, ← Category.assoc]
  rfl

theorem reversedArrow_start {w : C _⦋0⦌} (hw : intervalFace U 1 ≫ h = SSet.const w) :
    intervalFace (T U) 0 ≫ (src U ▷ I) ≫ reversedArrow h = SSet.const (opObjEquiv.symm w) := by
  rw [← exponentLeg_second_src, ← Category.assoc, exponentLeg_zero h fromSecondIdentity 1,
    src_naturality, hw, opposite_const, SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
  decide

theorem reversedArrow_end {b : C _⦋0⦌} (hb : intervalFace U 0 ≫ h = SSet.const b) :
    intervalFace (T U) 1 ≫ (src U ▷ I) ≫ reversedArrow h = SSet.const (opObjEquiv.symm b) := by
  rw [← exponentLeg_second_src, ← Category.assoc, ← exponentLeg_agree, Category.assoc,
    exponentLeg_first_src, hb, opposite_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
  (a : C _⦋0⦌)

/-- The actual paired unit on one leg, evaluated at `a`. The inner interval
moves the exponent and the outer one traverses the unit. -/
def exponentSquare : (T U ⊗ I) ⊗ I ⟶ C :=
  (lift (SSet.const a) (exponentLeg h leg) ▷ I) ≫ (familyOfPairedMap F.paired).unitFamily.h

theorem exponentSquare_agree :
    (intervalFace (T U) 1 ▷ I) ≫ F.exponentSquare h fromFirstIdentity a =
      (intervalFace (T U) 1 ▷ I) ≫ F.exponentSquare h fromSecondIdentity a := by
  simp only [exponentSquare, ← comp_whiskerRight_assoc, comp_lift, SSet.comp_const,
    exponentLeg_agree]

theorem exponentSquare_source :
    intervalFace (T U ⊗ I) 0 ≫ F.exponentSquare h leg a = SSet.const a := by
  rw [exponentSquare, ← Category.assoc, intervalFace_whiskerRight, Category.assoc]
  exact (congrArg (lift (SSet.const a) (exponentLeg h leg) ≫ ·)
    (familyOfPairedMap F.paired).unitFamily.h₀).trans (lift_fst _ _)

private theorem exponentSquare_target :
    intervalFace (T U ⊗ I) 1 ≫ F.exponentSquare h leg a =
      lift ((exponentLeg h leg ≫ tgt C) ≫ leftMultiplication mul a)
        (exponentLeg h leg ≫ src C) ≫ rightFamily (F.paired ≫ rightEndpoint C C) := by
  rw [exponentSquare, ← Category.assoc, intervalFace_whiskerRight, Category.assoc]
  refine (congrArg (lift (SSet.const a) (exponentLeg h leg) ≫ ·)
    (familyOfPairedMap F.paired).unitFamily.h₁).trans ?_
  change _ ≫ composite (F.paired ≫ leftEndpoint C C) (F.paired ≫ rightEndpoint C C) = _
  simp only [composite, F.originalProduct, ← Category.assoc, comp_lift, lift_snd,
    lift_whiskerLeft, leftMultiplication, SSet.comp_const, Category.comp_id]

private theorem right_at_vertex (k : V ⟶ C) (b : C _⦋0⦌) :
    lift k (SSet.const (opObjEquiv.symm b)) ≫ rightFamily (F.paired ≫ rightEndpoint C C) =
      k ≫ rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm b) := by
  simp only [SSet.yonedaEquiv_symm_zero, rightAt, atPoint, opposite_const, SSet.comp_const,
    ← Category.assoc, comp_lift, Category.comp_id]

/-- Along the first leg the moving arrow acts by `a × -`, with the
right adjoint fixed at its initial exponent. -/
theorem exponentSquare_first_target {b : C _⦋0⦌} (hb : intervalFace U 0 ≫ h = SSet.const b) :
    intervalFace (T U ⊗ I) 1 ≫ F.exponentSquare h fromFirstIdentity a =
      (tgt U ▷ I) ≫ h ≫ leftMultiplication mul a ≫
        rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm b) := by
  rw [exponentSquare_target, exponentLeg_first_tgt, exponentLeg_first_src, hb,
    opposite_const, SSet.comp_const, SSet.comp_const]
  rw [right_at_vertex, Category.assoc, Category.assoc]

/-- Along the second leg the moving arrow acts by the actual contravariant
exponential, at the fixed product with the terminal exponent. -/
theorem exponentSquare_second_target {w : C _⦋0⦌} (hw : intervalFace U 1 ≫ h = SSet.const w) :
    intervalFace (T U ⊗ I) 1 ≫ F.exponentSquare h fromSecondIdentity a =
      (src U ▷ I) ≫ reversedArrow h ≫ F.exponential (mul.app (op ⦋0⦌) (a, w)) := by
  rw [exponentSquare_target, exponentLeg_second_tgt, exponentLeg_second_src, hw,
    SSet.comp_const, SSet.comp_const, SSet.const_comp, leftMultiplication_app]
  simp only [exponential, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

private theorem exponentSquare_zero (i : Fin 2)
    (hl : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ leg =
      twistedPoint ≫ Tmap (SSet.const (stdSimplex.obj₀Equiv.symm i)))
    {v : C _⦋0⦌} (hv : intervalFace U i ≫ h = SSet.const v) :
    (intervalFace (T U) 0 ▷ I) ≫ F.exponentSquare h leg a =
      snd (T U) I ≫ intervalEdge a ≫
        ((familyOfPairedMap F.paired).unit (SSet.yonedaEquiv.symm v)).h := by
  let j := twistedPoint ≫ Tmap (SSet.yonedaEquiv.symm v)
  have e : lift (SSet.const a) (stdSimplex.isTerminalObj₀.from (T U) ≫ j) =
      SSet.const a ≫ atPoint C j := by
    rw [atPoint, comp_lift, Category.comp_id, ← Category.assoc (SSet.const a)]
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const a ≫ stdSimplex.isTerminalObj₀.from C)
      (stdSimplex.isTerminalObj₀.from (T U))]
  rw [exponentSquare, ← comp_whiskerRight_assoc, comp_lift, SSet.comp_const,
    exponentLeg_zero h leg i hl, hv, Tmap_const, e, comp_whiskerRight, Category.assoc]
  change _ = _ ≫ _ ≫ (atPoint C j ▷ I) ≫ _
  rw [← Category.assoc (snd _ _)]
  have w : snd (T U) I ≫ intervalEdge a = (SSet.const a : T U ⟶ C) ▷ I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.comp_const]
  rw [w]

/-- The initial side of the first square is the original unit at `b`. -/
theorem exponentSquare_first_unit {b : C _⦋0⦌} (hb : intervalFace U 0 ≫ h = SSet.const b) :
    (intervalFace (T U) 0 ▷ I) ≫ F.exponentSquare h fromFirstIdentity a =
      snd (T U) I ≫ intervalEdge a ≫
        ((familyOfPairedMap F.paired).unit (SSet.yonedaEquiv.symm b)).h := by
  refine F.exponentSquare_zero h fromFirstIdentity a 0 ?_ hb
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
  decide

/-- The initial side of the second square is the original unit at `w`. -/
theorem exponentSquare_second_unit {w : C _⦋0⦌} (hw : intervalFace U 1 ≫ h = SSet.const w) :
    (intervalFace (T U) 0 ▷ I) ≫ F.exponentSquare h fromSecondIdentity a =
      snd (T U) I ≫ intervalEdge a ≫
        ((familyOfPairedMap F.paired).unit (SSet.yonedaEquiv.symm w)).h := by
  refine F.exponentSquare_zero h fromSecondIdentity a 1 ?_ hw
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
  decide

variable {y x : C _⦋0⦌} (ev : C.Edge y x)

/-- Apply the *same* right family simultaneously to the evaluation and to
`h` in the exponent. No naturality of a chosen counit is required. -/
def evaluationSquare : (T U ⊗ I) ⊗ I ⟶ C :=
  lift (snd _ I ≫ SSet.yonedaEquiv.symm ev.edge)
    (fst _ I ≫ (src U ▷ I) ≫ reversedArrow h) ≫ rightFamily (F.paired ≫ rightEndpoint C C)

theorem evaluationSquare_source :
    intervalFace (T U ⊗ I) 0 ≫ F.evaluationSquare h ev =
      (src U ▷ I) ≫ reversedArrow h ≫ F.exponential y := by
  have e : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T U ⊗ I ⟶ I) ≫
      SSet.yonedaEquiv.symm ev.edge = SSet.const y := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (T U ⊗ I)), Category.assoc,
      ← stdSimplex.δ_one_eq_const, ev.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  simp only [evaluationSquare, intervalFace, ← Category.assoc, comp_lift, lift_fst,
    lift_snd, e, exponential, SSet.comp_const, Category.comp_id, Category.id_comp]

theorem evaluationSquare_target :
    intervalFace (T U ⊗ I) 1 ≫ F.evaluationSquare h ev =
      (src U ▷ I) ≫ reversedArrow h ≫ F.exponential x := by
  have e : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : T U ⊗ I ⟶ I) ≫
      SSet.yonedaEquiv.symm ev.edge = SSet.const x := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (T U ⊗ I)), Category.assoc,
      ← stdSimplex.δ_zero_eq_const, ev.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  simp only [evaluationSquare, intervalFace, ← Category.assoc, comp_lift, lift_fst,
    lift_snd, e, exponential, SSet.comp_const, Category.comp_id, Category.id_comp]

theorem evaluationSquare_start {w : C _⦋0⦌} (hw : intervalFace U 1 ≫ h = SSet.const w) :
    (intervalFace (T U) 0 ▷ I) ≫ F.evaluationSquare h ev =
      snd (T U) I ≫ SSet.yonedaEquiv.symm ev.edge ≫
        rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm w) := by
  rw [evaluationSquare, ← Category.assoc, comp_lift, whiskerRight_snd_assoc,
    whiskerRight_fst_assoc, reversedArrow_start h hw, SSet.comp_const, right_at_vertex, Category.assoc]

theorem evaluationSquare_end {b : C _⦋0⦌} (hb : intervalFace U 0 ≫ h = SSet.const b) :
    (intervalFace (T U) 1 ▷ I) ≫ F.evaluationSquare h ev =
      snd (T U) I ≫ SSet.yonedaEquiv.symm ev.edge ≫
        rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm b) := by
  rw [evaluationSquare, ← Category.assoc, comp_lift, whiskerRight_snd_assoc,
    whiskerRight_fst_assoc, reversedArrow_end h hb, SSet.comp_const, right_at_vertex, Category.assoc]

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
