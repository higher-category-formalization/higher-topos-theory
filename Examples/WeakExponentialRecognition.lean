module

import HigherToposTheory.Chapter4.WeakExponentialLimit.Recognition
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
A moving input for HTT A.3.6.15. On simplicial sets keep the Kan–Quillen
cofibrations and trivial fibrations but make every map a weak equivalence.
Thus the localized hom sets are singletons; the *original* arrows still
vary. Present this model by the forgetful/fully marked adjunction from
the absolute marked model, so the two model categories differ and it is
the localized source, not the absolute model, that must pass both tests.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open scoped Simplicial

namespace HigherToposTheory.Examples.WeakExponentialRecognition

noncomputable section

@[instance_reducible] private def indiscrete : ModelCategory SSet.{0} := by
  let old : ModelCategory SSet.{0} := kanQuillenModelCategory
  let F := trivialFibrations SSet.{0}
  have hf : F.IsStableUnderRetracts := inferInstance
  have fact : (cofibrations SSet.{0}).HasFactorization F := old.cm5b
  have lift {A B X Y : SSet.{0}} (i : A ⟶ B) (p : X ⟶ Y) [Cofibration i]
      (hp : F p) : HasLiftingProperty i p := by
    obtain ⟨_, _⟩ := (mem_trivialFibrations_iff _).1 hp
    infer_instance
  exact {
    categoryWithFibrations := ⟨F⟩
    categoryWithWeakEquivalences := ⟨⊤⟩
    cm2 := by change (⊤ : MorphismProperty SSet.{0}).HasTwoOutOfThreeProperty; infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := hf
    cm4a i p _ _ h := lift i p h.mem
    cm4b i p _ h _ := lift i p h.mem
    cm5a := by
      change (cofibrations SSet.{0} ⊓ ⊤ : MorphismProperty SSet.{0}).HasFactorization F
      simpa using fact
    cm5b := by
      change (cofibrations SSet.{0}).HasFactorization (F ⊓ ⊤)
      simpa using fact }

local instance targetModel : ModelCategory SSet.{0} := indiscrete

private instance targetPresentable : IsLocallyPresentable.{0} SSet.{0} :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩

private instance smallGenerators : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _

private theorem generated : modelCategoryQuillen.I.rlp = fibrations SSet.{0} := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory
  change modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0}
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]

private theorem allWeak {X Y : SSet.{0}} (f : X ⟶ Y) : WeakEquivalence f := ⟨trivial⟩

private abbrev localization := MorphismProperty.Q (weakEquivalences SSet.{0})

private def terminalImage (X : SSet.{0}) : IsTerminal (localization.obj X) :=
  isTerminalLocalizedObjOfHom localization (weakEquivalences SSet.{0}) terminalIsTerminal
    (terminal.from X) (allWeak _).mem

private theorem product {P X Y : SSet.{0}} (f : P ⟶ X) (g : P ⟶ Y) :
    PresentsHomotopyProduct f g := by
  apply (presentsHomotopyProduct_iff f g).2
  intro D
  exact ⟨fun _ _ _ ↦ (terminalImage P).hom_ext _ _, fun z ↦ ⟨(terminalImage P).from D,
    Prod.ext ((terminalImage X).hom_ext _ _) ((terminalImage Y).hom_ext _ _)⟩⟩

private theorem hypotheses (d : ModelDiagram (Fin 3) SSet.{0}) :
    ModelHypotheses.{0,1,0,0} d := by
  constructor
  · refine ⟨modelCategoryQuillen.I, modelCategoryQuillen.I, inferInstance, inferInstance,
      ?_, generated⟩
    change modelCategoryQuillen.I.rlp = fibrations SSet.{0} ⊓ ⊤
    rw [inf_top_eq, generated]
  · exact fun _ ↦ product _ _
  · intro a
    refine ⟨(product _ _).some, ?_⟩
    intro W V f g _
    exact ⟨fun _ _ _ ↦ (terminalImage _).hom_ext _ _, fun _ ↦
      ⟨(terminalImage _).from _, (terminalImage _).hom_ext _ _⟩⟩
  · intro Y _ J _ F G _ _ a b _
    exact product _ _
  · refine ⟨⊥_ _, initial.to _, ?_, (diagramWeakEquivalences_iff _).2 (fun _ ↦ allWeak _),
      allWeak _⟩
    apply (projectiveCofibrations_iff _).2
    intro X Y p _ _
    rw [initial.hom_ext (initial.to (⊥_ _)) (𝟙 _)]
    infer_instance

/-! Work first in sets: the first inclusion chooses a Boolean. The opposite
arrows restrict Boolean-valued functions. At `(a,b)` evaluate a function on
`Y(a)` at the image of an element of `Y(b)` under the specified transition. -/

private abbrev points (t : Bool) : Fin 3 ⥤ Type :=
  ComposableArrows.mk₂ (↾fun _ : Unit ↦ t) (↾fun b : Bool ↦ some b)

private def predicates (V : Fin 3 ⥤ Type) : (Fin 3)ᵒᵖ ⥤ Type where
  obj a := V.obj a.unop → Bool
  map f := ↾fun p x ↦ p (V.map f.unop x)
  map_id a := by ext p x; simp
  map_comp f g := by ext p x; simp

private def pairs (V : Fin 3 ⥤ Type) : Index (Fin 3) ⥤ Type where
  obj i := (first ⋙ predicates V).obj i × (second ⋙ V).obj i
  map f := ↾fun p ↦ ((first ⋙ predicates V).map f p.1, (second ⋙ V).map f p.2)
  map_id i := by simp; rfl
  map_comp f g := by simp; rfl

private abbrev step (i : Index (Fin 3)) : second.obj i ⟶ (first.obj i).unop :=
  homOfLE i.property

private def evaluation (V : Fin 3 ⥤ Type) : pairs V ⟶ (Functor.const _).obj Bool where
  app i := ↾fun p ↦ p.1 (V.map (step i) p.2)
  naturality i j f := by
    ext p
    change p.1 (V.map (first.map f).unop (V.map (step j) (V.map (second.map f) p.2))) =
      p.1 (V.map (step i) p.2)
    rw [← ConcreteCategory.comp_apply, ← V.map_comp, ← ConcreteCategory.comp_apply,
      ← V.map_comp, Subsingleton.elim (second.map f ≫ step j ≫ (first.map f).unop) (step i)]

private abbrev discrete := SimplicialObject.const (Type 0)

private def moving (t : Bool) : ModelDiagram (Fin 3) SSet.{0} where
  X := discrete.obj Bool
  Y := points t ⋙ discrete
  Z := predicates (points t) ⋙ discrete
  P := pairs (points t) ⋙ discrete
  fst := { app := fun _ ↦ discrete.map (↾Prod.fst), naturality := by intros; rfl }
  snd := { app := fun _ ↦ discrete.map (↾Prod.snd), naturality := by intros; rfl }
  eval := Functor.whiskerRight (evaluation (points t)) discrete

private abbrev zero : BelowTop (Fin 3) := ⟨0, by decide⟩

private theorem yMoves : (moving false).yCocone.ι.app zero ≠ (moving true).yCocone.ι.app zero := by
  intro h
  have bad : some false = some true := congrArg
    (fun f : discrete.obj Unit ⟶ discrete.obj (Option Bool) ↦ f.app (op ⦋0⦌) ()) h
  cases bad

private theorem zMoves : (moving false).zCone.π.app (op zero) ≠ (moving true).zCone.π.app (op zero) := by
  intro h
  have bad : false = true := congrArg
    (fun f : discrete.obj (Option Bool → Bool) ⟶ discrete.obj (Unit → Bool) ↦
      f.app (op ⦋0⦌) (fun x ↦ x.getD false) ()) h
  cases bad

private abbrev corner : Index (Fin 3) := ⟨(OrderDual.toDual ⊤, 0), bot_le⟩

private theorem evaluationMoves : (moving false).eval.app corner ≠ (moving true).eval.app corner := by
  intro h
  have bad : false = true := congrArg
    (fun f : discrete.obj ((Option Bool → Bool) × Unit) ⟶ discrete.obj Bool ↦
      f.app (op ⦋0⦌) (fun x ↦ x.getD false, ())) h
  cases bad

open CatInfinityMarkedModel

local instance sharpEnrichment : EnrichedOrdinaryCategory SSet.{0} MarkedSSet.{0} :=
  sharpEnrichedOrdinaryCategory

private theorem forgetQuillen (M : ModelCategory MarkedSSet.{0})
    (hc : cofibrations MarkedSSet.{0} = MarkedSSet.cofibrations) :
    IsQuillenAdjunction MarkedSSet.sharpAdjunction.{0} := by
  have h {X Y : MarkedSSet.{0}} (f : X ⟶ Y) (hf : cofibrations MarkedSSet.{0} f) :
      cofibrations SSet.{0} (MarkedSSet.forget.map f) := by
    rw [hc, MarkedSSet.cofibrations_iff] at hf
    let : ModelCategory SSet.{0} := kanQuillenModelCategory
    exact (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 hf)
  exact ⟨fun _ _ ↦ h, fun _ _ f hf ↦ ⟨h f hf.1, (allWeak _).mem⟩⟩

/-- Both tests are used after localization, with the new generating trivial
cofibrations. The realized diagrams still use the moving input on `Fin 3`. -/
private theorem localized (t : Bool) :
    ∃ m : ModelCategory MarkedSSet.{0}, letI := m
      cofibrations MarkedSSet.{0} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{0} = ⊤ ∧
      ∃ (p : IsLocallyPresentable.{0} MarkedSSet.{0})
          (sI : IsSmall.{0} MarkedSSet.cofibrationGenerators.{0})
          (hi : MarkedSSet.cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{0})
          (R : MorphismProperty MarkedSSet.{0}) (sR : IsSmall.{0} R)
          (hr : R.rlp = fibrations MarkedSSet.{0})
          (J : MorphismProperty SSet.{0}) (sJ : IsSmall.{0} J) (hj : J.rlp = fibrations SSet.{0}),
        letI := p
        letI := sI
        letI := sR
        letI := sJ
        let r := quillenRealization hj hi hr MarkedSSet.sharp
        ModelPresentation.{0,1,0,0} r ∧
        IsColimitDiagram (topChart.{0,1} ≫ ModelDiagram.realizedY.{0,1,0,0} (moving t) r) ∧
        (IsLimitDiagram (topChartOp.{0,1} ≫ ModelDiagram.realizedZ.{0,1,0,0} (moving t) r) →
          IsHomotopyLimit (moving t).zCone) := by
  obtain ⟨M, _, hc, _, _, _, hN, hP, sI, _, hI, _, _⟩ :=
    exists_absoluteSimplicialModelNerveIso.{0}
  let : ModelCategory MarkedSSet.{0} := M
  have hp := isLeftProper_of_all_cofibrant _ (allCofibrant hc)
  have hs : HomotopicallySurjective hI MarkedSSet.sharpAdjunction := fun _ _ ↦ allWeak _
  obtain ⟨m, _, _, hc', hw, hi, R, sR, hr, J, sJ, hj, _, _, P, hy, hz⟩ :=
    (hypotheses (moving t)).exists_duggerPresentation (forgetQuillen M hc) hI hN hp hs
  exact ⟨m, hc'.trans hc, hw, hP, sI, hi, R, sR, hr, J, sJ, hj, P, hy, hz⟩

end

end HigherToposTheory.Examples.WeakExponentialRecognition
