module

import all Examples.StrictificationCoverChoiceObstruction
import HigherToposTheory.Chapter4.StrictificationFreeOrdinaryIndex
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter1.SpacesComponents

/-!
# A nonconstant strictification indexed by a free loop

The generator interchanges the two components of a discrete space. The
bifibrant factorization of the actual weighted comparison preserves this
action on components.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.StrictificationFreeOrdinaryIndex

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private inductive LoopVertex where
  | star

local instance : Quiver.{0} LoopVertex := ⟨fun _ _ ↦ PUnit⟩

private abbrev I := Paths LoopVertex
private abbrev star : I := (Paths.of LoopVertex).obj LoopVertex.star
private abbrev edge : star ⟶ star := (Paths.of LoopVertex).map PUnit.unit
private abbrev Two := (discreteKan Bool).obj

private abbrev flip : Two ⟶ Two := (discreteKanFunctor.map (↾Bool.not)).hom

private def loopAction : LoopVertex ⥤q SSet.{0} where
  obj _ := Two
  map _ := flip

private abbrev seed := Paths.lift loopAction
private abbrev augmentation := coherentRealizationOrdinaryAugmentation I
private abbrev coherent :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem coherentCofibrant (x : coherentRealization.obj (nerve I)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private def weighted : Result coherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherent coherentCofibrant

private def chosen := weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen weighted.strict

private theorem loopMoves : π₀Functor.map (seed.map edge) ≠ 𝟙 _ := by
  intro h
  have he : seed.map edge = flip := Paths.lift_toPath loopAction PUnit.unit
  rw [he] at h
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := Two) false)
  change π₀.mk (X := Two) true = π₀.mk (X := Two) false at hv
  exact Bool.false_ne_true (congrArg (π₀DiscreteKanEquiv Bool) hv).symm

private theorem loop_moves_iff_of_weak {D E : I ⥤ SSet.{0}} (h : D ⟶ E)
    (hw : WeakEquivalence (h.app star)) :
    π₀Functor.map (D.map edge) = 𝟙 _ ↔ π₀Functor.map (E.map edge) = 𝟙 _ := by
  let := simplicialGeometricWeakEquivalences_invertedBy_components (h.app star)
    ((weakEquivalence_iff _).1 hw)
  have w := congrArg (fun f ↦ π₀Functor.map f) (h.naturality edge)
  rw [Functor.map_comp, Functor.map_comp] at w
  constructor
  · intro he
    apply (cancel_epi (π₀Functor.map (h.app star))).1
    simpa only [he, Category.id_comp, Category.comp_id] using w.symm
  · intro he
    apply (cancel_mono (π₀Functor.map (h.app star))).1
    simpa only [he, Category.id_comp, Category.comp_id] using w

/-- The actual chosen weak replacement of the weighted free-loop diagram has
a strict bifibrant factorization. The generating endomorphism of its middle
still acts nontrivially on components. -/
theorem weightedLoop_has_moving_bifibrantFactorization :
    ∃ (Q : I ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ trivialFibrations SSet.{0} (p.app j)) ∧
      π₀Functor.map (Q.map edge) ≠ 𝟙 _ := by
  obtain ⟨Q, i, p, fac, h⟩ :=
    exists_bifibrantFactorization_paths chosen.η weighted.cofibrant
      chosen.fibrant chosen.weakEquivalence
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  refine ⟨Q, i, p, fac, h, fun he ↦ loopMoves ((loop_moves_iff_of_weak q (hq star)).1 ?_)⟩
  exact (loop_moves_iff_of_weak i ((mem_trivialCofibrations_iff _).1 (h star).2.2.1).2).2 he

open HigherToposTheory.WalkingArrowProduct
open HigherToposTheory.Examples.StrictificationCoverChoiceObstruction (Labels projection_trivial)
open Opposite
open scoped Simplicial

private def falseLabel (X : SSet.{0}) : X ⟶ Labels :=
  terminal.from X ≫ labelLift (fun _ ↦ false)

@[reassoc (attr := simp)]
private theorem comp_falseLabel {X Y : SSet.{0}} (f : X ⟶ Y) :
    f ≫ falseLabel Y = falseLabel X := by
  simp [falseLabel]

/-- Independent lifts through a trivial cofibration and a trivial fibration
can violate a commuting relation between two generators. The
first generator interchanges the components of the input and output. -/
theorem commutingGenerators_can_have_noncommuting_lifts :
    ∃ (Q : SSet.{0}) (i : Two ⟶ Q) (p : Q ⟶ Two) (s t : Q ⟶ Q),
      i ≫ p = 𝟙 Two ∧ trivialCofibrations SSet.{0} i ∧ trivialFibrations SSet.{0} p ∧
      i ≫ s = flip ≫ i ∧ s ≫ p = p ≫ flip ∧
      i ≫ t = (𝟙 Two) ≫ i ∧ t ≫ p = p ≫ (𝟙 Two) ∧ s ≫ t ≠ t ≫ s := by
  let Q := (Two ⨯ Labels) ⨯ Labels
  let p : Q ⟶ Two := prod.fst ≫ prod.fst
  let a : Q ⟶ Labels := prod.fst ≫ prod.snd
  let b : Q ⟶ Labels := prod.snd
  let i : Two ⟶ Q := prod.lift (prod.lift (𝟙 Two) (falseLabel Two)) (falseLabel Two)
  let s : Q ⟶ Q := prod.lift (prod.lift (p ≫ flip) b) a
  let t : Q ⟶ Q := prod.lift (prod.lift p a) (falseLabel Q)
  have hip : i ≫ p = 𝟙 Two := by simp [i, p]
  have hp : trivialFibrations SSet.{0} p :=
    (trivialFibrations SSet.{0}).comp_mem _ _ (projection_trivial _) (projection_trivial _)
  have hi : trivialCofibrations SSet.{0} i := by
    let : Mono i := mono_of_mono_fac hip
    let := ((mem_trivialFibrations_iff _).1 hp).2
    exact (mem_trivialCofibrations_iff _).2
      ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
        weakEquivalence_of_postcomp_of_fac hip⟩
  refine ⟨Q, i, p, s, t, hip, hi, hp, ?_, ?_, ?_, ?_, ?_⟩
  · apply prod.hom_ext
    · apply prod.hom_ext <;> simp [i, s, p, b, Category.assoc]
    · simp [i, s, a]
  · simp [s, p, Category.assoc]
  · apply prod.hom_ext
    · apply prod.hom_ext <;> simp [i, t, p, a]
    · simp [i, t]
  · simp [t, p]
  · intro he
    have hb : falseLabel Q = a := by
      simpa [s, t, a, b, Category.assoc] using congrArg (fun f ↦ f ≫ b) he
    let v : (Δ[0] : SSet.{0}) ⟶ Q :=
      prod.lift (prod.lift (SSet.const false) (labelLift (fun _ ↦ true))) (falseLabel _)
    have hv : falseLabel (Δ[0] : SSet.{0}) = labelLift (fun _ ↦ true) := by
      simpa [v, a, Category.assoc] using congrArg (fun f ↦ v ≫ f) hb
    have hv' := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Labels ↦
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) 0) hv
    exact Bool.false_ne_true hv'

end

end HigherToposTheory.Examples.StrictificationFreeOrdinaryIndex
