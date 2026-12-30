module

import all Examples.StrictificationLimitObstruction
import all HigherToposTheory.Chapter1.HigherHornTrivialKan
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
import HigherToposTheory.Chapter4.StrictificationRelativeSmallObject
import all HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import all HigherToposTheory.Chapter6.GroupoidObjectCriteria

/-!
# A moving bifibrant factorization with a relative cell test

The target is the projective simplicial model category on the walking
idempotent. The outer walking span moves from an empty value to a value
with a vertex. The test family for the chosen fibrant replacement consists
of free horns in dimensions at least two. Its lifting property detects
fibrancy of the source even when the comparison is not a fibration.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.Examples.StrictificationLimitObstruction
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.WeakExponentialLimit.Dugger

namespace HigherToposTheory.Examples.StrictificationRelativeSmallObject

noncomputable section

attribute [local instance] kanQuillenModelCategory kanQuillen_isMonoidalModelCategory

local instance : ModelCategory D := projectiveKanQuillenModelCategory Index
local instance : EnrichedOrdinaryCategory SSet.{0} D :=
  projectivePresheafEnrichedOrdinaryCategory Index

private theorem modelCondition : IsSimplicialModelCategory.{0} D :=
  inverseSpan_limit_loses_cofibrancy.1

private theorem enrichedCondition : IsEnrichedModelCategory SSet.{0} D :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.2 modelCondition

private def tensors : EnrichedTensors SSet.{0} D := enrichedCondition.tensored.some
private def cotensors : EnrichedCotensors SSet.{0} D := enrichedCondition.cotensored.some

private theorem compatible : tensors.IsModelCompatible :=
  (tensors.isLeftQuillenBifunctor_iff cotensors).1 (enrichedCondition.tensor tensors)

private abbrev seed := span (initial.to regular) (𝟙 (⊥_ D))
private abbrev augmentation := coherentRealizationOrdinaryAugmentation WalkingSpan
private abbrev coherent :=
  (restriction D augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem seedCofibrant (i : WalkingSpan) : IsCofibrant (seed.obj i) := by
  have h : IsCofibrant (⊥_ D) :=
    (isCofibrant_iff_of_isInitial (𝟙 _) initialIsInitial).2 inferInstance
  cases i with
  | none => exact h
  | some k =>
    cases k
    · exact cofibrant_regular
    · exact h

private theorem coherentCofibrant (x : coherentRealization.obj (nerve WalkingSpan)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  seedCofibrant (augmentation.obj x)

private def result : Result coherent :=
  strictification tensors cotensors compatible coherent coherentCofibrant

private def replacement := weakFibrantDiagramReplacement modelCondition result.strict

private abbrev tests : MorphismProperty D := projectiveGenerators Index higherHornInclusions

private theorem higherHorns_le_horns : higherHornInclusions.{0} ≤ SSet.modelCategoryQuillen.J := by
  unfold higherHornInclusions
  rintro _ _ _ ⟨⟨n, i⟩⟩
  exact SSet.modelCategoryQuillen.horn_ι_mem_J (n + 2) i

private theorem detectsFibrancy {U Y : D} (p : U ⟶ Y) [IsFibrant Y] (hp : tests.rlp p) :
    IsFibrant U := by
  apply RelativeNerve.isFibrant_of_kanValues
  intro j
  let := RelativeNerve.kanComplex_obj_of_projectiveFibrant Y j
  exact kanComplexOfHigherHornLifts (p.app j) ((higherHornInclusions_rlp_iff _).1
    (le_of_eq (projectiveGenerators_rlp Index higherHornInclusions) p hp j))

private def components {X Y : D} (f : X ⟶ Y) (hf : WeakEquivalence f) :
    (X.obj j).π₀ ≃ (Y.obj j).π₀ := by
  have h : diagramWeakEquivalences Index SSet.{0} f :=
    projectiveKanQuillenModelCategory_weakEquivalences Index ▸ (weakEquivalence_iff f).1 hf
  exact Equiv.ofBijective _ ((isIso_iff_bijective (π₀Functor.map (f.app j))).1
    (simplicialGeometricWeakEquivalences_invertedBy_components (f.app j) (h j)))

private theorem initialComponentsEmpty : IsEmpty (((⊥_ D).obj j).π₀) := by
  let Z : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty
  let f := (initialIsInitial.isInitialObj ((evaluation Index SSet.{0}).obj j) (⊥_ D)).to Z
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective x
  exact PEmpty.elim (f.app _ v)

/-- The original weighted strict span admits a pointwise bifibrant weak cover
of its actual chosen replacement using the finite-domain test family.
The cover still separates the left endpoint from the apex. -/
theorem movingWeightedSpan_has_bifibrant_smallObjectCover :
    ∃ (Q : WalkingSpan ⥤ D) (i : result.strict ⟶ Q) (p : Q ⟶ replacement.target),
      i ≫ p = replacement.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧ WeakEquivalence (p.app j)) ∧
      IsEmpty (Q.obj WalkingSpan.left ≅ Q.obj WalkingSpan.zero) := by
  let : HasSmallObjectArgument.{0} higherHornInclusions.{0} :=
    higherHornInclusions_hasSmallObjectArgument
  let : HasSmallObjectArgument.{0} tests :=
    projectiveGenerators_hasSmallObjectArgument higherHornInclusions
  let : HasSmallObjectArgument.{0} (projectiveGenerators WalkingSpan tests) :=
    projectiveGenerators_hasSmallObjectArgument tests
  have hTests : tests ≤ trivialCofibrations D := by
    rw [← fibrations_llp]
    apply (le_llp_rlp tests).trans (antitone_llp ?_)
    rw [projectiveGenerators_rlp, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro _ _ f hf k
    exact antitone_rlp higherHorns_le_horns _ (hf k)
  obtain ⟨Q, i, p, fac, _, h⟩ :=
    exists_bifibrantFactorization_of_relativeSmallObject replacement.η result.cofibrant
      replacement.weakEquivalence tests hTests (fun k {_} p _ _ hp ↦ by
        let := replacement.fibrant k
        exact detectsFibrancy p hp)
  obtain ⟨r, hr⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) tensors cotensors compatible coherentCofibrant (fun x ↦ by
      rw [component_id]
      infer_instance)
  refine ⟨Q, i, p, fac, fun k ↦ (h k).2, ⟨fun e ↦ ?_⟩⟩
  let c (k : WalkingSpan) : ((Q.obj k).obj j).π₀ ≃ ((seed.obj k).obj j).π₀ :=
    (components (i.app k) ((mem_trivialCofibrations_iff _).1 (h k).1).2).symm.trans
      (components (r.app k) (hr k))
  let z : ((Q.obj WalkingSpan.left).obj j).π₀ :=
    (c WalkingSpan.left).symm (SSet.π₀.mk (regularVertex (𝟙 j)))
  let e₀ := (π₀Functor.mapIso (((evaluation Index SSet.{0}).obj j).mapIso e)).toEquiv
  exact initialComponentsEmpty.false (c WalkingSpan.zero (e₀ z))

open Opposite WalkingArrowProduct
open scoped Simplicial

/-- A weak equivalence into a fibrant value can pass all higher horn tests
without being a fibration. -/
theorem higherHorn_test_allows_a_nonfibration :
    let p : labelNerve PUnit ⟶ labelNerve Bool := labelMap (fun _ ↦ false)
    IsFibrant (labelNerve Bool) ∧ WeakEquivalence p ∧ higherHornInclusions.rlp p ∧
      ¬ Fibration p := by
  intro p
  let q : labelNerve Bool ⟶ labelNerve PUnit := labelMap (fun _ ↦ PUnit.unit)
  have hq : trivialFibrations SSet.{0} q := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact labelMap_rlp_monomorphisms (fun y ↦ ⟨false, Subsingleton.elim _ y⟩)
  let t : IsTerminal (labelNerve PUnit) :=
    IsTerminal.ofUniqueHom (fun _ ↦ labelLift (fun _ ↦ PUnit.unit))
      (fun _ _ ↦ label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _))
  let e := t.uniqueUpToIso terminalIsTerminal
  have hT : IsFibrant (labelNerve Bool) := by
    let := ((mem_trivialFibrations_iff _).1 hq).1
    change Fibration (terminal.from (labelNerve Bool))
    rw [show terminal.from (labelNerve Bool) = q ≫ e.hom from terminalIsTerminal.hom_ext _ _]
    infer_instance
  have hW : WeakEquivalence p := by
    let := ((mem_trivialFibrations_iff _).1 hq).2
    exact weakEquivalence_of_postcomp_of_fac (t.hom_ext (p ≫ q) (𝟙 _))
  refine ⟨hT, hW, (higherHornInclusions_rlp_iff p).2 ?_, ?_⟩
  · intro n i
    constructor
    intro a b s
    let l := t.from (Δ[n + 2] : SSet.{0})
    refine ⟨⟨l, t.hom_ext _ _, label_eq_on_vertices (fun x ↦ ?_)⟩⟩
    have hx : x ∈ (horn (n + 2) i).obj (op ⦋0⦌) := by simp
    let x' : (horn (n + 2) i : SSet.{0}) _⦋0⦌ := ⟨x, hx⟩
    have h := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app s.w _) x') 0
    change false = b.app _ x 0 at h
    exact h
  · intro hp
    have hLift : (monomorphisms SSet.{0}).rlp p := by
      rw [← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
      exact (mem_trivialFibrations_iff _).2 ⟨hp, hW⟩
    let v : Δ[0] ⟶ labelNerve Bool := labelLift (fun _ ↦ true)
    let a := initial.to (Δ[0] : SSet.{0})
    have hMono : Mono a := by
      rw [NatTrans.mono_iff_mono_app]
      intro n
      rw [mono_iff_injective]
      intro x
      exact ((Types.initial_iff_empty _).1
        ⟨initialIsInitial.isInitialObj ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj n)⟩).elim x
    let := hLift a hMono
    let square : CommSq (initial.to (labelNerve PUnit)) a p v :=
      ⟨initialIsInitial.hom_ext _ _⟩
    have h := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app square.fac_right _)
      (stdSimplex.obj₀Equiv.symm 0)) 0
    change false = true at h
    contradiction

end

end HigherToposTheory.Examples.StrictificationRelativeSmallObject
