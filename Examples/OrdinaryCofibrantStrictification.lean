module

import HigherToposTheory.Chapter4.WeightedStrictificationLifting
import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
import HigherToposTheory.Chapter4.StrictificationTransfiniteLifts
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import HigherToposTheory.Chapter4.StrictDiagramMappingPath
import HigherToposTheory.Chapter4.EnrichedChunkPathObject
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
The strict diagram produced from a walking span with a chosen map from
one point to two points has different component sets at those objects.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.OrdinaryCofibrantStrictification

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private abbrev augmentation := coherentRealizationOrdinaryAugmentation WalkingSpan
private abbrev diagram (b : Bool) := span (leg b) (𝟙 Point)
private abbrev coherent (b : Bool) :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich (diagram b)))

private def result (b : Bool) : Result (coherent b) :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    (coherent b) (fun _ ↦ (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private def componentsEquiv {X Y : SSet.{0}} (f : X ⟶ Y) (h : WeakEquivalence f) : X.π₀ ≃ Y.π₀ :=
  Equiv.ofBijective _ ((isIso_iff_bijective (π₀Functor.map f)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components f ((weakEquivalence_iff f).1 h)))

private def compareComponents (b : Bool) (j : WalkingSpan) :
    ((diagram b).obj j).π₀ ≃ ((result b).strict.obj j).π₀ := by
  let c := LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve WalkingSpan) (nerveEquiv.symm j)
  let r := result b
  let l := componentsEquiv (component r.span.left c) (r.span.weak_left c)
  let g := componentsEquiv (component r.span.right c) (r.span.weak_right c)
  have e : (augmentation.obj c : WalkingSpan) = j := coherentRealizationOrdinaryAugmentation_vertex j
  change ((diagram b).obj j).π₀ ≃ (r.strict.obj j).π₀
  rw [← e]
  exact l.symm.trans g

/-- The strict output has two components at the left endpoint and one
at the apex, so it cannot have isomorphic values at the two objects. -/
theorem strictValues_differ (b : Bool) :
    IsEmpty ((result b).strict.obj WalkingSpan.left ≅ (result b).strict.obj WalkingSpan.zero) := by
  refine ⟨fun e ↦ ?_⟩
  let h : Bool ≃ PUnit :=
    (π₀DiscreteKanEquiv Bool).symm.trans ((compareComponents b WalkingSpan.left).trans
      ((π₀Functor.mapIso e).toEquiv.trans ((compareComponents b WalkingSpan.zero).symm.trans
        (π₀DiscreteKanEquiv PUnit))))
  exact Bool.false_ne_true (h.injective (Subsingleton.elim (h false) (h true)))

private theorem exists_productCover (Y : WalkingSpan ⥤ SSet.{0}) :
    ∃ (Q : WalkingSpan ⥤ SSet.{0}) (q : Q ⟶ Y),
      ∀ j, trivialFibrations SSet.{0} (q.app j) := by
  let d := MorphismProperty.factorizationData (cofibrations SSet.{0})
    (trivialFibrations SSet.{0}) (terminal.from Two)
  let Q : WalkingSpan ⥤ SSet.{0} :=
    { obj := fun j ↦ Y.obj j ⨯ d.Z
      map := fun f ↦ prod.map (Y.map f) (𝟙 d.Z)
      map_id := fun j ↦ by rw [Y.map_id, prod.map_id_id]
      map_comp := fun f g ↦ by
        apply prod.hom_ext <;> simp [Y.map_comp] }
  let q : Q ⟶ Y :=
    { app := fun _ ↦ prod.fst
      naturality := fun _ _ _ ↦ prod.map_fst _ _ }
  refine ⟨Q, q, fun j ↦ ?_⟩
  have hd : d.p = terminal.from d.Z := terminal.hom_ext _ _
  exact (trivialFibrations SSet.{0}).of_isPullback
    (IsPullback.of_hasBinaryProduct' (Y.obj j) d.Z).flip (hd ▸ d.hp)

private theorem moving_of_weak (b : Bool) {Q : WalkingSpan ⥤ SSet.{0}}
    (l : (result b).strict ⟶ Q) (h : ∀ j, WeakEquivalence (l.app j)) :
    IsEmpty (Q.obj WalkingSpan.left ≅ Q.obj WalkingSpan.zero) := by
  refine ⟨fun e ↦ ?_⟩
  let components (j : WalkingSpan) :=
    (compareComponents b j).trans (componentsEquiv (l.app j) (h j))
  let he : Bool ≃ PUnit := (π₀DiscreteKanEquiv Bool).symm.trans
    ((components WalkingSpan.left).trans ((π₀Functor.mapIso e).toEquiv.trans
      ((components WalkingSpan.zero).symm.trans (π₀DiscreteKanEquiv PUnit))))
  exact Bool.false_ne_true (he.injective (Subsingleton.elim (he false) (he true)))

/-- The natural lifting test applies to a product cover of the strict walking
span. The cover has different component sets at its left endpoint and apex. -/
theorem strictLift_has_moving_cover (b : Bool) :
    ∃ (Q : WalkingSpan ⥤ SSet.{0}) (q : Q ⟶ (result b).strict)
      (l : (result b).strict ⟶ Q),
      l ≫ q = 𝟙 _ ∧ IsEmpty (Q.obj WalkingSpan.left ≅ Q.obj WalkingSpan.zero) := by
  let Y := (result b).strict
  obtain ⟨Q, q, hq⟩ := exists_productCover Y
  have hproj : HigherToposTheory.projectiveCofibrations WalkingSpan SSet.{0} (initial.to Y) :=
    strictification_projectiveCofibrations_initial kanEnrichedTensors kanEnrichedCotensors
      kanEnrichedTensors_isModelCompatible (coherent b)
      (fun _ ↦ (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have hlift : HasLiftingProperty (initial.to Y) q :=
    hproj q ⟨fun j ↦ (hq j).1, fun j ↦ (hq j).2⟩
  let sq : CommSq (initial.to Q) (initial.to Y) q (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let := hlift.sq_hasLift sq
  refine ⟨Q, q, sq.lift, sq.fac_right, moving_of_weak b sq.lift (fun j ↦ ?_)⟩
  let := ((mem_trivialFibrations_iff _).1 (hq j)).2
  exact weakEquivalence_of_postcomp_of_fac (congrArg (fun α ↦ α.app j) sq.fac_right)

/-- The lift across a bifibrant cover of a weak fibrant replacement is a
pointwise weak equivalence and retains the two different component counts. -/
theorem weakLift_has_moving_bifibrant_cover (b : Bool) :
    ∃ (Q : WalkingSpan ⥤ SSet.{0}) (l : (result b).strict ⟶ Q),
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧ WeakEquivalence (l.app j)) ∧
      IsEmpty (Q.obj WalkingSpan.left ≅ Q.obj WalkingSpan.zero) := by
  let M : ModelCategory (WalkingSpan ⥤ SSet.{0}) := projectiveKanQuillenModelCategory WalkingSpan
  let := M
  let d := MorphismProperty.factorizationData (trivialCofibrations (WalkingSpan ⥤ SSet.{0}))
    (fibrations (WalkingSpan ⥤ SSet.{0})) (terminal.from (result b).strict)
  have hf : projectiveFibrations WalkingSpan SSet.{0} d.p :=
    projectiveKanQuillenModelCategory_fibrations WalkingSpan ▸ d.hp
  have hw : diagramWeakEquivalences WalkingSpan SSet.{0} d.i :=
    projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan ▸ d.hi.2
  have hY (j : WalkingSpan) : IsFibrant (d.Z.obj j) :=
    (isFibrant_iff_of_isTerminal (d.p.app j)
      (terminalIsTerminal.isTerminalObj ((evaluation WalkingSpan SSet.{0}).obj j) _)).2
      ((fibration_iff _).2 (hf j))
  obtain ⟨Q, q, hq⟩ := exists_productCover d.Z
  have hQ (j : WalkingSpan) : IsFibrant (Q.obj j) := by
    let := hY j
    let := ((mem_trivialFibrations_iff _).1 (hq j)).1
    exact isFibrant_of_fibration (q.app j)
  obtain ⟨l, hl⟩ := strictification_exists_weak_lift_of_fibrantCover
    kanEnrichedTensors kanEnrichedCotensors
    kanEnrichedTensors_isModelCompatible (coherent b)
    (fun _ ↦ (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    q hQ hY (fun j ↦ ((mem_trivialFibrations_iff _).1 (hq j)).2)
    d.i (fun j ↦ (weakEquivalence_iff _).2 (hw j))
  exact ⟨Q, l, fun j ↦ ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
    hQ j, hl j⟩, moving_of_weak b l hl⟩

private theorem kanModelCompatible : IsSimplicialModelCategory.{0} SSet.{0} := by
  let := kanQuillen_isMonoidalModelCategory.{0}
  exact isEnrichedModelCategory_iff_isSimplicialModelCategory.1
    (isEnrichedModelCategory_iff_exists.2
      ⟨⟨kanEnrichedCotensors⟩, kanEnrichedTensors, kanEnrichedTensors_isModelCompatible⟩)

/-- The chosen weak fibrant replacement of the weighted output still has two
components on the left and one at the apex of the walking span. -/
theorem weakFibrantReplacement_moves (b : Bool) :
    ∃ (Y : WalkingSpan ⥤ SSet.{0}) (η : (result b).strict ⟶ Y),
      (∀ j, IsFibrant (Y.obj j) ∧ WeakEquivalence (η.app j)) ∧
      IsEmpty (Y.obj WalkingSpan.left ≅ Y.obj WalkingSpan.zero) := by
  let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
  exact ⟨r.target, r.η, fun j ↦ ⟨r.fibrant j, r.weakEquivalence j⟩,
    moving_of_weak b r.η r.weakEquivalence⟩

/-- Solve all trivial-cofibration squares against the actual weighted comparison
at the next strict stage. The pointwise cofibrant extension retains the
different component counts of the walking span. -/
theorem localLiftExtension_over_weakFibrantReplacement_moves (b : Bool) :
    let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
    ∃ (H : WalkingSpan ⥤ SSet.{0}) (i : (result b).strict ⟶ H) (p : H ⟶ r.target),
      i ≫ p = r.η ∧ (∀ j, IsCofibrant (H.obj j) ∧ WeakEquivalence (p.app j)) ∧
      ExtendsTrivialCofibrationLifts i p ∧
      IsEmpty (H.obj WalkingSpan.left ≅ H.obj WalkingSpan.zero) := by
  intro r
  obtain ⟨H, i, p, hh, _, hi, hLift⟩ := exists_extendTrivialCofibrationLifts r.η
  have hiw (j : WalkingSpan) : WeakEquivalence (i.app j) := ((mem_trivialCofibrations_iff _).1 (hi j)).2
  refine ⟨H, i, p, hh, fun j ↦ ⟨?_, ?_⟩, hLift, moving_of_weak b i hiw⟩
  · let := (result b).cofibrant j
    let := ((mem_trivialCofibrations_iff _).1 (hi j)).1
    exact isCofibrant_of_cofibration (i.app j)
  · let := hiw j
    let := r.weakEquivalence j
    exact weakEquivalence_of_precomp_of_fac (congrArg (fun α ↦ α.app j) hh)

/-- Simultaneously attach the chosen component factorizations over the actual
weak replacement of the walking span. The strict extension is still
pointwise cofibrant and retains the different component counts. -/
theorem freeCellExtension_over_weakFibrantReplacement_moves (b : Bool) :
    let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
    ∃ (H : WalkingSpan ⥤ SSet.{0}) (i : (result b).strict ⟶ H) (p : H ⟶ r.target),
      i ≫ p = r.η ∧ (∀ j, IsCofibrant (H.obj j) ∧ WeakEquivalence (p.app j)) ∧
      IsEmpty (H.obj WalkingSpan.left ≅ H.obj WalkingSpan.zero) := by
  intro r
  obtain ⟨H, i, p, fac, h, _, moves⟩ := localLiftExtension_over_weakFibrantReplacement_moves b
  exact ⟨H, i, p, fac, h, moves⟩

/-- The countable extension of the actual weighted walking span is bifibrant.
The finite horn domains factor through the stages, and the two different
component counts survive in the resulting strict diagram. -/
theorem countableLiftExtension_over_weakFibrantReplacement_moves (b : Bool) :
    let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
    ∃ (H : WalkingSpan ⥤ SSet.{0}) (i : (result b).strict ⟶ H) (p : H ⟶ r.target),
      i ≫ p = r.η ∧ (∀ j, IsCofibrant (H.obj j) ∧ IsFibrant (H.obj j) ∧
        Fibration (p.app j) ∧ WeakEquivalence (p.app j)) ∧
      IsEmpty (H.obj WalkingSpan.left ≅ H.obj WalkingSpan.zero) := by
  intro r
  obtain ⟨H, i, p, T, fac, hi, hLift⟩ := exists_transfiniteLiftExtension r.η ℕ
  have hiw (j : WalkingSpan) : WeakEquivalence (i.app j) := ((mem_trivialCofibrations_iff _).1 (hi j)).2
  have hp (j : WalkingSpan) : Fibration (p.app j) := by
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    intro D E g hg
    have hD : IsFinitelyPresentable.{0} D := by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
      obtain ⟨n, ⟨k⟩⟩ := hg
      infer_instance
    have hTC : trivialCofibrations SSet.{0} g := by
      rw [← fibrations_llp]
      intro X Z q hq
      exact (SSet.modelCategoryQuillen.fibration_iff q).1 ((fibration_iff _).2 hq) g hg
    constructor
    intro a c sq
    let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
    let := (isCardinalFiltered_aleph0_iff.{0} ℕ).2 inferInstance
    have hC := isColimitOfPreserves ((evaluation WalkingSpan SSet).obj j) T.isColimit
    obtain ⟨m, a', ha⟩ := IsCardinalPresentable.exists_hom_of_isColimit (κ := Cardinal.aleph0) hC a
    change a' ≫ (T.incl.app m).app j = a at ha
    subst a
    obtain ⟨l, hl, hr⟩ := hLift m j g hTC a' c sq
    exact ⟨⟨l, hl, hr⟩⟩
  refine ⟨H, i, p, fac, fun j ↦ ?_, moving_of_weak b i hiw⟩
  let := (result b).cofibrant j
  let := ((mem_trivialCofibrations_iff _).1 (hi j)).1
  let := hiw j
  let := hp j
  let := r.fibrant j
  let := r.weakEquivalence j
  exact ⟨isCofibrant_of_cofibration (i.app j), isFibrant_of_fibration (p.app j), hp j,
    weakEquivalence_of_precomp_of_fac (NatTrans.congr_app fac j)⟩

/-- A factorization of the final comparison on the two-component value can
be retracted over its chosen target on every bounded part of the countable
diagram. The comparison still distinguishes the left value and the apex. -/
theorem countableLiftExtension_retractsThroughWeightedStages (b : Bool) :
    let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
    ∃ (H : WalkingSpan ⥤ SSet.{0}) (i : (result b).strict ⟶ H) (p : H ⟶ r.target)
      (T : (projectiveFibrations WalkingSpan SSet.{0}).llp.TransfiniteCompositionOfShape ℕ i),
      i ≫ p = r.η ∧ IsEmpty (H.obj WalkingSpan.left ≅ H.obj WalkingSpan.zero) ∧
      ∃ (E : SSet.{0}) (g : H.obj WalkingSpan.left ⟶ E) (q : E ⟶ r.target.obj WalkingSpan.left),
        trivialCofibrations SSet.{0} g ∧ Fibration q ∧ g ≫ q = p.app WalkingSpan.left ∧
        ∀ m : ℕ, ∃ l : E ⟶ H.obj WalkingSpan.left, l ≫ p.app WalkingSpan.left = q ∧
          ∀ n ≤ m, (T.incl.app n).app WalkingSpan.left ≫ g ≫ l = (T.incl.app n).app WalkingSpan.left := by
  intro r
  obtain ⟨H, i, p, T, fac, hi, hRetract⟩ := exists_transfiniteLiftExtension_stageRetractions r.η ℕ
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{0}) (fibrations SSet.{0}) (p.app WalkingSpan.left)
  have hmove := moving_of_weak b i (fun j ↦ ((mem_trivialCofibrations_iff _).1 (hi j)).2)
  exact ⟨H, i, p, T, fac, hmove, d.Z, d.i, d.p, d.hi, (fibration_iff _).2 d.hp,
    d.fac, hRetract WalkingSpan.left d.i d.hi d.p d.fac⟩

/-- The mapping path of the identity of the chosen fibrant replacement
has a fibration to that replacement. The two component counts of the
weighted walking span persist in the mapping-path diagram. -/
theorem mappingPath_on_weakFibrantReplacement_moves (b : Bool) :
    let r := weakFibrantDiagramReplacement kanModelCompatible (result b).strict
    let P := StrictDiagramMappingPath.mappingPathFactorization kanEnrichedTensors
      kanEnrichedCotensors kanEnrichedTensors_isModelCompatible (𝟙 r.target) r.fibrant
    (∀ j, Fibration ((P.endpoints ≫ prod.snd).app j)) ∧
      IsEmpty (P.middle.obj WalkingSpan.left ≅ P.middle.obj WalkingSpan.zero) := by
  intro r P
  refine ⟨fun j ↦ (P.last_fibration_iff j (r.fibrant j)).2 (r.fibrant j), ?_⟩
  apply moving_of_weak b (r.η ≫ P.unit)
  intro j
  let := r.weakEquivalence j
  let := P.unit_weakEquivalence j
  change WeakEquivalence (r.η.app j ≫ P.unit.app j)
  infer_instance

end

end HigherToposTheory.Examples.OrdinaryCofibrantStrictification
