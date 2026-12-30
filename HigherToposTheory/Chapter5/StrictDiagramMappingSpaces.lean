module

public import HigherToposTheory.Chapter5.StrictDiagramSlices
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial

/-!
# Mapping spaces of projectively cofibrant diagrams

The mapping space of strict diagrams on a small category is invariant under pointwise weak
equivalences of the target between diagrams of Kan complexes, when the source is projectively
cofibrant. It is invariant under pointwise weak equivalences of projectively cofibrant sources,
when the target has Kan values.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HomotopicalAlgebra

universe u

namespace HigherToposTheory.StrictDiagram

noncomputable section

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (J : Type u) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

variable {C : Type u} [SmallCategory C]

/-- A pointwise weak equivalence of diagrams. -/
def IsPointwise {F G : C ⥤ SSet.{u}} (w : F ⟶ G) : Prop :=
  ∀ c, simplicialGeometricWeakEquivalences (w.app c)

section Model

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

/-- The weak equivalences of the projective model structure are the pointwise weak equivalences. -/
theorem weakEquivalence_iff_isPointwise {F G : C ⥤ SSet.{u}} (w : F ⟶ G) :
    WeakEquivalence w ↔ IsPointwise w := by
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  rfl

/-- The lifting property characterizes the projectively cofibrant diagrams. -/
theorem isCofDiagram_iff (F : C ⥤ SSet.{u}) : IsCofDiagram F ↔ IsCofibrant F := by
  have hq {Y Z : C ⥤ SSet.{u}} (q : Y ⟶ Z) :
      trivialFibrations (C ⥤ SSet.{u}) q ↔
        ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (q.app c) := by
    have h : (MorphismProperty.monomorphisms SSet.{u}).rlp = trivialFibrations SSet.{u} := by
      rw [← cofibrations_rlp]
      rfl
    rw [h, trivialFibrations, trivialFibrations, projectiveKanQuillenModelCategory_fibrations,
      projectiveKanQuillenModelCategory_weakEquivalences]
    exact ⟨fun k c ↦ ⟨k.1 c, k.2 c⟩, fun k ↦ ⟨fun c ↦ (k c).1, fun c ↦ (k c).2⟩⟩
  constructor
  · intro h
    rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
    intro Y Z q hq'
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := h q ((hq q).1 hq') g
    exact ⟨⟨l, initialIsInitial.hom_ext _ _, hl⟩⟩
  · intro h Y Z q hq' g
    have h' : Cofibration (initial.to F) := inferInstance
    rw [cofibration_iff, ← trivialFibrations_llp] at h'
    have := h' q ((hq q).2 hq')
    have sq : CommSq (initial.to Y) (initial.to F) q g := ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩

private theorem isFibrant_of_kanComplex (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsFibrant F := by
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  intro c
  refine (SSet.modelCategoryQuillen.fibration_iff _).1 ?_
  have h : IsTerminal ((⊤_ (C ⥤ SSet.{u})).obj c) :=
    terminalIsTerminal.isTerminalObj ((evaluation C SSet.{u}).obj c)
  have : (F.obj c).KanComplex := hF c
  have e : (terminal.from F).app c = terminal.from (F.obj c) ≫ h.from _ := h.hom_ext _ _
  rw [e]
  have : IsIso (h.from (⊤_ SSet.{u})) := isIso_of_isTerminal terminalIsTerminal h _
  infer_instance

/-- The projectively fibrant diagrams are the diagrams of Kan complexes. -/
theorem isFibrant_iff_kanComplex (F : C ⥤ SSet.{u}) :
    IsFibrant F ↔ ∀ c, (F.obj c).KanComplex := by
  refine ⟨fun hF c ↦ ?_, isFibrant_of_kanComplex F⟩
  have hf := (fibration_iff _).1 ((isFibrant_iff F).1 hF)
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hf
  have : Fibration ((terminal.from F).app c) :=
    (SSet.modelCategoryQuillen.fibration_iff ((terminal.from F).app c)).2 (hf c)
  exact (isFibrant_iff_of_isTerminal ((terminal.from F).app c)
    (terminalIsTerminal.isTerminalObj ((evaluation C SSet.{u}).obj c) _)).2 this

/-- Mapping out of a projectively cofibrant diagram preserves pointwise weak equivalences between
diagrams of Kan complexes. -/
theorem weakEquivalence_eHomWhiskerLeft {X F G : C ⥤ SSet.{u}} (hX : IsCofDiagram X)
    (w : F ⟶ G) (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (hw : IsPointwise w) :
    simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{u} X w) := by
  obtain ⟨T, hT⟩ := WeakExponentialLimit.Dugger.projectivePresheaf_isSimplicialModelCategory C
  have := (isCofDiagram_iff X).1 hX
  have := isFibrant_of_kanComplex F hF
  have := isFibrant_of_kanComplex G hG
  have := (weakEquivalence_iff_isPointwise w).2 hw
  exact (weakEquivalence_iff _).1
    (((T.enrichedModelTensors hT).tensorHomQuillen X).map_fibrant_weakEquivalence w)

/-- Mapping into a diagram of Kan complexes preserves pointwise weak equivalences between
projectively cofibrant diagrams. -/
theorem weakEquivalence_eHomWhiskerRight {X Y F : C ⥤ SSet.{u}} (hX : IsCofDiagram X)
    (hY : IsCofDiagram Y) (hF : ∀ c, (F.obj c).KanComplex) (w : X ⟶ Y) (hw : IsPointwise w) :
    simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} w F) := by
  obtain ⟨T, hT⟩ := WeakExponentialLimit.Dugger.projectivePresheaf_isSimplicialModelCategory C
  have := (isCofDiagram_iff X).1 hX
  have := (isCofDiagram_iff Y).1 hY
  have := isFibrant_of_kanComplex F hF
  have := (weakEquivalence_iff_isPointwise w).2 hw
  have : IsIso ((weakEquivalences (C ⥤ SSet.{u})).Q.map w) :=
    (weakEquivalence_iff_localization_isIso w).1 inferInstance
  exact (isIso_derivedMappingInto_map_iff T hT F w).1 inferInstance

/-- The mapping space from a projectively cofibrant diagram to a diagram of Kan complexes is a
Kan complex. -/
theorem kanComplex_eHom {X F : C ⥤ SSet.{u}} (hX : IsCofDiagram X)
    (hF : ∀ c, (F.obj c).KanComplex) : (X ⟶[SSet.{u}] F).KanComplex := by
  have := (isCofDiagram_iff X).1 hX
  have := isFibrant_of_kanComplex F hF
  exact (WeakExponentialLimit.Dugger.projectivePresheaf_isSimplicialModelCategory C).kanComplex_eHom
    X F

end Model

end

end HigherToposTheory.StrictDiagram
