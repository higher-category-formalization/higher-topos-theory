module

import HigherToposTheory.Chapter4.OriginalOrdinaryStrictificationCases
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.ReedyStructureData
import HigherToposTheory.Chapter1.SpacesComponents
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.ZMod.Basic

/-!
A nonconstant walking span can be strictified from its original simplicial
diagram. The ordinary projective Kan model supplies exactly the required
terminal replacement on the constructed strict output.

The Kan horn factorization also gives a strict representative of the regular
action of the cyclic group of order two.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed MorphismProperty SSet
open HigherToposTheory HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.CoherentDiagramComparison (WalkingIdem)
open HigherToposTheory.OriginalOrdinaryStrictification
open LeanFormalizations.Quasicategories (WalkingIdempotentEnd)

namespace HigherToposTheory.Examples.OriginalOrdinaryStrictification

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

private abbrev spanDiagram (b : Bool) := span (leg b) (𝟙 Point)

private theorem bifibrantValues (b : Bool) (x : WalkingSpan) :
    IsCofibrant ((spanDiagram b).obj x) ∧ IsFibrant ((spanDiagram b).obj x) := by
  refine ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, ?_⟩
  cases x with
  | none => exact (inferInstance : IsFibrant Point)
  | some j =>
    cases j
    · exact (inferInstance : IsFibrant Two)
    · exact (inferInstance : IsFibrant Point)

private abbrev original (b : Bool) :=
  bifibrantDiagramNerve (pointwiseBifibrantDiagram (spanDiagram b) (bifibrantValues b))

private theorem modelCompatible : IsSimplicialModelCategory.{0} SSet.{0} := by
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  let := kanQuillen_isMonoidalModelCategory.{0}
  exact isEnrichedModelCategory_iff_exists.2
    ⟨⟨kanEnrichedCotensors⟩, kanEnrichedTensors, kanEnrichedTensors_isModelCompatible⟩

private theorem two_not_iso_point : IsEmpty (Two ≅ Point) := by
  refine ⟨fun e ↦ ?_⟩
  let h : Bool ≃ PUnit := (π₀DiscreteKanEquiv Bool).symm.trans
    ((π₀Functor.mapIso e).toEquiv.trans (π₀DiscreteKanEquiv PUnit))
  exact Bool.false_ne_true (h.injective (Subsingleton.elim (h false) (h true)))

private abbrev arrowDiagram := ComposableArrows.mk₁ (leg false)

private theorem arrowBifibrantValues (j : Fin 2) :
    IsCofibrant (arrowDiagram.obj j) ∧ IsFibrant (arrowDiagram.obj j) := by
  refine ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, ?_⟩
  fin_cases j
  · exact (inferInstance : IsFibrant Point)
  · exact (inferInstance : IsFibrant Two)

/-- The inverse Reedy walking arrow from one point to two points has a strict
representative in the original bifibrant nerve. Its two values are nonisomorphic. -/
theorem walkingArrow_has_strictRepresentative :
    (∃ (G : Fin 2 ⥤ SSet.{0}) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic (bifibrantDiagramNerve (pointwiseBifibrantDiagram arrowDiagram arrowBifibrantValues))
        (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG))) ∧
      IsEmpty (arrowDiagram.obj 1 ≅ arrowDiagram.obj 0) := by
  have hR : (ReedyCategory.ofWellFoundedGT (Fin 2)).HasTrivialEndomorphisms :=
    ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨exists_strict_of_reedy hR modelCompatible _, two_not_iso_point⟩

private abbrev idemObject : WalkingIdem.{0} := PUnit.unit

private abbrev idemEdge : idemObject ⟶ idemObject := ULift.up WalkingIdempotentEnd.idempotent

private abbrev idemDiagram : WalkingIdem.{0} ⥤ SSet.{0} :=
  coyoneda.obj (Opposite.op idemObject) ⋙ SimplicialObject.const (Type 0)

private theorem idemBifibrantValues (j : WalkingIdem.{0}) :
    IsCofibrant (idemDiagram.obj j) ∧ IsFibrant (idemDiagram.obj j) :=
  ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
    (inferInstance : IsFibrant ((SimplicialObject.const (Type 0)).obj (idemObject ⟶ j)))⟩

/-- The discrete representable of the walking idempotent has a strict representative
in the original bifibrant nerve. Its idempotent acts nontrivially on the identity. -/
theorem walkingIdem_has_strictRepresentative :
    (∃ (G : WalkingIdem.{0} ⥤ SSet.{0}) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic (bifibrantDiagramNerve (pointwiseBifibrantDiagram idemDiagram idemBifibrantValues))
        (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG))) ∧
      idemDiagram.map idemEdge ≠ 𝟙 (idemDiagram.obj idemObject) := by
  refine ⟨exists_strict_of_walkingIdem modelCompatible _, fun h ↦ ?_⟩
  have hEdge := congrArg
    (fun f : idemDiagram.obj idemObject ⟶ idemDiagram.obj idemObject ↦
      f.app (Opposite.op (SimplexCategory.mk 0)) (𝟙 idemObject)) h
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down hEdge)

private abbrev WalkingInvolution := SingleObj (Multiplicative (ZMod 2))

private abbrev groupObject : WalkingInvolution := SingleObj.star _

private abbrev groupEdge : groupObject ⟶ groupObject := Multiplicative.ofAdd 1

private abbrev groupDiagram : WalkingInvolution ⥤ SSet.{0} :=
  coyoneda.obj (Opposite.op groupObject) ⋙ SimplicialObject.const (Type 0)

private theorem groupBifibrantValues (j : WalkingInvolution) :
    IsCofibrant (groupDiagram.obj j) ∧ IsFibrant (groupDiagram.obj j) :=
  ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
    (inferInstance : IsFibrant ((SimplicialObject.const (Type 0)).obj (groupObject ⟶ j)))⟩

/-- The regular two-element group action has a strict representative via
functorial terminal factorization. Its nonidentity element moves the identity
vertex in the input diagram. -/
theorem regularAction_has_strictRepresentative :
    (∃ (G : WalkingInvolution ⥤ SSet.{0})
      (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic
        (bifibrantDiagramNerve (pointwiseBifibrantDiagram groupDiagram groupBifibrantValues))
        (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG))) ∧
      groupDiagram.map groupEdge ≠ 𝟙 (groupDiagram.obj groupObject) := by
  constructor
  · apply exists_strict_of_functorialFactorization modelCompatible
    rw [← llp_eq_of_wfs (trivialCofibrations SSet.{0}) (fibrations SSet.{0}),
      SSet.modelCategoryQuillen.fibrations_eq]
    exact functorialFactorizationData _ _
  · intro h
    have hEdge := congrArg
      (fun f : groupDiagram.obj groupObject ⟶ groupDiagram.obj groupObject ↦
        f.app (Opposite.op (SimplexCategory.mk 0)) (𝟙 groupObject)) h
    change (𝟙 groupObject) ≫ groupEdge = 𝟙 groupObject at hEdge
    rw [Category.id_comp] at hEdge
    change (1 : ZMod 2) = 0 at hEdge
    exact one_ne_zero hEdge

private theorem compatibleReplacement (b : Bool) :
    HasCompatibleReplacement (cofibrantStrictification modelCompatible (original b)) := by
  let G₀ := (cofibrantStrictification modelCompatible (original b)).strict
  let : ModelCategory (WalkingSpan ⥤ SSet.{0}) := projectiveKanQuillenModelCategory WalkingSpan
  let d := factorizationData (trivialCofibrations (WalkingSpan ⥤ SSet.{0}))
    (fibrations (WalkingSpan ⥤ SSet.{0})) (terminal.from G₀)
  have hf : projectiveFibrations WalkingSpan SSet.{0} d.p := by
    rw [← projectiveKanQuillenModelCategory_fibrations]
    exact d.hp
  have hc : projectiveCofibrations WalkingSpan SSet.{0} d.i := by
    rw [← projectiveKanQuillenModelCategory_cofibrations]
    exact d.hi.1
  have hw : diagramWeakEquivalences WalkingSpan SSet.{0} d.i := by
    rw [← projectiveKanQuillenModelCategory_weakEquivalences]
    exact d.hi.2
  have hi : injectiveCofibrations WalkingSpan SSet.{0} d.i :=
    projectiveCofibrations_le_injectiveCofibrations _ hc
  refine ⟨d.Z, d.i, fun j ↦ ?_, fun j ↦ ⟨hi j, hw j⟩⟩
  exact (isFibrant_iff_of_isTerminal (d.p.app j)
    (terminalIsTerminal.isTerminalObj ((evaluation WalkingSpan SSet.{0}).obj j) _)).2
    ((fibration_iff _).2 (hf j))

/-- The original diagram of the walking span has a strict representative
in the same bifibrant nerve. The two original values have distinct
component sets. -/
theorem walkingSpan_has_strictRepresentative (b : Bool) :
    (∃ (G : WalkingSpan ⥤ SSet.{0}) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic (original b) (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG))) ∧
      IsEmpty ((spanDiagram b).obj WalkingSpan.left ≅ (spanDiagram b).obj WalkingSpan.zero) := by
  obtain ⟨Y, η, hY, hη⟩ := compatibleReplacement b
  have hQ (j : WalkingSpan) : IsCofibrant (Y.obj j) ∧ IsFibrant (Y.obj j) :=
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, hY j⟩
  exact ⟨⟨Y, hQ, homotopic_of_bifibrantCover modelCompatible (original b) (𝟙 Y)
    hQ hY (fun _ ↦ inferInstance) η (fun j ↦ ((mem_trivialCofibrations_iff _).1 (hη j)).2)⟩,
    two_not_iso_point⟩

/-- The weak replacement of the weighted walking span already has bifibrant
values in simplicial sets. Its identity cover recovers the original diagram. -/
theorem walkingSpan_homotopic_to_weakFibrantReplacement (b : Bool) :
    let r := weakFibrantDiagramReplacement modelCompatible
      (cofibrantStrictification modelCompatible (original b)).strict
    ∃ (hG : ∀ j, IsCofibrant (r.target.obj j) ∧ IsFibrant (r.target.obj j)),
      AreHomotopic (original b) (bifibrantDiagramNerve (pointwiseBifibrantDiagram r.target hG)) ∧
        IsEmpty ((spanDiagram b).obj WalkingSpan.left ≅ (spanDiagram b).obj WalkingSpan.zero) := by
  intro r
  have hG (j : WalkingSpan) : IsCofibrant (r.target.obj j) ∧ IsFibrant (r.target.obj j) :=
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, r.fibrant j⟩
  exact ⟨hG, homotopic_of_bifibrantCover_of_weakFibrantReplacement modelCompatible (original b)
    (𝟙 r.target) hG (fun _ ↦ inferInstance), two_not_iso_point⟩

end

end HigherToposTheory.Examples.OriginalOrdinaryStrictification
