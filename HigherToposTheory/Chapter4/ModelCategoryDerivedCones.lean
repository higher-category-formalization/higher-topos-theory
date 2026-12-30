module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Strict cones for derived colimits and limits

A projectively cofibrant diagram has a colimit represented by its ordinary
colimit followed by fibrant replacement. The injectively fibrant case uses
ordinary limits followed by cofibrant replacement. These constructions preserve
the supplied strict diagram.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe u v w

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A]
  [ModelCategory A]
  [ModelCategory (I ⥤ A)]

/-- When the diagram cofibrations and fibrations are componentwise
cofibrations and fibrations, bifibrancy descends to each actual value. -/
theorem diagram_pointwise_bifibrant
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) ≤ projectiveFibrations I A)
    (F : I ⥤ A) [IsCofibrant F] [IsFibrant F] (j : I) :
    IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j) := by
  let i := (Functor.isInitialConst I initialIsInitial).to F
  let p := (Functor.isTerminalConst I terminalIsTerminal).from F
  have hi := (isCofibrant_iff_of_isInitial i (Functor.isInitialConst I initialIsInitial)).1
    (inferInstance : IsCofibrant F)
  have hp := (isFibrant_iff_of_isTerminal p (Functor.isTerminalConst I terminalIsTerminal)).1
    (inferInstance : IsFibrant F)
  exact ⟨(isCofibrant_iff _).2
    ((injectiveCofibrations_iff i).1 (hC _ ((cofibration_iff _).1 hi)) j),
    (isFibrant_iff _).2 ((projectiveFibrations_iff p).1 (hF _ ((fibration_iff _).1 hp)) j)⟩

section Projective
variable [HasColimitsOfShape I A]

variable (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
  (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)

include hF hW in
/-- The constant right adjoint is right Quillen for the projective model,
so the ordinary colimit functor is left Quillen. -/
theorem isQuillenAdjunction_colimConst_projective :
    IsQuillenAdjunction (colimConstAdj (J := I) (C := A)) := by
  constructor
  · intro X Y f hf
    rw [← trivialFibrations_llp]
    intro B C p hp
    apply (colimConstAdj.hasLiftingProperty_iff f p).2
    rw [← trivialFibrations_llp] at hf
    apply hf
    rw [trivialFibrations, hF, hW]
    exact ⟨fun _ ↦ hp.1, fun _ ↦ hp.2⟩
  · intro X Y f hf
    rw [← fibrations_llp]
    intro B C p hp
    apply (colimConstAdj.hasLiftingProperty_iff f p).2
    rw [← fibrations_llp] at hf
    apply hf
    rw [hF]
    exact fun _ ↦ hp

include hF hW in
/-- The derived colimit cocone on a projectively cofibrant diagram has a
bifibrant apex and a weak equivalence from its ordinary colimit. -/
theorem exists_projective_colimitCocone (F : I ⥤ A) [IsCofibrant F] :
    ∃ c : Cocone F, IsCofibrant c.pt ∧ IsFibrant c.pt ∧
      WeakEquivalence (colimit.desc F c) := by
  let : IsCofibrant (colimit F) :=
    (isQuillenAdjunction_colimConst_projective hF hW).isCofibrant_obj F
  let d := factorizationData (trivialCofibrations A) (fibrations A) (terminal.from (colimit F))
  let : Cofibration d.i := (cofibration_iff _).2 d.hi.1
  let : IsFibrant d.Z := (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).2
    ((fibration_iff _).2 d.hp)
  let c := (colimit.cocone F).extend d.i
  have hc : colimit.desc F c = d.i := by
    apply colimit.hom_ext
    intro j
    exact colimit.ι_desc c j
  refine ⟨c, isCofibrant_of_cofibration d.i, ‹IsFibrant d.Z›, ?_⟩
  rw [hc]
  exact (weakEquivalence_iff _).2 d.hi.2

end Projective

section Injective
variable [HasLimitsOfShape I A]

variable (hC : cofibrations (I ⥤ A) = injectiveCofibrations I A)
  (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
  (hF : fibrations (I ⥤ A) = injectiveFibrations I A)

include hC hW in
/-- The ordinary limit functor is right Quillen for the injective model. -/
theorem isQuillenAdjunction_constLim_injective :
    IsQuillenAdjunction (constLimAdj (J := I) (C := A)) where
  map_cofibration {X Y} f hf := by
    rw [hC]
    exact fun _ ↦ hf
  map_trivialCofibration {X Y} f hf := by
    rw [trivialCofibrations, hC, hW]
    exact ⟨fun _ ↦ hf.1, fun _ ↦ hf.2⟩

include hC hW hF in
/-- The derived limit cone on an injectively fibrant diagram has a bifibrant
apex. Its actual map into the ordinary limit is a weak equivalence, and the
identity replacement verifies the Book's homotopy-limit predicate. -/
theorem exists_injective_limitCone (F : I ⥤ A) [IsFibrant F] :
    ∃ c : Cone F, IsCofibrant c.pt ∧ IsFibrant c.pt ∧
      WeakEquivalence (limit.lift F c) ∧ IsHomotopyLimit c := by
  let : IsFibrant (limit F) :=
    (isQuillenAdjunction_constLim_injective hC hW).isFibrant_obj F
  let d := factorizationData (cofibrations A) (trivialFibrations A) (initial.to (limit F))
  let : Fibration d.p := ((mem_trivialFibrations_iff _).1 d.hp).1
  let : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2
    ((cofibration_iff _).2 d.hi)
  let c := (limit.cone F).extend d.p
  have hc : limit.lift F c = d.p := by
    apply limit.hom_ext
    intro j
    exact limit.lift_π c j
  have hweak : WeakEquivalence (limit.lift F c) := by
    rw [hc]
    exact ((mem_trivialFibrations_iff _).1 d.hp).2
  refine ⟨c, ‹IsCofibrant d.Z›, isFibrant_of_fibration d.p, hweak, ?_⟩
  let R : InjectiveFibrantReplacement F :=
    ⟨F, 𝟙 F, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), by
      rw [IsInjectivelyFibrant, ← hF, ← fibration_iff]
      exact (isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst I terminalIsTerminal)).1
        inferInstance⟩
  have hR : R.comparison c = limit.lift F c := by
    apply limit.hom_ext
    intro j
    simp [R, InjectiveFibrantReplacement.comparison, Cone.postcompose]
  exact ⟨R, hR.symm ▸ hweak⟩

end Injective

end HigherToposTheory
