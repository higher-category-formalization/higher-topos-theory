module

public import HigherToposTheory.Chapter5.ColimitDiagramTrivialFibration
public import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Examples for the restriction of colimit diagrams (HTT §5.3.3)

1. **Positive witness.** The ∞-category of spaces admits small colimits, so for every small
   simplicial set `K` the restriction from the colimit diagrams in `Fun(K▹, S)` to `Fun(K, S)`
   is a trivial Kan fibration, and its simplicial set of sections is contractible.
2. **Negative control.** The existence of colimits cannot be dropped. In the empty
   quasicategory `∅` the empty diagram has no cone at all, so the restriction from the
   colimit diagrams in `Fun(∅▹, ∅)` to `Fun(∅, ∅)` has no section and is not a trivial Kan
   fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

namespace ColimitDiagramTrivialFibrationExample

noncomputable section

universe u

/-! ### Positive witness: spaces -/

/-- For every small shape, colimit diagrams of spaces restrict to their bases by a trivial Kan
fibration. -/
example (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    trivialKanFibrations (colimitDiagramRestriction K spaces.{u}) :=
  trivialKanFibrations_colimitDiagramRestriction fun d ↦ admitsSmallColimits_spaces d

/-- The sections of that restriction form a contractible simplicial set. -/
example (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    trivialKanFibrations
      (pullback.snd
        ((ihom (functorSimplicialSet K spaces.{u})).map (colimitDiagramRestriction K spaces.{u}))
        (functionSpaceDiagramPoint (𝟙 (functorSimplicialSet K spaces.{u})))) :=
  trivialKanFibrations_colimitDiagramSections fun d ↦ admitsSmallColimits_spaces d

/-! ### Negative control: the empty quasicategory -/

/-- The empty simplicial set. -/
abbrev empty : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- No cone maps to the empty simplicial set. -/
theorem isEmpty_cone (K : SSet.{u}) : IsEmpty (simplicialRightCone K ⟶ empty.{u}) :=
  ⟨fun f ↦ (f.app (op ⦋0⦌) (simplicialRightConeVertex K)).property⟩

/-- Without colimits of the given shape, restriction of colimit diagrams is not a trivial Kan
fibration: in the empty quasicategory the empty diagram has no colimit. -/
theorem not_trivialKanFibrations_colimitDiagramRestriction_empty :
    ¬ trivialKanFibrations (colimitDiagramRestriction empty.{u} empty.{u}) := by
  intro h
  obtain ⟨s, -⟩ := exists_colimitDiagramSection_of_trivialKanFibrations h
  exact (isEmpty_cone empty.{u}).false
    (functorSimplicialSetVertexEquiv _ _
      (s.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv empty.{u} empty.{u}).symm (𝟙 _))).val)

end

end ColimitDiagramTrivialFibrationExample
