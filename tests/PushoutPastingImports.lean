module

import HigherToposTheory.Chapter4.PushoutPasting

/-!
Narrow-import witnesses for HTT Lemma 4.4.2.1 (pushout and pullback pasting laws in
∞-categories) and supporting undercategory/cone/duality APIs. Run with
`lake env lean -DwarningAsError=true tests/PushoutPastingImports.lean` after building the Book.

This file is itself a `module`, so it sees only what `HigherToposTheory.Chapter4.PushoutPasting`
(and its public imports) export.
-/

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

namespace PushoutPastingImportTests

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : trivialKanFibrations f) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (f.app (op ⦋0⦌) x) :=
  isInitial_iff_of_trivialKanFibrations hf x

example {K C : SSet.{u}} (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      trivialKanFibrations (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) :=
  isColimitDiagram_iff_trivialKanFibrations_restrict f

example {K K' C : SSet.{u}} (e : K' ≅ K) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f) :=
  isColimitDiagram_iff_of_iso e f

example {K C : SSet.{u}} (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsLimitDiagram ((opUnderJoin0Iso K).inv ≫ SSet.opFunctor.map f) :=
  isColimitDiagram_iff_isLimitDiagram_op f

example {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ IsPushoutSquare (squareOpIso.inv ≫ SSet.opFunctor.map σ) :=
  isPullbackSquare_iff_isPushoutSquare_op σ

example {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hleft : IsPushoutSquare (leftSquareInclusion ≫ σ)) :
    IsPushoutSquare (rightSquareInclusion ≫ σ) ↔
      IsPushoutSquare (outerSquareInclusion ≫ σ) :=
  isPushoutSquare_right_iff_outer_of_left σ hleft

example {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hright : IsPullbackSquare (rightSquareInclusion ≫ σ)) :
    IsPullbackSquare (leftSquareInclusion ≫ σ) ↔
      IsPullbackSquare (outerSquareInclusion ≫ σ) :=
  isPullbackSquare_left_iff_outer_of_right σ hright

end PushoutPastingImportTests

/-! Resolve every public declaration name explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.isInitial_iff_of_trivialKanFibrations,
  ``HigherToposTheory.simplicialUndercategoryJoinPointIso,
  ``HigherToposTheory.simplicialUndercategoryJoinPointIso_hom_projection,
  ``HigherToposTheory.isColimitDiagram_iff_trivialKanFibrations_restrict,
  ``HigherToposTheory.isPushout_simplicialJoin_whiskerRight,
  ``HigherToposTheory.isPullback_simplicialUndercategoryChange_of_isPushout,
  ``HigherToposTheory.isColimitDiagram_iff_of_iso,
  ``HigherToposTheory.opUnderJoinSimplexIso,
  ``HigherToposTheory.opUnderJoin0Iso,
  ``HigherToposTheory.simplicialUndercategoryOpIso,
  ``HigherToposTheory.isColimitDiagram_iff_isLimitDiagram_op,
  ``HigherToposTheory.nerveProdIso,
  ``HigherToposTheory.SquarePoset,
  ``HigherToposTheory.SpanPoset,
  ``HigherToposTheory.CospanPoset,
  ``HigherToposTheory.squareIsoNerve,
  ``HigherToposTheory.horn20IsoNerveSpan,
  ``HigherToposTheory.horn22IsoNerveCospan,
  ``HigherToposTheory.horn20RightConeIsoSquare,
  ``HigherToposTheory.horn20RightConeIsoSquare_hom_inl,
  ``HigherToposTheory.horn20RightConeIsoSquare_hom_inr,
  ``HigherToposTheory.horn22LeftConeIsoSquare,
  ``HigherToposTheory.IsPushoutSquare,
  ``HigherToposTheory.IsPullbackSquare,
  ``HigherToposTheory.PrismPoset,
  ``HigherToposTheory.prismIsoNerve,
  ``HigherToposTheory.leftSquareInclusion,
  ``HigherToposTheory.rightSquareInclusion,
  ``HigherToposTheory.outerSquareInclusion,
  ``HigherToposTheory.isPushoutSquare_right_iff_outer_of_left,
  ``HigherToposTheory.squareOpIso,
  ``HigherToposTheory.prismOpIso,
  ``HigherToposTheory.horn20OpIsoHorn22,
  ``HigherToposTheory.isPullbackSquare_iff_isPushoutSquare_op,
  ``HigherToposTheory.isPullbackSquare_left_iff_outer_of_right,
  ``HigherToposTheory.simplicialOvercategoryVertexEquiv_symm_apply,
  ``HigherToposTheory.simplicialOvercategoryVertexEquiv_apply]
