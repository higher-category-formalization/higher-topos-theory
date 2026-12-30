module

import HigherToposTheory.Chapter5.FilteredFiberLifting
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
Examples for HTT Lemma 5.4.4.1.

A product projection `C × S ⟶ S` with `C` a `κ`-filtered ∞-category meets the hypotheses: it is
the base change of `C ⟶ Δ⁰`, so it is coCartesian, and its fiber over each vertex is a copy
of `C`. For `C = N(ℕ)` this lifts right cones on finite diagrams along `N(ℕ) × S ⟶ S`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FilteredFiberLiftingTests

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-! ### Product projections -/

-- The projection `C × S ⟶ S` is the base change of `C ⟶ Δ⁰`, hence coCartesian.
theorem isCocartesianFibration_snd (C S : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (snd C S) :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct C S)
        stdSimplex.isTerminalObj₀)
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
        stdSimplex.isTerminalObj₀))

-- The fiber of `C × S ⟶ S` over a vertex projects isomorphically to `C`.
theorem isKappaFiltered_fiber_snd {C S : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (x : S _⦋0⦌) :
    IsKappaFiltered (pullback (snd C S) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)) κ := by
  have h := (IsPullback.of_hasPullback (snd C S)
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)).paste_horiz
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct C S)
      stdSimplex.isTerminalObj₀)
  have : IsIso ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ S) ≫ toPoint S) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
    infer_instance
  have : IsIso (pullback.fst _ _ ≫ fst C S) := h.isIso_fst_of_isIso
  exact (isKappaFiltered_iff_of_iso (asIso (pullback.fst _ _ ≫ fst C S)) κ).2 hC

-- Products with a `κ`-filtered ∞-category lift right cones on `κ`-small diagrams.
example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) (S : SSet.{u})
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) :
    HasLiftingProperty (simplicialRightConeDiagram.app K) (snd C S) :=
  haveI := hC.1
  hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers
    (isCocartesianFibration_snd C S) (isKappaFiltered_fiber_snd hC) hK

/-! ### The natural numbers -/

-- Finite sets of natural numbers are bounded above, so `N(ℕ)` is filtered
-- (HTT Example 5.3.1.8).
theorem isFiltered_nerve_nat : HigherToposTheory.IsFiltered (nerve ℕ) := by
  rw [HigherToposTheory.IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro T hT
  have : Finite T := (hasCardinalLT_aleph0_iff _).1 hT
  obtain ⟨b, hb⟩ := (Set.toFinite T).bddAbove
  exact ⟨b, fun a ha ↦ hb ha⟩

-- `N(ℕ) × S ⟶ S` lifts right cones on every finite diagram, over any base `S`.
example (S K : SSet.{0}) [K.Finite] :
    HasLiftingProperty (simplicialRightConeDiagram.app K) (snd (nerve ℕ) S) :=
  hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers
    (isCocartesianFibration_snd _ S) (isKappaFiltered_fiber_snd isFiltered_nerve_nat)
    (hasCardinalLT_of_finite _ _ le_rfl)

-- In particular two vertices of `N(ℕ) × Δ¹` over the same vertex of `Δ¹` have a common
-- upper bound in that fiber: the cone on `∂Δ¹` over the degenerate cone at that vertex.
example (f : (∂Δ[1] : SSet.{0}) ⟶ nerve ℕ ⊗ Δ[1]) (e : (Δ[0] : SSet.{0}) ⟶ Δ[1])
    (he : f ≫ snd _ _ = toPoint _ ≫ e) :
    ∃ g : simplicialRightCone (∂Δ[1] : SSet.{0}) ⟶ nerve ℕ ⊗ Δ[1],
      simplicialRightConeDiagram.app _ ≫ g = f ∧ g ≫ snd _ _ = toPoint _ ≫ e := by
  have hl : HasLiftingProperty (simplicialRightConeDiagram.app (∂Δ[1] : SSet.{0}))
      (snd (nerve ℕ) (Δ[1] : SSet.{0})) :=
    hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers
      (isCocartesianFibration_snd _ _) (isKappaFiltered_fiber_snd isFiltered_nerve_nat)
      (hasCardinalLT_of_finite _ _ le_rfl)
  have sq : CommSq f (simplicialRightConeDiagram.app _) (snd _ _) (toPoint _ ≫ e) :=
    ⟨by rw [he, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (toPoint _)]⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end FilteredFiberLiftingTests
