module

import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.HypercoverReflectorFinality
import Examples.SplitHypercoverResolution
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Reflecting the original two-open augmentation

On the open-set site of `Bool`, a split refinement of the two-open cover has no map back
from the terminal representable. The test follows its original augmentation through the
pointwise completion and through the chosen left adjoints.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverReflectorFinalityExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample SplitHypercoverResolutionExample
open LocalModelStructure
open SSet.HomotopyCategory (homMk)

local notation "J" => Opens.grothendieckTopology Bool
local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

private theorem twoOpenCompletedAugmentation :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ∧
      IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι ∧
      IsIso (homMk ((completedHypercoverAugmentation p).map (a ≫ L))) ∧
      IsFinal Hyp ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf W)) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  let hX : IsTerminal (⊤ : Opens Bool) := isTerminalTop
  exact ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ha.adjunction, hL.adjunction,
    isIso_completedHypercoverAugmentation J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact,
    isFinal_completedHypercoverPresheaf J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact⟩

private abbrev Interval := (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})

private noncomputable def projectedInterval {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    Interval.op ⟶ D.op :=
  opFunctor.map ((uliftStdIso.{0, 1} ⦋1⦌).hom ≫ SSet.yonedaEquiv.symm e.edge)

private theorem projectedInterval_vertex {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y)
    (v : Interval.op _⦋0⦌) :
    (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm x ∨
      (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm y := by
  let t := SSet.yonedaEquiv.symm e.edge
  let u := (uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌) (opObjEquiv v)
  change opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm x ∨
    opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm y
  have hy : SSet.yonedaEquiv t = e.edge := Equiv.apply_symm_apply _ _
  obtain ⟨n, hn⟩ := stdSimplex.obj₀Equiv.symm.surjective u
  fin_cases n
  · left
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeSource t = x
    exact (edge_δ_one t).symm.trans ((congrArg (D.δ 1) hy).trans e.src_eq)
  · right
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeTarget t = y
    exact (edge_δ_zero t).symm.trans ((congrArg (D.δ 0) hy).trans e.tgt_eq)

private theorem twoOpenProjection :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      ∀ v, IsInitial (Hyp).op
        ((projectedInterval (completedHypercoverAugmentation p) ≫ opFunctor.map (a ≫ L)).app
          (op ⦋0⦌) v) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  refine ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ?_⟩
  apply projectedHypercoversAreFinal J (show IsTerminal (⊤ : Opens Bool) from isTerminalTop)
    (projectedInterval (completedHypercoverAugmentation p)) _ ha.adjunction hL.adjunction
    ha.leftExact hL.leftExact
  intro v
  rcases projectedInterval_vertex (completedHypercoverAugmentation p) v with hv | hv
  · exact ⟨W, p, hp.1, hv⟩
  · exact ⟨G, 𝟙 G, (Split.id_isSplitHypercover _ J).1, hv⟩

end HigherToposTheory.HypercoverReflectorFinalityExample
