module

import HigherToposTheory.Chapter6.CechNerveExistence
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
Witnesses for the existence of Čech nerves in ∞-categories with pullbacks.

- In a Kan complex the target projection `Fun(Δ¹, X) → X` is a Cartesian fibration, so every edge
  of a Kan complex has a Čech nerve. In the walking isomorphism, whose two objects are distinct,
  every Čech nerve of `x₀ ⟶ x₁` is moreover a simplicial resolution, because this edge is an
  equivalence.
- In the nerve of a complete lattice every diagram has a limit, namely the infimum of its values,
  so every edge has a Čech nerve. In `nerve Prop` this applies to the edge `False ⟶ True`. That
  edge has no inverse, since there is no edge `True ⟶ False`. So it is not an equivalence, and
  `nerve Prop` is not a Kan complex.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
  HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoints
  quasicategoryIsofibrations_arrowEndpoints)
open scoped Simplicial

namespace CechNerveExistenceExamples

noncomputable section

/-! ### Kan complexes -/

/-- In a Kan complex the target projection of the arrow simplicial set is a Cartesian fibration,
so a Kan complex has pullbacks. -/
theorem isCartesianFibration_arrowEndpoint_of_kanComplex (X : SSet.{0}) [X.KanComplex] :
    IsCartesianFibration (arrowEndpoint X 1) := by
  apply isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
  rw [← show arrowEndpoints X ≫ snd X X = arrowEndpoint X 1 from lift_snd _ _]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints _)
    (SSet.quasicategoryIsofibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct X X)
        terminalIsTerminal) (SSet.quasicategoryIsofibrations_terminal_from X))

/-- Every edge of a Kan complex has a Čech nerve. -/
example (X : SSet.{0}) [X.KanComplex] {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V f :=
  exists_isCechNerveOf_of_hasPullbacks (isCartesianFibration_arrowEndpoint_of_kanComplex X) f

/-- The edge `x₀ ⟶ x₁` of the walking isomorphism joins two distinct objects, it has a Čech nerve,
and each of its Čech nerves is a simplicial resolution. -/
example : SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁ ∧
    (∃ V : AugmentedSimplicialObjectIn SSet.coherentIso.{0},
      IsCechNerveOf V SSet.coherentIso.hom) ∧
    ∀ V : AugmentedSimplicialObjectIn SSet.coherentIso.{0},
      IsCechNerveOf V SSet.coherentIso.hom → IsSimplicialResolution V := by
  let : SSet.coherentIso.{0}.KanComplex := coherentIso_kanComplex
  have hC := isCartesianFibration_arrowEndpoint_of_kanComplex SSet.coherentIso.{0}
  refine ⟨coherentIso_x₀_ne_x₁, exists_isCechNerveOf_of_hasPullbacks hC _, ?_⟩
  exact (isEffectiveEpimorphism_iff_forall_of_hasPullbacks hC).1
    (isEffectiveEpimorphism_of_isIso _
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩))

/-! ### Nerves of complete lattices -/

/-- In the nerve of a complete lattice, every diagram has a limit: the cone whose apex is the
infimum of the values of the diagram. -/
theorem exists_isInfinityLimit_nerve {U : Type} [CompleteLattice U] {K : SSet.{0}}
    (p : K ⟶ nerve U) : ∃ c, IsInfinityLimit p c := by
  let g : U := sInf (Set.range (posetNerveEval p))
  let f := (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K U).symm
    ⟨(SSet.const (nerveVertex g), p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hf : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ f = p :=
    nervePosetJoinHomEquiv_symm_inr _
  have hapex : leftConeApex f = g := by
    have h := nervePosetJoinHomEquiv_symm_inl (K := (Δ[0] : SSet.{0})) (L := K) (U := U)
      ⟨(SSet.const (nerveVertex g), p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
    exact congrArg nerveEquiv (congrArg (fun h ↦ h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨f, hf⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply, isLimitDiagram_nerve_iff, hf,
    hapex]
  exact isGLB_sInf _

/-- The edge `False ⟶ True` of `nerve Prop`. -/
def falseTrue : (nerve Prop).Edge (nerveEquiv.symm False) (nerveEquiv.symm True) :=
  nerve.edgeMk (homOfLE (show False ≤ True from fun h ↦ h.elim))

/-- The edge `False ⟶ True` has no inverse: an inverse would be an edge `True ⟶ False`. -/
theorem not_nonempty_invStruct_falseTrue : ¬ Nonempty falseTrue.InvStruct := by
  rintro ⟨ei⟩
  exact leOfHom (nerve.homEquiv ei.inv) trivial

/-- The edge `False ⟶ True` is not an equivalence. -/
example : ¬ IsIso (HomotopyCategory.homMk falseTrue) := fun h ↦
  not_nonempty_invStruct_falseTrue ((isIso_homMk_iff_nonempty_invStruct _).1 h)

/-- `nerve Prop` is not a Kan complex: in a Kan complex every edge has an inverse. -/
example : ¬ (nerve Prop).KanComplex := fun _ ↦ by
  obtain ⟨inv⟩ := edge_mem_equivalenceCore_iff.1
    (range_le_equivalenceCore_of_kanComplex (𝟙 (nerve Prop)) (op ⦋1⦌) ⟨falseTrue.edge, rfl⟩)
  exact not_nonempty_invStruct_falseTrue ⟨inv.ofEq rfl⟩

/-- The edge `False ⟶ True` of `nerve Prop` has a Čech nerve. -/
example : ∃ V : AugmentedSimplicialObjectIn (nerve Prop), IsCechNerveOf V falseTrue :=
  exists_isCechNerveOf_of_cospanLimits (fun p ↦ exists_isInfinityLimit_nerve p) _

end

end CechNerveExistenceExamples
