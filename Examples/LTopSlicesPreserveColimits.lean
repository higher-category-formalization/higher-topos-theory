module

import HigherToposTheory.Chapter6.LTopSlicesPreserveColimits
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The slices of the ∞-topos of sheaves on the real line

Let `X` be the ∞-topos of sheaves of spaces on `ℝ` and `V ↦ X_{/V}` its slice functor to
`(LTopᵒᵖ)_{/X}`, from HTT Proposition 6.3.5.14. The structure functor `X ⟶ X_{/V}` is the product
with `V`. It is an equivalence when `V` is a final object, that is, the constant sheaf with value a
point.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

/-- The slice functor of the ∞-topos of sheaves on `ℝ` sends a final object to an object whose
structure functor is an equivalence. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} ℝ) spaces.{0}
    ∃ (hX : IsInfinityTopos.{0, 1} X)
      (G : (SSet.uliftFunctor.{2, 1}).obj X ⟶ simplicialOvercategory
        (SSet.const (toposVertex hX) : (Δ[0] : SSet.{2}) ⟶ LTop.{0}.op)),
      IsSliceFunctor hX G ∧ ∀ t : X _⦋0⦌, IsFinal X t →
        categoricalEquivalences (eqToHom (LTopOpObject_toposVertex hX).symm ≫
          LTopOpFunctor (overStructureEdge (G.app (op ⦋0⦌) (ULift.up t)))) := by
  intro X
  have hX : IsInfinityTopos.{0, 1} X := isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)
  obtain ⟨G, hG⟩ := hX.exists_isSliceFunctor
  refine ⟨hX, G, hG, fun t ht ↦ ?_⟩
  have := hX.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{1}) ⟶ X)
  have (C : SmallQuasicategory.{1}) : C.1.Quasicategory := C.2
  obtain ⟨r, w, hr, hw, h⟩ := hG.exists_equivalence t
  obtain ⟨φ, -, -, hφ, hσ, -⟩ := exists_etaleEquivalence_sliceOverFinal hX ht
  have hr' := categoricalEquivalences_of_areHomotopic (hσ.areHomotopic_rightAdjoint hr) hφ
  exact categoricalEquivalences_of_areHomotopic h.symm
    (categoricalEquivalences.comp_mem _ _ hr' hw)
