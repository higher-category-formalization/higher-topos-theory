module

import HigherToposTheory.Chapter6.TCompleteness
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Metrizable.Urysohn

/-!
# t-complete and non-t-complete ∞-topoi

HTT Remark 6.5.2.11 identifies the t-completeness of Toën and Vezzosi with hypercompleteness.

1. The ∞-topos `Shv([0, 1])` is t-complete: truncated objects detect its equivalences.
2. Let `X` be the coherent space of HTT Counterexample 6.5.4.5, a countable product of three-point
   spaces. Then `Shv(X)` is not t-complete. Explicitly, there is a morphism `f : F ⟶ G` of sheaves
   of spaces on `X` which is not an equivalence, although composition with `f` is a bijection
   `[G, a] ⟶ [F, a]` for every truncated sheaf `a`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

namespace HigherToposTheory.Examples.TCompleteness

/-- Truncated sheaves detect the equivalences of `Shv([0, 1])`. -/
example : IsTComplete (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) :=
  (isInfinityTopos_sheavesOfSpace _).isTComplete_iff_hypercompletion_eq_top.2
    hasCoveringDimLE_one_unitInterval.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

/-- The sheaves of spaces on a countable product of three-point spaces do not form a t-complete
∞-topos. -/
example :
    ¬ IsTComplete (sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0}) spaces.{0} :
      SSet.{1}) :=
  fun h ↦ hypercompletion_sheavesOfSpace_sequences_ne_top.{0}
    ((isInfinityTopos_sheavesOfSpace _).isTComplete_iff_hypercompletion_eq_top.1 h)

/-- A morphism of sheaves of spaces on a countable product of three-point spaces which induces
bijections on homotopy classes of maps into every truncated sheaf, but is not an equivalence. -/
example : ∃ (F G : (sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0}) spaces.{0} :
      SSet.{1}) _⦋0⦌) (f : Edge F G),
    (∀ (n : ℤ) a, IsTruncatedObject n a →
      Function.Bijective fun s : HomotopyCategory.mk G ⟶ HomotopyCategory.mk a ↦ homMk f ≫ s) ∧
    ¬ IsIso (homMk f) := by
  by_contra hne
  refine hypercompletion_sheavesOfSpace_sequences_ne_top.{0}
    ((isInfinityTopos_sheavesOfSpace _).isTComplete_iff_hypercompletion_eq_top.1 ?_)
  intro F G f hf
  obtain ⟨e, rfl⟩ : ∃ e : Edge F G, homMk e = f := exists_edge_of_homotopyCategory_hom f
  by_contra hf'
  exact hne ⟨F, G, e, hf, hf'⟩

end HigherToposTheory.Examples.TCompleteness
