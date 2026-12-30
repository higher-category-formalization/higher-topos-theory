module

import HigherToposTheory.Chapter6.CompactlyGeneratedSheaves
import all Examples.CoherentGlobalSections
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Examples for HTT Proposition 6.5.4.4

The space `WithTop ℕ` with the topology of lower sets is coherent but not Hausdorff, and it has
infinitely many compact open subsets `{x | x ≤ a}`. By HTT Proposition 6.5.4.4 its ∞-category of
sheaves of spaces is compactly generated. Unwinding HTT Definition 5.5.7.1, every sheaf is the
colimit of a small filtered diagram of compact sheaves. We apply this to the colimit `F∞` of the
subterminal sheaves of the open subsets `{x | x < n}`, a sheaf without global sections
(`Examples/CoherentGlobalSections.lean`).
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.Examples.CoherentGlobalSections
open Topology
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.CompactlyGeneratedSheaves

noncomputable section

/-- In a compactly generated quasicategory every object is the colimit of a small filtered diagram
of compact objects. -/
theorem exists_compact_filtered_colimit {C : SSet.{u + 1}}
    (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) (x : C _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K Cardinal.aleph0.{u})
      (c : simplicialRightCone K ⟶ C), IsColimitDiagram c ∧
      (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) := by
  obtain ⟨-, B, _, _, f, -, hComp, hGen⟩ := hC.2
  obtain ⟨K, hK, hKf, d, c, hc, hcol, e⟩ := hGen x
  refine ⟨K, hK, hKf, c, hcol, fun k ↦ ?_, e⟩
  rw [hc]
  exact hComp _

/-- The coherent, non-Hausdorff space `WithTop ℕ` with the lower-set topology, in the universe of
its sheaves of spaces. -/
abbrev X : Type 1 := ULift.{1} (WithLowerSet (WithTop ℕ))

/-- **HTT Proposition 6.5.4.4 for `WithTop ℕ`.** -/
theorem isCompactlyGenerated_X :
    IsCompactlyGeneratedQuasicategory.{0, 1} (sheavesOfSpace X spaces.{0} : SSet.{1}) :=
  isCompactlyGeneratedQuasicategory_sheavesOfSpace_ulift (WithLowerSet (WithTop ℕ))

/-- The colimit `F∞` of the subterminal sheaves of the open subsets `{x | x < n}` of `WithTop ℕ`
has no global section, and it is the colimit of a small filtered diagram of compact sheaves. -/
example : ∃ q : simplicialRightCone (nerve CoherentGlobalSections.N) ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1}),
    simplicialRightConeDiagram.app (nerve CoherentGlobalSections.N) ≫ q =
        sheafSequence (segments ⟨fun n ↦ (n : WithTop ℕ), WithTop.coe_mono⟩) ∧
      IsColimitDiagram q ∧ IsEmpty ((sheafSections (colimitConeApex q) ⊤) _⦋0⦌) ∧
      ∃ (K : SSet.{1}) (_ : FunctorToTypes.Small.{0} K) (_ : IsKappaFiltered K Cardinal.aleph0.{0})
        (c : simplicialRightCone K ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1})),
        IsColimitDiagram c ∧
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) ∧
        Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅
          SSet.HomotopyCategory.mk (colimitConeApex q)) := by
  have h := (Homeomorph.ulift.{1, 0} (X := WithLowerSet (WithTop ℕ))).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  obtain ⟨q, hq, hcolim⟩ := (isSmallKappaContinuous_sheafGlobalSections_ulift.{0, 0}
    (WithLowerSet (WithTop ℕ))).domain.exists_colimit isKappaFiltered_N (sheafSequence _)
  exact ⟨q, hq, hcolim,
    isEmpty_globalSections_of_isColimitDiagram _ (segments_ne_top _) q hq hcolim,
    exists_compact_filtered_colimit isCompactlyGenerated_X _⟩

end

end HigherToposTheory.Examples.CompactlyGeneratedSheaves
