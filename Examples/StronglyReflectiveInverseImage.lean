module

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter5.StronglyReflectiveInverseImage

/-!
# Examples for HTT Lemma 5.5.4.17

The reflector `L : C ⟶ C₀ = S⁻¹C` of presheaves preserves small colimits. It therefore has a
right adjoint `g`, and the objects `d` of `C₀` with `g d` local for a small set `T` of arrows of
`C` form a strongly reflective subcategory of `C₀`.
-/

open CategoryTheory SSet
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u

namespace HigherToposTheory.StronglyReflectiveInverseImageExamples

noncomputable section

example (A : SSet.{u}) (S T : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) [Small.{u} S]
    [Small.{u} T] :
    ∃ (L : printedPresheaves A ⟶ (localSubcategory S : SSet.{u + 1}))
      (g : (localSubcategory S : SSet.{u + 1}) ⟶ printedPresheaves A),
      IsQuasicategoryLeftAdjoint L g ∧
      IsStronglyReflectiveSubcategory.{u, u + 1}
        ((localObjects T).inverseImage (mapHomotopyCategory g)) := by
  have hC := isPresentableQuasicategory_printedPresheaves A
  obtain ⟨-, hD, L, hL, -⟩ := exists_smallSetLocalization.{u, u} (S := S) hC
  exact ⟨L, (isStronglyReflectiveSubcategory_localObjects.{u, u} hC T)
    |>.exists_rightAdjoint_inverseImage hC hD fun q hq ↦ hL.isColimitDiagram_comp q hq⟩

end

end HigherToposTheory.StronglyReflectiveInverseImageExamples
