module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter2.OvercategoryRightFibration

import HigherToposTheory.Chapter5.RightFibrationCompleteCompactness

/-!
# Complete compactness in an overcategory

[HTT Lemma 5.1.6.7, April 2017, pp. 348–349](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=348).

The projection is a right fibration. By HTT Proposition 1.2.13.8, it preserves each small
colimit as soon as the projected diagram admits a colimit. Apply the right-fibration
comparison to the given vertex and its projection.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe s v

namespace HigherToposTheory

noncomputable section

/-- HTT Lemma 5.1.6.7. An object of the literal overcategory is completely compact if its
projection is completely compact at the same smallness bound. The proof uses the existence
of small colimits in the ambient category, which is part of presentability. It works over
any diagram in the ambient universe. -/
theorem IsCompletelyCompact.overcategory {K C : SSet.{v}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{s,v} C) (p : K ⟶ C)
    (x : (simplicialOvercategory p) _⦋0⦌)
    (hx : IsCompletelyCompact.{s,v}
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)) :
    IsCompletelyCompact.{s,v} x := by
  let Q := simplicialOvercategory p
  let : Q.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  have hπ : PresheafAmbient.PreservesSmallColimits.{s} π := by
    intro J _ c hc
    let i := simplicialRightConeDiagram.app J
    obtain ⟨c₀, w, h₀⟩ := hC (K := J) ((i ≫ c) ≫ π)
    let z := (simplicialUndercategoryVertexEquiv ((i ≫ c) ≫ π)).symm ⟨c₀, w⟩
    have hz : IsInfinityColimit ((i ≫ c) ≫ π) z := by
      rw [isInfinityColimit_iff_isColimitDiagram]
      dsimp only [z]
      rw [Equiv.apply_symm_apply]
      exact h₀
    exact (isColimitDiagram_iff_isColimitDiagram_comp_projection p c ⟨z, hz⟩).1 hc
  exact @IsCompletelyCompact.of_isRightFibration.{s, v} Q C _ _ π
    (isRightFibration_simplicialOvercategoryProjection p) (@hπ) x hx

end

end HigherToposTheory
