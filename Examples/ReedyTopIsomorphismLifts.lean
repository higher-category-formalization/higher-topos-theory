module

import HigherToposTheory.Chapter1.ReedyCategory
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory HigherToposTheory

namespace HigherToposTheory.Examples.ReedyTopIsomorphismLifts

private def swapIso : Bool ≅ Bool := (Equiv.swap false true).toIso
private def restrictFalse : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false

/-- The left map is not surjective (so the moving check is not the degenerate
case where uniqueness follows from a left epimorphism). -/
theorem nonSurjectiveLeft : ¬ Function.Surjective (restrictFalse : PUnit → Bool) := by
  intro h
  obtain ⟨x, hx⟩ := h true
  change false = true at hx
  cases hx

private theorem testSquare :
    CommSq (restrictFalse ≫ swapIso.inv) restrictFalse swapIso.hom (𝟙 Bool) :=
  ⟨by simp [Category.assoc]⟩

private def expectedLift : testSquare.LiftStruct where
  l := swapIso.inv
  fac_left := rfl
  fac_right := swapIso.inv_hom_id

/-- Invoke the actual producer's top/isomorphism factorization system; the
unique lift in the concrete square reverses both Boolean labels. -/
theorem uniqueMovingDiagonal :
    ∃! l : testSquare.LiftStruct, l.l false = true ∧ l.l true = false := by
  have hp : (MorphismProperty.isomorphisms (Type)) swapIso.hom := by
    change IsIso swapIso.hom
    infer_instance
  have h : HasUniqueLiftingProperty restrictFalse swapIso.hom :=
    ((IsOrthogonalFactorizationSystem.top_isomorphisms (J := Type)).right_iff
      swapIso.hom).1 hp restrictFalse trivial
  obtain ⟨d, hd, hu⟩ := hasUniqueLiftingProperty_iff.mp h testSquare
  let l : testSquare.LiftStruct := ⟨d, hd.1, hd.2⟩
  have hUnique (l' : testSquare.LiftStruct) : l' = l :=
    CommSq.LiftStruct.ext (hu l'.l ⟨l'.fac_left, l'.fac_right⟩)
  refine ⟨l, ?_, fun l' _ ↦ hUnique l'⟩
  have he : expectedLift = l := hUnique expectedLift
  rw [← he]
  exact ⟨rfl, rfl⟩

end HigherToposTheory.Examples.ReedyTopIsomorphismLifts
