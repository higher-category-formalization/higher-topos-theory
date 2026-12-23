module

import HigherToposTheory.Chapter5.CompactPresheafAdjunction
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
The walking arrow is idempotent complete and admits small colimits.
The compact Yoneda adjunction takes the actual colimit of its nonconstant
Yoneda diagram back to the original walking-arrow colimit.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (Idem IsKappaSmall isKappaSmall_aleph0_iff)
open scoped Simplicial

namespace HigherToposTheoryExamples.CompactPresheafAdjunction

private abbrev A : SSet.{0} := nerve (Fin 2)
private abbrev U := SSet.uliftFunctor.{1,0}
private abbrev κ := Cardinal.aleph0.{2}

private theorem isIdempotentComplete_walkingArrow : IsIdempotentComplete A := by
  intro f
  let x : (Idem : SSet.{0}) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star _)
  let a := f.app (op ⦋0⦌) x
  refine ⟨SSet.const a, ?_⟩
  rw [SSet.comp_const]
  apply (nervePosetHomEquiv (Idem : SSet.{0}) (Fin 2)).injective
  apply Subtype.ext
  funext y
  have hy : y = x := ComposableArrows.ext₀ (Subsingleton.elim _ _)
  subst y
  change nerveEquiv ((SSet.const a : (Idem : SSet.{0}) ⟶ A).app (op ⦋0⦌) x) =
    nerveEquiv (f.app (op ⦋0⦌) x)
  have ha : (SSet.const x : Δ[0] ⟶ (Idem : SSet.{0})) ≫ SSet.const a =
      (SSet.const x : Δ[0] ⟶ (Idem : SSet.{0})) ≫ f := by
    rw [SSet.comp_const, SSet.const_comp]
  exact congrArg (nerveEquiv ∘ SSet.yonedaEquiv) ha

private theorem admitsKappaSmallColimits_walkingArrow :
    admits_original_kappa_small_colimits A κ := by
  have h : HasSmallColimits A := (hasSmallColimits_nerve_iff (U := Fin 2)).2 fun s ↦ by
    classical
    by_cases hs : (1 : Fin 2) ∈ s
    · refine ⟨1, ⟨?_, fun _ hb ↦ hb hs⟩⟩
      intro x _
      exact Fin.le_last x
    · refine ⟨0, ⟨?_, fun x _ ↦ Fin.zero_le x⟩⟩
      intro x hx
      fin_cases x
      · exact le_rfl
      · exact (hs hx).elim
  intro K _ d
  exact h K d

private noncomputable def walkingArrow : (Δ[1] : SSet.{0}) ⟶ A :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (L : (printedCompactPresheaves A κ : SSet.{1}) ⟶ U.obj A)
      (q : simplicialRightCone (U.obj (Δ[1] : SSet.{0})) ⟶ printedPresheaves A)
      (c : simplicialRightCone (U.obj (Δ[1] : SSet.{0})) ⟶ (printedCompactPresheaves A κ : SSet.{1}))
      (r : simplicialRightCone (Δ[1] : SSet.{0}) ⟶ A),
      IsQuasicategoryLeftAdjoint L (printedCompactYoneda A κ) ∧
      c ≫ (printedCompactPresheaves A κ).ι = q ∧
      simplicialRightConeDiagram.app _ ≫ c = U.map walkingArrow ≫ printedCompactYoneda A κ ∧
      IsColimitDiagram q ∧ IsColimitDiagram c ∧ IsColimitDiagram (c ≫ L) ∧
      simplicialRightConeDiagram.app _ ≫ r = walkingArrow ∧ IsColimitDiagram r ∧
      rightConeApex r = 1 := by
  obtain ⟨L, hL⟩ := (admits_original_kappa_small_colimits_iff_exists_leftAdjoint_printedCompactYoneda
    A isIdempotentComplete_walkingArrow Cardinal.isRegular_aleph0).1 admitsKappaSmallColimits_walkingArrow
  have hK : IsKappaSmall (Δ[1] : SSet.{0}) κ := (isKappaSmall_aleph0_iff _).2 inferInstance
  obtain ⟨q, c, hι, hBase, hq, hc, hLc, r, hr, hrc⟩ :=
    exists_original_colimit_of_printedCompactYoneda_adjoint A Cardinal.isRegular_aleph0 hL hK walkingArrow
  refine ⟨L, q, c, r, hL, hι, hBase, hq, hc, hLc, hr, hrc, ?_⟩
  apply le_antisymm (Fin.le_last _)
  have ht : IsLUB (Set.range (posetNerveEval walkingArrow)) (rightConeApex r) := by
    have h := (isColimitDiagram_nerve_iff r).1 hrc
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app _ ≫ r))) _ at h
    rwa [hr] at h
  apply ht.1
  use stdSimplex.obj₀Equiv.symm 1
  rfl

end HigherToposTheoryExamples.CompactPresheafAdjunction
