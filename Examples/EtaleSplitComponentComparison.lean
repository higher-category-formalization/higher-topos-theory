module

import HigherToposTheory.Chapter7.EtaleSplitComponentComparison
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech

/-! A moving refinement of the Čech stages of identity étale charts over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open HigherToposTheory.EtaleSchemeComponents HigherToposTheory.SmallEtaleLimitSite

namespace HigherToposTheory.Examples.EtaleSplitComponentComparison

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private def charts (I : Type) : FormalCoproduct (Site base) :=
  ⟨I, fun _ ↦ ⊤_ (Site base)⟩

private def fold : charts Bool ⟶ charts PUnit :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ 𝟙 _⟩

private abbrev level (I : Type) (n : SimplexCategoryᵒᵖ) := ((charts I).cech).obj n

/-- The original strict fold as a map of the realized Čech stages. -/
def schemeRefinement :
    (charts Bool).cech ⋙ realize base ⟶ (charts PUnit).cech ⋙ realize base :=
  Functor.whiskerRight (FormalCoproduct.cechFunctor.map fold) (realize base)

private def terminalChart {I : Type} {n : SimplexCategoryᵒᵖ} (w : (level I n).I) :
    IsTerminal ((level I n).obj w) := by
  change IsTerminal (∏ᶜ fun _ : Fin (n.unop.len + 1) ↦ ⊤_ (Site base))
  exact IsTerminal.ofUniqueHom (fun T ↦ Pi.lift fun _ ↦ terminal.from T)
    (fun _ f ↦ Pi.hom_ext _ _ fun _ ↦ terminalIsTerminal.hom_ext _ _)

private def chartIso {I : Type} {n : SimplexCategoryᵒᵖ} (w : (level I n).I) :
    ((inclusion base).obj ((level I n).obj w)).left ≅ base :=
  (underlying base).mapIso
    ((inclusion base).mapIso ((terminalChart w).uniqueUpToIso terminalIsTerminal) ≪≫ terminalIso base)

private theorem chartConnected {I : Type} {n : SimplexCategoryᵒᵖ} (w : (level I n).I) :
    ConnectedSpace ((inclusion base).obj ((level I n).obj w)).left :=
  (chartIso w).hom.homeomorph.connectedSpace_iff.2
    (inferInstanceAs (ConnectedSpace (PrimeSpectrum ℤ)))

private abbrev degree := op ⦋1⦌

private def word (b : Bool) : (level Bool degree).I :=
  fun _ ↦ b

private def simplexComponent (b : Bool) :
    ((simplicialComponents base).obj ((charts Bool).cech ⋙ realize base)).obj degree :=
  coproductEquiv (fun j ↦ (inclusion base).obj ((level Bool degree).obj j))
    ⟨word b, ConnectedComponents.mk ((chartIso (word b)).inv
      (Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))))⟩

/-- The two degree-one components read back to the labels of the original representable
summands, using the same chart indices on the geometric and presheaf sides. -/
theorem readback_word (b : Bool) :
    (componentToLabel base).app (level Bool degree) (simplexComponent b) =
      (labelLeg.app (level Bool degree)).app (op ((level Bool degree).obj (word b)))
        ((Sigma.ι (fun j ↦ yoneda.obj ((level Bool degree).obj j)) (word b)).app _
          (𝟙 ((level Bool degree).obj (word b)))) := by
  rw [labelLeg_chart]
  exact componentToLabel_chart base _ _ _

/-- The original fold merges distinct degree-one scheme components already distinguished by
their presheaf labels. -/
theorem movingCechSchemeRefinement :
    simplexComponent false ≠ simplexComponent true ∧
      ((simplicialComponents base).map schemeRefinement).app degree (simplexComponent false) =
        ((simplicialComponents base).map schemeRefinement).app degree (simplexComponent true) := by
  constructor
  · intro h
    have h' := congrArg ((componentToLabel base).app (level Bool degree)) h
    rw [readback_word, readback_word, labelLeg_chart, labelLeg_chart] at h'
    exact Bool.noConfusion (congrFun h' 0)
  · apply (componentToLabel_bijective base (level PUnit degree) chartConnected).1
    have : Subsingleton (labels.obj (level PUnit degree)) :=
      inferInstanceAs (Subsingleton (Fin 2 → PUnit))
    exact Subsingleton.elim _ _

end

end HigherToposTheory.Examples.EtaleSplitComponentComparison
