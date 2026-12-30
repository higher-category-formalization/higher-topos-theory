module

public import HigherToposTheory.Chapter1.JoyalTerminology
/-! # Testing the strict obstruction and the all-target criterion -/
@[expose] public section
open CategoryTheory Opposite SSet HigherToposTheory.JoyalTerminology
open scoped Simplicial
universe u
namespace HigherToposTheory.JoyalTerminologyExamples

/-- This inner horn has no inverse even only on its simplex side, up to τ₀. -/
theorem triangle : ¬∃ r, SameClass (r ≫ (horn.{u} 2 1).ι) (𝟙 (Δ[2] : SSet.{u})) :=
  horn_not_right_inverse 2 1

/-- The same obstruction is insensitive to choosing the other inner face in a tetrahedron. -/
theorem other_inner : ¬ strong (horn.{u} 3 2).ι := horn_not_strong 3 2

/-- The standard simplex/ordinary-nerve comparison, in contrast, passes every target. -/
theorem comparison_passes (Q : SSet.{u}) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map
      ((MonoidalClosed.pre (stdSimplex.isoNerve.{u} 2).hom).app Q)) :=
  (strong_iff_all _).mp (strong_of_iso _) Q

end HigherToposTheory.JoyalTerminologyExamples
