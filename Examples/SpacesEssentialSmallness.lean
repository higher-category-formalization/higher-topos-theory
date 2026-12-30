import HigherToposTheory.Chapter1.SpacesEssentialSmallness

/-!
Examples for the last sentence of HTT Remark 1.2.16.4, read up to equivalence:
the ∞-category of small spaces is not essentially small, and the ∞-category of
large spaces is not equivalent to it.
-/

open CategoryTheory HigherToposTheory SSet Opposite
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Simplicial

universe u

namespace SpacesEssentialSmallnessExamples

/-! ### Essential smallness is weaker than smallness

The contractible nerve of the codiscrete category on `Type u` has a vertex type
which is not `u`-small, as the ∞-category of spaces does. It is nevertheless
essentially small. So the statement that the ∞-category of spaces is not
essentially small does not follow from the size of its vertex type. -/

example : ¬ Small.{u} ((nerve (Codiscrete (Type u))) _⦋0⦌) := fun _ ↦
  not_small_type.{u, u} (small_of_surjective
    (f := fun x : (nerve (Codiscrete (Type u))) _⦋0⦌ ↦ (x.obj 0).as)
    fun A ↦ ⟨(nerveEquiv (C := Codiscrete (Type u))).symm ⟨A⟩, rfl⟩)

example : IsEssentiallySmall.{u} (nerve (Codiscrete (Type u))) :=
  isEssentiallySmall_nerve_codiscrete _

example : ¬ IsEssentiallySmall.{u} spaces.{u} := not_isEssentiallySmall_spaces

/-! ### The lowest universe

In the universe of ordinary sets, the ∞-category of spaces is not equivalent to
any countable quasicategory, nor to one bounded by any other cardinal of
`Type`. -/

example : ¬ IsEssentiallyKappaSmall spaces.{0} Cardinal.aleph0.{0} :=
  not_isEssentiallyKappaSmall_spaces _

example : ¬ IsEssentiallyKappaSmall spaces.{0} (Cardinal.aleph.{0} 1) :=
  not_isEssentiallyKappaSmall_spaces _

example : IsEssentiallySmall.{1} spaces.{0} := isEssentiallySmall_succ_spaces

example : ¬ IsEssentiallySmall.{1} largeSpaces.{0} := not_isEssentiallySmall_largeSpaces

/-! ### Essentially small spaces

A discrete large space on a small set of points is essentially small, so the
predicate which excludes the discrete space on `Type u` is not empty. -/

example : IsEssentiallySmallSpace.{u} (discreteKan (ULift.{u + 1} ℕ)).obj :=
  (isEssentiallySmallSpace_discreteKan_iff _).2 inferInstance

example (A : Type u) : IsEssentiallySmallSpace.{u} (discreteKan (ULift.{u + 1} A)).obj :=
  (isEssentiallySmallSpace_discreteKan_iff _).2 inferInstance

example : ¬ IsEssentiallySmallSpace.{u} (discreteKan (Type u)).obj :=
  not_isEssentiallySmallSpace_discreteKan_type

/-- The universe lift of a small space is not equivalent to the discrete space
on `Type u`. -/
example (x : spaces.{u} _⦋0⦌) :
    IsEmpty (HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) ⟨x⟩) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan (Type u)))) :=
  isEmpty_iso_spacesValueUniverseLift_discreteKan_type _

end SpacesEssentialSmallnessExamples
