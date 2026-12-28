module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegreeOneYoneda

/-!
# Yoneda representatives in every compact comma degree

For the compact comma used in the study of HTT Remark 7.3.6.7, the native
degree-one representative supplies the remaining input to Segal induction.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Every degree of the original compact comma, after taking opposites and
lifting the universe, is compared to a literal Yoneda pullback over the
lifted opposite of the original parameter topos. -/
theorem hasPrintedYonedaRepresentative_compactArrowCommaAllDegrees
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (n : ℕ) :
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋n⦌)) :=
  hasPrintedYonedaRepresentative_compactArrowCommaDegrees_of_degreeOne hY F
    (hasPrintedYonedaRepresentative_compactArrowCommaDegreeOne hY F) n

end HigherToposTheory
