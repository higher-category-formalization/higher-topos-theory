import HigherToposTheory.Chapter4.FatUndercategoryPostcomp
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
Examples for the paragraph before HTT Proposition 4.2.1.5: the passage from `C` to `C^{p/}`
preserves categorical fibrations, and categorical equivalences between ∞-categories. Run with
`lake env lean -DwarningAsError=true Examples/FatUndercategoryPostcomp.lean` after building the
Book.

* The hypothesis of the fibration clause is met by the map from any ∞-category to the point, for
  every diagram.
* The two clauses agree where both apply: for a categorical fibration of ∞-categories that is a
  categorical equivalence, they give that `C^{p/} ⟶ D^{pq/}` is a trivial Kan fibration, which is
  also what the direct lifting argument gives.
* The fibration clause needs no ∞-category hypothesis: `∂Δ²` is not an ∞-category, and its
  identity is a categorical fibration.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatUndercategoryPostcompTests

-- The map from an ∞-category to the point is a categorical fibration, so postcomposition with
-- it is a categorical fibration of fat undercategories for every diagram.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    categoricalFibrations (fatUndercategoryPostcomp p (terminal.from C)) :=
  categoricalFibrations_fatUndercategoryPostcomp p
    ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)

-- Where both printed clauses apply they combine to a trivial Kan fibration.
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : K ⟶ C) {q : C ⟶ D}
    (hf : categoricalFibrations q) (he : categoricalEquivalences q) :
    trivialKanFibrations (fatUndercategoryPostcomp p q) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categoricalFibrations_fatUndercategoryPostcomp p hf,
    categoricalEquivalences_fatUndercategoryPostcomp p he⟩

-- The fibration clause for a target that is not an ∞-category.
example (p : (Δ[1] : SSet.{u}) ⟶ ∂Δ[2]) :
    categoricalFibrations (fatUndercategoryPostcomp p (𝟙 _)) :=
  categoricalFibrations_fatUndercategoryPostcomp p (categoricalFibrations.id_mem _)

end FatUndercategoryPostcompTests
