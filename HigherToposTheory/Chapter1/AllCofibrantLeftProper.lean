module

public import HigherToposTheory.Chapter1.ProperModelCategories
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence

/-!
# Left properness when every object is cofibrant

[HTT Proposition A.2.4.2, p. 814](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=832)
follows from the pushout lemma A.2.4.3 by applying cofibrancy to the two objects
joined by the weak equivalence.
-/

public section

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory

universe v u

/-- **HTT Proposition A.2.4.2.** A model category in which every object is cofibrant
is left proper. -/
theorem isLeftProper_of_all_cofibrant (C : Type u) [Category.{v} C] [ModelCategory C]
    (hC : ∀ X : C, IsCofibrant X) : IsLeftProper C := by
  apply (isLeftProper_iff C).2
  intro A B A' B' i j j' i' sq hi hj
  have : IsCofibrant A := hC A
  have : IsCofibrant A' := hC A'
  exact weakEquivalence_of_isPushout_of_cofibrant sq

end HigherToposTheory
