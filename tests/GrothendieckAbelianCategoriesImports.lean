module

import HigherToposTheory.Chapter7.GrothendieckAbelianCategories
import HigherToposTheory.Chapter7.GrothendieckAbelianPresentability

open HigherToposTheory

-- HTT Example 7.3.4.3
example : List Lean.Name :=
  [``isGrothendieckAbelian_iff_nerve,
   ``isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve,
   ``isGrothendieckAbelian_iff_nerve_largeCategory,
   ``isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve_largeCategory]

-- The ordinary part
example : List Lean.Name :=
  [``exists_isCardinalPresentable_of_isGrothendieckAbelian,
   ``isLocallyPresentable_of_isGrothendieckAbelian,
   ``hasSeparator_of_isLocallyPresentable,
   ``isGrothendieckAbelian_iff_isLocallyPresentable]

section

open CategoryTheory

universe w v u

-- The narrow module makes the presentability of all objects available to instance search.
example {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] (X : C) :
    IsPresentable.{w} X := by
  have := isLocallyPresentable_of_isGrothendieckAbelian.{w} C
  infer_instance

end
