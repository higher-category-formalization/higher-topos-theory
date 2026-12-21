module

import HigherToposTheory

open CategoryTheory MonoidalClosed
open HigherToposTheory HigherToposTheory.PresheafUniversalProperty

universe u

example : List Lean.Name :=
  [``HigherToposTheory.PresheafUniversalProperty.AdmitsSmallColimits,
   ``HigherToposTheory.PresheafUniversalProperty.colimitPreservingFunctors,
   ``HigherToposTheory.PresheafUniversalProperty.yonedaRestriction,
   ``HigherToposTheory.PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction]

example (A : SSet.{u}) (C D : SSet.{u+1}) [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsSmallColimits C) :
    SSet.categoricalEquivalences
      ((pre ((colimitPreservingFunctors A C).ι ≫ (pre (printedYonedaEmbedding A)).app C)).app D) := by
  rw [← yonedaRestriction_eq A C]
  exact (SSet.categoricalEquivalences_iff_pre (yonedaRestriction A C)).1
    (categoricalEquivalences_yonedaRestriction A hC) D
