module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.PresheafAmbient.densityIndexIso_evaluation,
   ``HigherToposTheory.PresheafAmbient.representableIndexIso_evaluation,
   ``HigherToposTheory.PresheafAmbient.yonedaRestriction_eq,
   ``HigherToposTheory.PresheafAmbient.categoricalEquivalences_yonedaRestriction]

open CategoryTheory MonoidalClosed
open HigherToposTheory HigherToposTheory.PresheafAmbient

universe u w

example (A : SSet.{u}) (C D : SSet.{max (u + 1) w}) [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsSmallColimits.{u} C) :
    SSet.categoricalEquivalences
      ((pre ((colimitPreservingFunctors.{u, w} A C).ι ≫
        (pre ((SSet.uliftFunctor.{w, u + 1}).map (printedYonedaEmbedding A))).app C)).app D) := by
  rw [← yonedaRestriction_eq A C]
  exact (SSet.categoricalEquivalences_iff_pre (yonedaRestriction.{u, w} A C)).1
    (categoricalEquivalences_yonedaRestriction A hC) D
