module

import HigherToposTheory

open CategoryTheory MonoidalClosed
open HigherToposTheory HigherToposTheory.IndUniversalProperty

universe u v

example : List Lean.Name :=
  [``CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits,
   ``HigherToposTheory.PreservesSmallKappaFilteredColimits,
   ``continuousFunctors, ``mem_continuousFunctors_obj_zero,
   ``continuousPostcomp, ``yonedaRestriction_naturality,
   ``admitsSmallKappaFilteredColimits_indObjects, ``preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan,
   ``exists_isPointwiseLeftKan,
   ``isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits,
   ``categoricalEquivalences_yonedaRestriction,
   ``preservesSmallKappaFilteredColimits_iff_isSmallKappaContinuous,
   ``preservesSmallKappaFilteredColimits_iff_preservesColimitsIndexedBy,
   ``continuousFunctors_eq_functorsPreservingColimits,
   ``printedIndYoneda_eq_indYonedaEmbedding, ``representativeVertices_eq, ``representables_eq]

example (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) (D : SSet.{u + 1})
    [D.Quasicategory] (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    SSet.categoricalEquivalences
      ((continuousFunctors A κ D).ι ≫ (pre (printedIndYoneda A hκ)).app D) := by
  rw [← yonedaRestriction_eq]
  exact categoricalEquivalences_yonedaRestriction hκ hD

example (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D E : SSet.{u + 1}} {g : D ⟶ E} (hg : PreservesSmallKappaFilteredColimits.{u + 1, v, u} g κ) :
    continuousPostcomp A hg ≫ (continuousFunctors A κ E).ι ≫ (pre (printedIndYoneda A hκ)).app E =
      ((continuousFunctors A κ D).ι ≫ (pre (printedIndYoneda A hκ)).app D) ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj A)).map g := by
  rw [← yonedaRestriction_eq, ← yonedaRestriction_eq]
  exact yonedaRestriction_naturality A hκ hg

example : List Lean.Name :=
  [``HigherToposTheory.IndAmbient.exists_isPointwiseLeftKan,
   ``HigherToposTheory.IndAmbient.isPointwiseLeftKan_iff_preservesColimits,
   ``HigherToposTheory.IndAmbient.categoricalEquivalences_yonedaRestriction,
   ``HigherToposTheory.IndAmbient.yonedaRestriction_naturality]
