module

import HigherToposTheory.Chapter5.IndSmallColimitCocompletion

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall)

universe u

namespace HigherToposTheory

-- For `C` with `κ`-small colimits, a `κ`-continuous endofunctor of `Ind_κ(C)` which restricts to
-- the Yoneda embedding is homotopic to the identity, so it preserves all small colimits.
example {C : SSet.{u}} {κ : Cardinal.{u}} [C.Quasicategory] (hC : IsKappaClosed C κ)
    (f : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}))
    (hf : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} κ) f)
    (h : AreHomotopic (indYonedaEmbedding C κ hC.isRegular ≫ f)
      (indYonedaEmbedding C κ hC.isRegular)) :
    AreHomotopic f (𝟙 _) ∧ PreservesColimitsIndexedBy smallShapes.{u, u + 1} f := by
  have hj := isFreeCocompletion_indYonedaEmbedding C hC.isRegular
  refine ⟨hj.comparison_unique hj hf (.id _ _) h (by rw [Category.comp_id]; exact .refl _), ?_⟩
  exact (preservesColimitsIndexedBy_smallShapes_indObjects_iff hC f).2
    ⟨hf, .of_areHomotopic h.symm (preservesColimitsIndexedBy_indYonedaEmbedding hC.isRegular)⟩

example : List Lean.Name :=
  [``admitsColimitsIndexedBy_smallFilteredShapes_iff,
    ``categoricalEquivalences_kappaContinuous_restriction,
    ``isFreeCocompletion_smallFilteredShapes_iff_exists_categoricalEquivalence,
    ``isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed,
    ``isFreeCocompletion_smallShapes_iff_exists_categoricalEquivalence]

end HigherToposTheory
