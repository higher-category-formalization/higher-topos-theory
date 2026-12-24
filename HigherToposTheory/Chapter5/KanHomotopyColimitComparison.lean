module

public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits

/-!
# Two forms of the test for homotopy colimits of simplicial sets

The Book has two definitions of homotopy colimit cocones for the Kan–Quillen model structure.
`IsHomotopyColimit` concerns cocones in any model category, as in
[HTT Remark A.2.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852).
`IsProjectiveKanHomotopyColimit` concerns functors on `J ∪ {∞}` with values in simplicial sets, as
in HTT Lemma 5.4.5.6. We show that they agree.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory

variable {J : Type u} [SmallCategory J]

/-- A functor `F` on `J ∪ {∞}` is a homotopy colimit in the sense of HTT Lemma 5.4.5.6 exactly when
the corresponding cocone under its restriction to `J` is a homotopy colimit cocone. -/
theorem isProjectiveKanHomotopyColimit_iff_isHomotopyColimit (F : WithTerminal J ⥤ SSet.{u}) :
    letI := kanQuillenModelCategory.{u}
    IsProjectiveKanHomotopyColimit F ↔ IsHomotopyColimit (withTerminalCocone F) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory J
  have hc (Q : J ⥤ SSet.{u}) : IsProjectivelyCofibrant Q ↔ IsCofibrant Q :=
    isProjectivelyCofibrant_iff_isCofibrant (projectiveKanQuillenModelCategory_cofibrations J) Q
  constructor
  · rintro ⟨Q, q, hQ, hq, h⟩
    refine ⟨⟨Q, q, (projectiveKanQuillenModelCategory_weakEquivalences J).le _
      (mem_weakEquivalences q), (hc Q).2 hQ⟩, ?_⟩
    rwa [ProjectiveCofibrantReplacement.comparison_eq_colimMap_desc]
  · rintro ⟨R, h⟩
    refine ⟨R.diagram, R.hom, (hc _).1 R.cofibrant, (weakEquivalence_iff _).2
      ((projectiveKanQuillenModelCategory_weakEquivalences J).ge _ R.weakEquivalence), ?_⟩
    rwa [ProjectiveCofibrantReplacement.comparison_eq_colimMap_desc] at h

end HigherToposTheory
