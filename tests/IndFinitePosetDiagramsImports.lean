module

import HigherToposTheory.Chapter5.IndFinitePosetDiagrams

open CategoryTheory MonoidalClosed SSet HigherToposTheory

universe u

namespace HigherToposTheory

-- Two `κ`-continuous extensions of the embedding of `Fun(N(A), C)` are homotopic, and both are
-- equivalences.
example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (A : Type u) [PartialOrder A] [Finite A]
    {F G : (indObjects ((ihom (nerve A)).obj C) κ : SSet.{u + 1}) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))).obj (indObjects C κ : SSet.{u + 1})}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ) (hG : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (h : AreHomotopic (indYonedaEmbedding _ κ hκ ≫ F) (indDiagramEmbedding C hκ A))
    (h' : AreHomotopic (indYonedaEmbedding _ κ hκ ≫ G) (indDiagramEmbedding C hκ A)) :
    AreHomotopic F G ∧ categoricalEquivalences F ∧ categoricalEquivalences G :=
  ⟨(isFreeCocompletion_indYonedaEmbedding _ hκ).areHomotopic_of_comp
      (isFreeCocompletion_indDiagramEmbedding C hκ A).admits
      ((preservesColimitsIndexedBy_smallFilteredShapes_iff hF.domain F).2 hF)
      ((preservesColimitsIndexedBy_smallFilteredShapes_iff hG.domain G).2 hG) (h.trans h'.symm),
    categoricalEquivalences_of_areHomotopic_indDiagramEmbedding C hκ A hF h,
    categoricalEquivalences_of_areHomotopic_indDiagramEmbedding C hκ A hG h'⟩

example : List Lean.Name :=
  [``exists_categoricalEquivalence_indObjects_diagrams,
    ``isSmallFilteredColimitOf_ihom_indYonedaEmbedding,
    ``isKappaFiltered_link_diagrams,
    ``isColimitDiagram_linkEvaluation_diagrams]

end HigherToposTheory
