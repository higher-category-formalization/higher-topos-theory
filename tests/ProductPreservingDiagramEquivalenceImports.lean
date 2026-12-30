module

import HigherToposTheory

open CategoryTheory HigherToposTheory

universe u

example : List Lean.Name :=
  [``SimplicialPresheafDiagram.exists_pointwiseProjectiveModelCategory,
    ``SimplicialPresheafDiagram.extend_isQuillenAdjunction,
    ``SimplicialPresheafDiagram.extend_map_weakEquivalence,
    ``EnrichedProductReflection.Diagram.alpha_weakEquivalence,
    ``EnrichedProductReflection.Diagram.unit_weakEquivalence_of_kanComplex,
    ``ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts,
    ``ProductPreservingDiagramModel.unit_weakEquivalence,
    ``ProductPreservingDiagramModel.derivedInclusionComparison_isIso,
    ``ProductPreservingDiagramModel.derivedInclusionFullyFaithful,
    ``ProductPreservingDiagramModel.essImage_derivedInclusion_iff]

/-- The derived inclusion is available as a fully faithful functor by instance search. -/
example (C : Type u) [SmallCategory C] [Limits.HasFiniteProducts C] :
    (ProductPreservingDiagramModel.derivedInclusion C).Full ∧
      (ProductPreservingDiagramModel.derivedInclusion C).Faithful :=
  ⟨inferInstance, inferInstance⟩
