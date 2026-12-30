module

import HigherToposTheory

/-! Downstream access to HTT Proposition 5.5.1.9 from the Book root. -/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)

universe u v

example : List Lean.Name :=
  [``IsKappaCompactObject.of_isColimitDiagram_isKappaSmall,
    ``preservesKappaSmallColimits_iff_isColimitDiagram,
    ``exists_isColimitDiagram_kappaCompactObjects,
    ``isKappaClosed_kappaCompactObjects,
    ``isColimitDiagram_comp_kappaCompactObjects_ι_iff,
    ``preservesKappaSmallColimits_kappaCompactObjects_ι_comp_iff,
    ``preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects,
    ``IsPresentableQuasicategory.preservesSmallColimits_iff,
    ``preservesSmallColimits_iff_filteredColimits_and_finiteColimits_compactObjects]

/-- For importers, a colimit-preserving functor sends a colimit cone on a finite diagram of compact
objects to a colimit cone. The universes of the objects and of the diagrams differ. -/
example {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max u v} C) {κ : Cardinal.{u}}
    (hacc : IsKappaAccessibleQuasicategory.{max u v, u, u} C κ) (f : C ⟶ D)
    (hf : PresheafAmbient.PreservesSmallColimits.{u} f) {K : SSet.{max u v}}
    (hK : IsKappaSmall K κ)
    (c : simplicialRightCone K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}))
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ (kappaCompactObjects.{max u v, u, u} C κ).ι ≫ f) :=
  (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1
    ((hC.preservesSmallColimits_iff hacc f).1 hf).2 hK c hc
