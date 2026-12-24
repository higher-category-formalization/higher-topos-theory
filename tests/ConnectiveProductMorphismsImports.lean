module
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms

/-!
Narrow-import name checks for finite products of connective morphisms.
-/

example : List Lean.Name := [
  ``HigherToposTheory.ConnectivityAmbient.isNConnective_map_of_isProductDiagram,
  ``HigherToposTheory.isLimitDiagram_of_isIso_comparison]
