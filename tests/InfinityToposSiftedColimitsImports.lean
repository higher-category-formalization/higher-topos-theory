module
import HigherToposTheory.Chapter7.InfinityToposSiftedColimits

/-!
Narrow-import witnesses for HTT Remark 5.5.8.12.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityToposSiftedColimitsImportTests

-- The empty product: a colimit functor of sifted shape preserves final objects.
example {X K : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsSifted K)
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u + 1})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    (p : simplicialLeftCone (nerve (Discrete PEmpty.{u + 2})) ⟶ functorSimplicialSet K X)
    (hp : IsProductDiagram p) : IsProductDiagram (p ≫ colimitFunctorFromSection s) :=
  hX.isProductDiagram_colimitFunctorFromSection_of_sifted hK hs p hp

end InfinityToposSiftedColimitsImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsInfinityTopos.exists_colimitFunctor_isProductDiagram_of_sifted,
  ``HigherToposTheory.IsInfinityTopos.isProductDiagram_colimitConeApex_of_sifted]
