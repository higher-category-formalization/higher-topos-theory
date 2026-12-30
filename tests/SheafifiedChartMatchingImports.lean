module

import HigherToposTheory.Chapter6.SheafifiedChartMatching
import HigherToposTheory.Chapter6.SheafifiedChartExtensions

/-!
Import and exposure check for `HigherToposTheory.Chapter6.SheafifiedChartMatching` and
`HigherToposTheory.Chapter6.SheafifiedChartExtensions`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.HCFMatching Limits Opposite SSet
open TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``HCFMatching.Charts,
  ``HCFMatching.raw,
  ``HCFMatching.Sec,
  ``HCFMatching.loc,
  ``HCFMatching.res,
  ``HCFMatching.ev,
  ``HCFMatching.includeRaw,
  ``HCFMatching.by_nondegenerate,
  ``HCFMatching.simultaneous,
  ``HCFMatching.locally_raw,
  ``HCFMatching.transfer,
  ``HCFMatching.boundary,
  ``HCFMatching.glue_sections,
  ``HCFMatching.etaleEquiv,
  ``HCFMatching.disconnected,
  ``HCFMatching.empty_sections,
  ``HCFMatching.reflect_lifts,
  ``HCFMatching.matching_iff,
  ``HCFMatching.coproductOver,
  ``HCFMatching.labelSet,
  ``HCFMatching.atlas,
  ``HCFMatching.read_face,
  ``HCFMatching.fill,
  ``HCFMatching.fill_comm,
  ``HCFMatching.atlas_raw_matching,
  ``HCFMatching.atlas_sheaf_matching,
  ``HCFMatching.basis_matching,
  ``HCFMatching.locOn,
  ``HCFMatching.site_boundary,
  ``HCFMatching.CoverGluing,
  ``HCFMatching.level_sheaf,
  ``HCFMatching.sheafCoproduct,
  ``HCFMatching.sheafIsColimit,
  ``HCFMatching.coverGluing_iff_isSheaf,
  ``HCFMatching.shEquivTopCatSheaf,
  ``HCFMatching.topCatLevel_isSheaf,
  ``HCFMatching.topCatSheafIsColimit,
  ``HCFMatching.locOpens,
  ``HCFMatching.hasLocalBoundaryFillers_locOpens,
  ``HCFMatching.isLocallyConnective_locOpens,
  ``HCFMatching.exists_local_extension_locOpens]

-- Exposure check: `module` consumers can unfold `locOpens`, `siteOpenEquivOpens`, `domOpen`.
example {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X) (U : Opens X) :
    (locOpens C).obj (op U) = loc C U.1 :=
  rfl

example {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X)
    (d : SimplexCategoryᵒᵖ) (j : S.obj d) :
    (siteOpenEquivOpens (domOpen C d j) : Set X) = C.dom d j :=
  rfl
