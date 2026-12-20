module

public import HigherToposTheory

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpace sectionSpacePostcompose)
open scoped Simplicial

universe u

-- A caller can express the comparison using the actual free-endpoint projection.
example {S X : SSet.{u}} {q : X ⟶ S}
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 S)) :
    ParametrizedFatUndercategory.undercategoryToRelativeSection (X := Over.mk q) a ≫
      sectionSpacePostcompose _ q
        (ParametrizedFatUndercategory.projection
          (ParametrizedFatUndercategory.sectionDiagram (X := Over.mk q) a)).left
        (Over.w _) (𝟙 S) =
      simplicialUndercategoryProjection a :=
  ParametrizedFatUndercategory.undercategoryToRelativeSection_projection (X := Over.mk q) a
