module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshLabelNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshLabelNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalCoreInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- The actual total relative rows form a strict label-slice functor
before taking the nerve in each degree. -/
def relativeTotalCatDiagram : Over D ⥤ SimplicialObject Cat.{u, u} where
  obj := relativeTotalCatRows F x
  map := relativeTotalCatRowsMap F x
  map_id A := by
    apply NatTrans.ext
    funext d
    apply (nerveFunctor.{u, u}).map_injective
    change nerveFunctor.map (totalDegreeFactorizationMap F x d (𝟙 A)) =
      nerveFunctor.map (𝟙 (totalDegreeFactorization F x d A))
    rw [CategoryTheory.Functor.map_id]
    exact NatTrans.congr_app ((relativeTotalNerveDiagram F x).map_id A) d
  map_comp {A B C} f g := by
    apply NatTrans.ext
    funext d
    apply (nerveFunctor.{u, u}).map_injective
    change nerveFunctor.map (totalDegreeFactorizationMap F x d (f ≫ g)) =
      nerveFunctor.map (totalDegreeFactorizationMap F x d f ≫ totalDegreeFactorizationMap F x d g)
    rw [CategoryTheory.Functor.map_comp]
    exact NatTrans.congr_app ((relativeTotalNerveDiagram F x).map_comp f g) d

/-- Include the actual marked coefficient core in the full relative
label diagram before taking the ordinary nerves. -/
def relativeTotalCategoryCoreInclusion :
    relativeTotalCatDiagram (markedCoreDiagram F) x ⟶ relativeTotalCatDiagram F x where
  app := relativeTotalCatCoreInclude F x
  naturality A B p := by
    apply NatTrans.ext
    funext d
    exact (totalDegreeCoreInclude_relabel F x p d).symm

/-- The strict diagram of paired core and full relative factorization
categories in the original label slice. -/
def relativeTotalCategoryArrowDiagram : Over D ⥤ Arrow (SimplicialObject Cat.{u, u}) where
  obj A := Arrow.mk ((relativeTotalCategoryCoreInclusion F x).app A)
  map {A B} p :=
    Arrow.homMk
      (f := Arrow.mk ((relativeTotalCategoryCoreInclusion F x).app A))
      (g := Arrow.mk ((relativeTotalCategoryCoreInclusion F x).app B))
      ((relativeTotalCatDiagram (markedCoreDiagram F) x).map p)
      ((relativeTotalCatDiagram F x).map p) ((relativeTotalCategoryCoreInclusion F x).naturality p)
  map_id A := by
    apply Arrow.hom_ext
    · exact (relativeTotalCatDiagram (markedCoreDiagram F) x).map_id A
    · exact (relativeTotalCatDiagram F x).map_id A
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (relativeTotalCatDiagram (markedCoreDiagram F) x).map_comp f g
    · exact (relativeTotalCatDiagram F x).map_comp f g

/-- The fresh mixed marked nerve is a strict functor of the original
label in the slice, with the original core and full rows. -/
def relativeTotalFreshMixedMarkedNerve : Over D ⥤ MarkedSSet.{u} :=
  relativeTotalCategoryArrowDiagram F x ⋙ FreshIdentity.freshNerves.mapArrow ⋙ mixedDiagonalMarkingFunctor

/-- The actual collapse is a natural transformation of strict label
diagrams. -/
def relativeTotalFreshMixedCollapse : relativeTotalFreshMixedMarkedNerve F x ⟶ relativeTotalMixedMarkedNerve F x where
  app A := mixedDiagonalMarkingFunctor.map (FreshIdentity.collapseNervesArrow ((relativeTotalCategoryArrowDiagram F x).obj A))
  naturality A B p := by
    let T := mixedDiagonalMarkingFunctor.{u}
    let S := FreshIdentity.freshNerves.{u}
    let S' := FreshIdentity.ordinaryNerves.{u}
    let r := (relativeTotalCategoryArrowDiagram F x).map p
    change T.map ((S.mapArrow).map r) ≫ T.map (FreshIdentity.collapseNervesArrow _) =
      T.map (FreshIdentity.collapseNervesArrow _) ≫ T.map ((S'.mapArrow).map r)
    rw [← T.map_comp, ← T.map_comp]
    apply congrArg T.map
    apply Arrow.hom_ext
    · exact FreshIdentity.collapseNerves.naturality r.left
    · exact FreshIdentity.collapseNerves.naturality r.right

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
