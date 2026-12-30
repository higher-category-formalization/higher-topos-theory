module

import all HigherToposTheory.Chapter6.EtaleGroupoidResolution.Components
import all HigherToposTheory.Chapter6.LTopEdges
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.FinalInfinityTopos
import all HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter6.RepresentableToposSheaves
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves

/-! HTT 6.3.5.15, p. 635. On the slice at each evaluating object,
use the small homotopy fibers of composition with an étale morphism. -/

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.FamilySections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Every `Edge` in `LTop.{u}` between `lTopVertex (LTopStrict.of i.isTopos)` and
`lTopVertex (LTopStrict.of j.isTopos)` is presented by a geometric morphism
`f : GeometricMorphism.{u, u + 1} j.space i.space` whose inverse image is the chosen
edge functor `lTopEdgeFunctor e`. -/
theorem exists_geometricMorphism_of_lTopEdge {i j : ToposObj.{u}}
    (e : Edge (lTopVertex (LTopStrict.of i.isTopos)) (lTopVertex (LTopStrict.of j.isTopos))) :
    ∃ f : GeometricMorphism.{u, u + 1} j.space i.space,
      f.inverseImage = lTopEdgeFunctor e ∧
      lTopEdge (X := LTopStrict.of i.isTopos) (Y := LTopStrict.of j.isTopos)
        (.of_geometricMorphism f) = e := by
  let F : i.space ⟶ j.space := lTopEdgeFunctor e
  have hF : IsInverseImageFunctor F := isInverseImageFunctor_lTopEdgeFunctor e
  obtain ⟨G, hAdj⟩ := i.isTopos.exists_rightAdjoint j.isTopos hF.1
  let f : GeometricMorphism.{u, u + 1} j.space i.space :=
    ⟨j.isTopos, i.isTopos, G, F, hAdj, hF.2⟩
  have hEdge : lTopEdge (X := LTopStrict.of i.isTopos) (Y := LTopStrict.of j.isTopos)
      (.of_geometricMorphism f) = e :=
    lTopEdge_lTopEdgeFunctor e
  exact ⟨f, rfl, hEdge⟩

end
end HigherToposTheory.FamilySections

end

section
universe u
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.SimplicialObjectRestriction
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.LTopRepresentableSheaves
namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
set_option backward.isDefEq.respectTransparency false
private theorem projectionSmall_of_representable
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    HasEssentiallySmallLTopSheafFibers α := by
  intro X hX c
  let p := (Edge.mk' (SSet.yonedaEquiv α)).map
    (lTopSheafRestriction hX ≫ (largeSheaves X).ι)
  let i := printedYonedaEvaluationVertex c
  let E := evalAtVertex i spaces.{u+1}
  refine (hasEssentiallySmallFiberAt_spacesHom_iff_kanValueMap p c (Edge.mk' (p.map E).edge) (p.map E).src_eq (p.map E).tgt_eq rfl).mp ?_
  let z := (LTopUniversalSheafMorphisms.etaleSliceFunctor hX).app (op ⦋0⦌) i
  obtain ⟨j,hj⟩ := FamilySections.exists_toposObj_eq_lTopVertex z
  have he : (p.map E).edge = SSet.yonedaEquiv
      (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex (LTopStrict.of j.isTopos)) spaces.{u+1}) := by
    rw [← hj, evalAtVertex_pre_eq, ← Category.assoc lTopSheaves.{u}.ι,
      ← lTopSheafRestriction_ι, SSet.yonedaEquiv_comp]
    rfl
  have hh := hasEssentiallySmallFiberAt_of_isRepresentableByEtaleMorphism hα (LTopStrict.of j.isTopos)
  rw [← he] at hh
  exact hh

end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.EtaleSliceFibration
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

open EtaleRepresentableUniversal
set_option backward.isDefEq.respectTransparency false

private theorem nativeEtale
    {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w)
    (he : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    IsRepresentableByEtaleMorphism (SSet.yonedaEquiv.symm e.edge ≫ rTopToLTopOp ≫ lTopYoneda) := by
  let t := rTopOpToLTop.app (op ⦋1⦌) (opObjEquiv.symm e.edge)
  let a₀ := Edge.mk' t
  let A := lTopStrictOfVertex ((LTop.{u} : SSet.{u + 2}).δ 1 t)
  let B := lTopStrictOfVertex ((LTop.{u} : SSet.{u + 2}).δ 0 t)
  let a : Edge (lTopVertex A) (lTopVertex B) :=
    a₀.ofEq (lTopVertex_lTopStrictOfVertex _).symm (lTopVertex_lTopStrictOfVertex _).symm
  have ht : t ∈ lTopEt.{u}.obj (op ⦋1⦌) :=
    (rTopOpToLTop_mem_lTopEt_iff (opObjEquiv.symm e.edge)).2 he
  have ha := (HigherToposTheory.edge_mem_lTopEt_iff a₀).1 ht
  have hi : IsEtaleInverseImage (lTopEdgeFunctor a) :=
    ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage A.property B.property _).1
      ((lTopEdgeInverseImage_eq_lTopEdgeFunctor a).1 ha)).2
  obtain ⟨π,hπ,hEdge⟩ := FamilySections.exists_geometricMorphism_of_lTopEdge
    (i := ⟨_,A.property⟩) (j := ⟨_,B.property⟩) a
  refine ⟨_,_,π,hπ.symm ▸ hi,?_⟩
  have hactual : SSet.yonedaEquiv.symm e.edge ≫ rTopToLTopOp ≫ lTopYoneda =
      SSet.yonedaEquiv.symm ((opEdge a).map lTopYoneda).edge := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  rw [hactual, lTopRepresentableEdge_eq, hEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact AreHomotopic.refl _

private theorem nativeSmall
    {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w)
    (he : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    HasEssentiallySmallLTopSheafFibers (SSet.yonedaEquiv.symm e.edge ≫ rTopToLTopOp ≫ lTopYoneda) :=
  projectionSmall_of_representable (nativeEtale e he)

end HigherToposTheory.EtaleGroupoidResolution

end
