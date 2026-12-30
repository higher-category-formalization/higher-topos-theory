module

import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.EtaleRepresentability.NativeTarget
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter5.AccKappaSubcategory
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.RepresentableToposSheaves
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves

/-! HTT 6.3.5.15, pp. 633–634. A represented étale arrow gives a
represented source. Full faithfulness reflects its étaleness to the original edge. -/

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open HigherToposTheory.LTopRepresentableSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

open EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false
/-- For any geometric morphism `π : Y ⟶ X`, applying `rTopToLTopOp ≫ lTopYoneda` (`nativeEmbedding`)
to `π.rTopEdge` yields an edge in `lTopSheaves.{u}` homotopic to
`lTopRepresentableEdge (.of_geometricMorphism π)`. -/
private theorem areHomotopic_rTopEdge_comp_nativeEmbedding
    {X Y : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} Y X) :
    AreHomotopic (π.rTopEdge ≫ nativeEmbedding)
      (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)) := by
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves
  have h1 := (AreHomotopic.opFunctor_map (rTopOpToLTop_geometricMorphism_edge π)).comp_left
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv
  have hlhs : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      opFunctor.map (opEdgeMap π.rTopEdge ≫ rTopOpToLTop.{u}) =
      π.rTopEdge ≫ rTopToLTopOp.{u} := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap π.rTopEdge) =
        π.rTopEdge ≫ opFunctorCompOpFunctorIso.inv.app rTop.{u} := by
      have h2 : opEdgeMap (opEdgeMap π.rTopEdge) ≫
          opFunctorCompOpFunctorIso.hom.app rTop.{u} = π.rTopEdge :=
        opEdgeMap_opEdgeMap_hom π.rTopEdge
      have h3 := congrArg (· ≫ opFunctorCompOpFunctorIso.inv.app rTop.{u}) h2
      rw [Category.assoc, Iso.hom_inv_id_app] at h3
      exact (Category.comp_id _).symm.trans h3
    rw [hinv, Category.assoc]
    rfl
  rw [hlhs] at h1
  have h2 := h1.comp_right lTopYoneda.{u}
  rw [Category.assoc] at h2
  have hrhs :
      ((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map π.lTopEdge) ≫ lTopYoneda.{u} =
        lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
          (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) := by
    rw [lTopRepresentableEdge_eq, yonedaEquiv_symm_lTopEdge_eq]
    rfl
  rw [hrhs] at h2
  exact h2

/-- First step (HTT 6.3.5.25 → 6.3.5.15, morphism form): any morphism
`α : Δ[1] ⟶ lTopSheaves.{u}` represented by an étale geometric morphism is homotopic to
`π.rTopEdge ≫ nativeEmbedding` for a single étale geometric morphism `π` whose `rTop`-edge
lies in `rTopEt`. -/
private theorem exists_etale_rTopEdge_nativeEmbedding
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    ∃ (X Y : SSet.{u + 1}) (π : GeometricMorphism.{u, u + 1} Y X),
      π.IsEtale ∧
      SSet.yonedaEquiv π.rTopEdge ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      AreHomotopic α (π.rTopEdge ≫ nativeEmbedding) := by
  let : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves
  obtain ⟨X, Y, π, hEt, hHom⟩ := hα
  exact ⟨X, Y, π, hEt, π.rTopEdge_mem_rTopEt_iff.2 hEt,
    hHom.trans (areHomotopic_rTopEdge_comp_nativeEmbedding π).symm⟩

/-- First step (HTT 6.3.5.25 → 6.3.5.15, `Edge` form via `projectionEdge`): same single `π`
with `e := projectionEdge π : Edge (rTopVertexOf π.sourceTopos) (rTopVertexOf π.targetTopos)`
satisfying `e.edge ∈ rTopEt` and `AreHomotopic α (yonedaEquiv.symm e.edge ≫ nativeEmbedding)`. -/
private theorem exists_etale_projectionEdge_nativeEmbedding
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    ∃ (X Y : SSet.{u + 1}) (π : GeometricMorphism.{u, u + 1} Y X),
      π.IsEtale ∧
      (projectionEdge π).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      AreHomotopic α (SSet.yonedaEquiv.symm (projectionEdge π).edge ≫ nativeEmbedding) := by
  obtain ⟨X, Y, π, hEt, hMem, hHom⟩ := exists_etale_rTopEdge_nativeEmbedding hα
  refine ⟨X, Y, π, hEt, hMem, ?_⟩
  rwa [show SSet.yonedaEquiv.symm (projectionEdge π).edge = π.rTopEdge from
    Equiv.symm_apply_apply SSet.yonedaEquiv π.rTopEdge]

/-- Second step (HTT 6.3.5.25 → 6.3.5.15): evaluating at the source vertex `0 ∈ Δ[1]` shows that
the source of any `α` satisfying `IsRepresentableByEtaleMorphism α` lies in the essential image
of `nativeEmbedding`. -/
private theorem essImage_source_nativeEmbedding_of_isRepresentableByEtaleMorphism
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    essImageProperty nativeEmbedding
      (SSet.HomotopyCategory.mk (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  let : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves
  obtain ⟨X, Y, π, _, _, hHom⟩ := exists_etale_projectionEdge_nativeEmbedding hα
  obtain ⟨iso⟩ := nonempty_iso_app_of_areHomotopic hHom (stdSimplex.obj₀Equiv.symm 0)
  have hSrc :
      (SSet.yonedaEquiv.symm (projectionEdge π).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = rTopVertexOf π.sourceTopos := by
    have h0 :
        (SSet.yonedaEquiv.symm (projectionEdge π).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          (rTop.{u} : SSet.{u + 2}).δ 1
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (projectionEdge π).edge)) :=
      (EtaleSliceFunctor.edgeVertex_zero_eq _).trans (stdSimplex.yonedaEquiv_δ_comp _ 1)
    rw [h0, Equiv.apply_symm_apply]
    exact (projectionEdge π).src_eq
  refine ⟨rTopVertexOf π.sourceTopos, ⟨?_⟩⟩
  rw [← hSrc]
  exact iso.symm

end HigherToposTheory.EtaleGroupoidResolution

end

section
universe u
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace HigherToposTheory.EtaleGroupoidResolution

/-- Reflect the naturality square at the generating edge of the interval. -/
private theorem reflectEtaleSquare
    {v w v' w' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge v w) (e' : Edge v' w')
    (he' : e'.edge ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (i : HomotopyCategory.mk (nativeEmbedding.app _ v) ≅
      HomotopyCategory.mk (nativeEmbedding.app _ v'))
    (j : HomotopyCategory.mk (nativeEmbedding.app _ w) ≅
      HomotopyCategory.mk (nativeEmbedding.app _ w'))
    (sq : homMk (e.map nativeEmbedding) ≫ j.hom = i.hom ≫ homMk (e'.map nativeEmbedding)) :
    e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let := quasicategory_rTop.{u}
  let F := mapHomotopyCategory nativeEmbedding.{u}
  let ff : F.FullyFaithful := nativeFF.ordinary.some
  let a : HomotopyCategory.mk v ≅ HomotopyCategory.mk v' := ff.preimageIso i
  let b : HomotopyCategory.mk w ≅ HomotopyCategory.mk w' := ff.preimageIso j
  have comm : homMk e ≫ b.hom = a.hom ≫ homMk e' := by
    apply ff.map_injective
    rw [F.map_comp, F.map_comp, show F.map a.hom = i.hom from ff.map_preimage _,
      show F.map b.hom = j.hom from ff.map_preimage _]
    unfold F
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    exact sq
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom a.hom
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom b.hom
  have : IsIso (homMk s) := hs.symm ▸ a.isIso_hom
  have : IsIso (homMk t) := ht.symm ▸ b.isIso_hom
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom (homMk s ≫ homMk e')
  obtain ⟨left⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hd.symm
  obtain ⟨right⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk e ≫ homMk t = homMk d by rw [hd, hs, ht, comm])
  exact edge_mem_rTopEt_of_comp_right right (edge_mem_rTopEt_of_isIso t)
    (edge_mem_rTopEt_of_compStruct left (edge_mem_rTopEt_of_isIso s) he')

set_option maxHeartbeats 800000 in
/-- HTT 6.3.5.25 applied in 6.3.5.15. Transport étaleness along the given
equivalence of represented arrows, allowing both endpoints to vary. -/
private theorem reflectEtale
    {v w v' w' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge v w) (e' : Edge v' w')
    (he' : e'.edge ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (h : AreHomotopic (SSet.yonedaEquiv.symm e.edge ≫ nativeEmbedding)
      (SSet.yonedaEquiv.symm e'.edge ≫ nativeEmbedding)) :
    e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let := quasicategory_lTopSheaves.{u}
  let k := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+2})))
  have recover {x y : (rTop.{u} : SSet.{u+2}) _⦋0⦌} (a : Edge x y) :
      (k.map (SSet.yonedaEquiv.symm a.edge)).edge = a.edge := by
    change (SSet.yonedaEquiv.symm a.edge).app _ (SSet.yonedaEquiv (𝟙 _)) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨H, hH⟩ := h.exists_homotopy
  let η := homotopyNatIsoOfHomotopy H hH
  have sq := η.hom.naturality (homMk k)
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at sq
  rw [← recover e]
  exact reflectEtaleSquare (k.map (SSet.yonedaEquiv.symm e.edge))
    (k.map (SSet.yonedaEquiv.symm e'.edge)) (by rw [recover]; exact he')
    (η.app (HomotopyCategory.mk _)) (η.app (HomotopyCategory.mk _)) sq

end HigherToposTheory.EtaleGroupoidResolution

end
