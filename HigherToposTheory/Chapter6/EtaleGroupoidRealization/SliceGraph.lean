module

import all HigherToposTheory.Chapter6.SliceClassifyingTopos
import all HigherToposTheory.Chapter6.SliceConnectivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import all HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# The graph of the slice unit

HTT 6.3.5.13, step (b″). The unit is fixed first, and the
counit represents its class in the homotopy category of functors.
-/

open CategoryTheory MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleTransition

open SliceClassification EtaleSliceFunctor

open MonoidalClosed

private theorem triangle_edges {C : SSet.{u + 1}} {x y x' y' z' : C _⦋0⦌}
    {f : Edge x y} {g : Edge y x} {f' : Edge x' y'} {g' : Edge y' z'} {i : Edge x' z'}
    (h : homMk f ≫ homMk g = 𝟙 _) (hf : f'.edge = f.edge) (hg : g'.edge = g.edge)
    (hi : i.edge = (Edge.id z').edge) : homMk f' ≫ homMk g' = homMk i := by
  obtain rfl : x' = x := f'.src_eq.symm.trans ((congrArg (C.δ 1) hf).trans f.src_eq)
  obtain rfl : y' = y := f'.tgt_eq.symm.trans ((congrArg (C.δ 0) hf).trans f.tgt_eq)
  obtain rfl : z' = x' := g'.tgt_eq.symm.trans ((congrArg (C.δ 0) hg).trans g.tgt_eq)
  rw [Edge.ext hf, Edge.ext hg, Edge.ext hi, HomotopyCategory.homMk_id]
  exact h

variable {X : SSet.{u + 1}} {U : X _⦋0⦌} {p : X ⟶ sliceOver U}
  [X.Quasicategory] [(sliceOver U).Quasicategory]
  (a : AdjunctionUnitTransformation (sliceProj U) p) (ha : a.IsUnit)
  (c : SSet.Homotopy (p ≫ sliceProj U) (𝟙 X)) (hc : natTransHom c = ha.counit)

include hc in
private theorem counit_app (W : X _⦋0⦌) :
    homMk (homEdge c W) = (ordinaryAdjunction a ha).counit.app (HomotopyCategory.mk W) := by
  let adj := ordinaryAdjunction a ha
  apply (adj.homEquiv (HomotopyCategory.mk (p.app (op ⦋0⦌) W)) (HomotopyCategory.mk W)).injective
  refine Eq.trans ?_ (adj.right_triangle_components (HomotopyCategory.mk W)).symm
  refine (Adjunction.homEquiv_unit ..).trans ?_
  have hu : adj.unit.app (HomotopyCategory.mk (p.app (op ⦋0⦌) W)) =
      homMk (homEdge a (p.app (op ⦋0⦌) W)) := ordinaryAdjunction_unit_app a ha _
  refine (congrArg (· ≫ _) hu).trans ?_
  have h := ha.right_triangle
  rw [← hc, natTransWhiskerLeft_natTransHom _ _ _ _ (homotopyPrecomp p a) rfl,
    natTransWhiskerRight_natTransHom _ _ _ _ (homotopyPostcomp p c) rfl] at h
  let ev := evalAtVertex W (sliceOver U)
  have he {f g : X ⟶ sliceOver U} (H : SSet.Homotopy f g) :
      (homEdge H W).edge = ((natTransEdge H).map ev).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
    change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex W _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  have ht := congrArg (mapHomotopyCategory ev).map h
  unfold natTransHom at ht
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    CategoryTheory.Functor.map_id] at ht
  refine Eq.trans ?_ (HomotopyCategory.homMk_id (p.app (op ⦋0⦌) W))
  exact triangle_edges ht
    ((congrArg Edge.edge (homEdge_homotopyPrecomp p a W)).symm.trans (he _))
    ((congrArg Edge.edge (homEdge_homotopyPostcomp p c W)).symm.trans (he _)) rfl

include hc in
/-- The actual graph has the given edge over U and splits the specified counit.
Both composites are witnessed by triangles on the original edges. -/
theorem sliceUnitGraph (V : (sliceOver U) _⦋0⦌) :
    let W := (sliceProj U).app (op ⦋0⦌) V
    let g := (homEdge a V).map (sliceProj U)
    homMk g ≫ homMk (homEdge c W) = 𝟙 _ ∧
      Nonempty (g.CompStruct (homEdge c W) (Edge.id W)) ∧
      Nonempty (g.CompStruct (structEdge U (p.app (op ⦋0⦌) W)) (structEdge U V)) := by
  intro W g
  have ht : homMk g ≫ homMk (homEdge c W) = 𝟙 _ := by
    refine Eq.trans ?_ ((ordinaryAdjunction a ha).left_triangle_components (HomotopyCategory.mk V))
    exact congrArg₂ (· ≫ ·) (congrArg (mapHomotopyCategory (sliceProj U)).map
      (ordinaryAdjunction_unit_app a ha V)).symm (counit_app a ha c hc W)
  exact ⟨ht, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (ht.trans (HomotopyCategory.homMk_id W).symm),
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (overEdge_comp_homMk U (homEdge a V))⟩

end HigherToposTheory.EtaleTransition
