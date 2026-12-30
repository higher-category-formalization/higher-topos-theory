module

import all HigherToposTheory.Chapter6.SpacesUniversalColimits
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderStrictSliceEdges
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison

open CategoryTheory SSet HigherToposTheory
open CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private theorem comparison_obj_edge {D : SSet.{u}} {a b : D _⦋0⦌} (s : Edge a b) :
    (comparison D).obj (HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D (SSet.yonedaEquiv.symm s.edge))) =
      Arrow.mk (HomotopyCategory.homMk s) := by
  rw [comparison_obj_mk]
  apply arrow_mk_homMk_eq_of_edge_eq
  rw [evaluatedEdge_edge_uncurry]
  have hv (k : (Δ[1] : SSet.{u}) ⟶ D) :
      SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D k =
        SSet.unitHomEquiv _ (curry' k) := rfl
  rw [hv, Equiv.symm_apply_apply, uncurry'_curry', Equiv.apply_symm_apply]

/-- The mate's homotopy compares the classes of the very same edge after
reindexing; both component isomorphisms commute with the mapped edge. -/
private theorem arrow_iso_of_areHomotopic {D E : SSet.{u}} {L R : D ⟶ E}
    (H : AreHomotopic L R) {a b : D _⦋0⦌} (s : Edge a b) :
    Nonempty (Arrow.mk (HomotopyCategory.homMk (s.map L)) ≅
      Arrow.mk (HomotopyCategory.homMk (s.map R))) := by
  let j := SSet.yonedaEquiv.symm s.edge
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (H.comp_left j))
  change HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (j ≫ L)) ≅
    HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (j ≫ R)) at e
  have hL : j ≫ L = SSet.yonedaEquiv.symm (s.map L).edge := by
    rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  have hR : j ≫ R = SSet.yonedaEquiv.symm (s.map R).edge := by
    rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  rw [hL, hR] at e
  refine ⟨?_⟩
  have k := (comparison E).mapIso e
  rwa [comparison_obj_edge (s.map L), comparison_obj_edge (s.map R)] at k

local notation:max "Sl[" e "," i "]" => simplicialOvercategory (edgeEndpointPoint e i)

/-- Apply the retained provider to the arbitrary original associated
pullback. For any edge in the strict target slice, in particular a model
of the sphere unit, this retains the commuting square with that very
mapped edge and both original endpoints. -/
theorem exists_boundaryMateWithUnitComparison (e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
    (F : Sl[e, 1] ⟶ Sl[e, 0]) (hF : (slicePullbackCorrespondence e).IsAssociatedRight F) :
    ∃ c : OriginalReindexingContract.Comparison e F,
      ∀ {a b : (KanSliceBaseChange.nerve c.Y) _⦋0⦌} (η : Edge a b),
        Nonempty (Arrow.mk (HomotopyCategory.homMk
          (η.map (KanSliceBaseChange.nervePullback c.f ≫ c.source))) ≅
          Arrow.mk (HomotopyCategory.homMk (η.map (c.target ≫ F)))) := by
  obtain ⟨c⟩ := originalKanReindexing e F hF
  exact ⟨c, fun η ↦ arrow_iso_of_areHomotopic c.compatibility η⟩

set_option backward.isDefEq.respectTransparency false in
/-- As an arrow of the original homotopy category, the ordinary strict
pullback map agrees with the image under the actual associated right mate
of the model map at the target endpoint. -/
theorem exists_boundaryMateWithStrictMap (e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
    (F : Sl[e, 1] ⟶ Sl[e, 0]) (hF : (slicePullbackCorrespondence e).IsAssociatedRight F) :
    ∃ c : OriginalReindexingContract.Comparison e F,
      ∀ {A B : KanSliceBaseChange.KanSlice c.Y} (m : A.val ⟶ B.val),
        Nonempty (Arrow.mk (HomotopyCategory.homMk
          ((strictSliceEdge (A := (KanSliceBaseChange.kanPullback c.f).obj A)
            (B := (KanSliceBaseChange.kanPullback c.f).obj B) ((Over.pullback c.f).map m)).map c.source)) ≅
          Arrow.mk (HomotopyCategory.homMk ((strictSliceEdge m).map (c.target ≫ F)))) := by
  obtain ⟨c, hc⟩ := exists_boundaryMateWithUnitComparison e F hF
  refine ⟨c, fun {A B} m ↦ ?_⟩
  obtain ⟨k⟩ := hc (strictSliceEdge m)
  let c₁ := (KanSliceBaseChange.kanPullback c.f).obj A
  let c₂ := (KanSliceBaseChange.kanPullback c.f).obj B
  have h : Arrow.mk (HomotopyCategory.homMk
      ((strictSliceEdge m).map (KanSliceBaseChange.nervePullback c.f ≫ c.source))) =
      Arrow.mk (HomotopyCategory.homMk
        ((strictSliceEdge (A := c₁) (B := c₂) ((Over.pullback c.f).map m)).map c.source)) := by
    apply arrow_mk_homMk_eq_of_edge_eq
    simp only [Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (c.source.app _) (strictSliceEdge_pullback c.f m)
  exact ⟨(eqToIso h).symm ≪≫ k⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
