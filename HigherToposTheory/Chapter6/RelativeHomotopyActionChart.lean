module

import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

/-!
# Transport of a specified raw boundary chart

Carry a given source isomorphism and the two boundary squares through
the equivalence from the iterated slice. The source chart remains fixed
when choosing the target and basepoint isomorphisms.
-/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyActionReconciliation

attribute [local instance] quasicategory_simplicialOvercategory

private theorem mapSquare {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {a b c d : C} {a' b' : D} (p : a' = G.obj a) (q : b' = G.obj b)
    (u : a ⟶ b) (s : a ≅ c) (t : b ≅ d) (v : c ⟶ d) (h : u ≫ t.hom = s.hom ≫ v) :
    (eqToHom p ≫ G.map u ≫ eqToHom q.symm) ≫ (eqToIso q ≪≫ G.mapIso t).hom =
      (eqToIso p ≪≫ G.mapIso s).hom ≫ G.map v := by
  subst a' b'
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_refl,
    Category.id_comp, Category.comp_id, ← G.map_comp, h]

private theorem mapPoint {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {a b c d : C} {a' b' c' : D} (p : a' = G.obj a) (q : b' = G.obj b) (r : c' = G.obj c)
    (u : a ⟶ b) (s : c ≅ a) (t : b ≅ d) (v : c ⟶ d) (h : s.hom ≫ u ≫ t.hom = v) :
    (eqToIso r ≪≫ G.mapIso s ≪≫ eqToIso p.symm).hom ≫
      (eqToHom p ≫ G.map u ≫ eqToHom q.symm) ≫ (eqToIso q ≪≫ G.mapIso t).hom =
        eqToHom r ≫ G.map v := by
  subst a' b' c'
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_refl,
    Category.id_comp, Category.comp_id, ← G.map_comp, h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
private theorem compareRaw
    {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (seq : RelativeHomotopySeq (triangleEdgeInSlice σ))
    (a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌)
    (sIsoZ : HomotopyCategory.mk
      ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app
        (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅ HomotopyCategory.mk (seq.cones.pullVertex (i + 1)))
    (ht :
      ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex h))) ≅
        HomotopyCategory.mk ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌) a₀))
        (tIso : HomotopyCategory.mk ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (seq.cones.fibJoinVertex i)),
      homMk ((nativeBoundaryEdge (triangleEdgeInSlice σ) i τ P υ).map (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ))) ≫ tIso.hom = sIsoZ.hom ≫ seq.cones.rawδ i ∧
      eId.hom ≫ homMk ((nativeBoundaryTargetPoint (triangleEdgeInSlice σ) i υ a₀).map (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ))) ≫ tIso.hom =
        (seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) :
    let hObjP := ConcreteCategory.congr_hom (NatTrans.congr_app
      (RelativeHomotopyDeltaComparison.triangleBoundaryProjection_eq_comp_triangleSliceEquiv σ)
      (op ⦋0⦌)) (overcategoryVertex P.evaluation)
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex υ.evaluation)) ≅ HomotopyCategory.mk (triangleRawRelVertex σ seq i)),
      homMk (triangleBoundaryEdge σ i τ P υ) ≫ tIso.hom =
        (eqToIso (congrArg HomotopyCategory.mk hObjP) ≪≫ (mapHomotopyCategory (triangleSliceEquiv h)).mapIso sIsoZ).hom ≫ triangleRawδ σ seq i ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫ tIso.hom =
        eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
          (mapHomotopyCategory (triangleSliceEquiv h)).map
            ((seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) := by
  intro hp
  obtain ⟨eIdZ, tIsoZ, hMainZ, hPtZ⟩ := ht
  let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
  have hProj := RelativeHomotopyDeltaComparison.triangleBoundaryProjection_eq_comp_triangleSliceEquiv σ
  have hObjP : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  have hObjυ : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌)
          (overcategoryVertex υ.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  have hObja₀ : (triangleBoundaryProjection σ).app (op ⦋0⦌) a₀ =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌) a₀) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀) :=
    eqToIso (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≪≫
      MΦ.mapIso eIdZ ≪≫ eqToIso ((congrArg HomotopyCategory.mk hObja₀).symm)
  let sIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (triangleRawPullVertex σ seq (i + 1)) :=
    eqToIso (congrArg HomotopyCategory.mk hObjP) ≪≫ MΦ.mapIso sIsoZ
  let tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex υ.evaluation)) ≅
      HomotopyCategory.mk (triangleRawRelVertex σ seq i) :=
    eqToIso (congrArg HomotopyCategory.mk hObjυ) ≪≫ MΦ.mapIso tIsoZ
  have hEdgeB : homMk (triangleBoundaryEdge σ i τ P υ) =
      eqToHom (congrArg HomotopyCategory.mk hObjP) ≫
      MΦ.map (homMk ((nativeBoundaryEdge (triangleEdgeInSlice σ) i τ P υ).map
        (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)))) ≫
      eqToHom ((congrArg HomotopyCategory.mk hObjυ).symm) := by
    rw [mapHomotopyCategory_map_homMk]
    refine RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq' hObjP hObjυ _ _ ?_
    change (triangleBoundaryProjection σ).app (op ⦋1⦌) _ =
      (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h).app (op ⦋1⦌) _
    rw [hProj]
  have hEdgePt : homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) =
      eqToHom (congrArg HomotopyCategory.mk hObja₀) ≫
      MΦ.map (homMk ((nativeBoundaryTargetPoint (triangleEdgeInSlice σ) i υ a₀).map
        (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)))) ≫
      eqToHom ((congrArg HomotopyCategory.mk hObjυ).symm) := by
    rw [mapHomotopyCategory_map_homMk]
    refine RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq' hObja₀ hObjυ _ _ ?_
    change (triangleBoundaryProjection σ).app (op ⦋1⦌) _ =
      (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h).app (op ⦋1⦌) _
    rw [hProj]
  have hRaw : homMk (triangleBoundaryEdge σ i τ P υ) ≫ tIso.hom = sIso.hom ≫ triangleRawδ σ seq i := by
    rw [hEdgeB]
    have hsq := mapSquare MΦ (congrArg HomotopyCategory.mk hObjP)
      (congrArg HomotopyCategory.mk hObjυ) _ sIsoZ tIsoZ _ hMainZ
    exact hsq
  have hPtRaw : eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫ tIso.hom =
      eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
        MΦ.map ((seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) := by
    rw [hEdgePt]
    have hpt := mapPoint MΦ (congrArg HomotopyCategory.mk hObja₀)
      (congrArg HomotopyCategory.mk hObjυ)
      (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm)
      (homMk ((nativeBoundaryTargetPoint (triangleEdgeInSlice σ) i υ a₀).map
        (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ)))) eIdZ tIsoZ
      ((seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) hPtZ
    exact hpt
  exact ⟨eId, tIso, hRaw, hPtRaw⟩

end HigherToposTheory.RelativeHomotopyActionReconciliation
