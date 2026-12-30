module

import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceMap

/-! # The marked comparison over a coherent Cartesian gerbe square -/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- After transporting the two actual descended markings to the faces of the
sphere-cotensor cone, their compatibility is equality on its apex edge. -/
private theorem relativeBandSliceMap_preserves_markings_iff_cotensor_projection
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))}
    (hQ : simplicialJoinInr _ _ ≫ Q =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
    (hlim : IsLimitDiagram Q)
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint _ 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint _ 1))
    {A : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f)) _⦋0⦌}
    {B : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g)) _⦋0⦌}
    (hA : letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (βf : HomotopyCategory.mk (relativeBandOfGerbe hX m f).sliceVertex ⟶ HomotopyCategory.mk A)
    (βg : HomotopyCategory.mk (relativeBandOfGerbe hX m g).sliceVertex ⟶ HomotopyCategory.mk B)
    (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B) ⟶ HomotopyCategory.mk A) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g
    let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    let D_f := gerbeBandDescentData hX m f
    let D_g := gerbeBandDescentData hX m g
    let M := SSet.mapHomotopyCategory P.functor
    have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g)) := by
      rw [← Category.assoc, D_g.hq, SSet.const_comp]
    have hApex_f : D_f.cotensorApex = limitConeApex D_f.q :=
      projection_cotensorEvaluation_eq_limitConeApex D_f.q D_f.hq (boundaryLastVertex (m + 2))
    have hApex_g : P.functor.app (op ⦋0⦌) D_g.cotensorApex = limitConeApex (D_g.q ≫ P.functor) :=
      (congrArg (fun v ↦ P.functor.app (op ⦋0⦌) v)
        (projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq (boundaryLastVertex (m + 2)))).trans
        ((SSet.yonedaEquiv_comp _ P.functor).symm.trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
    let c_f := limitConeApexIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀
    let c_g := limitConeApexIso (sphereCotensorArrowCone_base_one hQ) hlim₁
      hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)
    relativeBandSliceMap hX m s P ≫ M.map βg ≫ a = βf ↔
      homMk (sphereCotensorApexEdge Q) ≫
        c_g.hom ≫ eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) ≫
        M.map (homMk D_g.totalTruncationEdge ≫ βg) ≫ a =
      c_f.inv ≫ eqToHom (congrArg HomotopyCategory.mk hApex_f.symm) ≫
        homMk D_f.totalTruncationEdge ≫ βf := by
  intro S Y _ _ D_f D_g M hq_gP hApex_f hApex_g c_f c_g
  refine (relativeBandSliceMap_preserves_markings_iff_total hX m s P hA βf βg a).trans ?_
  have hCotensor := cotensorOverEdge_factorOverEdge hX m s P hQ hlim hlim₀ hlim₁
  dsimp only at hCotensor
  let i := eqToIso (congrArg HomotopyCategory.mk hApex_f) ≪≫ c_f
  let v := homMk (sphereCotensorApexEdge Q) ≫ c_g.hom ≫
    eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) ≫ M.map (homMk D_g.totalTruncationEdge ≫ βg) ≫ a
  let w := homMk D_f.totalTruncationEdge ≫ βf
  have h : P.factorOverEdge (cotensorOverEdge hX m s) ≫ M.map (homMk D_g.totalTruncationEdge ≫ βg) ≫ a =
      i.hom ≫ v := by
    rw [hCotensor]
    simp only [i, v, c_f, c_g, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [h]
  refine (i.eq_inv_comp (f := w) (g := v)).symm.trans ?_
  simp only [i, v, w, Iso.trans_inv, eqToIso.inv, Category.assoc]

end HigherToposTheory.RelativeBandFunctor
