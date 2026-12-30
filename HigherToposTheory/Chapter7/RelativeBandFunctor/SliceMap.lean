module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws

/-! # The relative band map in a pullback slice

On a coherent gerbe square the band map is the unique factor of the relative
cotensor map through discrete truncation in the base slice.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.BandedGerbeCompatibility
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The component of the relative band map in the chosen pullback slice. -/
def relativeBandSliceMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
    let D_f := gerbeBandDescentData hX m f
    let D_g := gerbeBandDescentData hX m g
    HomotopyCategory.mk D_f.band.sliceVertex ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex) :=
  P.factorOverEdge (f := s.map (unbandedGerbesTarget X (m + 2))) (bandOverEdge hX m s)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the base slice, the relative band map commutes with total sphere truncation. -/
private theorem relativeBandSliceMap_totalTruncation {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
    let D_f := gerbeBandDescentData hX m f
    let D_g := gerbeBandDescentData hX m g
    homMk D_f.totalTruncationEdge ≫ relativeBandSliceMap hX m s P =
      P.factorOverEdge (f := s.map (unbandedGerbesTarget X (m + 2)))
        (u := D_f.cotensorApex) (v := D_g.cotensorApex) (cotensorOverEdge hX m s) ≫
        (SSet.mapHomotopyCategory P.functor).map (homMk D_g.totalTruncationEdge) := by
  intro D_f D_g
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let w := cotensorOverEdge hX m s
  let ρ := D_g.totalTruncationEdge
  let ψ := w ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk ρ)
  calc
    _ = P.factorOverEdge ψ := by
      apply P.eq_factorOverEdge
      dsimp only [relativeBandSliceMap]
      rw [homotopyCategoryMap_comp, Category.assoc, P.factorOverEdge_spec (bandOverEdge hX m s)]
      exact bandOverEdge_spec hX m s
    _ = _ := by
      symm
      apply P.eq_factorOverEdge
      rw [homotopyCategoryMap_comp, Category.assoc]
      change homotopyCategoryMap (ArrowsOver.ofSource e) (P.factorOverEdge w) ≫
        homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (ρ.map P.functor)) ≫
        homMk (P.overEdge D_g.band.sliceVertex) = ψ
      rw [homotopyCategoryMap_homMk, ← P.homMk_overEdge_naturality ρ, ← Category.assoc,
        P.factorOverEdge_spec w]
      rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison with fixed markings is detected by the total sphere cotensor in
the base slice. -/
private theorem relativeBandSliceMap_preserves_markings_iff_total {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge))
    {A : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f)) _⦋0⦌}
    {B : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g)) _⦋0⦌}
    (hA : letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (βf : HomotopyCategory.mk (relativeBandOfGerbe hX m f).sliceVertex ⟶ HomotopyCategory.mk A)
    (βg : HomotopyCategory.mk (relativeBandOfGerbe hX m g).sliceVertex ⟶ HomotopyCategory.mk B)
    (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B) ⟶ HomotopyCategory.mk A) :
    let D_f := gerbeBandDescentData hX m f
    let D_g := gerbeBandDescentData hX m g
    let M := SSet.mapHomotopyCategory P.functor
    (relativeBandSliceMap hX m s P ≫ M.map βg ≫ a = βf) ↔
      P.factorOverEdge (f := s.map (unbandedGerbesTarget X (m + 2)))
        (u := D_f.cotensorApex) (v := D_g.cotensorApex) (cotensorOverEdge hX m s) ≫
        M.map (homMk D_g.totalTruncationEdge ≫ βg) ≫ a = homMk D_f.totalTruncationEdge ≫ βf := by
  intro D_f D_g M
  let : (sliceAt X D_f.band.base).Quasicategory := quasicategory_simplicialOvercategory _
  let ρ := homMk D_f.totalTruncationEdge
  have hInjective := (((isLocalizationMorphism_zero_iff_bijective D_f.totalTruncationEdge).1
    D_f.isLocalizationMorphism_totalTruncationEdge).2 A hA).injective
  have hCompute :
      ρ ≫ (relativeBandSliceMap hX m s P ≫ M.map βg ≫ a) =
        P.factorOverEdge (f := s.map (unbandedGerbesTarget X (m + 2)))
        (u := D_f.cotensorApex) (v := D_g.cotensorApex) (cotensorOverEdge hX m s) ≫
          M.map (homMk D_g.totalTruncationEdge ≫ βg) ≫ a := by
    rw [← Category.assoc ρ, relativeBandSliceMap_totalTruncation hX m s P]
    simp only [M.map_comp, Category.assoc]
    rfl
  rw [← hCompute]
  exact hInjective.eq_iff.symm

end

end HigherToposTheory.RelativeBandFunctor
