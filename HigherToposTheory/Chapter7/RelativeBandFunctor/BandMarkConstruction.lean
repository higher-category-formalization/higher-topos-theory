module

import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandCrossingLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource

/-! # Realizing an isomorphism of pulled-back bands -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeSliceDescent
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_bandMap_of_sliceMonIso
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} (e : Edge a.base b.base)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e.edge))
    (φ : HomotopyCategory.mk a.sliceVertex ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) (hφ : IsIso φ)
    (hMon :
      letI := sliceHomotopyCart hX a.base
      letI := sliceHomotopyCart hX b.base
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX P
      letI : (SSet.mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := a.sliceGrpObj
      letI := b.sliceGrpObj
      letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) :=
        (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
      IsMonHom φ) :
    ∃ f : a ⟶ b,
      eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map f ≫ eqToHom (bandToSource_obj b) =
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base)) φ ≫
          homMk (P.edge b.sliceVertex) := by
  obtain ⟨s, he, hs⟩ := exists_bandEdge_of_sliceIso e P φ hφ
  let P' : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge) :=
    he.symm ▸ P
  have hTransport : ∀ (d : Edge a.base b.base) (hd : d = e)
      (Q : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm d.edge))
      (_ : Q = hd.symm ▸ P)
      (ψ : HomotopyCategory.mk a.sliceVertex ⟶
        HomotopyCategory.mk (Q.functor.app (op ⦋0⦌) b.sliceVertex)) (_ : HEq ψ φ),
      letI := sliceHomotopyCart hX a.base
      letI := sliceHomotopyCart hX b.base
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Q.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX Q
      letI : (SSet.mapHomotopyCategory Q.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := a.sliceGrpObj
      letI := b.sliceGrpObj
      letI : MonObj (HomotopyCategory.mk (Q.functor.app (op ⦋0⦌) b.sliceVertex)) :=
        (SSet.mapHomotopyCategory Q.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
      IsMonHom ψ ∧
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base)) ψ ≫
            homMk (Q.edge b.sliceVertex) =
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base)) φ ≫
            homMk (P.edge b.sliceVertex) := by
    intro d hd Q hQ ψ hψ
    subst d
    subst Q
    cases eq_of_heq hψ
    exact ⟨hMon, rfl⟩
  obtain ⟨hGroup, hSource⟩ :=
    hTransport _ he P' rfl (sliceMapOfEdge s P') hs
  let f : a ⟶ b := ⟨homMk s, ⟨s, rfl, P', hGroup⟩⟩
  exact ⟨f, (bandToSource_map_eq_sliceMapOfEdge f s rfl P').trans hSource⟩

end HigherToposTheory.RelativeBandFunctor
