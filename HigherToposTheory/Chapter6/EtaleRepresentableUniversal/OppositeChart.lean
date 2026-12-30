module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SlicePullback
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import all HigherToposTheory.Chapter6.YonedaPointClasses

section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

/-- Transpose after reversal so the two side maps become the ends of the
homotopy. The original left side then gives the component at 1. -/
private theorem reverseChart26 {C : SSet.{v}}
    {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsPushoutSquare s) (h : IsSquareWithSides s xa xb ac bc)
    {d : Δ[1] ⟶ C.op} (hd : opEdgeMap (SSet.yonedaEquiv.symm ac.edge) = d) :
    ∃ H : SSet.Homotopy d (opEdgeMap (SSet.yonedaEquiv.symm xb.edge)),
      IsPullbackSquare H.h ∧
      SSet.yonedaEquiv.symm (homEdge H t₁).edge = opEdgeMap (SSet.yonedaEquiv.symm xa.edge) := by
  let H : SSet.Homotopy d (opEdgeMap (SSet.yonedaEquiv.symm xb.edge)) :=
    { h := (β_ _ _).hom ≫ squareOpIso.inv ≫ opFunctor.map s
      h₀ := by
        rw [← hd, h.bottom, opEdgeMap_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ opFunctor.map s) (SSet.yonedaEquiv.injective rfl)
      h₁ := by
        rw [h.top, opEdgeMap_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ opFunctor.map s) (SSet.yonedaEquiv.injective rfl)
      rel := ((SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{v}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  refine ⟨H, (isPullbackSquare_swap _).2 ((isPushoutSquare_iff_isPullbackSquare_op s).1 hs), ?_⟩
  rw [homEdge_yoneda, h.left, opEdgeMap_comp]
  dsimp only [H]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ opFunctor.map s) (SSet.yonedaEquiv.injective rfl)

private theorem sliceOpEdge26 {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
    {T V : P _⦋0⦌} (a : P.Edge T V) :
    opEdgeMap (SSet.yonedaEquiv.symm (etaleSliceEdge hP a).edge) =
      liftSimplex (SSet.yonedaEquiv.symm a.edge) ≫ etaleSliceOpFunctor hP := by
  rw [yonedaEquiv_symm_etaleSliceEdge, opEdgeMap_comp, etaleSliceOpFunctor, ← Category.assoc]
  congr 1
  apply (cancel_mono (opFunctorCompOpFunctorIso.app _).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact opEdgeMap_opEdgeMap_hom _

/-- Keep the endpoint identifications available for composing the component
in the homotopy category, even when the vertices are not definitionally equal. -/
private theorem identifyComponent26 {C : SSet.{v}} {x y : C _⦋0⦌}
    {p q : C.op _⦋0⦌} (e : C.Edge x y) (b : C.op.Edge p q)
    (h : SSet.yonedaEquiv.symm b.edge = opEdgeMap (SSet.yonedaEquiv.symm e.edge)) :
    ∃ (hs : SSet.opObjEquiv.symm y = p) (ht : SSet.opObjEquiv.symm x = q),
      b = Edge.mk (opEdge e).edge ((opEdge e).src_eq.trans hs) ((opEdge e).tgt_eq.trans ht) := by
  rw [presheaves.opEdgeMap_edge] at h
  have he := SSet.yonedaEquiv.symm.injective h
  exact ⟨(opEdge e).src_eq.symm.trans ((congrArg (C.op.δ 1) he.symm).trans b.src_eq),
    (opEdge e).tgt_eq.symm.trans ((congrArg (C.op.δ 0) he.symm).trans b.tgt_eq), Edge.ext he⟩

/-- The geometric part of the chart for Remark 6.3.5.26, given γ.
The same arrow reads γ(U), indexes the slice functor and lies over V. -/
private theorem sliceChartOp26 {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
    (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (V : P _⦋0⦌)
    (γ : GeometricMorphism.{u, u + 1} (etaleSliceObj hP V).val.1 X.val.1) :
    let πₒ := opEdgeMap (SSet.yonedaEquiv.symm
      (lTopEdge (X := X) (Y := .of π.sourceTopos) (.of_geometricMorphism π)).edge)
    let b := opEdge (lTopEdge (X := X) (Y := etaleSliceObj hP V) (.of_geometricMorphism γ))
    ∃ (T : P _⦋0⦌) (a : P.Edge T V),
      Reads26 hP (γ.inverseImage.app (op ⦋0⦌) U) a ∧
      let d := liftSimplex (SSet.yonedaEquiv.symm a.edge)
      d.app (op ⦋0⦌) t₁ = ULift.up V ∧
      ∃ H : SSet.Homotopy (d ≫ etaleSliceOpFunctor hP) πₒ,
        IsPullbackSquare H.h ∧
        ∃ (hs : SSet.opObjEquiv.symm (lTopVertex (etaleSliceObj hP V)) =
            (d ≫ etaleSliceOpFunctor hP).app (op ⦋0⦌) t₁)
          (ht : SSet.opObjEquiv.symm (lTopVertex X) = πₒ.app (op ⦋0⦌) t₁),
          homEdge H t₁ = Edge.mk b.edge (b.src_eq.trans hs) (b.tgt_eq.trans ht) := by
  obtain ⟨T, a, ha, s, k, hs, sides⟩ := sliceBase26 hP X U π hπ V γ
  obtain ⟨H, hH, hb⟩ := reverseChart26 hs sides (sliceOpEdge26 hP a)
  exact ⟨T, a, ha, chartTarget26 a, H, hH, identifyComponent26 _ _ hb⟩

end HigherToposTheory.EtaleRepresentableUniversal

end
