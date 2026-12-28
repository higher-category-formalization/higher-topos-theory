module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedIncomingTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-! The stipulated native incoming triangle gives a morphism into an
original strict mark in the actual lifted coherent slice. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero
open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

private abbrev N := SimplicialNerve (KanIndex (ObjectClass.split J X))

private theorem head_zero : head.{u+2} 0 = stdSimplex.δ (1 : Fin 2) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u+2}) Δ[0] ≫
    (prefixPointJoinStdIso 0).hom = _
  rw [prefixPointJoinStdIso_point]
  congr 1
  decide

private theorem head_one_face : head.{u+2} 0 ≫ stdSimplex.δ (2 : Fin 3) = head.{u+2} 1 := by
  change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u+2}) Δ[0] ≫
    (prefixPointJoinStdIso 0).hom) ≫ stdSimplex.δ (2 : Fin 3) =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u+2}) Δ[1] ≫
        (prefixPointJoinStdIso 1).hom
  rw [prefixPointJoinStdIso_point, prefixPointJoinStdIso_point]
  change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
    SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  rw [← Functor.map_comp]
  congr 1

private theorem nativeMarkedVertex_last (x : (coherentMarkedSlice a) _⦋0⦌) :
    (N (J := J) (X := X)).δ 0 (nativeMarkedSimplex a 0 x) = simplicialNerveVertex (complete a) := by
  let A := N (J := J) (X := X)
  let T := markedSliceSimplexChart (originalLiftedStage a) 0 x
  have h : (largeComparisonIndex J X).δ 1 (SSet.yonedaEquiv T.val) = originalLiftedStage a := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← head_zero]
    exact (congrArg SSet.yonedaEquiv T.property).trans (SSet.yonedaEquiv_const _)
  have h' : A.op.δ 1 (SSet.yonedaEquiv T.val).down =
      SSet.opObjEquiv.symm (simplicialNerveVertex (complete a)) :=
    congrArg ULift.down h
  rw [SSet.op_δ] at h'
  exact (congrArg SSet.opObjEquiv h').trans (Equiv.apply_symm_apply _ _)

private theorem exists_nativeMarkedVertex_strict (x : (coherentMarkedSlice a) _⦋0⦌) :
    ∃ (b : Index (ObjectClass.split J X)) (f : b ⟶ a),
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) f).edge = nativeMarkedSimplex a 0 x := by
  let s := nativeMarkedSimplex a 0 x
  let A := N (J := J) (X := X)
  let b : Index (ObjectClass.split J X) := simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X)) (A.δ 1 s)
  let e : Edge (simplicialNerveVertex (complete b)) (simplicialNerveVertex (complete a)) :=
    Edge.mk s ((Equiv.symm_apply_apply _ _).symm) (nativeMarkedVertex_last a x)
  exact ⟨b, simplicialNerveHom e,
    congrArg (fun g : Edge (simplicialNerveVertex (complete b)) (simplicialNerveVertex (complete a)) =>
      g.edge) (simplicialNerveEdge_simplicialNerveHom e)⟩

private def raiseNativeTriangle (s : (N (J := J) (X := X)) _⦋2⦌) :
    (Δ[2] : SSet.{u+2}) ⟶ largeComparisonIndex J X :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.opObjEquiv.symm s))

private theorem raiseNativeTriangle_face (s : (N (J := J) (X := X)) _⦋2⦌) (i : Fin 3)
    (x : (coherentMarkedSlice a) _⦋0⦌)
    (h : (N (J := J) (X := X)).δ i.rev s = nativeMarkedSimplex a 0 x) :
    stdSimplex.δ i ≫ raiseNativeTriangle s = (markedSliceSimplexChart (originalLiftedStage a) 0 x).val := by
  apply SSet.yonedaEquiv.injective
  apply ULift.down_injective
  apply SSet.opObjEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, raiseNativeTriangle, Equiv.apply_symm_apply]
  change SSet.opObjEquiv ((N (J := J) (X := X)).op.δ i (SSet.opObjEquiv.symm s)) = _
  have hs := SSet.op_δ (N (J := J) (X := X)) i (SSet.opObjEquiv.symm s)
  exact (congrArg SSet.opObjEquiv hs).trans h

private theorem exists_coherentMarkedEdge_of_nativeTriangle
    (x y : (coherentMarkedSlice a) _⦋0⦌) (s : (N (J := J) (X := X)) _⦋2⦌)
    (hx : (N (J := J) (X := X)).δ 0 s = nativeMarkedSimplex a 0 x)
    (hy : (N (J := J) (X := X)).δ 1 s = nativeMarkedSimplex a 0 y) :
    Nonempty (Edge x y) := by
  let T := raiseNativeTriangle s
  have Hx := raiseNativeTriangle_face a s 2 x hx
  have Hy := raiseNativeTriangle_face a s 1 y hy
  have hT : head 1 ≫ T = SSet.const (originalLiftedStage a) := by
    change head 1 ≫ raiseNativeTriangle s = _
    rw [← head_one_face, Category.assoc, Hx]
    exact (markedSliceSimplexChart (originalLiftedStage a) 0 x).property
  let chart := markedSliceSimplexChart (originalLiftedStage a) 1
  let t := chart.symm ⟨T, hT⟩
  have ht : (chart t).val = T := congrArg Subtype.val (chart.apply_symm_apply ⟨T,hT⟩)
  have face (i : Fin 2) (w : (coherentMarkedSlice a) _⦋0⦌)
      (hh : stdSimplex.δ i.succ ≫ T = (markedSliceSimplexChart (originalLiftedStage a) 0 w).val) :
      (coherentMarkedSlice a).δ i t = w := by
    apply (markedSliceSimplexChart (originalLiftedStage a) 0).injective
    apply Subtype.ext
    rw [markedSliceSimplexChart_face, show (markedSliceSimplexChart (originalLiftedStage a) 1 t).val = T from ht]
    exact hh
  exact ⟨Edge.mk t (face 1 x Hx) (face 0 y Hy)⟩

theorem strictMarkedComponentFunctor_incoming :
    ∀ d : (coherentMarkedSlice a).HomotopyCategory,
      ∃ j : (MarkedSourceNerve a).HomotopyCategory,
        Nonempty (d ⟶ (strictMarkedComponentFunctor a).obj j) := by
  intro d
  induction d using SSet.HomotopyCategory.rec with | mk x
  obtain ⟨b, f, hf⟩ := exists_nativeMarkedVertex_strict a x
  obtain ⟨k, r, ⟨T⟩⟩ := exists_originalMarkedIncomingTriangle f
  let j : (MarkedSourceNerve a) _⦋0⦌ := ULift.up (nerveVertex (op k))
  let y := (strictMarkedSourceSlice a).app (op ⦋0⦌) j
  have hx : (N (J := J) (X := X)).δ 0 T.simplex = nativeMarkedSimplex a 0 x :=
    T.d₀.trans hf
  have hy : (N (J := J) (X := X)).δ 1 T.simplex = nativeMarkedSimplex a 0 y :=
    T.d₁.trans ((nativeMarkedSimplex_strictMark a k).trans (originalMark_edge k.obj.hom)).symm
  obtain ⟨e⟩ := exists_coherentMarkedEdge_of_nativeTriangle a x y T.simplex hx hy
  exact ⟨SSet.HomotopyCategory.mk j, ⟨SSet.HomotopyCategory.homMk e⟩⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
