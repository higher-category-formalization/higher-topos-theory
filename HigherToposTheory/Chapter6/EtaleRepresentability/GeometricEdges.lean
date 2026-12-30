module

import all HigherToposTheory.Chapter5.AccKappaSubcategory
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Consequences
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopPushouts
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter6.LTopRepresentableSheaves

section
open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
noncomputable section
/-- `lTopVertex (LTopStrict.of hZ)` coincides literally with `lTopVertexOf hZ`. -/
theorem lTopVertex_eq_lTopVertexOf {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    lTopVertex (LTopStrict.of hZ) = lTopVertexOf hZ :=
  HigherToposTheory.EtaleSliceFullFaithfulness.lTopVertex_of_eq_lTopVertexOf hZ
/-- The `LTop` edge constructed by `LTopEdges.lTopEdge` for a geometric morphism `g` coincides
literally with `GeometricMorphism.lTopEdge g`. -/
theorem yonedaEquiv_symm_lTopEdge_eq {Y X : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} Y X) :
    SSet.yonedaEquiv.symm
      (lTopEdge (X := LTopStrict.of g.targetTopos) (Y := LTopStrict.of g.sourceTopos)
        (.of_geometricMorphism g)).edge = g.lTopEdge := by
  apply (cancel_mono LTop.{u}.ι).1
  rw [GeometricMorphism.lTopEdge_comp_ι]
  have hfun := lTopEdgeFunctor_lTopEdge (X := LTopStrict.of g.targetTopos)
    (Y := LTopStrict.of g.sourceTopos) (.of_geometricMorphism g)
  unfold lTopEdgeFunctor at hfun
  have hval := congrArg (fun φ ↦ ((catInfinity.edgeEquiv (LTopStrict.of g.targetTopos).val
      (LTopStrict.of g.sourceTopos).val).symm φ).val) hfun
  rw [Equiv.symm_apply_apply] at hval
  exact (SSet.yonedaEquiv_symm_comp _ LTop.{u}.ι).trans hval
variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (U : X _⦋0⦌)

/-- The actual `LTop` edge of `π = sliceProjection f.targetTopos U`. -/
abbrev sliceLTopEdge :=
  lTopEdge (X := LTopStrict.of f.targetTopos)
    (Y := LTopStrict.of (sliceProjection f.targetTopos U).sourceTopos)
    (.of_geometricMorphism (sliceProjection f.targetTopos U))

/-- The actual `LTop` edge of `f : GeometricMorphism Y X`. -/
abbrev morphismLTopEdge :=
  lTopEdge (X := LTopStrict.of f.targetTopos)
    (Y := LTopStrict.of f.sourceTopos)
    (.of_geometricMorphism f)

/-- Any edge `e : Edge (lTopVertexOf f.targetTopos) v` realizing `f.lTopEdge` (as in
`Outer.actionPullback` and `Outer.outerBeforeG`) has target `lTopVertex (LTopStrict.of f.sourceTopos)
= lTopVertexOf f.sourceTopos` and underlying 1-simplex `(morphismLTopEdge f).edge`. -/
theorem targetVertex_eq_of_lTopEdge
    {v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge (lTopVertexOf f.targetTopos) v)
    (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge) :
    v = lTopVertex (LTopStrict.of f.sourceTopos) ∧
    v = lTopVertexOf f.sourceTopos ∧
    e.edge = (morphismLTopEdge f).edge := by
  have hedge : e.edge = (morphismLTopEdge f).edge := by
    apply SSet.yonedaEquiv.symm.injective
    exact he.trans (yonedaEquiv_symm_lTopEdge_eq f).symm
  have hv : v = lTopVertex (LTopStrict.of f.sourceTopos) := by
    rw [← e.tgt_eq, hedge, (morphismLTopEdge f).tgt_eq]
  exact ⟨hv, hv.trans (lTopVertex_eq_lTopVertexOf f.sourceTopos), hedge⟩
/-- The `LTop` mapping-space precomposition map induced by `π = sliceProjection f.targetTopos U`
into `Y`. -/
abbrev lTopPrecompMap :
    (LTopStrict.of (sliceProjection f.targetTopos U).sourceTopos ⟶[SSet.{u + 2}]
      LTopStrict.of f.sourceTopos) ⟶
    (LTopStrict.of f.targetTopos ⟶[SSet.{u + 2}] LTopStrict.of f.sourceTopos) :=
  eHomWhiskerRight SSet.{u + 2}
    (LTopStrict.hom (.of_geometricMorphism (sliceProjection f.targetTopos U)))
    (LTopStrict.of f.sourceTopos)

/-- The marked point in `Hom_{LTop}(X, Y)` given by `f : Y → X`. -/
abbrev lTopBasepointF :
    (Δ[0] : SSet.{u + 2}) ⟶
      (LTopStrict.of f.targetTopos ⟶[SSet.{u + 2}] LTopStrict.of f.sourceTopos) :=
  lTopHomPoint (X := LTopStrict.of f.targetTopos) (Z := LTopStrict.of f.sourceTopos)
    (.of_geometricMorphism f)

end
end HigherToposTheory.EtaleGroupoidResolution
namespace HigherToposTheory.EtaleSliceFunctor
private theorem edgeFunctorLTop {A B : LTopStrict.{u}}
    {f : A.val.1 ⟶ B.val.1} (hf : IsInverseImageFunctor f) :
    catInfinity.edgeFunctor ((lTopEdge (X := A) (Y := B) hf).map LTop.{u}.ι) =
      eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex A)) ≫ f ≫
        eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex B).symm) := by
  let a := lTopEdge (X := A) (Y := B) hf
  trans eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex A)) ≫ lTopEdgeFunctor a ≫
    eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex B).symm)
  · exact catInfinity_edgeEquiv_cast (vertexEquiv_lTopVertex A).symm
      (vertexEquiv_lTopVertex B).symm _ _ rfl
  · rw [show lTopEdgeFunctor a = f from lTopEdgeFunctor_lTopEdge hf]

end HigherToposTheory.EtaleSliceFunctor

end

section
open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories

open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X Y : SSet.{u + 1}}

private abbrev leg (π : GeometricMorphism.{u,u+1} Y X) :=
  lTopEdge (X := LTopStrict.of π.targetTopos) (Y := LTopStrict.of π.sourceTopos)
    (.of_geometricMorphism π)

private theorem leg_simplex (π : GeometricMorphism.{u,u+1} Y X) :
    (leg π).edge = SSet.yonedaEquiv π.lTopEdge := by
  apply Subtype.ext
  have he : (SSet.yonedaEquiv π.lTopEdge).val = SSet.yonedaEquiv
      (catInfinityEdgeOf (C := ⟨X, π.targetTopos.quasicategory⟩)
        (D := ⟨Y, π.sourceTopos.quasicategory⟩) π.inverseImage) := by
    rw [← π.lTopEdge_comp_ι, SSet.yonedaEquiv_comp]
    rfl
  rw [he]
  let A := LTopStrict.of π.targetTopos
  let B := LTopStrict.of π.sourceTopos
  have h := lTopEdgeFunctor_lTopEdge (X := A) (Y := B)
    (IsInverseImageFunctor.of_geometricMorphism π)
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrArg Subtype.val
    ((catInfinity.edgeEquiv A.val B.val).eq_symm_apply.mpr h)

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution
noncomputable section

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌)

private theorem representedIndex :
    opObjEquiv (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf hX)) = lTopVertexOf hX :=
  rTopOpToLTop_vertex (opObjEquiv.symm (rTopVertexOf hX))

/-- Reverse the inverse image simplex, fixing the two indices used by the family. -/
private def inverseImageOp {Y : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} Y X) :
    (LTop.{u} : SSet.{u + 2}).op.Edge
      (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf π.sourceTopos))
      (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf π.targetTopos)) := by
  let C : SmallQuasicategory.{u + 1} := ⟨X, π.targetTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨Y, π.sourceTopos.quasicategory⟩
  have he : (SSet.yonedaEquiv π.lTopEdge).val =
      SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage) := by
    rw [← π.lTopEdge_comp_ι, SSet.yonedaEquiv_comp]
    rfl
  refine ⟨SSet.yonedaEquiv (opEdgeMap π.lTopEdge), ?_, ?_⟩
  · change (LTop.{u} : SSet.{u + 2}).op.δ 1 (SSet.yonedaEquiv (opEdgeMap π.lTopEdge)) =
      rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf π.sourceTopos)
    rw [← stdSimplex.yonedaEquiv_δ_comp, EtaleSliceFunctor.opEdgeMap_δ_one,
      EtaleSliceFunctor.edgeVertex_one_eq, stdSimplex.yonedaEquiv_δ_comp]
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply, representedIndex]
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv π.lTopEdge).val =
      catInfinity.vertexEquiv.symm D
    rw [he, ← stdSimplex.yonedaEquiv_δ_comp]
    exact catInfinity.vertexEquiv.eq_symm_apply.mpr
      ((catInfinity.edgeEquiv C D).symm π.inverseImage).property.2
  · change (LTop.{u} : SSet.{u + 2}).op.δ 0 (SSet.yonedaEquiv (opEdgeMap π.lTopEdge)) =
      rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf π.targetTopos)
    rw [← stdSimplex.yonedaEquiv_δ_comp, EtaleSliceFunctor.opEdgeMap_δ_zero,
      EtaleSliceFunctor.edgeVertex_zero_eq, stdSimplex.yonedaEquiv_δ_comp]
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply, representedIndex]
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv π.lTopEdge).val =
      catInfinity.vertexEquiv.symm C
    rw [he, ← stdSimplex.yonedaEquiv_δ_comp]
    exact catInfinity.vertexEquiv.eq_symm_apply.mpr
      ((catInfinity.edgeEquiv C D).symm π.inverseImage).property.1

/-- HTT 6.3.5.25, p. 630. Precomposition by π* on the chosen representables. -/
def directProjection : (lTopSheaves.{u} : SSet.{u + 2}).Edge
    (toSheaves.app (op ⦋0⦌) (rTopVertexOf (isInfinityTopos_simplicialOvercategory hX U)))
    (toSheaves.app (op ⦋0⦌) (rTopVertexOf hX)) :=
  (inverseImageOp (sliceProjection hX U)).map (Subcomplex.lift LTopRepresentableSheaves.family family_range)

theorem directProjection_eq :
    SSet.yonedaEquiv.symm (directProjection hX U).edge ≫ lTopSheaves.{u}.ι =
      opEdgeMap (sliceProjection hX U).lTopEdge ≫ LTopRepresentableSheaves.family := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

end
end HigherToposTheory.EtaleGroupoidResolution

end
