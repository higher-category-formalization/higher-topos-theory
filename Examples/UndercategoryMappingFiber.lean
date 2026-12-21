module

import HigherToposTheory.Chapter5.UndercategoryMappingFiber

/-! The nondegenerate standard triangle exhibits the actual edge 12 over
the specified composite 02 when precomposing with 01. -/

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheoryExamples.UndercategoryMappingFiber

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev f : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)
private abbrev g : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
private abbrev k : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
private abbrev y : (Δ[0] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 2) ≫ g

private theorem sameSource : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f := by
  simp only [arrowCone, sourcePoint_arrowShapeIso_assoc, g, f, CosimplicialObject.δ, ← Functor.map_comp]
  exact congrArg stdSimplex.{0}.map (by decide)

private theorem target_g : targetPoint ≫ arrowCone g = y :=
  targetPoint_arrowShapeIso_assoc g

private def triangle : simplicialJoin ArrowShape (Δ[0] : SSet.{0}) ⟶ Δ[2] :=
  simplicialJoinBifunctor.map (arrowShapeIso.hom ×ₘ 𝟙 Δ[0]) ≫ (simplicialJoinStdIso 1 0).hom

private theorem triangle_inl : simplicialJoinInl ArrowShape Δ[0] ≫ triangle = arrowCone f := by
  have h : simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom = f := by
    rw [simplicialJoinStdIso_inl, f, CosimplicialObject.δ]
    exact congrArg stdSimplex.{0}.map (by decide)
  rw [triangle, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, h, arrowCone]

private theorem triangle_inr : simplicialJoinInr ArrowShape Δ[0] ≫ triangle = y := by
  have h : simplicialJoinInr (Δ[1] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom = y := by
    rw [simplicialJoinStdIso_inr, y, g, CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg stdSimplex.{0}.map (by decide)
  rw [triangle, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, h]

private theorem triangle_restrict (i : Fin 2) (v : (Δ[0] : SSet.{0}) ⟶ ArrowShape)
    (hv : v ≫ arrowShapeIso.hom = stdSimplex.δ i) :
    simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫ triangle =
      arrowCone (stdSimplex.δ (Fin.castSucc i)) := by
  rw [triangle, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hv, arrowCone]
  rw [← stdSimplex.map_id (⦋0⦌), CosimplicialObject.δ, simplicialJoinStdIso_naturality, CosimplicialObject.δ]
  change (simplicialJoinStdIso 0 0).hom ≫ _ = (simplicialJoinStdIso 0 0).hom ≫ _
  congr 1
  apply congrArg stdSimplex.{0}.map
  fin_cases i <;> decide

private def trianglePoint : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory (arrowCone f) :=
  (simplicialUndercategoryHomEquiv (arrowCone f) Δ[0]).symm ⟨triangle, triangle_inl⟩

private def fixedTargetTriangle : (Δ[0] : SSet.{0}) ⟶
    CompositionSpace (arrowCone f) (targetPoint ≫ arrowCone g) :=
  pullback.lift trianglePoint (𝟙 _) (by
    rw [Category.id_comp, simplicialUndercategoryProjection_homEquiv, trianglePoint,
      Equiv.apply_symm_apply, triangle_inr, target_g])

private theorem restrictedTriangle (v : (Δ[0] : SSet.{0}) ⟶ ArrowShape) (j : Fin 2)
    (hv : v ≫ arrowShapeIso.hom = stdSimplex.δ j) :
    (simplicialUndercategoryHomEquiv (v ≫ arrowCone f) Δ[0]
      (fixedTargetTriangle ≫ simplicialUndercategoryFiberRestrict (arrowCone f) v
        (targetPoint ≫ arrowCone g) ≫ pullback.fst _ _)).val =
    arrowCone (stdSimplex.δ (Fin.castSucc j)) := by
  rw [compositionSpace_restrict_homEquiv, fixedTargetTriangle, pullback.lift_fst, trianglePoint,
    Equiv.apply_symm_apply]
  exact triangle_restrict j v hv

private theorem fixedTargetTriangle_source :
    fixedTargetTriangle ≫ simplicialUndercategoryFiberRestrict (arrowCone f) sourcePoint
      (targetPoint ≫ arrowCone g) =
    originalPointStrict (arrowCone f) (arrowCone g) sameSource := by
  apply pullback.hom_ext
  · apply (simplicialUndercategoryHomEquiv _ Δ[0]).injective
    apply Subtype.ext
    rw [Category.assoc, originalPointStrict_fst, restrictedTriangle _ _ sourcePoint_arrowShapeIso]
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
      Equiv.apply_symm_apply]
    rfl
  · rw [Category.assoc, simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_snd,
      fixedTargetTriangle, pullback.lift_snd, originalPointStrict_snd]

private def triangleFiberPoint : (Δ[0] : SSet.{0}) ⟶
    PrecompositionFiber (arrowCone f) (arrowCone g) sameSource :=
  pullback.lift fixedTargetTriangle (𝟙 _) (by
    rw [Category.id_comp, precompositionMap, originalPoint, ← Category.assoc, fixedTargetTriangle_source])

/-- The tip restriction of the actual fiber point is the distinct edge 12. -/
example :
    (simplicialUndercategoryHomEquiv (targetPoint ≫ arrowCone f) Δ[0]
      (triangleFiberPoint ≫ pullback.fst _ _ ≫
        simplicialUndercategoryFiberRestrict (arrowCone f) targetPoint (targetPoint ≫ arrowCone g) ≫
        pullback.fst _ _)).val = arrowCone k := by
  have h : triangleFiberPoint ≫ pullback.fst _ _ = fixedTargetTriangle :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc triangleFiberPoint, h]
  rw [restrictedTriangle targetPoint (0 : Fin 2) targetPoint_arrowShapeIso]
  have hcast : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := by decide
  rw [hcast]

/-- The fiber identification sends that triangle to the original arrow
between 01 and 02 in the undercategory of 0. -/
example :
    triangleFiberPoint ≫ (precompositionFiberIso (arrowCone f) (arrowCone g) sameSource).hom ≫
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _).inv ≫ pullback.fst _ _ =
    trianglePoint ≫ (simplicialUndercategoryConeVertexIso (arrowCone f)).hom := by
  have h : triangleFiberPoint ≫ pullback.fst _ _ = fixedTargetTriangle :=
    pullback.lift_fst _ _ _
  rw [precompositionFiberIso_hom_fst, ← Category.assoc triangleFiberPoint, h,
    ← Category.assoc fixedTargetTriangle, fixedTargetTriangle, pullback.lift_fst]

end

end HigherToposTheoryExamples.UndercategoryMappingFiber
