module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LiftedPrismWhiskerEvaluation
import all HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Identify the fixed enriched point in a tetrahedron whisker with the
actual Kan map of the corresponding native edge. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SimplicialThickening
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}

private abbrev intervalHomVertex :
    ((SimplicialThickening.mk (ULift.up (0 : Fin 2)) : SimplicialThickening (ULift.{u} (Fin 2)))
      ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up (1 : Fin 2))) _⦋0⦌ :=
  nerveEquiv.symm (thickeningEndpointPath (ULift.up (0 : Fin 2)) (ULift.up 1) (by decide))

/-- A fixed Kan map, used as a family on the lifted interval, is the
constant lifted mapping-space vertex of that exact map. -/
private theorem liftedHomInterval_const {X Y : KanCat.{u}} (f : X ⟶ Y) :
    liftHomInterval (curry (fst X.obj (Δ[1] : SSet.{u}) ≫ f.hom)) =
      SSet.const (ULift.up (homVertex f.hom)) := by
  have h : curry (fst X.obj (Δ[1] : SSet.{u}) ≫ f.hom) =
      stdSimplex.σ (0 : Fin 1) ≫ curry (fst X.obj (Δ[0] : SSet.{u}) ≫ f.hom) := by
    rw [← curry_natural_left, whiskerLeft_fst_assoc]
  have h' : curry (fst X.obj (Δ[1] : SSet.{u}) ≫ f.hom) = SSet.const (homVertex f.hom) := by
    rw [h, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero]
    exact congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  apply SSet.yonedaEquiv.injective
  calc
    _ = ULift.up (SSet.yonedaEquiv (curry (fst X.obj (Δ[1] : SSet.{u}) ≫ f.hom))) :=
      yonedaEquiv_liftHomInterval _
    _ = ULift.up (SSet.yonedaEquiv (SSet.const (homVertex f.hom) :
        (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj)) :=
      congrArg ULift.up (congrArg SSet.yonedaEquiv h')
    _ = _ := rfl

set_option maxHeartbeats 600000 in
private theorem nativeEdge_whiskerPoint {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    let τ := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) e.edge
    ∃ (hx : τ.obj ⟨⟨0⟩⟩ = spaces.vertexEquiv x) (hy : τ.obj ⟨⟨1⟩⟩ = spaces.vertexEquiv y),
      coherentNerveMorphismPoint τ hx hy = ULift.up (homVertex (spacesHom e).hom) := by
  obtain ⟨s, hs, ht⟩ := e
  subst x y
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let τ := E.inv.app (op ⦋1⦌) s
  let O := uliftOrdinalEnrichedFunctor.{u, u + 1} 1
  have he : E.hom.app (op ⦋1⦌) τ = s :=
    ConcreteCategory.congr_hom (E.inv_hom_id_app (op ⦋1⦌)) s
  have h : O.comp SSet.{u + 1} τ = enrichedFunctorTransport L s :=
    (nerveSimplexEquiv_transport KanCat.{u} (op ⦋1⦌) τ).symm.trans (congrArg _ he)
  have hA : τ.obj ⟨⟨0⟩⟩ = edgeSource s :=
    congrArg (fun F => F.obj ⟨⟨0⟩⟩) h
  have hB : τ.obj ⟨⟨1⟩⟩ = edgeTarget s :=
    congrArg (fun F => F.obj ⟨⟨1⟩⟩) h
  refine ⟨hA, hB, ?_⟩
  have hMap := enrichedFunctor_map_eq h
    (SimplicialThickening.mk (ULift.up (0 : Fin 2)))
    (SimplicialThickening.mk (ULift.up (1 : Fin 2)))
  have hEval := congrArg (fun f => f.app (op ⦋0⦌) (ULift.up intervalHomVertex)) hMap
  have hv :
      (O.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ULift.up intervalHomVertex) =
        (intervalHomVertex.{u + 1}) := by
    exact @Subsingleton.elim _ (subsingleton_hom_app
      (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin 2))) ⟨⟨1⟩⟩ (op ⦋0⦌)) _ _
  let k := congrArg₂ (fun X Y : D => X ⟶[SSet.{u + 1}] Y) hA hB
  change (τ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom k).app (op ⦋0⦌)
      ((O.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ULift.up intervalHomVertex)) =
    ULift.up ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) intervalHomVertex) at hEval
  rw [hv] at hEval
  change coherentNerveMorphismPoint τ hA hB = ULift.up (homVertex
    (eqToHom _ ≫ simplicialNerveEdgeHom s ≫ eqToHom _).hom)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, homVertex_edgeHom]
  exact hEval

/-- When the whisker edge is the indicated native edge, its constant
interval in the tetrahedron is exactly the family of its Kan map. -/
private theorem tetraFaceEdge_liftedHomInterval
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j : Fin 3)
    {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i ≫ B) =
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) e.edge) :
    let A := coherentNerveTetrahedronVertex B (i.succAbove (j.succAbove 0))
    let Z := coherentNerveTetrahedronVertex B (i.succAbove (j.succAbove 1))
    ∃ (hx : A = spaces.vertexEquiv x) (hy : Z = spaces.vertexEquiv y),
      (edgePath (j.succAbove 0) (j.succAbove 1) (j.succAboveOrderEmb.monotone (by decide)) ≫
        tetraFaceMap B i (j.succAbove 0) (j.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun X Y : D => X ⟶[SSet.{u + 1}] Y) hx hy) =
      liftHomInterval (curry (fst (spaces.vertexEquiv x).obj (Δ[1] : SSet.{u}) ≫ (spacesHom e).hom)) := by
  let τ := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) e.edge
  obtain ⟨x₀, y₀, hpoint⟩ := nativeEdge_whiskerPoint e
  have hh := (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) (boundary.ι i ≫ B)).trans he
  have vertex (l : Fin 2) :
      (SSet.yonedaEquiv (boundary.ι i ≫ B)).obj (node (j.succAbove l)) = τ.obj (node l) :=
    congrArg (fun F : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ D => F.obj (node l)) hh
  let hx := (tetraFaceObjEq B i (j.succAbove 0)).symm.trans ((vertex 0).trans x₀)
  let hy := (tetraFaceObjEq B i (j.succAbove 1)).symm.trans ((vertex 1).trans y₀)
  refine ⟨hx, hy, ?_⟩
  rw [tetraFaceEdge_const_at B i j hx hy τ he x₀ y₀,
    ← yonedaEquiv_const_path, Equiv.symm_apply_apply, hpoint, liftedHomInterval_const]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
