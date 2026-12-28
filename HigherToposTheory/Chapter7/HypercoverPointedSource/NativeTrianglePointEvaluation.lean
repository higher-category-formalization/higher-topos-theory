module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTrianglePathCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint

/-! The exact path used by the native source and stage charts is the
pointwise evaluation of the same path in the lifted prism enrichment. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition
open HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def specifiedTriangleMappingEdge {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e) :
    let V := functorSimplicialSetVertexEquiv (spaces.vertexEquiv x).obj (spaces.vertexEquiv z).obj
    Edge (V.symm (spacesHom e).hom) (V.symm ((spacesHom f).hom ≫ (spacesHom g).hom)) := by
  let d := spacesHom e
  let c := spacesHom f ≫ spacesHom g
  let w := triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁
  exact Edge.mk w.val
    ((w.property.1.trans (kanPoint_eq_functionSpaceVertex d)).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)
    ((w.property.2.1.trans (kanPoint_eq_functionSpaceVertex c)).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)

/-- The specified triangle gives its long-Hom path from the direct edge
to the composite. This uses the same simplex as the source cone paths. -/
private def specifiedTriangleHomotopy {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e) :
    SSet.Homotopy (spacesHom e).hom ((spacesHom f).hom ≫ (spacesHom g).hom) :=
  (functorSimplicialSetEdgeEquiv _ _) (specifiedTriangleMappingEdge T)

private theorem specifiedTriangleHomotopy_evaluation {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    (SliceClassification.homEdge (specifiedTriangleHomotopy T) p).edge =
      (evalAtVertex p (spaces.vertexEquiv z).obj).app (op ⦋1⦌)
        (triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁).val := by
  have h := (edge_map_evalAtVertex (specifiedTriangleHomotopy T) p).symm
  refine h.trans ?_
  apply congrArg ((evalAtVertex p (spaces.vertexEquiv z).obj).app (op ⦋1⦌))
  change (((functorSimplicialSetEdgeEquiv _ _).symm
    ((functorSimplicialSetEdgeEquiv _ _) (specifiedTriangleMappingEdge T))).edge) = _
  rw [Equiv.symm_apply_apply]
  rfl


/-- The particular native triangle homotopy agrees, simplex by simplex at
each point, with the evaluation of the lifted-enrichment long-Hom path. -/
private theorem nativeTriangleEvaluation_lift {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
    let τ := E.inv.app (op ⦋2⦌) T.simplex
    let t := SSet.yonedaEquiv.symm τ
    let X : KanCat.{u} := (SSet.yonedaEquiv t).obj ⟨⟨0⟩⟩
    let Z : KanCat.{u} := (SSet.yonedaEquiv t).obj ⟨⟨2⟩⟩
    ∃ (hx : spaces.vertexEquiv x = X) (hz : spaces.vertexEquiv z = Z),
      Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋1⦌) hz)
        (SliceClassification.homEdge (specifiedTriangleHomotopy T) p).edge =
        (((SSet.uliftFunctor.{u + 1, u}).map
          (evalAtVertex (show X.obj _⦋0⦌ from hx ▸ p) Z.obj)).app (op ⦋1⦌)
          (SSet.yonedaEquiv (coherentNerveTrianglePath t))).down := by
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let σ := T.simplex
  let τ := E.inv.app (op ⦋2⦌) σ
  let t := SSet.yonedaEquiv.symm τ
  let O := uliftOrdinalEnrichedFunctor.{u, u + 1} 2
  let L := SSet.uliftFunctor.{u + 1, u}
  have hτ : enrichedFunctorTransport L σ = O.comp SSet.{u + 1} τ := by
    have h := nerveSimplexEquiv_transport KanCat.{u} (op ⦋2⦌) τ
    change enrichedFunctorTransport L (E.hom.app (op ⦋2⦌) (E.inv.app (op ⦋2⦌) σ)) = _ at h
    rw [Iso.inv_hom_id_app_apply] at h
    exact h
  have hobj (i : Fin 3) : σ.obj ⟨⟨i⟩⟩ = (SSet.yonedaEquiv t).obj ⟨⟨i⟩⟩ :=
    (congrArg (fun F => F.obj ⟨⟨i⟩⟩) hτ).trans
      (congrArg (fun F => F.obj ⟨⟨i⟩⟩) (Equiv.apply_symm_apply SSet.yonedaEquiv τ)).symm
  have hx : spaces.vertexEquiv x = (SSet.yonedaEquiv t).obj ⟨⟨0⟩⟩ :=
    (congrArg spaces.vertexEquiv (show spaces.{u}.δ 1 (spaces.{u}.δ 2 σ) = x from T.d₂ ▸ f.src_eq)).symm.trans
      (hobj 0)
  have hz : spaces.vertexEquiv z = (SSet.yonedaEquiv t).obj ⟨⟨2⟩⟩ :=
    (congrArg spaces.vertexEquiv (show spaces.{u}.δ 0 (spaces.{u}.δ 0 σ) = z from T.d₀ ▸ g.tgt_eq)).symm.trans
      (hobj 2)
  let w := triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁
  let q := SSet.yonedaEquiv (coherentNerveTrianglePath t)
  have hw : HEq (ULift.up.{u + 1} w.val) q := by
    have liftCongr {V W : Type u} {v : V} {w : W} (h : HEq v w) :
        HEq (ULift.up.{u + 1} v) (ULift.up.{u + 1} w) := by
      cases h
      rfl
    exact (liftCongr w.property.2.2).trans (nativeTriangleEdge_lift σ)
  have transport {X Z X' Z' : KanCat.{u}} (hx : X = X') (hz : Z = Z') (p : X.obj _⦋0⦌)
      (a : (X ⟶[SSet.{u}] Z) _⦋1⦌) (b : (L.obj (X' ⟶[SSet.{u}] Z')) _⦋1⦌)
      (hab : HEq (ULift.up.{u + 1} a) b) :
      HEq ((evalAtVertex p Z.obj).app (op ⦋1⦌) a)
        ((L.map (evalAtVertex (hx ▸ p) Z'.obj)).app (op ⦋1⦌) b).down := by
    subst X' Z'
    cases hab
    rfl
  refine ⟨hx, hz, ?_⟩
  apply eq_of_heq
  exact (cast_heq _ _).trans
    ((heq_of_eq (specifiedTriangleHomotopy_evaluation T p)).trans (transport hx hz p w.val q hw))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
