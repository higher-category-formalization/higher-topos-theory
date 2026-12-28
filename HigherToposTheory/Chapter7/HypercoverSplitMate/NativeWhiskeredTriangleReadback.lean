module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronWhiskerEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronFaceEvaluation

/-! Read the two whiskered sides as actual native paths: one evaluates
at the image source point and one postcomposes the whole path. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev E := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv

private theorem kanPoint_castCancel {A B : KanCat.{u}} (e : A = B) (d : SimplexCategoryᵒᵖ)
    (v : A.obj.obj d) :
    Eq.mp (congrArg (fun C : KanCat.{u} => C.obj.obj d) e.symm)
        (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj.obj d) e) v) = v := by
  subst B
  rfl

private theorem kanPoint_mp_eq_transport {A B : KanCat.{u}} (e : A = B)
    (d : SimplexCategoryᵒᵖ) (v : A.obj.obj d) :
    Eq.mp (congrArg (fun C : KanCat.{u} => C.obj.obj d) e) v =
      (show B.obj.obj d from e ▸ v) := by
  subst B
  rfl

private theorem transportedKanMap_app {A B X Y : KanCat.{u}}
    (hx : A = X) (hy : B = Y) (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) (p : X.obj.obj d) :
    (eqToHom hx ≫ f ≫ eqToHom hy.symm).hom.app d
        (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj.obj d) hx.symm) p) =
      Eq.mp (congrArg (fun C : KanCat.{u} => C.obj.obj d) hy.symm) (f.hom.app d p) := by
  subst X Y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private theorem yonedaEquiv_downHomInterval_comp {X Y : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj X) (g : X ⟶ Y) :
    SSet.yonedaEquiv (downHomInterval f ≫ g) =
      ((L.map g).app (op ⦋1⦌) (SSet.yonedaEquiv f)).down := by
  rw [SSet.yonedaEquiv_comp]
  change g.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem nativePrewhiskeredTriangle_readback
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D)
    {x y z w : spaces.{u} _⦋0⦌}
    (e : Edge x y) {f : Edge y z} {g : Edge z w} {h : Edge y w} (t : Edge.CompStruct f g h)
    (he : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B) =
      E.app (op ⦋1⦌) e.edge)
    (ht : boundary.ι (0 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (E.app (op ⦋2⦌) t.simplex))
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    let A := nativeTetVertex B 0
    let Z := nativeTetVertex B 3
    ∃ (hx : A = spaces.vertexEquiv x) (hz : Z = spaces.vertexEquiv w),
      Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz)
        (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 1 ≫
          L.map (evalAtVertex (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋0⦌) hx.symm) p) Z.obj))).down =
      (SliceClassification.homEdge (specifiedTriangleHomotopy t)
        ((spacesHom e).hom.app (op ⦋0⦌) p)).edge := by
  obtain ⟨hx, hy, _⟩ := tetraFaceEdge_liftedHomInterval B 3 2 e he
  have hx₀ : nativeTetVertex B 0 = spaces.vertexEquiv x := hx
  let p₀ : (nativeTetVertex B 0).obj _⦋0⦌ :=
    Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋0⦌) hx₀.symm) p
  obtain ⟨hx', hy', hW⟩ := tetrahedronWhisker_pre_evaluate B e he p₀
  change coherentNerveTetrahedronSide B 0 1 ≫ L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj) =
    liftHomInterval (downHomInterval (tetraTrianglePath B 0) ≫
      evalAtVertex ((eqToHom hx₀ ≫ spacesHom e ≫ eqToHom hy'.symm).hom.app (op ⦋0⦌) p₀)
        (nativeTetVertex B 3).obj) at hW
  have hpoint := transportedKanMap_app hx₀ hy' (spacesHom e) (op ⦋0⦌) p
  change (eqToHom hx₀ ≫ spacesHom e ≫ eqToHom hy'.symm).hom.app (op ⦋0⦌) p₀ = _ at hpoint
  rw [hpoint] at hW
  let p₁ := (spacesHom e).hom.app (op ⦋0⦌) p
  obtain ⟨hy'', hz, hτ⟩ := tetraTrianglePath_evaluation B 0 t ht p₁
  have hy₀ : spaces.vertexEquiv y = nativeTetVertex B 1 := hy''
  have hz₀ : spaces.vertexEquiv w = nativeTetVertex B 3 := hz
  change Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz₀)
      (SliceClassification.homEdge (specifiedTriangleHomotopy t) p₁).edge =
    ((L.map (evalAtVertex (show (nativeTetVertex B 1).obj _⦋0⦌ from hy₀ ▸ p₁)
      (nativeTetVertex B 3).obj)).app (op ⦋1⦌) (SSet.yonedaEquiv (tetraTrianglePath B 0))).down at hτ
  refine ⟨hx₀, hz₀.symm, ?_⟩
  change Eq.mp _ (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 1 ≫
    L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj))).down = _
  rw [hW, yonedaEquiv_liftHomInterval, ULift.down_up, yonedaEquiv_downHomInterval_comp]
  rw [kanPoint_mp_eq_transport hy'.symm (op ⦋0⦌) ((spacesHom e).hom.app (op ⦋0⦌) p)]
  exact (congrArg (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz₀.symm)) hτ.symm).trans
    (kanPoint_castCancel hz₀ _ _)

private theorem nativePostwhiskeredTriangle_readback
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D)
    {x y z w : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (t : Edge.CompStruct f g h) (e : Edge z w)
    (ht : boundary.ι (3 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (E.app (op ⦋2⦌) t.simplex))
    (he : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ boundary.ι (0 : Fin 4) ≫ B) =
      E.app (op ⦋1⦌) e.edge)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    let A := nativeTetVertex B 0
    let Z := nativeTetVertex B 3
    ∃ (hx : A = spaces.vertexEquiv x) (hz : Z = spaces.vertexEquiv w),
      Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz)
        (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 1 ≫
          L.map (evalAtVertex (show A.obj _⦋0⦌ from hx.symm ▸ p) Z.obj))).down =
        ((SliceClassification.homEdge (specifiedTriangleHomotopy t) p).map (spacesHom e).hom).edge := by
  obtain ⟨hx, hz, hτ⟩ := tetraTrianglePath_evaluation B 3 t ht p
  have hx₀ : spaces.vertexEquiv x = nativeTetVertex B 0 := hx
  have hz₀ : spaces.vertexEquiv z = nativeTetVertex B 2 := hz
  let p₀ : (nativeTetVertex B 0).obj _⦋0⦌ := hx₀ ▸ p
  change Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz₀)
      (SliceClassification.homEdge (specifiedTriangleHomotopy t) p).edge =
    ((L.map (evalAtVertex p₀ (nativeTetVertex B 2).obj)).app (op ⦋1⦌)
      (SSet.yonedaEquiv (tetraTrianglePath B 3))).down at hτ
  obtain ⟨hz', hw, hW⟩ := tetrahedronWhisker_post_evaluate B e he p₀
  change coherentNerveTetrahedronSide B 1 1 ≫ L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj) =
    liftHomInterval (downHomInterval (tetraTrianglePath B 3) ≫
      evalAtVertex p₀ (nativeTetVertex B 2).obj ≫
      (eqToHom hz₀.symm ≫ spacesHom e ≫ eqToHom hw.symm).hom) at hW
  refine ⟨hx₀.symm, hw, ?_⟩
  change Eq.mp _ (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 1 ≫
    L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj))).down = _
  rw [hW, yonedaEquiv_liftHomInterval, ULift.down_up, ← Category.assoc, SSet.yonedaEquiv_comp,
    yonedaEquiv_downHomInterval_comp]
  let F := eqToHom hz₀.symm ≫ spacesHom e ≫ eqToHom hw.symm
  let v := (SliceClassification.homEdge (specifiedTriangleHomotopy t) p).edge
  let castW := Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hw)
  have hmap := transportedKanMap_app hz₀.symm hw (spacesHom e) (op ⦋1⦌) v
  refine (congrArg (fun u => castW (F.hom.app (op ⦋1⦌) u)) hτ.symm).trans ?_
  exact (congrArg castW hmap).trans (kanPoint_castCancel hw.symm _ _)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
