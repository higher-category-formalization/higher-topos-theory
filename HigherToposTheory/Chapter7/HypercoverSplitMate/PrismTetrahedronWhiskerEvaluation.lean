module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismWhiskerEdgeCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LiftedPrismWhiskerEvaluation
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Evaluate the native tetrahedron's two whiskered sides using the
actual Kan maps of their indicated interval edges. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}

private abbrev nativeTetVertex
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) : KanCat.{u} :=
  coherentNerveTetrahedronVertex B i

private theorem castWhiskerInterval {X X' Y Y' : KanCat.{u}} (hx : X = X') (hy : Y = Y')
    (f : X' ⟶ Y') (k : (Δ[1] : SSet.{u + 1}) ⟶ L.obj ((ihom X.obj).obj Y.obj))
    (he : k ≫ eqToHom (congrArg₂ (fun A B : D => A ⟶[SSet.{u + 1}] B) hx hy) =
      liftHomInterval (curry (fst X'.obj (Δ[1] : SSet.{u}) ≫ f.hom))) :
    k = liftHomInterval (curry (fst X.obj (Δ[1] : SSet.{u}) ≫
      (eqToHom hx ≫ f ≫ eqToHom hy.symm).hom)) := by
  subst X' Y'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using he

private theorem tetrahedronWhisker_pre_evaluate
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D)
    {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B) =
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) e.edge)
    (p : (nativeTetVertex B 0).obj _⦋0⦌) :
    let A := nativeTetVertex B 0
    let M := nativeTetVertex B 1
    let Z := nativeTetVertex B 3
    ∃ (hx : A = spaces.vertexEquiv x) (hy : M = spaces.vertexEquiv y),
      let f := eqToHom hx ≫ spacesHom e ≫ eqToHom hy.symm
      coherentNerveTetrahedronSide B 0 1 ≫ L.map (evalAtVertex p Z.obj) =
        liftHomInterval (downHomInterval (tetraTrianglePath B 0) ≫
          evalAtVertex (f.hom.app (op ⦋0⦌) p) Z.obj) := by
  obtain ⟨hx, hy, hf⟩ := tetraFaceEdge_liftedHomInterval B 3 2 e he
  have hx' : nativeTetVertex B 0 = spaces.vertexEquiv x := hx
  have hy' : nativeTetVertex B 1 = spaces.vertexEquiv y := hy
  let f := eqToHom hx' ≫ spacesHom e ≫ eqToHom hy'.symm
  refine ⟨hx', hy', ?_⟩
  have hc := castWhiskerInterval hx' hy' (spacesHom e) _ hf
  change lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
    (tetraTrianglePath B 0) ≫ eComp SSet.{u + 1} (tetraVertex B 0) (tetraVertex B 1)
      (tetraVertex B 3) ≫ L.map (evalAtVertex p (tetraVertex B 3).obj) = _
  have hc' : edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1 =
      liftHomInterval (curry (fst (nativeTetVertex B 0).obj (Δ[1] : SSet.{u}) ≫ f.hom)) := hc
  exact (congrArg (fun q => lift q (tetraTrianglePath B 0) ≫ eComp SSet.{u + 1}
    (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3) ≫
      L.map (evalAtVertex p (nativeTetVertex B 3).obj)) hc').trans (liftedWhisker_pre p f _)

private theorem tetrahedronWhisker_post_evaluate
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D)
    {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ boundary.ι (0 : Fin 4) ≫ B) =
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) e.edge)
    (p : (nativeTetVertex B 0).obj _⦋0⦌) :
    let M := nativeTetVertex B 2
    let Z := nativeTetVertex B 3
    ∃ (hx : M = spaces.vertexEquiv x) (hy : Z = spaces.vertexEquiv y),
      let g := eqToHom hx ≫ spacesHom e ≫ eqToHom hy.symm
      coherentNerveTetrahedronSide B 1 1 ≫ L.map (evalAtVertex p Z.obj) =
        liftHomInterval (downHomInterval (tetraTrianglePath B 3) ≫
          evalAtVertex p M.obj ≫ g.hom) := by
  obtain ⟨hx, hy, hg⟩ := tetraFaceEdge_liftedHomInterval B 0 0 e he
  have hx' : nativeTetVertex B 2 = spaces.vertexEquiv x := hx
  have hy' : nativeTetVertex B 3 = spaces.vertexEquiv y := hy
  let g := eqToHom hx' ≫ spacesHom e ≫ eqToHom hy'.symm
  refine ⟨hx', hy', ?_⟩
  have hc := castWhiskerInterval hx' hy' (spacesHom e) _ hg
  change lift (tetraTrianglePath B 3) (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫
    eComp SSet.{u + 1} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3) ≫
      L.map (evalAtVertex p (tetraVertex B 3).obj) = _
  have hc' : edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2 =
      liftHomInterval (curry (fst (nativeTetVertex B 2).obj (Δ[1] : SSet.{u}) ≫ g.hom)) := hc
  exact (congrArg (fun q => lift (tetraTrianglePath B 3) q ≫ eComp SSet.{u + 1}
    (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3) ≫
      L.map (evalAtVertex p (nativeTetVertex B 3).obj)) hc').trans (liftedWhisker_post p _ g)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
