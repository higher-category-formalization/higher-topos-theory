module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativeWhiskeredTriangleReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismSharedPaths

/-! A diagonal triangle shared by the two actual prisms is evaluated at
the image point of the original colimit leg in either occurrence. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev E := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv

private abbrev evaluateLiftedPathSimplex {X Z : KanCat.{u}}
    (p : X.obj _⦋0⦌) (t : (Δ[1] : SSet.{u + 1}) ⟶ L.obj (X ⟶[SSet.{u}] Z)) :
    Z.obj _⦋1⦌ :=
  ((L.map (evalAtVertex p Z.obj)).app (op ⦋1⦌) (SSet.yonedaEquiv t)).down

private theorem kanPoint_mp_comp {X Y Z : KanCat.{u}} (f : X = Y) (g : Y = Z)
    (d : SimplexCategoryᵒᵖ) (p : X.obj.obj d) :
    Eq.mp (congrArg (fun W : KanCat.{u} => W.obj.obj d) g)
      (Eq.mp (congrArg (fun W : KanCat.{u} => W.obj.obj d) f) p) =
      Eq.mp (congrArg (fun W : KanCat.{u} => W.obj.obj d) (f.trans g)) p := by
  subst Y Z
  rfl

/-- The pre-whiskered boundary side and the same unwhiskered face
evaluate to the same full simplex in the prescribed target Kan chart. -/
private theorem nativeDiagonal_evaluate
    (B B' : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D)
    (i : Fin 4) {x y : spaces.{u} _⦋0⦌} {Z : KanCat.{u}} (e : Edge x y)
    (he : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B) =
      E.app (op ⦋1⦌) e.edge)
    (ht : boundary.ι (0 : Fin 4) ≫ B = boundary.ι i ≫ B')
    (hx : nativeTetVertex B 0 = spaces.vertexEquiv x)
    (hz : nativeTetVertex B 3 = Z)
    (hy' : nativeTetVertex B' (i.succAbove 0) = spaces.vertexEquiv y)
    (hz' : nativeTetVertex B' (i.succAbove 2) = Z)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋1⦌) hz)
        (evaluateLiftedPathSimplex (Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋0⦌) hx.symm) p)
          (coherentNerveTetrahedronSide B 0 1)) =
      Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋1⦌) hz')
        (evaluateLiftedPathSimplex
          (Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋0⦌) hy'.symm)
            ((spacesHom e).hom.app (op ⦋0⦌) p)) (tetraTrianglePath B' i)) := by
  let p₀ := Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋0⦌) hx.symm) p
  let p₁ := (spacesHom e).hom.app (op ⦋0⦌) p
  obtain ⟨_, hy, hW⟩ := tetrahedronWhisker_pre_evaluate B e he p₀
  change coherentNerveTetrahedronSide B 0 1 ≫ L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj) =
    liftHomInterval (downHomInterval (tetraTrianglePath B 0) ≫ evalAtVertex
      ((eqToHom hx ≫ spacesHom e ≫ eqToHom hy.symm).hom.app (op ⦋0⦌) p₀)
        (nativeTetVertex B 3).obj) at hW
  rw [transportedKanMap_app hx hy (spacesHom e)] at hW
  let q₀ := Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋0⦌) hy.symm) p₁
  let q₁ := Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋0⦌) hy'.symm) p₁
  change Eq.mp _ (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 1 ≫
    L.map (evalAtVertex p₀ (nativeTetVertex B 3).obj))).down =
    Eq.mp _ (evaluateLiftedPathSimplex q₁ (tetraTrianglePath B' i))
  rw [hW, yonedaEquiv_liftHomInterval, ULift.down_up, yonedaEquiv_downHomInterval_comp]
  change Eq.mp _ (evaluateLiftedPathSimplex q₀ (tetraTrianglePath B 0)) =
    Eq.mp _ (evaluateLiftedPathSimplex q₁ (tetraTrianglePath B' i))
  have hq :
      HEq (evaluateLiftedPathSimplex q₀ (tetraTrianglePath B 0))
        (evaluateLiftedPathSimplex q₁ (tetraTrianglePath B' i)) := by
    have hh := evalLiftedInterval_heq (hy.trans hy'.symm) (hz.trans hz'.symm) q₀
      (prismTetraPath_heq_of_face_eq B B' 0 i ht)
    have hp : (show (nativeTetVertex B' (i.succAbove 0)).obj _⦋0⦌ from hy.trans hy'.symm ▸ q₀) = q₁ := by
      rw [← kanPoint_mp_eq_transport (hy.trans hy'.symm)]
      exact kanPoint_mp_comp hy.symm (hy.trans hy'.symm) (op ⦋0⦌) p₁
    change HEq (evaluateLiftedPathSimplex q₀ (tetraTrianglePath B 0))
      (evaluateLiftedPathSimplex (show (nativeTetVertex B' (i.succAbove 0)).obj _⦋0⦌ from
        hy.trans hy'.symm ▸ q₀) (tetraTrianglePath B' i)) at hh
    rwa [hp] at hh
  exact eq_of_heq ((cast_heq _ _).trans (hq.trans (cast_heq _ _).symm))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
