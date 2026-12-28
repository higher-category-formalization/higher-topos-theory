module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTrianglePointEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTetrahedronEvaluation
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Read a literal native triangle occurring on a prism tetrahedron at
the exact point of its source coordinate. -/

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

private theorem evalLiftedInterval_heq {X X' Y Y' : KanCat.{u}}
    (hx : X = X') (hy : Y = Y') (p : X.obj _⦋0⦌)
    {f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj (X ⟶[SSet.{u}] Y)}
    {g : (Δ[1] : SSet.{u + 1}) ⟶ L.obj (X' ⟶[SSet.{u}] Y')}
    (h : HEq f g) :
    HEq ((L.map (evalAtVertex p Y.obj)).app (op ⦋1⦌) (SSet.yonedaEquiv f)).down
      ((L.map (evalAtVertex (show X'.obj _⦋0⦌ from hx ▸ p) Y'.obj)).app (op ⦋1⦌)
        (SSet.yonedaEquiv g)).down := by
  subst X' Y'
  rw [show f = g from eq_of_heq h]

private theorem tetraTrianglePath_heq
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {t : (Δ[2] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D}
    (h : boundary.ι i ≫ B = t) :
    HEq (coherentNerveTrianglePath t) (tetraTrianglePath B i) := by
  subst t
  have cast_path {U V : SSet.{u + 1}} (e : U = V) (f : (Δ[1] : SSet.{u + 1}) ⟶ U) :
      HEq f (f ≫ eqToHom e) := by
    subst V
    rw [eqToHom_refl, Category.comp_id]
  change HEq _ (trianglePath ≫ _ ≫ eqToHom _)
  rw [← Category.assoc]
  exact cast_path _ _

/-- The native homotopy path of a specified triangle is the evaluation
of the exact tetrahedron face after changing to its endpoint coordinates. -/
private theorem tetraTrianglePath_evaluation
    (B : (∂Δ[3] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {e : Edge x z}
    (T : Edge.CompStruct f g e)
    (h : boundary.ι i ≫ B = SSet.yonedaEquiv.symm
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋2⦌) T.simplex))
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    let X := coherentNerveTetrahedronVertex B (i.succAbove 0)
    let Z := coherentNerveTetrahedronVertex B (i.succAbove 2)
    ∃ (hx : spaces.vertexEquiv x = X) (hz : spaces.vertexEquiv z = Z),
      Eq.mp (congrArg (fun W : KanCat.{u} => W.obj _⦋1⦌) hz)
        (SliceClassification.homEdge (specifiedTriangleHomotopy T) p).edge =
        ((L.map (evalAtVertex (show X.obj _⦋0⦌ from hx ▸ p) Z.obj)).app (op ⦋1⦌)
          (SSet.yonedaEquiv (tetraTrianglePath B i))).down := by
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let t := SSet.yonedaEquiv.symm (E.inv.app (op ⦋2⦌) T.simplex)
  obtain ⟨x₀, z₀, hp⟩ := nativeTriangleEvaluation_lift T p
  have vertex (j : Fin 3) :
      (SSet.yonedaEquiv t).obj ⟨⟨j⟩⟩ = coherentNerveTetrahedronVertex B (i.succAbove j) :=
    (congrArg (fun f : (Δ[2] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj D =>
      (SSet.yonedaEquiv f).obj ⟨⟨j⟩⟩) h).symm.trans (tetraFaceObjEq B i j)
  let hx := x₀.trans (vertex 0)
  let hz := z₀.trans (vertex 2)
  refine ⟨hx, hz, ?_⟩
  apply eq_of_heq
  refine (cast_heq _ _).trans ((cast_heq _ _).symm.trans ((heq_of_eq hp).trans ?_))
  have pointCast {A B C : KanCat.{u}} (e : A = B) (e' : B = C) (p : A.obj _⦋0⦌) :
      (show C.obj _⦋0⦌ from e.trans e' ▸ p) = (show C.obj _⦋0⦌ from e' ▸ e ▸ p) := by
    subst B C
    rfl
  rw [pointCast x₀ (vertex 0) p]
  exact evalLiftedInterval_heq (vertex 0) (vertex 2) (x₀ ▸ p) (tetraTrianglePath_heq B i h)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
