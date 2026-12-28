module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativeRefinementPrismSquares
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Work at a prescribed native Kan point and target, identifying them
with the actual endpoint objects of the prism. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open CategoryTheory.MonoidalClosed
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev prismEvaluationEnrichment := D.{u}

private abbrev nativePrismEvaluationAt
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment)
    {X Z : KanCat.{u}} (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = X)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z) (p : X.obj _⦋0⦌) :
    endpointHom (prismTetraBoundary H 2) ⟶ L.obj Z.obj :=
  eqToHom (congrArg₂ (fun X Y : prismEvaluationEnrichment => X ⟶[SSet.{u + 1}] Y) hx hz) ≫ L.map (evalAtVertex p Z.obj)

private abbrev nativePrismSquareAt
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment) (k : Fin 3)
    {X Z : KanCat.{u}} (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = X)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z) (p : X.obj _⦋0⦌) : KanPathSquare Z.obj :=
  (evaluatedPrismSquare H k prismNativeHom_kan (nativePrismEvaluationAt H hx hz p)).down

private theorem nativePrismSquareAt_sides
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment) (k : Fin 3)
    {X Z : KanCat.{u}} (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = X)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z) (p : X.obj _⦋0⦌) :
    let P := nativePrismSquareAt H k hx hz p
    let E := nativePrismEvaluationAt H hx hz p
    P.f.edge = (SSet.yonedaEquiv (prismEndpointSide H k 1 0 ≫ E)).down ∧
    P.g.edge = (SSet.yonedaEquiv (prismEndpointSide H k 0 1 ≫ E)).down ∧
    P.h.edge = (SSet.yonedaEquiv (prismEndpointSide H k 0 0 ≫ E)).down ∧
    P.k.edge = (SSet.yonedaEquiv (prismEndpointSide H k 1 1 ≫ E)).down := by
  obtain ⟨hf, hg, hh, hk⟩ := evaluatedPrismSquare_sides H k prismNativeHom_kan
    (nativePrismEvaluationAt H hx hz p)
  exact ⟨congrArg ULift.down hf, congrArg ULift.down hg, congrArg ULift.down hh, congrArg ULift.down hk⟩

private theorem nativePrismSquareAt_shared
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment)
    {X Z : KanCat.{u}} (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = X)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z) (p : X.obj _⦋0⦌) :
    (nativePrismSquareAt H 2 hx hz p).f.edge = (nativePrismSquareAt H 1 hx hz p).f.edge ∧
    (nativePrismSquareAt H 1 hx hz p).h.edge = (nativePrismSquareAt H 0 hx hz p).h.edge := by
  obtain ⟨h₂, h₁⟩ := evaluatedPrismSquare_shared H prismNativeHom_kan (nativePrismEvaluationAt H hx hz p)
  exact ⟨congrArg ULift.down h₂, congrArg ULift.down h₁⟩

private theorem evalLiftedInterval_inCoordinates
    {A B X Z : KanCat.{u}} (hx : A = X) (hz : B = Z) (p : X.obj _⦋0⦌)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj ((ihom A.obj).obj B.obj)) :
    (SSet.yonedaEquiv (f ≫ eqToHom (congrArg₂ (fun X Y : KanCat.{u} => L.obj ((ihom X.obj).obj Y.obj)) hx hz) ≫
      L.map (evalAtVertex p Z.obj))).down =
      Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz)
        (SSet.yonedaEquiv (f ≫ L.map (evalAtVertex (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋0⦌) hx.symm) p) B.obj))).down := by
  subst X Z
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- Evaluating the square in the chosen target coordinates has the same
edge simplex as evaluating each tetrahedron separately and carrying its
endpoints along the specified object identifications. -/
private theorem nativePrismSideAt_edge
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment) (k : Fin 3) (i j : Fin 2)
    {X Z : KanCat.{u}} (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = X)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z) (p : X.obj _⦋0⦌)
    (hx' : nativeTetVertex (prismTetraBoundary H k) 0 = X)
    (hz' : nativeTetVertex (prismTetraBoundary H k) 3 = Z) :
    let B := nativeTetVertex (prismTetraBoundary H k) 3
    (SSet.yonedaEquiv (prismEndpointSide H k i j ≫ nativePrismEvaluationAt H hx hz p)).down =
      Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋1⦌) hz')
        (SSet.yonedaEquiv (coherentNerveTetrahedronSide (prismTetraBoundary H k) i j ≫
          L.map (evalAtVertex (Eq.mp (congrArg (fun C : KanCat.{u} => C.obj _⦋0⦌) hx'.symm) p) B.obj))).down := by
  have h : (prismTetraEndpointHom_eq H k).trans
        (congrArg₂ (fun X Y : prismEvaluationEnrichment => X ⟶[SSet.{u + 1}] Y) hx hz) =
      congrArg₂ (fun X Y : prismEvaluationEnrichment => X ⟶[SSet.{u + 1}] Y) hx' hz' := Subsingleton.elim _ _
  change (SSet.yonedaEquiv ((coherentNerveTetrahedronSide _ _ _ ≫ eqToHom _) ≫
    eqToHom _ ≫ L.map (evalAtVertex p Z.obj))).down = _
  rw [Category.assoc, ← Category.assoc (eqToHom (prismTetraEndpointHom_eq H k)), eqToHom_trans, h]
  exact evalLiftedInterval_inCoordinates hx' hz' p _

end

end HigherToposTheory.HoyoisEquivalenceRecognition
