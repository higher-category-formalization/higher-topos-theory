module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedStrictificationInterval
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedFiberLifting
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedWhiskeringUniverse
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictTriangleBoundary
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse

/-! Realize the literal relative lift as the fourth native triangle in
the universe of the coherent tetrahedron filler. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex StrictLocalLifting

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment liftEnrichedOrdinary

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev D := simplicialEnrichmentULift.{u, u+1} (KanIndex (ObjectClass.split J X))

private abbrev liftOrdinalMap {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    @Quiver.Hom (ForgetEnrichment SSet.{u+1} (D (J := J) (X := X))) inferInstance
      (complete a) (complete b) :=
  (ForgetEnrichment.equivInverse SSet.{u+1}
    (TransportEnrichment (SSet.uliftFunctor.{u+1,u}) (KanIndex (ObjectClass.split J X)))).map r

private theorem liftOrdinalMap_comp {a b c : Index (ObjectClass.split J X)} (r : a ⟶ b) (s : b ⟶ c) :
    liftOrdinalMap (r ≫ s) = liftOrdinalMap r ≫ liftOrdinalMap s :=
  (ForgetEnrichment.equivInverse SSet.{u+1}
    (TransportEnrichment (SSet.uliftFunctor.{u+1,u}) (KanIndex (ObjectClass.split J X)))).map_comp r s

private abbrev liftInterval {M : SSet.{u}} (t : (Δ[1] : SSet.{u}) ⟶ M) :=
  (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u+1,u}.map t

private theorem liftInterval_face {a b : Index (ObjectClass.split J X)} (i : Fin 2)
    (ell : (Δ[1] : SSet.{u}) ⟶ fiber a b) (q : a ⟶ b)
    (h : stdSimplex.δ i ≫ ell = fiberPoint a b q) :
    (SSet.uliftFunctor.{u+1,u}.obj (fiber a b)).δ i (SSet.yonedaEquiv (liftInterval ell)) =
      pointOf (D := D (J := J) (X := X)) (liftOrdinalMap q) := by
  have he : SSet.yonedaEquiv (liftInterval ell) = ULift.up (SSet.yonedaEquiv ell) := rfl
  rw [he]
  change ULift.up ((fiber a b).δ i (SSet.yonedaEquiv ell)) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, h]
  rfl

/-- The lifted refinement interval supplies exactly the fourth triangle
with its literal strict endpoints in the common larger Hom universe. -/
theorem exists_liftedStrictMarkedTriangle {w a b : Index (ObjectClass.split J X)}
    (r : w ⟶ a) (g : a ⟶ b) (q : w ⟶ b)
    (ell : (Δ[1] : SSet.{u}) ⟶ fiber w b)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ ell = fiberPoint w b q)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ ell = fiberPoint w b (r ≫ g)) :
    ∃ t : (Δ[2] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj (D (J := J) (X := X)),
      stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge (liftOrdinalMap r)).edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge (liftOrdinalMap g)).edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge (liftOrdinalMap q)).edge ∧
      ∃ k : ((SSet.yonedaEquiv t).obj ⟨ULift.up 0⟩ ⟶[SSet.{u+1}]
        (SSet.yonedaEquiv t).obj ⟨ULift.up 2⟩) = SSet.uliftFunctor.{u+1,u}.obj (fiber w b),
        coherentNerveTrianglePath t ≫ eqToHom k = liftInterval ell := by
  apply exists_markedStrictTriangle_with_interval
  · exact liftInterval_face 1 ell q h₀
  · exact (liftInterval_face 0 ell (r ≫ g) h₁).trans (congrArg pointOf (liftOrdinalMap_comp r g))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
