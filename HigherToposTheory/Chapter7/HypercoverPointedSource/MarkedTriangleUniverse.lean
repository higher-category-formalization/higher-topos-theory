module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedTriangleInterval
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.IdempotentCoherence
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickeningUniverse

/-! The exact interval of a native triangle is the interval of the
same triangle after lifting the Hom universe. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories SimplicialThickening
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private theorem ulift_trianglePath :
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map trianglePath.{u} ≫
      (uliftOrdinalHomIso.{u, u + 1} 2 0 2).hom = trianglePath.{u + 1} := by
  apply SSet.yonedaEquiv.injective
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 3)) (ULift.up.{u + 1} (2 : Fin 3)))
  funext i
  apply SimplicialThickening.Path.ext
  change (((uliftOrdinalHomIso.{u, u + 1} 2 0 2).hom.app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv trianglePath.{u}))).obj i).I =
    ((SSet.yonedaEquiv trianglePath.{u + 1}).obj i).I
  rw [uliftOrdinalHomIso_hom_app_obj_I]
  change (fun x : ULift.{u} (Fin 3) => ULift.up.{u + 1} x.down) ''
    ((SSet.yonedaEquiv trianglePath.{u}).obj i).I =
      ((SSet.yonedaEquiv trianglePath.{u + 1}).obj i).I
  rw [trianglePath_set, trianglePath_set]
  fin_cases i <;> simp [Set.image_insert_eq, Set.image_singleton]

variable (B : Type (u + 1)) [Category.{u} B] [SimplicialCategory B]

private abbrev DU := simplicialEnrichmentULift.{u, u + 1} B
private abbrev nerveIso := simplicialNerveEnrichmentULiftIso.{u, u + 1} B
private abbrev liftedTriangle (T : (SimplicialNerve B) _⦋2⦌) :=
  (nerveIso B).inv.app (op ⦋2⦌) T

private theorem liftedTriangle_compare (T : (SimplicialNerve B) _⦋2⦌) :
    (uliftOrdinalEnrichedFunctor.{u, u + 1} 2).comp SSet.{u + 1} (liftedTriangle B T) =
      enrichedFunctorTransport U T := by
  have h := nerveSimplexEquiv_transport B (op ⦋2⦌) (liftedTriangle B T)
  have he : nerveSimplexEquiv B (op ⦋2⦌) (liftedTriangle B T) = T :=
    (nerveSimplexEquiv B (op ⦋2⦌)).apply_symm_apply T
  exact h.symm.trans (congrArg (enrichedFunctorTransport U) he)

private theorem liftedTriangle_obj (T : (SimplicialNerve B) _⦋2⦌) (i : Fin 3) :
    (liftedTriangle B T).obj (node.{u + 1} i) = T.obj (node.{u} i) :=
  congrArg (fun F => F.obj (node.{u} i)) (liftedTriangle_compare B T)

private theorem map_transport {A : Type*} [EnrichedCategory SSet.{u+1} A]
    {D : Type (u + 1)} [EnrichedCategory SSet.{u+1} D]
    {F G : EnrichedFunctor SSet.{u+1} A D} (h : F = G) (x y : A) :
    F.map x y ≫ eqToHom (congrArg₂ (fun a b : D => a ⟶[SSet.{u+1}] b)
      (congrArg (fun C => C.obj x) h) (congrArg (fun C => C.obj y) h)) = G.map x y := by
  subst G
  simp

/-- The actual coherent nerve universe comparison sends the entire
native triangle path to the lifted native path. -/
theorem liftedTriangle_path_eq (T : (SimplicialNerve B) _⦋2⦌) :
    coherentNerveTrianglePath (D := DU B) (SSet.yonedaEquiv.symm (liftedTriangle B T)) ≫
      eqToHom (congrArg₂ (fun x y : DU B => x ⟶[SSet.{u+1}] y)
        (liftedTriangle_obj B T 0) (liftedTriangle_obj B T 2)) =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map (nativeTriangleInterval T) := by
  let F := liftedTriangle B T
  let a := node.{u} (0 : Fin 3)
  let b := node.{u} (2 : Fin 3)
  let k := eqToHom (congrArg₂ (fun x y : DU B => x ⟶[SSet.{u+1}] y)
    (liftedTriangle_obj B T 0) (liftedTriangle_obj B T 2))
  have hm : ((uliftOrdinalHomIso.{u, u+1} 2 0 2).hom ≫
      F.map (node.{u+1} 0) (node 2)) ≫ k = U.map (T.map a b) :=
    map_transport (D := TransportEnrichment U.{u} B) (A := TransportEnrichment U.{u} (cosimplicialThickening.{u}.obj ⦋2⦌))
      (liftedTriangle_compare B T) a b
  let t := (SSet.yonedaEquiv.symm F : (Δ[2] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj (DU B))
  have hF : SSet.yonedaEquiv t = F := Equiv.apply_symm_apply SSet.yonedaEquiv F
  let k' := eqToHom (congrArg₂ (fun x y : DU B => x ⟶[SSet.{u+1}] y)
    (congrArg (fun G => G.obj (node.{u+1} (0 : Fin 3))) hF)
    (congrArg (fun G => G.obj (node.{u+1} (2 : Fin 3))) hF))
  have hm' : (SSet.yonedaEquiv t).map (node 0) (node 2) ≫ k' = F.map (node 0) (node 2) :=
    map_transport (D := TransportEnrichment U.{u} B) (A := cosimplicialThickening.{u+1}.obj ⦋2⦌) hF
      (node.{u+1} (0 : Fin 3)) (node 2)
  change (trianglePath.{u + 1} ≫ (SSet.yonedaEquiv t).map _ _) ≫ k' ≫ k =
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map (trianglePath.{u} ≫ T.map a b)
  rw [Category.assoc, ← Category.assoc ((SSet.yonedaEquiv t).map _ _), hm',
    ← ulift_trianglePath, U.map_comp]
  simpa only [Category.assoc] using
    congrArg (((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map trianglePath.{u}) ≫ ·) hm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
