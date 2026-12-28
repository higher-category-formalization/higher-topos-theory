module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-! The long interval of the source cone calculation is the one used by
the Book's coherent prism squares. -/

open CategoryTheory EnrichedCategory Opposite SSet
open CategoryTheory.SimplicialThickening
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem nativeTrianglePath_coordinate :
    (ComposableArrows.mk₁ trianglePathInclusion.{u} :
      ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶[SSet.{u}] ⟨⟨2⟩⟩) _⦋1⦌) =
      SSet.yonedaEquiv trianglePath.{u} := by
  let P := SimplicialThickening.Path (ULift.up.{u} (0 : Fin 3)) (ULift.up 2)
  let a : ComposableArrows P 1 := ComposableArrows.mk₁ trianglePathInclusion
  let b : ComposableArrows P 1 := SSet.yonedaEquiv trianglePath.{u}
  change a = b
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _ : Type u))) _ _)
  apply SimplicialThickening.Path.ext
  have sets (f : ULift.{u} (Fin 2) → ULift.{u} (Fin 3)) :
      f '' {ULift.up 0, ULift.up 1} = {f (ULift.up 0), f (ULift.up 1)} := by
    rw [Set.image_insert_eq, Set.image_singleton]
  change _ = ((SSet.yonedaEquiv trianglePath.{u}).obj i).I
  rw [trianglePath_set]
  fin_cases i
  · change (SimplexCategory.δ (n := 1) 1).toOrderHom.uliftMap '' {ULift.up 0, ULift.up 1}
      = {ULift.up 0, ULift.up 2}
    exact sets _
  · change (SimplexCategory.δ (n := 1) 2).toOrderHom.uliftMap '' {ULift.up 0, ULift.up 1} ∪
      (SimplexCategory.δ (n := 1) 0).toOrderHom.uliftMap '' {ULift.up 0, ULift.up 1} =
        {ULift.up 0, ULift.up 1, ULift.up 2}
    rw [sets, sets]
    change ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 3))) ∪ {ULift.up 1, ULift.up 2} = _
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The relabeling of the ordinal Hom through the enrichment universe
compares the exact long intervals, including the specified inclusion. -/
private theorem uliftNativeTrianglePath_coordinate :
    (uliftOrdinalHomIso.{u, v} 2 0 2).hom.app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ trianglePathInclusion.{u})) =
      SSet.yonedaEquiv trianglePath.{max u v} := by
  rw [nativeTrianglePath_coordinate]
  let P := SimplicialThickening.Path (ULift.up.{max u v} (0 : Fin 3)) (ULift.up 2)
  let a : ComposableArrows P 1 :=
    (uliftOrdinalHomIso.{u, v} 2 0 2).hom.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv trianglePath.{u}))
  let b : ComposableArrows P 1 := SSet.yonedaEquiv trianglePath.{max u v}
  change a = b
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  apply SimplicialThickening.Path.ext
  dsimp only [a, b]
  rw [uliftOrdinalHomIso_hom_app_obj_I]
  change (fun x : ULift.{u} (Fin 3) => ULift.up.{max u v} x.down) ''
    ((SSet.yonedaEquiv trianglePath.{u}).obj i).I =
      ((SSet.yonedaEquiv trianglePath.{max u v}).obj i).I
  rw [trianglePath_set, trianglePath_set]
  fin_cases i <;> simp [Set.image_insert_eq, Set.image_singleton]

/-- The Book enrichment chart takes the original native long-Hom simplex
to the literal long-Hom simplex of the same triangle upstairs. -/
private theorem nativeTriangleEdge_lift (σ : spaces.{u} _⦋2⦌) :
    let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
    let t := SSet.yonedaEquiv.symm (E.inv.app (op ⦋2⦌) σ)
    HEq (ULift.up.{u + 1} (coherentTriangleEdge σ))
      (SSet.yonedaEquiv (coherentNerveTrianglePath t)) := by
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let O := uliftOrdinalEnrichedFunctor.{u, u + 1} 2
  let τ := E.inv.app (op ⦋2⦌) σ
  let t := SSet.yonedaEquiv.symm τ
  let i : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩
  let p := ULift.up.{u + 1} (ComposableArrows.mk₁ trianglePathInclusion.{u})
  have hτ : enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) σ = O.comp SSet.{u + 1} τ := by
    have h := nerveSimplexEquiv_transport KanCat.{u} (op ⦋2⦌) τ
    change enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u})
      (E.hom.app (op ⦋2⦌) (E.inv.app (op ⦋2⦌) σ)) = _ at h
    rw [Iso.inv_hom_id_app_apply] at h
    exact h
  let I := TransportEnrichment (SSet.uliftFunctor.{u + 1, u})
    (SimplicialThickening (ULift.{u} (Fin 3)))
  have hh {F G : EnrichedFunctor SSet.{u + 1} I D} (h : F = G) :
      HEq ((F.map i j).app (op ⦋1⦌) p) ((G.map i j).app (op ⦋1⦌) p) := by
    subst G
    rfl
  refine (hh hτ).trans ?_
  change HEq ((τ.map (O.obj i) (O.obj j)).app (op ⦋1⦌)
    ((uliftOrdinalHomIso.{u, u + 1} 2 0 2).hom.app (op ⦋1⦌) p)) _
  rw [show (uliftOrdinalHomIso.{u, u + 1} 2 0 2).hom.app (op ⦋1⦌) p =
    SSet.yonedaEquiv trianglePath.{u + 1} from uliftNativeTrianglePath_coordinate]
  unfold coherentNerveTrianglePath
  rw [SSet.yonedaEquiv_comp]
  change HEq ((τ.map (O.obj i) (O.obj j)).app (op ⦋1⦌) (SSet.yonedaEquiv trianglePath.{u + 1}))
    (((SSet.yonedaEquiv (SSet.yonedaEquiv.symm τ)).map (O.obj i) (O.obj j)).app
      (op ⦋1⦌) (SSet.yonedaEquiv trianglePath.{u + 1}))
  rw [Equiv.apply_symm_apply]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
