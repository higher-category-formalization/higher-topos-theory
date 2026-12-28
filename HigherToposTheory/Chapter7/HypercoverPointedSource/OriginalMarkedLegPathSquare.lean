module
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegFaces
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceTetrahedronClasses
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTetrahedronEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictTetrahedronSide
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationTetrahedron

/-! In the tetrahedron of each exact pointed cone leg, the two strict
triangles become identities in the evaluated native path square. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open CoherentNerveBoundaryFillers
open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private theorem homMk_cancel_first_constant {X : SSet.{u}} {x y z : X _⦋0⦌}
    (f : Edge x y) (g : Edge y z) (h : Edge x z)
    (hf : f.edge = (Edge.id x).edge) (he : homMk f ≫ homMk g = homMk h) :
    ∃ hy : y = x, homMk (g.ofEq hy rfl) = homMk h := by
  have hy := f.tgt_eq.symm.trans (hf ▸ (Edge.id x).tgt_eq)
  refine ⟨hy, ?_⟩
  subst y
  have hId : f = Edge.id x := Edge.ext hf
  subst f
  have hg : g.ofEq rfl rfl = g := Edge.ext rfl
  rw [hg]
  simpa only [HomotopyCategory.homMk_id, Category.id_comp] using he

private abbrev pathEvaluation (t : (Δ[3] : SSet.{u+2}) ⟶ spaces.{u+1})
    (p : (coherentNerveTetrahedronVertex (nativeBoundary t) 0).obj _⦋0⦌) :
    endpointHom (nativeBoundary t) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj (coherentNerveTetrahedronVertex (nativeBoundary t) 3).obj :=
  (SSet.uliftFunctor.{u+2,u+1}).map (evalAtVertex p (coherentNerveTetrahedronVertex (nativeBoundary t) 3).obj)

private def NativePointedLegPathEquation (t : (Δ[3] : SSet.{u+2}) ⟶ spaces.{u+1})
    (p : (coherentNerveTetrahedronVertex (nativeBoundary t) 0).obj _⦋0⦌) : Prop :=
  let B := nativeBoundary t
  let M := endpointHom B
  let E := pathEvaluation t p
  let a := M.δ 1 (sideSimplex B 1 0)
  let b := M.δ 0 (sideSimplex B 1 0)
  let c := M.δ 1 (sideSimplex B 1 1)
  let e := M.δ 0 (sideSimplex B 1 1)
  let g : Edge b e := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
  let j : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
  ∃ hs : (E.app (op ⦋0⦌) b).down = (E.app (op ⦋0⦌) a).down,
    ∃ ht : (E.app (op ⦋0⦌) e).down = (E.app (op ⦋0⦌) c).down,
      homMk ((edgeULiftDown (g.map E)).ofEq hs ht) = homMk (edgeULiftDown (j.map E))

private theorem nativeBoundary_evaluate_pointedLeg
    (t : (Δ[3] : SSet.{u+2}) ⟶ spaces.{u+1})
    (c₂ c₃ : ComposableArrows KanCat.{u+1} 2)
    (h₂ : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 4) ≫ t) =
      (ordinaryToSimplicialNerve KanCat.{u+1}).app (op ⦋2⦌) c₂)
    (h₃ : SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ t) =
      (ordinaryToSimplicialNerve KanCat.{u+1}).app (op ⦋2⦌) c₃)
    (p : (coherentNerveTetrahedronVertex (nativeBoundary t) 0).obj _⦋0⦌) :
    NativePointedLegPathEquation t p := by
  let B := nativeBoundary t
  let E := pathEvaluation t p
  let M := endpointHom B
  let a := M.δ 1 (sideSimplex B 1 0)
  let b := M.δ 0 (sideSimplex B 1 0)
  let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
  have h := nativeBoundary_evaluate_strict_square t c₃ h₃ p
  dsimp only [NativeSourceTetrahedronPathEquation] at h
  obtain ⟨ht, hp⟩ := h
  have hf : f.edge = (Edge.id a).edge := by
    apply edge_simplex_of_const
    obtain ⟨c, hc⟩ := nativeTetrahedronSide_constant_of_strict t (2 : Fin 4) c₂ h₂
    change ∃ x, SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 0)) = SSet.const x
    exact ⟨c, (Equiv.symm_apply_apply _ _).trans hc⟩
  have hf' : (edgeULiftDown (f.map E)).edge = (Edge.id ((E.app (op ⦋0⦌) a).down)).edge :=
    (congrArg (fun x => (E.app (op ⦋1⦌) x).down) hf).trans
      (congrArg (fun x => x.down) (SSet.σ_naturality_apply E 0 a))
  obtain ⟨hs, he⟩ := homMk_cancel_first_constant _ _ _ hf' hp
  exact ⟨hs, ht, he⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)

/-- The upper pointed leg path equals the whiskered lower canonical
forward path, in the native evaluated path classes. -/
theorem originalMarkedLeg_pathSquare
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))
    (hl : exactMarkedTriangleFamily K a v l) (j : MarkedSource a)
    (p : (coherentNerveTetrahedronVertex (nativeBoundary (originalMarkedLegTetrahedron K a v l j)) 0).obj _⦋0⦌) :
    NativePointedLegPathEquation (originalMarkedLegTetrahedron K a v l j) p := by
  have ⟨h₂, h₃⟩ := originalMarkedLegTetrahedron_strict_faces K a v l hl j
  let c₂ := ComposableArrows.mk₂ (actualSourceStagePointMap K a v) (spacesHom (originalComponentLeg K a))
  let c₃ := ComposableArrows.mk₂ (actualSourceStagePointMap K a v) (spacesHom (sourceStageRefinement K j.obj.hom))
  refine nativeBoundary_evaluate_pointedLeg _ c₂ c₃ ?_ ?_ p
  · rw [h₂, Equiv.apply_symm_apply]
    rfl
  · rw [h₃, Equiv.apply_symm_apply]
    rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
