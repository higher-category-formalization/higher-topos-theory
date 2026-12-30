module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import HigherToposTheory.Chapter3.MarkedStraighteningNotation
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors

/-!
HTT 6.3.5.13 (b″), p. 625. For the terminal shift comparison of Keima
Akasaka (Hub #4060, comment 8021263839), keep the given triangle when
passing to the universal Cartesian fibration.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl' tensorHomOf)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection
open SimplicialPresheaf.Correspondence (asSCat inclusion apex)
noncomputable section

section
variable {Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (p : Z ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)

private abbrev transposedEdge (e : Δ[1] ⟶ Z) :=
  straighteningJoinedEdge p φ e ≫ SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m)
      (straighteningEdgeLabel p φ e)

private def ReadsTransposedTriangle (t : Δ[2] ⟶ Z) : Prop :=
    ∃ a : coherentRealization.obj (Δ[3] : SSet.{v}) ⟶ asSCat F.presheaf,
      coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ φ ≫ inclusion F.presheaf ∧
      ∀ i : Fin 3,
        let e := stdSimplex.δ i ≫ t
        let b := coherentRealization.map
          (stdSimplex.map (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌))) ≫ a
        ∃ (hx : b.obj (coherentTriangleVertex 0) =
            (inclusion F.presheaf).obj (straighteningEdgeLabel p φ e))
          (hy : b.obj (coherentTriangleVertex 2) = apex F.presheaf),
          coherentTriangleHomEdge ≫ homMap b hx hy = transposedEdge p φ F m e

set_option backward.isDefEq.respectTransparency false in
private theorem transposedTriangle (t : Δ[2] ⟶ Z) :
    ReadsTransposedTriangle p φ F m t := by
  let g := coherentUnstraighteningHomEquiv p φ (inclusion F.presheaf) (apex F.presheaf) m
  refine ⟨straighteningJoinedSimplex p φ t ≫ g.val, ?_, ?_⟩
  · rw [← Category.assoc, straighteningJoinedSimplex_oldFace, Category.assoc,
      Category.assoc, g.property.1]
  intro i e b
  have hb : straighteningJoinedSimplex p φ e ≫ g.val = b := by
    unfold b
    rw [← Category.assoc, straighteningJoinedSimplex_restrict]
    rfl
  have hx := straighteningJoinedEdge_obj_source p φ e
  have hy := straighteningJoinedEdge_obj_target p φ e
  have hc := congrArg (fun k : B ⟶ asSCat F.presheaf ↦
    k.obj (straighteningEdgeLabel p φ e)) g.property.1
  have hs := (congrArg (fun k ↦ k.obj (coherentTriangleVertex 0)) hb.symm).trans
    ((congrArg g.val.obj hx).trans hc)
  have ht := (congrArg (fun k ↦ k.obj (coherentTriangleVertex 2)) hb.symm).trans
    ((congrArg g.val.obj hy).trans g.property.2)
  refine ⟨hs, ht, ?_⟩
  unfold transposedEdge
  rw [coherentStraighteningAdjunction_homEquiv_symm, coherentStraighteningHomEquiv_mk_component,
    straighteningJoinedEdge_eq, Category.assoc, homMap_comp hb hx hy hc g.property.2 hs ht]

end

private abbrev ambientLabel :=
  coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}

private theorem markedValueIso (x : ambientOppositeQuasicategories.{u})
    (d : Δ[1] ⟶ (ambientMarkedValue x).obj) (hd : d ∈ (ambientMarkedValue x).marked) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv d))) := by
  let C := (show SmallQuasicategory.{u}ᵒᵖ from x).unop
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.1
  let : K.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let p := stdSimplex.isTerminalObj₀.from K
  apply (isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀
    (Edge.mk' (SSet.yonedaEquiv d))).1
  change IsCartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv d))
  exact (congrArg (IsCartesianEdge p) (SSet.yonedaEquiv.symm_apply_apply d)).mpr hd

variable {Z S : SSet.{u + 1}} {q : Z ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem classifierTriangles (hclass : IsCartesianClassifiedBy q χ) :
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection),
      f ≫ pullback.snd _ χ = q ∧ SimplicialMap.IsCategoricalEquivalence f ∧
      m.left = f ≫ pullback.fst _ χ ∧
      (∀ t : Δ[2] ⟶ Z, ReadsTransposedTriangle (q ≫ χ) ambientLabel
        ambientMarkedEvaluation.diagram m t) ∧
      ∀ e : Δ[1] ⟶ Z, IsCartesianEdge q e →
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
          (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m e)))) := by
  obtain ⟨f, hf, hc, he⟩ := hclass.classifiesLargeCartesianFibration.2
  let m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection :=
    Over.homMk (f ≫ pullback.fst _ χ) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hf]
      rfl)
  refine ⟨f, m, hf, he, rfl, transposedTriangle _ _ _ m, ?_⟩
  intro e h
  have hcart := (isCartesianFibration_ambientUniversalProjection.isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.hom χ) (e ≫ f)).1 (hc e h)
  rw [Category.assoc] at hcart
  have hm := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    rlp_markedAnodyne_ambientMarkedUniversalProjection).2 (e ≫ m.left)
  refine markedValueIso (straighteningEdgeLabel (q ≫ χ) ambientLabel e)
    (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m e) ?_
  exact (transpose_joinedEdge_mem_iff ambientLabel
    (MarkedSSetOver.mk (MarkedSSet.flat.obj Z) (q ≫ χ)) ambientMarkedEvaluation m e).2
      (hm.2 hcart)

open MonoidalCategory PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

/-- Both halves of a lift of the terminal shift use the very same transpose,
including on the diagonal. Reversing its projection gives the square used
by the pushout comparison, with its original commutativity witness. -/
private theorem shiftTransposedTriangles
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} {p : E ⟶ Base}
    (hclass : IsCartesianClassifiedBy p (inverseImages X)) :
    let c := inverseImages X
    ∃ (f : E ⟶ pullback ambientUniversalProjection.hom c)
      (m : Over.mk (p ≫ c) ⟶ ambientUniversalProjection),
      f ≫ pullback.snd _ c = p ∧ SimplicialMap.IsCategoricalEquivalence f ∧
      m.left = f ≫ pullback.fst _ c ∧
      ∀ (e : Δ[1] ⟶ Base) (L : Δ[1] ⊗ Δ[1] ⟶ E), L ≫ p = square e →
        let R := ReadsTransposedTriangle (p ≫ c) ambientLabel ambientMarkedEvaluation.diagram m
        R (lowerTriangle ≫ L) ∧ R (upperTriangle ≫ L) ∧
        stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
          stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L ∧
        reverseShift (shiftOpSquare X e) ≫ LTop.ι =
          reverseShift (C := catInfinity.{u + 1})
            (L ≫ p ≫ c ≫ catInfinity.oppositeIso.inv) ∧
        ∀ d : Δ[1] ⟶ E, IsCartesianEdge p d →
          IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
            (transposedEdge (p ≫ c) ambientLabel ambientMarkedEvaluation.diagram m d)))) := by
  intro c
  obtain ⟨f, m, hf, he, hm, ht, hi⟩ := classifierTriangles hclass
  refine ⟨f, m, hf, he, hm, ?_⟩
  intro e L hL R
  refine ⟨ht _, ht _, ?_, ?_, hi⟩
  · rw [← Category.assoc, triangle_one, Category.assoc]
  · rw [← Category.assoc L, hL]
    exact shiftPushout_classifier X e

end
end HigherToposTheory.ShiftSection
