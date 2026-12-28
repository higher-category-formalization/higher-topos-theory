module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegUpperPath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSphereTrackAction

/-! Evaluate the track of the actual pointed leg in the exact apex
Kan complex and identify its class with the canonical forward path. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories HigherToposTheory.CoherentBoundary
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

private theorem evaluation_moves_with_Hom {A D X Y : KanCat.{u}} (p : X.obj _⦋0⦌)
    (hA : A = X) (hB : D = Y) :
    eqToHom (congrArg₂ (fun M N : KanCat.{u} => M ⟶[SSet.{u}] N) hA hB) ≫ evalAtVertex p Y.obj =
      evalAtVertex (movePoint hA.symm p) D.obj ≫ moveValue hB := by
  subst X Y
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem originalTriangleTrack_eval {B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B) :
    originalNativeInterval T h₀ h₂ ≫ evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj =
      triangleInterval T ≫ evalAtVertex (movePoint h₀.symm PUnit.unit) _ ≫ moveValue h₂ := by
  let I := nativeTriangleInterval T
  let k := eqToHom (congrArg₂ (fun M N : KanCat.{u} => M ⟶[SSet.{u}] N) h₀ h₂)
  let E := evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj
  change (I ≫ k) ≫ E = I ≫ evalAtVertex (movePoint h₀.symm PUnit.unit) _ ≫ moveValue h₂
  have h := evaluation_moves_with_Hom (A := T.obj (node 0)) (D := T.obj (node 2))
    (X := onePointSpace.{u}) (Y := B) PUnit.unit h₀ h₂
  exact (Category.assoc I k E).trans (congrArg (I ≫ ·) h)

private theorem originalPointedEdgeInterval_congr {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (T : spaces.{u} _⦋2⦌) (hT : originalPointedEdgeKanTriangle e.edge = T)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B) :
    originalPointedEdgeInterval e = originalNativeInterval T h₀ h₂ := by
  subst T
  rfl

private theorem originalPointedLegTrack_of_tetrahedron {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (T : spaces.{u} _⦋3⦌) (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₃ : T.obj (node 3) = B)
    (hT : originalPointedEdgeKanTriangle e.edge = spaces.{u}.δ 1 T) :
    originalPointedEdgeInterval e ≫ evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj =
      squareSide 0 0 ≫ (apexSquare T ≫ evalAtVertex (movePoint h₀.symm PUnit.unit) _ ≫ moveValue h₃) := by
  let p := movePoint h₀.symm PUnit.unit
  let E := evalAtVertex p (T.obj (node 3)).obj
  let V := moveValue h₃
  let S := squareSide.{u} 0 0
  let Q := apexSquare T
  let U := spaces.{u}.δ (1 : Fin 4) T
  let i := triangleInterval U
  let e₀ := evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj
  have hq : originalPointedEdgeInterval e = originalNativeInterval U h₀ h₃ :=
    originalPointedEdgeInterval_congr e U hT h₀ h₃
  have he : originalNativeInterval U h₀ h₃ ≫ e₀ = i ≫ E ≫ V :=
    originalTriangleTrack_eval U h₀ h₃
  have hs : S ≫ Q = i := (apexSquare_side_direct T).2
  change originalPointedEdgeInterval e ≫ e₀ = S ≫ (Q ≫ E ≫ V)
  calc
    _ = originalNativeInterval U h₀ h₃ ≫ e₀ := congrArg (· ≫ e₀) hq
    _ = i ≫ E ≫ V := he
    _ = (S ≫ Q) ≫ E ≫ V := congrArg
      (fun q : (Δ[1] : SSet.{u}) ⟶ (T.obj (node 0) ⟶[SSet.{u}] T.obj (node 3)) => q ≫ E ≫ V) hs.symm
    _ = _ := Category.assoc S Q (E ≫ V)


variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a)

/-- The track in the actual pointed edge strictification evaluates
to the original forward refinement path class at the literal raw point. -/
theorem originalMarkedPointedLeg_track (hl : exactMarkedTriangleFamily K a v l)
    (hA : colimitConeApex (sourcePointedRightCone K a v l) =
      kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)))
    (hJ : (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) :
    ∃ t : Edge (sourceApexPoint K a v) (sourceApexPoint K j.obj.left (j.obj.hom.hom.left ≫ v)),
      originalPointedEdgeInterval (originalMarkedPointedLeg K a v l j hA hJ) ≫
        evalAtVertex (K := onePointSpace.{u+1}.obj) PUnit.unit (spaces.vertexEquiv (originalComparisonSource K)).obj =
        SSet.yonedaEquiv.symm t.edge ∧
      homMk t = homMk (originalSourceRefinementPath K j.obj.hom v) := by
  obtain ⟨t, ht, hc⟩ := originalMarkedLeg_upperPath K a v l j hl
  have h := originalPointedLegTrack_of_tetrahedron (originalMarkedPointedLeg K a v l j hA hJ) (legTet K a v l j)
    (legTet_source K a v l j hl) (legTet_target K a v l j) (originalMarkedPointedLeg_triangle K a v l j hA hJ)
  exact ⟨t, h.trans ht, hc⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
