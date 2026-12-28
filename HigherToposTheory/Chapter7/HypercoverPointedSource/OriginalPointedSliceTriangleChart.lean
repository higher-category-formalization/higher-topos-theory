module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedOppositeClassifier
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedComparisonTriangle

/-! A triangle over the fixed terminal vertex identifies the exact
slice arrow under the Book and shared join classifiers. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private theorem originalSharedRightReadback {X : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ X)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p) :
    ((simplicialOvercategoryIsoShared p).hom.app (op ⦋1⦌) (SSet.yonedaEquiv f)).right =
      (simplicialOvercategoryHomEquiv p Δ[1] f).val := by
  let x := SSet.yonedaEquiv (f ≫ (simplicialOvercategoryIsoShared p).hom)
  let A := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
    (Δ[1] : SSet.{u}) (Under.mk p)
  let g := A.symm (f ≫ (simplicialOvercategoryIsoShared p).hom)
  have h := simplicialJoinUnderRight_homEquiv_app_right g (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  change ((A g).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).right =
    _ at h
  rw [Equiv.apply_symm_apply] at h
  change x.right = _ at h
  rw [Equiv.symm_apply_apply] at h
  have hi : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[1] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      𝟙 (LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
  have hp := (congrArg (fun t => t ≫ g.right) hi).trans (Category.id_comp _)
  have ha : x.right = (simplicialOvercategoryHomEquiv p Δ[1] f).val :=
    h.trans (hp.trans (simplicialOvercategoryIsoShared_homEquiv p f))
  exact (congrArg Under.Hom.right (SSet.yonedaEquiv_comp f (simplicialOvercategoryIsoShared p).hom).symm).trans ha

private abbrev nativePointVertex := simplicialNerveVertex
  (ForgetEnrichment.of SSet.{u+1} (kPoint.{u}))

private theorem nativePoint_const : nativePoint.{u} = SSet.const nativePointVertex.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [EnrichedOver.yonedaEquiv_nervePoint, SSet.yonedaEquiv_const]
  apply (simplicialNerveVertexEquiv (Ord KOp.{u})).injective
  exact (simplicialNerveVertexEquiv (Ord KOp.{u})).apply_symm_apply _ |>.symm

private abbrev toNativeShared :
    simplicialOvercategory (SSet.const nativePointVertex.{u} : (Δ[0] : SSet.{u+1}) ⟶ originalOppositeNerve.{u}) ⟶
      leftJoinExtensions nativePoint.{u} :=
  (simplicialOvercategoryIsoShared _).hom ≫ eqToHom (congrArg leftJoinExtensions nativePoint_const.symm)

/-- The full triangle readback of the exact pointed slice edge after
the comparison to the shared native join. -/
theorem originalNativeSliceTriangleChart {w j : Ord KOp.{u}}
    {g : w ⟶ j} {m : j ⟶ originalOppositeKanObj onePointSpace.{u}}
    {p : w ⟶ originalOppositeKanObj onePointSpace.{u}}
    (T : Edge.CompStruct (simplicialNerveEdge g) (simplicialNerveEdge m) (simplicialNerveEdge p)) :
    rightJoinEdgeIso.{u+1}.inv ≫
      (toNativeShared.{u}.app (op ⦋1⦌) (triangleEdgeInSlice T).edge).right =
      SSet.yonedaEquiv.symm T.simplex := by
  have h := originalSharedRightReadback (SSet.const nativePointVertex.{u}) (triangleSliceMap T)
  have hc :
      ((toNativeShared.{u}.app (op ⦋1⦌) (triangleEdgeInSlice T).edge)).right =
        ((simplicialOvercategoryIsoShared (SSet.const nativePointVertex.{u})).hom.app
          (op ⦋1⦌) (triangleEdgeInSlice T).edge).right := by
    have castRight {X : SSet.{u+1}} {p q : (Δ[0] : SSet.{u+1}) ⟶ X}
        (hp : p = q) (x : (leftJoinExtensions p) _⦋1⦌) :
        ((eqToHom (congrArg leftJoinExtensions hp)).app (op ⦋1⦌) x).right = x.right := by
      cases hp
      rfl
    exact castRight nativePoint_const.symm _
  rw [hc]
  change rightJoinEdgeIso.{u+1}.inv ≫ _ = _
  refine (congrArg (rightJoinEdgeIso.{u+1}.inv ≫ ·) h).trans ?_
  rw [triangleSliceMap, Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _

end
end HigherToposTheory.HoyoisEquivalenceRecognition
