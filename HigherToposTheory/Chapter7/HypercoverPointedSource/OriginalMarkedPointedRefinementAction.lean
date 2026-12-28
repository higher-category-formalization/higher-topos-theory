module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedRefinementChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegAction

/-! Read the sphere action through a homotopy of the actual completed
precomposition, keeping the literal moving basepoint. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 175000

private theorem originalHomMk_id_of_same_loop {S : SSet.{u}}
    {y z : S _⦋0⦌} (e : Edge y y) (t : Edge z z) (h : e.edge = t.edge) (ht : homMk t = 𝟙 _) :
    homMk e = 𝟙 _ := by
  have h' : y = z := e.src_eq.symm.trans ((congrArg (S.δ 1) h).trans t.src_eq)
  subst z
  exact (congrArg homMk (Edge.ext h)).trans ht

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) {j k : MarkedSource a} (f : j ⟶ k)

private theorem originalMarkedRefinement_point :
    (spacesHom (sourceStageRefinement K f.hom.left)).hom.app (op ⦋0⦌) (originalStrictMarkPoint K a v k) =
      originalStrictMarkPoint K a v j := by
  refine (originalStageRefinement_point K f.hom.left (k.obj.hom.hom.left ≫ v)).trans ?_
  have h := congrArg (fun r : j.obj.left ⟶ a => r.hom.left) (Over.w f.hom)
  exact congrArg (originalComparisonStagePoint K j.obj.left)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) h))

/-- The strict marked refinement has a pointed representative whose
homotopy to the original completed precomposition has identity track. -/
theorem exists_originalMarkedPointedRefinementAction (hv : originalMarkedPointedVertexFamily K a v l)
    (hl : exactMarkedTriangleFamily K a v l) :
    let A := markedWithApex_value K a (.inl k)
    let B := markedWithApex_value K a (.inl j)
    let x := originalStrictMarkPoint K a v k
    let y := originalStrictMarkPoint K a v j
    let d := spacesHom (sourceStageRefinement K f.hom.left)
    let e := originalMarkedPointedRefinement K a v l f hv
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom d.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg (originalMarkedRefinement_point K a v f)) = 𝟙 _ ∧
      ∀ (n : ℕ) (h : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
        originalPointedObject (Y := A) x),
        let : A.obj.KanComplex := A.property
        let : B.obj.KanComplex := B.property
        originalPointedSphereHomEquiv n y (h ≫ homMk e) =
          map g.hom y hg (originalPointedSphereHomEquiv n x h) := by
  intro A B x y d e
  obtain ⟨g, hg, H, hH, hmap⟩ := exists_originalPointedSphereTrackAction x y e
  obtain ⟨z, t, ht, hc⟩ := originalMarkedPointedRefinement_track K a v l f hv hl
  have hf : originalPointedEdgeKanMap e = d := originalMarkedPointedRefinement_map K a v l f hv
  have hb := originalMarkedRefinement_point K a v f
  let hE := SSet.yonedaEquiv.symm.injective (hH.trans ht)
  have hy : z = y := t.src_eq.symm.trans
    ((congrArg (B.obj.δ 1) hE.symm).trans ((SliceClassification.homEdge H x).src_eq.trans hg))
  let t' : Edge y (d.hom.app (op ⦋0⦌) x) := t.ofEq hy (hy.trans hb.symm)
  obtain ⟨H', hH'⟩ := compare_evalHomotopy x y hf hg H t' (hH.trans ht)
  have hh : ((SliceClassification.homEdge H' x).ofEq hg hb).edge = t.edge := congrArg Edge.edge hH'
  exact ⟨g, hg, H', originalHomMk_id_of_same_loop _ t hh hc, hmap⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
