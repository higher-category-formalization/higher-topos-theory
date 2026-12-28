module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegTrack

/-! Read the action of the actual marked pointed leg through one
homotopy whose evaluated class is the prescribed original forward path. -/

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
set_option maxHeartbeats 170000

private theorem compare_evalHomotopy {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    {f f' g : A ⟶ B} (hf : f = f') (hg : g.hom.app (op ⦋0⦌) a = b)
    (H : SSet.Homotopy g.hom f.hom) (t : Edge b (f'.hom.app (op ⦋0⦌) a))
    (ht : SSet.yonedaEquiv.symm (SliceClassification.homEdge H a).edge = SSet.yonedaEquiv.symm t.edge) :
    ∃ H' : SSet.Homotopy g.hom f'.hom, (SliceClassification.homEdge H' a).ofEq hg rfl = t := by
  subst f'
  exact ⟨H, Edge.ext (SSet.yonedaEquiv.symm.injective ht)⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a)

/-- The representative of the actual pointed cone leg has the exact
original forward track class and computes its action on positive spheres. -/
theorem exists_originalMarkedPointedLegAction (hl : exactMarkedTriangleFamily K a v l)
    (hA : colimitConeApex (sourcePointedRightCone K a v l) =
      kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)))
    (hJ : (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) :
    let A := markedWithApex_value K a (.inl j)
    let B := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)
    let x := originalStrictMarkPoint K a v j
    let y := sourceApexPoint K a v
    let f := spacesHom (originalComponentLeg K j.obj.left)
    let e := originalMarkedPointedLeg K a v l j hA hJ
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom f.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg rfl) = homMk (originalSourceRefinementPath K j.obj.hom v) ∧
      ∀ (n : ℕ) (h : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
        originalPointedObject (Y := A) x),
        let : A.obj.KanComplex := A.property
        let : B.obj.KanComplex := B.property
        originalPointedSphereHomEquiv n y (h ≫ homMk e) =
          map g.hom y hg (originalPointedSphereHomEquiv n x h) := by
  intro A B x y f e
  obtain ⟨g, hg, H, hH, hmap⟩ := exists_originalPointedSphereTrackAction x y e
  obtain ⟨t, ht, hc⟩ := originalMarkedPointedLeg_track K a v l j hl hA hJ
  have hf : originalPointedEdgeKanMap e = f := originalMarkedPointedLeg_map K a v l j hA hJ
  obtain ⟨H', hH'⟩ := compare_evalHomotopy x y hf hg H t (hH.trans ht)
  exact ⟨g, hg, H', (congrArg homMk hH').trans hc, hmap⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
