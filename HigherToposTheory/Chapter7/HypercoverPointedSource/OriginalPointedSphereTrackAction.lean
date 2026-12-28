module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSphereHomAction
import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedIntervalEvaluation

/-! The action of the actual pointed edge and the evaluated homotopy
of underlying maps use the same lift of the given pointing interval. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

/-- The group action of the exact pointed edge is the strictly based
endpoint of a homotopy evaluating to the original pointing track. -/
theorem exists_originalPointedSphereTrackAction {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) :
    let f := originalPointedEdgeKanMap e
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) (H : SSet.Homotopy g.hom f.hom),
      SSet.yonedaEquiv.symm (SliceClassification.homEdge H a).edge =
        originalPointedEdgeInterval e ≫ evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj ∧
      ∀ (n : ℕ) (h : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
        originalPointedObject (Y := A) a),
        let : A.obj.KanComplex := A.property
        let : B.obj.KanComplex := B.property
        originalPointedSphereHomEquiv n b (h ≫ homMk e) =
          map g.hom b hg (originalPointedSphereHomEquiv n a h) := by
  intro f
  obtain ⟨g, hg, r, h₁, h₀, hr, he⟩ := exists_originalPointedEdge_strictification e
  let H := diagramIntervalHomotopy (f := f.hom) (g := g.hom) r h₁ h₀
  refine ⟨g, hg, H, ?_, fun n c => originalPointedSphereHomAction a b e g hg he n c⟩
  change SSet.yonedaEquiv.symm (SliceClassification.homEdge (diagramIntervalHomotopy r h₁ h₀) a).edge = _
  rw [diagramIntervalHomotopy_eval, ← hr, Category.assoc, pointRestriction_eval]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
