module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRadialBridge
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierAugmentationPath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierTriangleTransport

/-! Apply the existing based transport laws to the exact pointed
homotopies carried by the original sphere probe. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem originalProbe_homotopyGroup {A B : SSet.{u}} [B.KanComplex] {f g : A ⟶ B}
    (H : SSet.Homotopy g f) (x : A _⦋0⦌) {y z : B _⦋0⦌}
    (hg : g.app (op ⦋0⦌) x = y) (hf : f.app (op ⦋0⦌) x = z)
    (e : Edge y z) (h : homMk ((SliceClassification.homEdge H x).ofEq hg hf) = homMk e)
    (n : ℕ) (c : SimplicialHomotopyGroup A (n + 1) x) :
    edgeGroupTransport n e (map g y hg c) = map f z hf c := by
  subst y z
  have he : (SliceClassification.homEdge H x).ofEq rfl rfl = SliceClassification.homEdge H x :=
    Edge.ext rfl
  rw [he] at h
  exact (edgeGroupTransport_of_homMk_eq h.symm n _).trans (edgeGroupTransport_homotopy H x n c)

theorem originalProbe_homotopyGroup_refinement {A B : SSet.{u}} [B.KanComplex] {f g : A ⟶ B}
    (H : SSet.Homotopy g f) (x : A _⦋0⦌) {y : B _⦋0⦌}
    (hg : g.app (op ⦋0⦌) x = y) (hf : f.app (op ⦋0⦌) x = y)
    (h : homMk ((SliceClassification.homEdge H x).ofEq hg hf) = 𝟙 _) (n : ℕ)
    (c : SimplicialHomotopyGroup A (n + 1) x) :
    map g y hg c = map f y hf c := by
  let t := edgeGroupTransport n (Edge.id y)
  have ht (d : SimplicialHomotopyGroup B (n + 1) y) : t d = d :=
    t.injective (edgeGroupTransport_comp (Edge.CompStruct.idComp (Edge.id y)) n d)
  have he := HomotopyCategory.homMk_id y
  exact (ht _).symm.trans (originalProbe_homotopyGroup H x hg hf _ (h.trans he.symm) n c)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
