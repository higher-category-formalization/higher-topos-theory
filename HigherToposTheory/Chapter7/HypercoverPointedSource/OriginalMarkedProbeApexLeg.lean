module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereSourceCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalProbeRadialGroup

/-! Transport the same marked probe leg to the prescribed actual apex
using the path of the original identity mark. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

private abbrev Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj

variable {z : (Y (J := J) (X := X) K) _⦋0⦌}

private theorem transportRadial_cast {D E : SSet.{u+1}} [E.KanComplex] (n : ℕ)
    (f : D ⟶ E) (x : D _⦋0⦌) {y z : E _⦋0⦌} (h : f.app (op ⦋0⦌) x = y)
    (p : Edge (f.app (op ⦋0⦌) x) z) (c : SimplicialHomotopyGroup D (n + 1) x) :
    edgeGroupTransport n (p.ofEq h rfl) (map f y h c) = edgeGroupTransport n p (map f _ rfl c) := by
  subst y
  rfl

theorem originalProbeComparison_leg_at_apex (paths : MarkedRawSourcePaths K v (z := z))
    (n : ℕ) (P : OriginalMarkedProbeComparison K v n)
    (t : Edge (originalProbeNativeAnchor K v) z)
    (ht : ∀ j : Marked (A := HypercoverIndex.ObjectClass.split J X) a,
      homMk (originalProbeForward K (mark j) v) ≫
        homMk ((paths.path j).ofEq (originalProbeRadial_point K ((mark j).hom.left ≫ v)).symm rfl) =
      homMk t)
    (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) (c : P.diagram.obj (op j))
    (d : SimplicialHomotopyGroup (OriginalProbeRaw K j.obj.left) (n + 1) (originalProbeRawPoint K (originalProbeMarkedMap K v j)))
    (hd : P.stage j c = originalProbeStageChartGroup K (originalProbeMarkedMap K v j) n d) :
    let : (Y (J := J) (X := X) K).KanComplex := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    edgeGroupTransport n t (P.apex (P.cone.ι.app (op j) c)) =
      edgeGroupTransport n (paths.path j) (map (originalRawSourceLeg K j.obj.left) _ rfl
        (uliftMap _ _ _ d)) := by
  let : (Y (J := J) (X := X) K).KanComplex := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  let w := originalProbeMarkedMap K v j
  let p := (paths.path j).ofEq (originalProbeRadial_point K (b := j.obj.left) w).symm rfl
  let g := (originalProbeRadial K j.obj.left).hom
  let E := originalProbeStageChartGroup K w n
  let e := originalProbeForward K (mark j) v
  let s := P.apex (P.cone.ι.app (op j) c)
  obtain ⟨T⟩ : Nonempty (Edge.CompStruct e p t) := compStruct_of_homMk_comp_eq (ht j)
  let pe := edgeGroupTransport n e
  let pp := edgeGroupTransport n p
  let pt := edgeGroupTransport n t
  let f := map (n := n + 1) (x := originalProbeStagePoint K w) g _ rfl
  let y := (originalProbeRadial K j.obj.left).hom.app (op ⦋0⦌) (originalProbeStagePoint K w)
  let δ := uliftMap (OriginalProbeRaw K j.obj.left) (n + 1) (originalProbeRawPoint K w) d
  let psi := map (originalRawSourceLeg K j.obj.left) y (originalProbeRadial_point K (b := j.obj.left) w).symm δ
  have h₁ : pp (pe s) = pt s := edgeGroupTransport_comp T n s
  have h₂ : pe s = f (P.stage j c) := originalProbeComparison_leg K v n P j c
  have h₃ : f (P.stage j c) = f (E d) := congrArg f hd
  have h₄ : f (E d) = psi := by
    dsimp only [f, E, psi, g, y, δ]
    exact originalProbeStageChartGroup_radial K (b := j.obj.left) w n d
  let r := originalRawSourceLeg K j.obj.left
  let u := ULift.up.{u+1} (originalProbeRawPoint K w)
  let hh := (originalProbeRadial_point K (b := j.obj.left) w).symm
  have h₅ : pp psi = edgeGroupTransport n (paths.path j) (map r (r.app (op ⦋0⦌) u) rfl δ) :=
    transportRadial_cast n r u hh (paths.path j) δ
  have h₂₃ : pe s = f (E d) := h₂.trans h₃
  have h₂₄ : pe s = psi := h₂₃.trans h₄
  have hp : pp (pe s) = pp psi := congrArg (fun x => pp x) h₂₄
  have h₆ : pt s = pp psi := h₁.symm.trans hp
  exact h₆.trans h₅

end
end HigherToposTheory.HoyoisEquivalenceRecognition
