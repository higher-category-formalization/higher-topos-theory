module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierAugmentationPath

/-! Positive source groups along the actual marked refinement path. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex SimplicialHomotopyGroup ArrowHomotopyComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b)

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev F := (Functor.const Cᵒᵖ).obj K.obj
private abbrev rawStage (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) : SSet.{u + 1} :=
  L.obj (simplicialPresheafMappingSpace a.obj.left (F K))
private abbrev refineRaw := L.map
  (simplicialPresheafMappingPrecomp (F K) r.hom.left)

variable (x : (rawStage K b) _⦋0⦌)

private abbrev sourceVertex (x : (rawStage K b) _⦋0⦌) := (originalRawSourceLeg K b).app (op ⦋0⦌) x
private abbrev refinedVertex (x : (rawStage K b) _⦋0⦌) := (originalRawSourceLeg K a).app (op ⦋0⦌)
  ((refineRaw K r).app (op ⦋0⦌) x)

/-- Evaluate the original cone homotopy at the literal moving point. -/
def originalRawSourceRefinementEdge : Edge (sourceVertex K x) (refinedVertex K r x) :=
  SliceClassification.homEdge (originalRawSourceRefinementHomotopy K r) x

/-- The original refinement path transports the image of every based sphere
at the coarse stage to the image of its literal strict refinement. -/
theorem originalRawSourceRefinement_group (n : ℕ)
    (c : SimplicialHomotopyGroup (rawStage K b) (n + 1) x) :
    letI := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    edgeGroupTransport n (originalRawSourceRefinementEdge K r x)
        (map (originalRawSourceLeg K b) _ rfl c) =
      map (originalRawSourceLeg K a) _ rfl (map (refineRaw K r) _ rfl c) := by
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  let H := originalRawSourceRefinementHomotopy K r
  exact (edgeGroupTransport_homotopy H x n c).trans
    (map_comp (refineRaw K r) _ rfl (originalRawSourceLeg K a) _ rfl c)

/-- The based leg equation persists when the inverse marked path is followed
by the given apex path. It uses its specified composite class. -/
theorem originalRawSourceRefinement_group_at_apex
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (t : Edge (sourceVertex K x) z) (p : Edge (refinedVertex K r x) z)
    (hp : homMk (originalRawSourceRefinementEdge K r x) ≫ homMk p = homMk t)
    (n : ℕ) (c : SimplicialHomotopyGroup (rawStage K b) (n + 1) x) :
    letI := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    edgeGroupTransport n p
        (map (originalRawSourceLeg K a) _ rfl (map (refineRaw K r) _ rfl c)) =
      edgeGroupTransport n t (map (originalRawSourceLeg K b) _ rfl c) := by
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  rw [← originalRawSourceRefinement_group K r x n c]
  obtain ⟨T⟩ := compStruct_of_homMk_comp_eq hp
  exact edgeGroupTransport_comp T n _

end
end HigherToposTheory.HoyoisEquivalenceRecognition
