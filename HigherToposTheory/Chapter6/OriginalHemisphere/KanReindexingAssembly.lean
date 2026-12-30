module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalReindexingContract
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeTarget
import all HigherToposTheory.Chapter6.SpacesDescent.StrictSlicePostcompose

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- For the iterated strict slice, evaluation at the target of the original
edge gives the original strict postcomposition nerve followed by the target
slice comparison. The point used in the iteration represents that edge. -/
theorem strictIteratedNerveComparison_target {D : Type u} [Category.{u} D]
    [SimplicialCategory D] {x y : D}
    (F : EnrichedOver.Fibers SSet.{u} x) (G : EnrichedOver.Fibers SSet.{u} y) (f : x ⟶ y)
    (e : (Δ[1] : SSet.{u}) ⟶ SimplicialNerve D)
    (hp : EnrichedOver.nervePoint y = edgeEndpointPoint e 1) :
    letI := F.enrichment
    letI := G.enrichment
    let b := G.nerveComparison ≫ eqToHom (congrArg leftJoinExtensions hp)
    let q := EnrichedOver.nervePoint (Over.mk f) ≫ b
    (overcategoryConeDiagram (edgeEndpointPoint e 1) (SSet.yonedaEquiv q) =
      (simplicialJoinStdIso 0 0).hom ≫ e) →
    ∃ k : SimplicialNerve (Over x) ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e =
        SimplicialNerve.map (strictPostcompose F G f) ≫ b ≫
          (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).inv := by
  let := F.enrichment
  let := G.enrichment
  let b := G.nerveComparison ≫ eqToHom (congrArg leftJoinExtensions hp)
  let q := EnrichedOver.nervePoint (Over.mk f) ≫ b
  let q₀ := EnrichedOver.nervePoint (Over.mk f) ≫ G.nerveComparison
  let d := strictIteratedNerveComparison F G f ≫
    leftJoinExtensionsPostcomp q₀ (eqToHom (congrArg leftJoinExtensions hp)) ≫
    eqToHom (congrArg leftJoinExtensions (Category.assoc _ _ _))
  dsimp only
  intro hq
  obtain ⟨k, hk⟩ := exists_overEdge_lift_of_iteratedSlice e q hq d
  refine ⟨k, hk.trans ?_⟩
  dsimp only [d, b, q, q₀]
  slice_lhs 3 4 => rw [leftJoinExtensions_transport_projection]
  slice_lhs 2 3 => rw [leftJoinExtensionsPostcomp_projection]
  slice_lhs 1 2 => rw [strictIteratedNerveComparison_projection]
  simp only [Category.assoc]

/-- The two original restrictions of a single coherent comparison imply
preservation of colimits by every reindexing of the supplied original edge. -/
theorem spaces_reindexing_preserves_of_overEdge {X Y : SSet.{u}} (f : X ⟶ Y) [hf : Fibration f]
    (e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
    (k : KanSliceBaseChange.nerve X ⟶ simplicialOvercategory e)
    (a : KanSliceBaseChange.nerve X ⟶ simplicialOvercategory (edgeEndpointPoint e 0))
    (b : KanSliceBaseChange.nerve Y ⟶ simplicialOvercategory (edgeEndpointPoint e 1))
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (hs : k ≫ overEdgeToSource e = a)
    (ht : k ≫ overEdgeToTarget e = KanSliceBaseChange.nervePostcompose f ≫ b)
    (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0))
    (hg : (slicePullbackCorrespondence e).IsAssociatedRight g)
    {K : SSet.{u+1}}
    {q : simplicialRightCone K ⟶ simplicialOvercategory (edgeEndpointPoint e 1)}
    (hq : IsColimitDiagram q) : IsColimitDiagram (q ≫ g) :=
  (OriginalReindexingContract.Comparison.mk X Y f hf a b ha hb
    (spaces_reindexing_mate_of_overEdge f e k a b ha hb hs ht g hg)).preserves hq

end
end HigherToposTheory
