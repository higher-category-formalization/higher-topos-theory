module

import HigherToposTheory

open CategoryTheory EnrichedCategory SSet
open HigherToposTheory TopologicalCategory RealizedCoherentBoundary LastHornCubeExtension
open scoped Simplicial Topology unitInterval

namespace TopologicalNerveFilterednessTests

example : List Lean.Name :=
  [``LastHornPathCategory.exists_realized_extension,
    ``TopologicalCategory.IsFiltered.topologicalNerve,
    ``TopologicalCategory.isFiltered_iff_topologicalNerve]

-- A filtered nerve supplies a leg along which the two endpoint values of
-- the realized triangular boundary extend over the interval.
example {C : TopologicalCategory.{0, 0}} (h : HigherToposTheory.IsFiltered (topologicalNerve C))
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0}
      (topologicalCoherentRealization.obj (∂Δ[2] : SSet.{0})) C) :
    let x := F.obj (boundaryVertex 1 0)
    let y := F.obj (boundaryVertex 1 (Fin.last 2))
    ∃ (z : C) (p : homSpace y z) (f : C(I^(Fin 1), homSpace x z)),
      f.comp (ContinuousMap.subtypeVal _) =
        (postcomposeHomSpace x p).comp (coherentBoundaryEndpointMap 1 F) := by
  obtain ⟨z, p, G, hG⟩ :=
    (isFiltered_of_topologicalNerve h).exists_lastHornEndpointExtension 0 F
  exact ⟨z, p, (exists_realized_extension_iff _).mp ⟨G, hG⟩⟩

open LastHornPathCategory LastHornCoherentPathLifts

-- The actual endpoint hom of the three-dimensional last horn reaches
-- the midpoint of the added lower face.
example :
    ∃ (a b : coherentRealization.obj (Λ[3, Fin.last 3] : SSet.{0}))
      (ha : ((toPathModel 1).obj a).label = ⊥) (hb : ((toPathModel 1).obj b).label = ⊤)
      (t : |(a ⟶[SSet.{0}] b)|),
      (RealizedBooleanCube.boundaryCylinderWithLowerFaceHomeo 1
        (toTop.map (actualEndpointMap 1 a b ha hb) t)).val =
        Fin.snoc (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : I)) 0 := by
  obtain ⟨a, ha⟩ := toThickening_obj_surjective 1 ⟨⊥⟩
  obtain ⟨b, hb⟩ := toThickening_obj_surjective 1 ⟨⊤⟩
  have ha' := (toPathModel_obj_label 1 a).trans (congrArg SimplicialThickening.as ha)
  have hb' := (toPathModel_obj_label 1 b).trans (congrArg SimplicialThickening.as hb)
  let q : I^(Fin 1) := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  let e := RealizedBooleanCube.boundaryCylinderWithLowerFaceHomeo.{0} 1
  obtain ⟨t, ht⟩ :=
    actualEndpointMap_realized_surjective 1 a b ha' hb' (e.symm (lowerFace 1 q))
  refine ⟨a, b, ha', hb', t, ?_⟩
  rw [ht]
  change (e (e.symm (lowerFace 1 q))).val = _
  exact (congrArg Subtype.val (e.apply_symm_apply (lowerFace 1 q))).trans (lowerFace_val q)

end TopologicalNerveFilterednessTests
