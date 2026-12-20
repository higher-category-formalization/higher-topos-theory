module

import HigherToposTheory.Chapter5.RealizedLastHornEndpoint
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoherentBoundary HigherToposTheory.LastHornPathCategory
open scoped Simplicial Topology unitInterval

namespace LastHornPathCategoryExamples

noncomputable section

private def edgeStart (upper : Bool) : Set (ULift.{0} (Fin 2)) :=
  if upper then {ULift.up 1} else ∅

private def squareEdge (upper : Bool) : (simplicialCube.{0} 2) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Set.subset_insert (ULift.up 0) (edgeStart upper)))

private def edgePaths (upper : Bool) : (ambientHom (⊥ : Vertex.{0} 1) ⊤) _⦋1⦌ :=
  (endpointCubeIso.{0} 2).inv.app (op ⦋1⦌) (squareEdge upper)

private theorem coordinate_iff (upper : Bool) (i t : Fin 2) :
    ULift.up i ∈ (squareEdge upper).obj t ↔
      ULift.up i.succ.castSucc ∈ ((edgePaths upper).obj t).I := by
  let e := endpointCubeIso.{0} 2
  have h : e.hom.app (op ⦋1⦌) (edgePaths upper) = squareEdge upper :=
    congrArg (fun f ↦ f.app (op ⦋1⦌) (squareEdge upper)) e.inv_hom_id
  rw [← h]
  exact endpointCubeIso_app_mem _ _ _

-- The two edges both vary the first free coordinate. Only the one
-- omitting the penultimate vertex belongs to the restricted hom.
example : edgePaths false ∈ (pathHom (⊥ : Vertex.{0} 1) ⊤).obj (op ⦋1⦌) ∧
    edgePaths true ∉ (pathHom (⊥ : Vertex.{0} 1) ⊤).obj (op ⦋1⦌) := by
  rw [mem_pathHom_extreme_iff, mem_pathHom_extreme_iff]
  constructor
  · right
    exact (coordinate_iff false 1 1).not.mp (by
      change ULift.up (1 : Fin 2) ∉ insert (ULift.up 0) (edgeStart false)
      simp [edgeStart])
  · rintro (⟨k, hlow, hupp, fixed⟩ | hn)
    · have hk : k = ULift.up (1 : Fin 4) := by
        apply ULift.ext
        apply Fin.ext
        change 0 < k.down.val at hlow
        change k.down.val < 2 at hupp
        change k.down.val = 1
        omega
      subst k
      rcases fixed with hn | hp
      · apply hn
        exact (coordinate_iff true 0 1).mp (by
          change ULift.up (0 : Fin 2) ∈ insert (ULift.up 0) (edgeStart true)
          simp)
      · have h := (coordinate_iff true 0 0).mpr hp
        change ULift.up (0 : Fin 2) ∈ edgeStart true at h
        simp [edgeStart] at h
    · exact hn ((coordinate_iff true 1 1).mp (by
        change ULift.up (1 : Fin 2) ∈ insert (ULift.up 0) (edgeStart true)
        simp [edgeStart]))

private abbrev first : PathModel.{0} 1 := ⟨⊥⟩
private abbrev middle : PathModel.{0} 1 := ⟨ULift.up 1⟩
private abbrev last : PathModel.{0} 1 := ⟨⊤⟩

-- The composite of the chosen legs uses the original union composition
-- in the ambient ordinal thickening.
example :
    eComp SSet.{0} first middle last ≫ (inclusion 1).map first last =
      ((inclusion 1).map first middle ⊗ₘ (inclusion 1).map middle last) ≫
        eComp SSet.{0} ((inclusion 1).obj first) ((inclusion 1).obj middle) ((inclusion 1).obj last) :=
  (inclusion 1).map_comp first middle last

-- A composite through vertex 2 of the three-dimensional horn reaches
-- the upper penultimate face above the earlier boundary.
example :
    ∃ z : |(first ⟶[SSet.{0}] (⟨penultimate 1⟩ : PathModel.{0} 1)) ⊗
        ((⟨penultimate 1⟩ : PathModel.{0} 1) ⟶[SSet.{0}] last)|,
      let q := RealizedBooleanCube.homeo 2
        (toTop.map (endpointComp 1 (penultimate 1) ≫ (endpointIso 1).hom ≫
          (RealizedBooleanCube.boundaryCylinderWithLowerFace 1).ι) z)
      q 1 = 1 ∧ (q 0 = 0 ∨ q 0 = 1) := by
  let p : PathModel.{0} 1 := ⟨penultimate 1⟩
  let s : (first ⟶[SSet.{0}] p) _⦋0⦌ := ⟨
    ComposableArrows.mk₀ (SimplicialThickening.Path.Icc bot_le),
    (mem_pathHom_penultimate_iff 1 _).mpr
      ⟨ULift.up 1, by decide, by decide, Or.inr (by
        simpa only [ComposableArrows.mk₀, Functor.const_obj_obj,
          SimplicialThickening.Path.Icc_I, Set.mem_Icc] using
          (show (⊥ : Vertex.{0} 1) ≤ ULift.up 1 ∧ ULift.up 1 ≤ penultimate.{0} 1 by decide))⟩⟩
  let t : (p ⟶[SSet.{0}] last) _⦋0⦌ := ⟨
    ComposableArrows.mk₀ (SimplicialThickening.Path.Icc le_top), by
      change _ ∈ (pathHom (penultimate.{0} 1) ⊤).obj _
      rw [pathHom_eq_top (fun h => (by decide : penultimate.{0} 1 ≠ ⊥) h.1)
        (fun h => (by decide : penultimate.{0} 1 ≠ ⊥) h.1)]
      trivial⟩
  let z := realizationPoint (X := (first ⟶[SSet.{0}] p) ⊗ (p ⟶[SSet.{0}] last))
    (s, t) (Convexity.StdSimplex.single 0)
  refine ⟨z, endpointComp_penultimate_upper 1 z, ?_⟩
  have hp₀ : (⊥ : Vertex.{0} 1) < penultimate 1 := by decide
  have hp₁ : penultimate.{0} 1 < ⊤ := by decide
  let w := toTop.map (endpointCompToCylinder 1 hp₀ hp₁) z
  obtain ⟨i, hi⟩ := (RealizedBooleanCube.boundaryCylinderHomeo 1 w).prop
  have he : i = 0 := Subsingleton.elim _ _
  subst i
  rw [RealizedBooleanCube.boundaryCylinderHomeo_apply] at hi
  change
    RealizedBooleanCube.homeo 2 (toTop.map (RealizedBooleanCube.boundaryCylinder 1).ι
      (toTop.map (endpointCompToCylinder 1 hp₀ hp₁) z)) 0 = 0 ∨
    RealizedBooleanCube.homeo 2 (toTop.map (RealizedBooleanCube.boundaryCylinder 1).ι
      (toTop.map (endpointCompToCylinder 1 hp₀ hp₁) z)) 0 = 1 at hi
  rw [← toTop.map_comp_apply,
    ← Subcomplex.homOfLE_ι (RealizedBooleanCube.boundaryCylinder_le_boundaryCylinderWithLowerFace 1),
    ← Category.assoc, endpointCompToCylinder_inclusion] at hi
  exact hi

end

end LastHornPathCategoryExamples
