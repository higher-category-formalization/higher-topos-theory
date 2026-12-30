module

public import HigherToposTheory.Chapter1.StrictCompositeObstruction
public import LeanFormalizations.Quasicategories.RightMappingSpaces

/-! # Strict composition in the companion right mapping spaces

HTT Remark 1.2.2.4, the absence of a natural strict composition, not the
comparison in the homotopy category. The action below is induced by a
simplicial map of the ambient simplicial set, not defined by transporting
an arbitrary permutation across a set equivalence.
-/

@[expose] public section
open CategoryTheory Opposite Simplicial MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.StrictCompositeObstruction

open LeanFormalizations.Quasicategories

theorem vertexEquiv_map {X Y : SSet} (f : X ⟶ Y) (x y : X _⦋0⦌)
    (v : (rightMappingSpace x y) _⦋0⦌) :
    rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMap f x y).app _ v) =
      (rightMappingSpaceVertexEquiv x y v).map f := by
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_epi (simplicialJoinStdIso 0 0).hom).mp
  rw [← rightMappingSpaceHomEquiv_vertex_val, ← SSet.yonedaEquiv_symm_comp,
    rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_vertex_val, Category.assoc,
    SSet.Edge.map_edge, SSet.yonedaEquiv_symm_comp]

noncomputable def transportR {X : SSet} {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b') :
    rightMappingSpace a b ⟶ rightMappingSpace a' b' := by
  subst a' b'
  exact 𝟙 _

theorem vertexEquiv_transport {X : SSet} {a b a' b' : X _⦋0⦌}
    (ha : a = a') (hb : b = b') (v : (rightMappingSpace a b) _⦋0⦌) :
    rightMappingSpaceVertexEquiv _ _ ((transportR ha hb).app _ v) =
      (rightMappingSpaceVertexEquiv a b v).ofEq ha hb := by
  subst a' b'
  rfl

noncomputable def actR (i j : Fin 3) :
    rightMappingSpace (point i) (point j) ⟶ rightMappingSpace (point i) (point j) :=
  rightMappingSpaceMap flip _ _ ≫ transportR (flip_point i) (flip_point j)

theorem vertexEquiv_actR (i j : Fin 3) (v : (rightMappingSpace (point i) (point j)) _⦋0⦌) :
    rightMappingSpaceVertexEquiv _ _ ((actR i j).app _ v) =
      onEdge (rightMappingSpaceVertexEquiv _ _ v) := by
  change rightMappingSpaceVertexEquiv _ _ ((transportR (flip_point i) (flip_point j)).app _
    ((rightMappingSpaceMap flip _ _).app _ v)) = _
  rw [vertexEquiv_transport, vertexEquiv_map]
  rfl

/-- Already the equivariance square for this single simplicial automorphism
rules out a strictly natural composition map on the actual right mapping spaces. -/
theorem no_right_mapping_space_map
    (c : rightMappingSpace (point 0) (point 1) ⊗ rightMappingSpace (point 1) (point 2) ⟶
      rightMappingSpace (point 0) (point 2)) :
    ¬ c ≫ actR 0 2 = (actR 0 1 ⊗ₘ actR 1 2) ≫ c := by
  intro H
  let e (i j : Fin 3) := rightMappingSpaceVertexEquiv (point i) (point j)
  let operation (f : SSet.Edge (point 0) (point 1)) (g : SSet.Edge (point 1) (point 2)) :=
    e 0 2 (c.app _ ((e 0 1).symm f, (e 1 2).symm g))
  apply no_equivariant_composition operation
  intro f g
  have h := congrArg (fun q => e 0 2 (q.app (op ⦋0⦌) ((e 0 1).symm f, (e 1 2).symm g))) H
  change e 0 2 ((actR 0 2).app _ (c.app _ _)) =
    e 0 2 (c.app _ ((actR 0 1).app _ ((e 0 1).symm f),
      (actR 1 2).app _ ((e 1 2).symm g))) at h
  have he' (i j : Fin 3) (a : SSet.Edge (point i) (point j)) :
      (actR i j).app _ ((e i j).symm a) = (e i j).symm (onEdge a) := by
    apply (e i j).injective
    simpa [e] using vertexEquiv_actR i j ((e i j).symm a)
  change onEdge (e 0 2 (c.app _ _)) = e 0 2 (c.app _ _)
  rw [← vertexEquiv_actR]
  simpa only [he'] using h

end HigherToposTheory.StrictCompositeObstruction
