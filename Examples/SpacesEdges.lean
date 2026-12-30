module

import HigherToposTheory.Chapter5.SpacesEdges
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier

/-!
# Examples for edges of spaces

Every edge of `spaces` between Kan complexes is `spacesEdge` of exactly one map
(`spacesEdge_bijective`). For maps from the point to the discrete space `{0, 1}` this says that
the edges of `spaces` from the point to `{0, 1}` are exactly the inclusions of the two points,
and that these two edges differ.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SpacesEdges

/-- A map from the point to a discrete space is the inclusion of its value at the vertex. -/
private theorem eq_discreteKanPoint {A : Type u}
    (g : onePointSpace.{u}.obj ⟶ (discreteKan A).obj) :
    g = discreteKanPoint (g.app (op ⦋0⦌) PUnit.unit) := by
  ext ⟨n⟩ x
  have h := ConcreteCategory.congr_hom
    (g.naturality (SimplexCategory.const ⦋0⦌ n 0).op) PUnit.unit
  exact h.symm

/-- The edges of `spaces` from the point to `{0, 1}` are the inclusions of the two points. -/
example (e : SSet.Edge (spaces.ofKan (KanCat.of onePointSpace.{u}.obj))
    (spaces.ofKan (KanCat.of (discreteKan (ULift.{u} Bool)).obj))) :
    ∃ b : ULift.{u} Bool, e = spacesEdge (discreteKanPoint b) := by
  obtain ⟨g, rfl⟩ := (spacesEdge_bijective _ _).2 e
  exact ⟨_, congrArg spacesEdge (eq_discreteKanPoint g)⟩

/-- The inclusions of `true` and of `false` are different edges of `spaces`. -/
example : spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool)) ≠
    spacesEdge (discreteKanPoint (⟨false⟩ : ULift.{u} Bool)) := by
  intro h
  have h' := ConcreteCategory.congr_hom
    (congr_app ((spacesEdge_bijective _ _).1 h) (op ⦋0⦌)) PUnit.unit
  simp [discreteKanPoint] at h'

end HigherToposTheory.Examples.SpacesEdges
