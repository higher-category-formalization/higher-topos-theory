module

public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import all HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Kan tests for morphisms of pro-spaces

In the model of [HTT Definition 7.1.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732),
a natural transformation from `F` to `G` gives an edge from `G` to `F` in `Pro(𝒮)`.
Equivalences at all Kan complexes detect equivalence of this edge.
-/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

open SliceClassification (homEdge isIso_homMk_of_homEdge)

/-- A natural transformation that is invertible at each Kan test gives an equivalence
from `proVertex G hG` to `proVertex F hF`. -/
public theorem isIso_opProSpaceEdge_of_kanTests {F G : spaces.{u} ⟶ spaces.{u}}
    (hF : IsProSpace F) (hG : IsProSpace G) (T : SSet.Homotopy F G)
    (h : ∀ K : KanCat.{u}, IsIso (homMk (homEdge T (spaces.ofKan K)))) :
    IsIso (homMk (opEdge (proSpaceEdge hF hG ((functorSimplicialSetEdgeEquiv F G).symm T)))) := by
  have hT := isIso_homMk_of_homEdge T fun x ↦ by
    obtain ⟨K, rfl⟩ : ∃ K, spaces.ofKan K = x := spaces.vertexEquiv.symm.surjective x
    exact h K
  let e : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G) :=
    (functorSimplicialSetEdgeEquiv F G).symm T
  exact (proHomEquiv_homMk hF hG e) ▸ (isIso_proHomEquiv_iff hF hG (homMk e)).2 hT

end HigherToposTheory.ToposShape
