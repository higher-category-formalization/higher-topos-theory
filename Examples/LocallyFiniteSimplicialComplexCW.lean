module

import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import HigherToposTheory.Chapter7.LocallyFiniteSimplicialComplexCW

open CategoryTheory HigherToposTheory HigherToposTheory.LocallyFiniteSimplicialComplexes Topology
open scoped Simplicial

private def edge : SimplicialComplex Bool :=
  ⟨{s | s.Nonempty}, id, fun _ _ h ↦ h⟩

private theorem singleton_mem_edge (a : Bool) : {a} ∈ edge.simplices :=
  Finset.singleton_nonempty a

-- The CW structure applies to an edge with two distinct vertices and yields a
-- homotopy equivalence to the realization of its singular complex.
example :
    let X := TopCat.of (Realization edge)
    ∃ (e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj X| X)
      (v w : X), e.toFun = (sSetTopAdj.counit.app X).hom ∧ v ≠ w := by
  have hfinite : edge.IsFinite := Set.toFinite _
  let : CWComplex (Set.univ : Set (Realization edge)) := realizationCWComplex edge hfinite.isLocallyFinite
  obtain ⟨e, he⟩ := CWSpacesModelEquivalence.exists_singularCounitHomotopyEquiv_of_cwDomination
    (CWSpacesModelEquivalence.classicalCWComplex (Realization edge))
    (ContinuousMap.id _) (ContinuousMap.id _)
    (by simpa using ContinuousMap.Homotopic.refl (ContinuousMap.id (Realization edge)))
  let v := Realization.vertexPoint edge false (singleton_mem_edge false)
  let w := Realization.vertexPoint edge true (singleton_mem_edge true)
  refine ⟨e, v, w, he, fun h ↦ ?_⟩
  have h' := congrArg (fun x : Realization edge ↦ x.1 false) h
  change (Realization.vertexPoint edge false _).1 false =
    (Realization.vertexPoint edge true _).1 false at h'
  rw [Realization.vertexPoint_apply, Realization.vertexPoint_apply] at h'
  simp at h'
