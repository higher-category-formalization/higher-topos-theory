import HigherToposTheory

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

example : List Lean.Name :=
  [``cgUnitSphere,
   ``localizedSphereHomEquiv,
   ``localizedSphereHomEquiv_mk,
   ``localizedSphereHomEquiv_naturality,
   ``isFiltered_iff_isEnrichedFilteredFor,
   ``isFiltered_iff_of_isGeometricEquivalence,
   ``isFiltered_iff_of_areEquivalent,
   ``SatisfiesSphereTest,
   ``SatisfiesFiniteCWTest,
   ``SatisfiesNonemptyFiniteCWTest,
   ``sphereTest_iff_nonemptyFiniteCWTest,
   ``isFiltered_iff_finiteCWTest,
   ``IsFiltered.nullhomotopic_of_finiteCW]

section SymbolicUniverseSmoke

universe u v w

example (C : TopologicalCategory.{u, v}) :
    C.IsFiltered ↔
      IsEnrichedFilteredFor
        (fun n ↦ toGeometricHomotopyCategory.{u}.obj (cgUnitSphere.{u} n))
        isTerminalGeometricUnit (geometricHomotopyEnrichment C) :=
  isFiltered_iff_isEnrichedFilteredFor C

example {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (hF : IsGeometricEquivalence F) :
    C.IsFiltered ↔ D.IsFiltered :=
  isFiltered_iff_of_isGeometricEquivalence F hF

example (C : TopologicalCategory.{u, v}) :
    C.IsFiltered ↔
      (∀ (n : ℕ) (objects : Fin n → C), ∃ z : C, ∀ i, Nonempty (homSpace (objects i) z)) ∧
        C.SatisfiesFiniteCWTest.{u, v, w} :=
  isFiltered_iff_finiteCWTest.{u, v, w} C

example (C : TopologicalCategory.{u, v}) :
    C.SatisfiesSphereTest ↔ C.SatisfiesNonemptyFiniteCWTest.{u, v, w} :=
  sphereTest_iff_nonemptyFiniteCWTest.{u, v, w} C

end SymbolicUniverseSmoke
