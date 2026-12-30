module

import HigherToposTheory.Chapter7.ProperTopologicalMaps

open CategoryTheory SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.TopologicalProperMaps

namespace HigherToposTheory.Tests.ProperTopologicalMapsImports

#check @HigherToposTheory.ProperTopologicalMaps.isClosedEmbedding_prodMk_of_isProperMap
#check @HigherToposTheory.ProperTopologicalMaps.isClosedEmbedding_prodMk_of_isUniversallyClosed
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_closedSubtopos_ι
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedImmersion
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedEmbedding_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedEmbedding
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_snd_compactHausdorff_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_fst_compactHausdorff_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_snd_compactHausdorff
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_fst_compactHausdorff
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed_small
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap
#check @HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed

def exportedDeclarations : List Lean.Name :=
  [``HigherToposTheory.ProperTopologicalMaps.isClosedEmbedding_prodMk_of_isProperMap,
    ``HigherToposTheory.ProperTopologicalMaps.isClosedEmbedding_prodMk_of_isUniversallyClosed,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_closedSubtopos_ι,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedImmersion,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedEmbedding_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedEmbedding,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_snd_compactHausdorff_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_fst_compactHausdorff_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_snd_compactHausdorff,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_fst_compactHausdorff,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed_small,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap,
    ``HigherToposTheory.ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed]

universe u v

/-- Multi-step derivation 1 (universe `u`): given a completely regular space `X : Type u`, a
compact Hausdorff ambient space `K : Type u`, an embedding `q : X → K`, and a universally closed
continuous map `p : C(X, Y)`, chains `isClosedEmbedding_prodMk_of_isUniversallyClosed`,
`isProperGeometricMorphism_of_isClosedEmbedding`, `isProperGeometricMorphism_snd_compactHausdorff`,
and `isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed` to certify
topological closed-embedding of `(q, p)` together with geometric-morphism properness of all three
maps in the compactified graph factorization `Shv(X) ⟶ Shv(K × Y) ⟶ Shv(Y)`. -/
theorem graphFactorization_all_legs_proper_of_isUniversallyClosed
    {X K Y : Type u} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y]
    [CompactSpace K] [T2Space K]
    (hX : IsCompletelyRegular X)
    {q : X → K} (hq : Topology.IsEmbedding q)
    (p : C(X, Y)) (hp : IsUniversallyClosed (TopCat.ofHom p)) :
    ∃ i : C(X, K × Y),
      (∀ x, i x = (q x, p x)) ∧
      Topology.IsClosedEmbedding i ∧
      IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} i)) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(K × Y, Y)))) ∧
      IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have hiClosed : Topology.IsClosedEmbedding (fun x : X ↦ (q x, p x)) :=
    isClosedEmbedding_prodMk_of_isUniversallyClosed hq p hp
  let i : C(X, K × Y) := ⟨fun x ↦ (q x, p x), hiClosed.continuous⟩
  exact ⟨i, fun _ ↦ rfl, hiClosed,
    isProperGeometricMorphism_of_isClosedEmbedding hiClosed,
    isProperGeometricMorphism_snd_compactHausdorff K Y,
    isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed hX p hp⟩

/-- Multi-step derivation 2 (independent universe `v`): for `v`-small spaces `X, K, Y : Type (v + 1)`
with `[T35Space X]`, `[CompactSpace K]`, `[T2Space K]`, an embedding `q : X → K`, and a proper map
`p : C(X, Y)`, chains `isClosedEmbedding_prodMk_of_isProperMap`,
`isProperGeometricMorphism_of_isClosedEmbedding_small`,
`isProperGeometricMorphism_fst_compactHausdorff_small`, and
`isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small` across the swapped graph
factorization `X ↪ Y × K → Y` to certify properness of every sheaf direct-image leg. -/
theorem swappedGraphFactorization_all_legs_proper_small
    {X K Y : Type (v + 1)} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y]
    [Small.{v} X] [Small.{v} K] [Small.{v} Y]
    [T35Space X] [CompactSpace K] [T2Space K]
    {q : X → K} (hq : Topology.IsEmbedding q)
    {p : C(X, Y)} (hp : IsProperMap p) :
    ∃ j : C(X, Y × K),
      (∀ x, j x = (p x, q x)) ∧
      Topology.IsClosedEmbedding j ∧
      IsProperGeometricMorphism (sheafGeometricMorphism j) ∧
      IsProperGeometricMorphism (sheafGeometricMorphism (ContinuousMap.fst : C(Y × K, Y))) ∧
      IsProperGeometricMorphism (sheafGeometricMorphism p) := by
  have hiClosed : Topology.IsClosedEmbedding (fun x : X ↦ (q x, p x)) :=
    isClosedEmbedding_prodMk_of_isProperMap hq hp
  have hjClosed : Topology.IsClosedEmbedding (fun x : X ↦ (p x, q x)) :=
    (Homeomorph.prodComm K Y).isClosedEmbedding.comp hiClosed
  let j : C(X, Y × K) := ⟨fun x ↦ (p x, q x), hjClosed.continuous⟩
  exact ⟨j, fun _ ↦ rfl, hjClosed,
    isProperGeometricMorphism_of_isClosedEmbedding_small hjClosed,
    isProperGeometricMorphism_fst_compactHausdorff_small Y K,
    isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small hp⟩

end HigherToposTheory.Tests.ProperTopologicalMapsImports
