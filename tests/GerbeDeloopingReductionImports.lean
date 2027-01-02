module

import HigherToposTheory

/-! The modules for HTT Proposition 6.3.6.6 relative to the gerbe-delooping boundary are available
through the Book root. -/

open HigherToposTheory

-- Essential image closure and pointed delooping
example : List Lean.Name :=
  [``SimplicialMap.IsFullyFaithful.isCategoricalEquivalence_toEssentialImage,
    ``SimplicialMap.IsFullyFaithful.exists_lift_of_mem_essImage,
    ``AreHomotopic.iso_app_zero,
    ``IsColimitDiagram.iso_apex,
    ``IsLimitDiagram.iso_apex,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_isColimitDiagram,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_isLimitDiagram,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_isPullbackSquare,
    ``isTruncatedKanMap_const_of_isHomotopyTruncated_succ,
    ``isTruncatedMorphism_of_isFinal_of_isTruncatedObject_succ,
    ``IsCechNerveOf.isTruncatedObject_degree_one,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_isEffectiveEpimorphism,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_oneConnective,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_twoConnective,
    ``SimplicialMap.IsFullyFaithful.mem_essImage_of_gerbe_pullback]

-- Slice reduction and inductive assembly
example : List Lean.Name :=
  [``ConnectivityAmbient.overcategory,
    ``SimplicialMap.IsFullyFaithful.isFullyFaithful_pointSliceMap,
    ``IsLeftExact.isLeftExact_pointSliceMap,
    ``pointSliceMap_preserves_simplicialColimits,
    ``SimplicialMap.IsFullyFaithful.essSurj_truncated_pointSliceMap,
    ``SimplicialMap.IsFullyFaithful.essSurj_truncated_step,
    ``GeometricMorphism.essSurj_truncated_of_truncation_and_delooping]

-- Moore-Postnikov truncations of simplicial sets and of spaces
example : List Lean.Name :=
  [``moorePostnikovObj, ``moorePostnikovProj, ``moorePostnikovMap, ``moorePostnikovProdIso,
    ``moorePostnikovObj_kanComplex, ``moorePostnikovProj_fibration, ``moorePostnikovProj_epi,
    ``hasLiftingProperty_boundary_moorePostnikovProj, ``isHomotopyTruncated_moorePostnikovObj,
    ``moorePostnikovEnrichedFunctor, ``spacesTrunc, ``spacesTruncUnit,
    ``spacesTruncUnit_component_edge]

-- Bounded-dimension lifting
example : List Lean.Name :=
  [``hasLiftingProperty_of_mono_of_hasDimensionLE]

-- Direct bounded-dimensional lifting for the nonempty boundary of a 2-simplex.
open CategoryTheory Limits SSet in
open scoped Simplicial in
example {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : ∀ k : ℕ, k ≤ 1 → HasLiftingProperty (SSet.boundary.{0} k).ι p) :
    HasLiftingProperty (initial.to (∂Δ[2] : SSet.{0})) p :=
  hasLiftingProperty_of_mono_of_hasDimensionLE p 1 hp _

-- Eilenberg subcomplexes and boundary lifting in spaces
example : List Lean.Name :=
  [``hasLiftingProperty_boundary_of_isNConnective_spaces,
    ``hasLiftingProperty_of_mono_of_surjective_lt,
    ``trivialKanFibrations_moorePostnikovProj_of_isHomotopyTruncated,
    ``trivialKanFibrations_moorePostnikovMap,
    ``constSimplex, ``map_constSimplex, ``eilenbergSubcomplex, ``const_mem_eilenbergSubcomplex,
    ``subsingleton_eilenbergSubcomplex_obj, ``eilenbergBasepoint, ``kanComplex_eilenbergSubcomplex,
    ``hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι]

-- The gerbe-delooping boundary and the reduction relative to it
example : List Lean.Name :=
  [``HasGerbeDelooping,
    ``IsInfinityTopos.exists_truncation_edge_pred,
    ``GeometricMorphism.essSurj_truncated_of_hasGerbeDelooping]
