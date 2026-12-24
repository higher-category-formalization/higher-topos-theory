module

import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LocalizedOuterCones

/-!
Import regression test: HTT Lemma 6.2.4.5 and Proposition 6.2.4.6 and the statements used in their
proofs are available from the narrow imports. The lemma is applied to a map which is surjective on
path components of all values, for every topology.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory HigherToposTheory.SiteSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.LocalEquivalences.isLocal_of_isLimitDiagram
  , ``HigherToposTheory.isColimitDiagram_of_isLocalizationMorphism_apexEdge
  , ``HigherToposTheory.SiteSheaves.admitsFiniteColimits_op_sheavesOnSite
  , ``HigherToposTheory.SiteSheaves.isLeftExact_sheavesOnSite_ι
  , ``HigherToposTheory.SiteSheaves.liftingSieve
  , ``HigherToposTheory.SiteSheaves.liftingSieve_homMk_iff
  , ``HigherToposTheory.SiteSheaves.IsLocallySurjective
  , ``HigherToposTheory.SiteSheaves.isLocallySurjective_iff_liftingSieve_mem
  , ``HigherToposTheory.SiteSheaves.isLocallySurjective_iff_forall_π₀
  , ``HigherToposTheory.SiteSheaves.IsLocallySurjective.of_forall_family
  , ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_of_forall_family
  , ``HigherToposTheory.presheaves.kanRestriction
  , ``HigherToposTheory.presheaves.spacesEdgeOfHom_kanRestriction
  , ``HigherToposTheory.presheaves.kanValueMap
  , ``HigherToposTheory.presheaves.spacesEdgeOfHom_kanValueMap
  , ``HigherToposTheory.presheaves.mapπ₀_kanRestriction_kanValueMap
  , ``HigherToposTheory.presheaves.yonedaPoint
  , ``HigherToposTheory.presheaves.yonedaClass
  , ``HigherToposTheory.presheaves.yonedaClassEquiv
  , ``HigherToposTheory.presheaves.yonedaClass_comp
  , ``HigherToposTheory.presheaves.yonedaClass_yonedaEdge_comp
  , ``HigherToposTheory.presheaves.exists_comp_eq_iff_yonedaClass_mem_range
  , ``HigherToposTheory.SiteSheaves.IsLocallySurjective.isLocalEquivalence_of_isMonomorphism
  , ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_of_isLocallySurjective
  , ``HigherToposTheory.InfinityMonoOver.isStableUnderSmallColimits_factors
  , ``HigherToposTheory.IsEffectiveEpimorphism.isIso_of_forall_factors
  , ``HigherToposTheory.SiteSheaves.isLocallySurjective_map_rightAdjoint
  , ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_map_rightAdjoint_factorization
  , ``HigherToposTheory.IsInfinityTopos.exists_rightAdjoint_factorization_isEffectiveEpimorphism
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌} (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F)
    (hp : ∀ c : C _⦋0⦌, Function.Surjective
      (mapπ₀ (presheaves.kanValueMap (p.map (sheavesOnSite J).ι) c).hom)) :
    IsEffectiveEpimorphism p :=
  isEffectiveEpimorphism_of_isLocallySurjective p <| isLocallySurjective_iff_forall_π₀.2 fun c s ↦
    ⟨⊤, by
      rw [OrderIso.map_top]
      exact J.top_mem' c, fun _ _ _ ↦ hp _ _⟩
