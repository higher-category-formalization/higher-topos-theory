module

import HigherToposTheory

/-! The subobjects of coproducts of HTT Remark 6.2.3.9 and the coproducts of effective
epimorphisms of HTT Corollary 6.2.3.11 are available through the Book root. The maps `θ` unfold
for a caller with a plain import, so their components can be computed. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

variable {K C : SSet.{u}} [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))

example (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))) (k : K _⦋0⦌) :
    InfinitySubobject.pullbackLegs hp d S k = InfinitySubobject.pullback hp (joinConeLeg d k) S :=
  rfl

example {A : Type u} (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) (a : A) :
    InfinitySubobject.pullbackSummands hp d S a =
      InfinitySubobject.pullback hp
        (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a))) S :=
  rfl

example : List Lean.Name :=
  [``exists_isCartesianTransformation_of_isMonomorphism, ``InfinitySubobject.pullbackLegs,
    ``InfinitySubobject.pullbackLegs_apply, ``InfinitySubobject.pullbackLegs_le_pullbackLegs_iff,
    ``InfinitySubobject.pullbackLegsEmbedding, ``InfinitySubobject.pullbackLegsEmbedding_apply,
    ``InfinitySubobject.injective_pullbackLegs,
    ``isEffectiveEpimorphism_of_forall_comp_joinConeLeg_factors,
    ``isEffectiveEpimorphism_apex_of_isColimitDiagram,
    ``InfinitySubobject.pullbackSummands, ``InfinitySubobject.pullbackSummands_apply,
    ``InfinitySubobject.pullbackSummands_le_pullbackSummands_iff,
    ``InfinitySubobject.pullbackSummandsEmbedding,
    ``InfinitySubobject.pullbackSummandsEmbedding_apply,
    ``InfinitySubobject.injective_pullbackSummands, ``isEffectiveEpimorphism_of_isCoproductDiagram,
    ``isEffectiveEpimorphism_apex_of_isCoproductDiagram,
    ``IsCoproductDiagram.exists_edge_comp_joinConeLeg, ``exists_isCoproductDiagram,
    ``exists_coproductMap_isEffectiveEpimorphism,
    ``yonedaEquiv_symm_joinConeLeg_discreteNerveVertex_edge,
    ``InfinitySubobject.surjective_pullbackSummands,
    ``InfinitySubobject.bijective_pullbackSummands,
    ``InfinitySubobject.pullbackSummandsOrderIso,
    ``InfinitySubobject.pullbackSummandsOrderIso_apply]
