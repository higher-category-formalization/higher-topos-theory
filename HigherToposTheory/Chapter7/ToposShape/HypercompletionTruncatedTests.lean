module

public import HigherToposTheory.Chapter7.ToposShape.ShapeMorphism
public import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# The shape of the hypercompletion on truncated coefficients

[HTT Example 7.1.6.9(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733), the general
comparison. Let `X` be an ∞-topos, let `L` be a left adjoint of the inclusion `i` of the
hypercomplete objects and let `q` be a geometric morphism from `X` to `𝒮`. The geometric morphism
`hypercompletionMorphism hX hL` from the hypercompletion `X^∧` to `X` has inverse image `L` and
pushforward `i`. Its morphism of shapes `Sh(X^∧) ⟶ Sh(X)` is represented by the transformation
`q_* q^* ⟶ q_* i L q^*` obtained from a unit `η` of `L ⊣ i`.

HTT remarks that the completion of a shape with respect to the truncated spaces erases the
distinction between `X` and `X^∧`. We prove the comparison of truncated tests behind this remark.

* `isIso_unit_map_pushforward`: for every `n`-truncated space `K` the map
  `q_* q^* K ⟶ q_* i L q^* K`, that is `q_*` of the unit at `q^* K`, is an equivalence. The object
  `q^* K` is `n`-truncated (HTT Proposition 5.5.6.16), hence hypercomplete (HTT Lemma 6.5.2.9).
* `exists_restrict_shapeClass_eq_homMk`, `isIso_restrict_shapeClass`: let `j : J ⟶ 𝒮` be any
  simplicial map which sends the vertices of `J` to truncated spaces (the truncation level may
  depend on the vertex). The restriction of the transformation along `j` is an equivalence in
  `Fun(J, 𝒮)`, and its value at a vertex `t` is the unit map above for `K = j(t)`.
* `isIso_restrictProSpaceAlong_map_shapeMap`: the same statement for the morphism of shapes in
  `Pro(𝒮)`, mapped to `Fun(J, 𝒮)ᵒᵖ` by restriction along `j`.
* `isIso_restrict_truncatedObjects_shapeClass` and
  `isIso_restrict_finitelyTruncatedObjects_shapeClass`: the cases of the `n`-truncated spaces
  `τ≤n 𝒮` for a fixed `n : ℤ`, and of the spaces which are `n`-truncated for some `n`
  (`finitelyTruncatedObjects`). The corresponding statements in `Pro(𝒮)` are
  `isIso_restrictProSpaceAlong_truncatedObjects_map_shapeMap` and
  `isIso_restrictProSpaceAlong_finitelyTruncatedObjects_map_shapeMap`.

This follows the sketch on Hub #4084.

**Scope.** We do not claim that `X` and `X^∧` have equivalent shapes, which fails in general (HTT
Example 7.1.6.9 and Hub #3905). Nor do we model the pro-truncation of a pro-space as a pro-space:
the statements are about the restriction of the actual shape transformation to truncated tests.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u w

namespace HigherToposTheory.ToposShape

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- The geometric morphism from the hypercompletion of `X` to `X`, with pushforward the inclusion
and inverse image a given left adjoint `L` of the inclusion. -/
@[expose] def hypercompletionMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (hypercompletion X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) :
    GeometricMorphism.{u, u + 1} (hypercompletion X : SSet.{u + 1}) X where
  sourceTopos := hX.isInfinityTopos_hypercompletion
  targetTopos := hX
  pushforward := hypercompletionInclusion X
  inverseImage := L
  adjunction := hL
  leftExact := (hX.isAccessibleLeftExactLocalization_hypercompleteObjects hL).leftExact

/-- The pushforward of `hypercompletionMorphism hX hL` is the inclusion. -/
theorem hypercompletionMorphism_pushforward (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (hypercompletion X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) :
    (hypercompletionMorphism hX hL).pushforward = hypercompletionInclusion X := by
  rfl

/-- The inverse image of `hypercompletionMorphism hX hL` is `L`. -/
theorem hypercompletionMorphism_inverseImage (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (hypercompletion X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) :
    (hypercompletionMorphism hX hL).inverseImage = L := by
  rfl

variable (q : GeometricMorphism.{u, u + 1} X spaces.{u})
  {L : X ⟶ (hypercompletion X : SSet.{u + 1})}

/-- **The local comparison.** Let `η` be a unit of `L ⊣ i`. For every `n`-truncated space `K`, the
map `q_* q^* K ⟶ q_* i L q^* K` obtained by applying `q_*` to the unit at `q^* K` is an
equivalence. -/
theorem isIso_unit_map_pushforward (hX : IsInfinityTopos.{u, u + 1} X)
    (η : AdjunctionUnitTransformation L (hypercompletionInclusion X)) (hη : η.IsUnit)
    {n : ℤ} {K : spaces.{u} _⦋0⦌} (hK : IsTruncatedObject n K) :
    IsIso (homMk ((η.component (q.inverseImage.app (op ⦋0⦌) K)).map q.pushforward)) := by
  have : (hypercompletion X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let z := q.inverseImage.app (op ⦋0⦌) K
  have hz : IsTruncatedObject n z :=
    q.leftExact.isTruncatedObject_map
      (fun A _ d ↦ (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (IsInfinityTopos.admitsFiniteColimits_op q.targetTopos)) A d) n hK
  let y : (hypercompletion X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨z, hX.mem_hypercompletion_of_isTruncatedObject hz⟩
  have hi : IsIso (homMk (η.component z)) :=
    isIso_unit_at (isFullyFaithful_fullSubcategory_ι (hypercompleteObjects X)) η hη y
  rw [← mapHomotopyCategory_map_homMk]
  exact Functor.map_isIso _ _

/-- **The restricted comparison and its values.** Let `η` be a unit of `L ⊣ i` and let
`j : J ⟶ 𝒮` be a simplicial map. The restriction along `j` of the transformation
`q_* q^* ⟶ q_* i L q^*` underlying the morphism of shapes is the class of an edge `e` of
`Fun(J, 𝒮)`. The value of `e` at a vertex `t` of `J` is `q_*` of the unit at `q^* j(t)`. -/
theorem exists_restrict_shapeClass_eq_homMk (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X))
    (η : AdjunctionUnitTransformation L (hypercompletionInclusion X)) (hη : η.IsUnit)
    {J : SSet.{u + 1}} (j : J ⟶ spaces.{u}) :
    ∃ e, homMk e = (mapHomotopyCategory ((pre j).app spaces.{u})).map
        (shapeClass (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q)) ∧
      ∀ t : J _⦋0⦌, (e.map (evalAtVertex t spaces.{u})).edge =
        ((η.component (q.inverseImage.app (op ⦋0⦌) (j.app (op ⦋0⦌) t))).map
          q.pushforward).edge := by
  have : (hypercompletion X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨e, he, hv⟩ := exists_shapeClass_eq_homMk (hypercompletionMorphism hX hL) q η hη
  refine ⟨e.map ((pre j).app spaces.{u}), ?_, fun t ↦ ?_⟩
  · rw [← he]
    rfl
  · have h := ConcreteCategory.congr_hom
      (congr_app (pre_app_comp_evalAtVertex j t spaces.{u}) (op ⦋1⦌)) e.edge
    exact h.trans (hv (j.app (op ⦋0⦌) t))

/-- **HTT Example 7.1.6.9(3), truncated tests.** Let `j : J ⟶ 𝒮` be a simplicial map which sends
every vertex to a truncated space; the truncation level may depend on the vertex. Then the
restriction along `j` of the transformation `q_* q^* ⟶ q_* i L q^*` underlying the morphism of
shapes `Sh(X^∧) ⟶ Sh(X)` is an equivalence in `Fun(J, 𝒮)`. -/
theorem isIso_restrict_shapeClass (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X))
    {J : SSet.{u + 1}} (j : J ⟶ spaces.{u})
    (hj : ∀ t : J _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory ((pre j).app spaces.{u})).map
      (shapeClass (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) := by
  have : (hypercompletion X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  obtain ⟨e, he, hv⟩ := exists_restrict_shapeClass_eq_homMk q hX hL η hη j
  rw [← he]
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2 fun t ↦ ?_
  obtain ⟨n, hn⟩ := hj t
  exact isIso_homMk_of_edge_eq _ _ (hv t).symm (isIso_unit_map_pushforward q hX η hη hn)

/-- Restriction of pro-spaces along `j : J ⟶ 𝒮`: the opposite of the composite of the inclusion
`Pro(𝒮)ᵒᵖ ⟶ Fun(𝒮, 𝒮)` and of the restriction `Fun(𝒮, 𝒮) ⟶ Fun(J, 𝒮)`. -/
@[expose] def restrictProSpaceAlong {J : SSet.{u + 1}} (j : J ⟶ spaces.{u}) :
    proSpaces.{u} ⟶ ((ihom J).obj spaces.{u}).op :=
  SSet.opFunctor.map (proSpaceFunctors.{u}.ι ≫ (pre j).app spaces.{u})

private theorem isIso_homMk_opEdge {A : SSet.{u + 1}} [A.Quasicategory] {a b : A _⦋0⦌}
    (e : A.Edge a b) [IsIso (homMk e)] : IsIso (homMk (opEdge e)) := by
  rw [← opHomEquiv_homMk]
  refine ⟨⟨opHomEquiv b a (inv (homMk e)), ?_, ?_⟩⟩
  · rw [← opHomEquiv_comp, IsIso.inv_hom_id, opHomEquiv_id]
  · rw [← opHomEquiv_comp, IsIso.hom_inv_id, opHomEquiv_id]

/-- **HTT Example 7.1.6.9(3), truncated tests, in `Pro(𝒮)`.** Let `j : J ⟶ 𝒮` send every vertex
to a truncated space. The morphism of shapes `Sh(X^∧) ⟶ Sh(X)` becomes an equivalence after
restriction of pro-spaces along `j`. -/
theorem isIso_restrictProSpaceAlong_map_shapeMap (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X))
    {J : SSet.{u + 1}} (j : J ⟶ spaces.{u})
    (hj : ∀ t : J _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map
      (shapeMap (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) := by
  have : (hypercompletion X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom J).obj spaces.{u}).Quasicategory := quasicategory_ihom _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  obtain ⟨e, he, -⟩ := exists_shapeClass_eq_homMk (hypercompletionMorphism hX hL) q η hη
  have hc := isIso_restrict_shapeClass q hX hL j hj
  rw [← he] at hc
  have hc' : IsIso (homMk (e.map ((pre j).app spaces.{u}))) := hc
  rw [shapeMap_eq_proHomEquiv, ← he, proHomEquiv_homMk]
  change IsIso (homMk ((opEdge (proSpaceEdge _ _ e)).map (restrictProSpaceAlong j)))
  exact isIso_homMk_opEdge (e.map ((pre j).app spaces.{u}))

/-- The full subcategory of `C` on the objects which are `n`-truncated for some `n : ℤ`. -/
abbrev finitelyTruncatedObjects (C : SSet.{w}) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ ∃ n : ℤ, IsTruncatedObject n (HomotopyCategory.objEquiv x))

/-- **HTT Example 7.1.6.9(3) for `τ≤n 𝒮`.** For every `n : ℤ`, the transformation underlying the
morphism of shapes `Sh(X^∧) ⟶ Sh(X)` becomes an equivalence after restriction to the `n`-truncated
spaces. -/
theorem isIso_restrict_truncatedObjects_shapeClass (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) (n : ℤ) :
    IsIso ((mapHomotopyCategory ((pre (truncatedObjects n spaces.{u}).ι).app spaces.{u})).map
      (shapeClass (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) :=
  isIso_restrict_shapeClass q hX hL _ fun t ↦ ⟨n, (mem_fullSubcategory_obj_zero _ _).1 t.2⟩

/-- **HTT Example 7.1.6.9(3) for all truncated spaces.** The transformation underlying the morphism
of shapes `Sh(X^∧) ⟶ Sh(X)` becomes an equivalence after restriction to the spaces which are
`n`-truncated for some `n`. -/
theorem isIso_restrict_finitelyTruncatedObjects_shapeClass (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) :
    IsIso ((mapHomotopyCategory ((pre (finitelyTruncatedObjects spaces.{u}).ι).app spaces.{u})).map
      (shapeClass (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) :=
  isIso_restrict_shapeClass q hX hL _ fun t ↦ (mem_fullSubcategory_obj_zero _ _).1 t.2

/-- **HTT Example 7.1.6.9(3) for `τ≤n 𝒮`, in `Pro(𝒮)`.** -/
theorem isIso_restrictProSpaceAlong_truncatedObjects_map_shapeMap
    (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) (n : ℤ) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong (truncatedObjects n spaces.{u}).ι)).map
      (shapeMap (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) :=
  isIso_restrictProSpaceAlong_map_shapeMap q hX hL _ fun t ↦
    ⟨n, (mem_fullSubcategory_obj_zero _ _).1 t.2⟩

/-- **HTT Example 7.1.6.9(3) for all truncated spaces, in `Pro(𝒮)`.** -/
theorem isIso_restrictProSpaceAlong_finitelyTruncatedObjects_map_shapeMap
    (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)).map
      (shapeMap (hypercompletionMorphism hX hL) q ((hypercompletionMorphism hX hL).comp q))) :=
  isIso_restrictProSpaceAlong_map_shapeMap q hX hL _ fun t ↦
    (mem_fullSubcategory_obj_zero _ _).1 t.2

end

end HigherToposTheory.ToposShape
