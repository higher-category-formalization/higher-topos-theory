module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.SliceProjectionAdjoint
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ToposFibrations

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.ReflectiveTopos

/-!
# The geometric morphism of a slice of an ∞-topos

Let `X` be an ∞-topos, let `y` be an object of `X`, and let `π_! : X_{/y} ⟶ X` be the projection.
Then `π_!` has a right adjoint `π^*`, which sends `x` to `x × y`. Since small colimits in `X` are
universal, `π^*` preserves small colimits, and by the adjoint functor theorem it has a right adjoint
`π_*`. As a right adjoint, `π^*` is left exact, so it is the inverse image of a geometric morphism
from `X_{/y}` to `X` (`IsInfinityTopos.exists_geometricMorphism_slice`).

Together with `isInfinityTopos_simplicialOvercategory`, this is
[HTT Proposition 6.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=634). The argument for
`π^*` is the one of the source.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_isInfinityColimit_of_admitsSmallColimits {C : SSet.{u + 1}}
    (hC : AdmitsSmallColimits.{u} C) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ C) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := hC d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **Small colimits in an ∞-topos are universal.** -/
theorem IsInfinityTopos.hasSmallUniversalColimits {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasSmallUniversalColimits.{u + 1, u} X := by
  have := hX.quasicategory_ambient
  obtain ⟨C, _, L, R, adj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u} :=
    uliftFunctorSelfIso.{u + 1} _
  have : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have he : SimplicialMap.IsCategoricalEquivalence e.inv := .of_isIso _
  have he' : SimplicialMap.IsCategoricalEquivalence e.hom := .of_isIso _
  have adj' := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id (f := e.inv) (g := e.hom)
      (e.inv_hom_id ▸ .refl _) (e.hom_inv_id ▸ .refl _)) adj
  refine adj'.hasUniversalColimits_smallShapes_of_leftExact
    ((SimplicialMap.postcomp_geometricEquivalence_iff R e.hom he').1.2 hR)
    ((isLeftExact_of_isCategoricalEquivalence he).comp hL)
    (exists_isInfinityColimit_of_admitsSmallColimits fun d ↦ ?_)
    (functorSpaces_hasSmallUniversalColimits _)
  exact exists_colimitDiagram_functorSpaces d

/-- A right adjoint between ∞-categories is left exact, if the source has finite limits. -/
theorem IsQuasicategoryLeftAdjoint.isLeftExact_right {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) (hD : AdmitsFiniteColimits D.op) : IsLeftExact g := by
  obtain ⟨M, -, -⟩ := id adj
  have : C.Quasicategory := M.sourceQuasicategory
  have : D.Quasicategory := M.targetQuasicategory
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hD g).2 fun _ _ q hq ↦
    adj.isLimitDiagram_comp q hq

/-- **HTT Proposition 6.3.5.1(2).** Let `X` be an ∞-topos and let `y` be an object of `X`. The
projection `π_! : X_{/y} ⟶ X` has a right adjoint `π^*`, which is left exact and preserves small
colimits, and `π^*` has a right adjoint. -/
theorem IsInfinityTopos.exists_rightAdjoints_slice {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (y : X _⦋0⦌) :
    ∃ (g : X ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (h : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ X),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) g ∧
      IsLeftExact g ∧ PreservesSmallColimits.{u} g ∧ IsQuasicategoryLeftAdjoint g h := by
  have := hX.quasicategory_ambient
  have hA := hX.connectivityAmbient
  obtain ⟨g, hg, hgc⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hA.isCartesianFibration hA.exists_isFinal y
  have hgs : PreservesSmallColimits.{u} g := fun {K} _ c hc ↦
    hgc (hX.hasSmallUniversalColimits K) c hc
  obtain ⟨h, hh⟩ := hX.exists_rightAdjoint (isInfinityTopos_simplicialOvercategory hX y) (@hgs)
  exact ⟨g, h, hg, hg.isLeftExact_right hX.admitsFiniteColimits_op, @hgs, hh⟩

/-- **HTT Proposition 6.3.5.1.** Let `X` be an ∞-topos and let `y` be an object of `X`. Then the
slice `X_{/y}` is an ∞-topos, and there is a geometric morphism from `X_{/y}` to `X` whose inverse
image is right adjoint to the projection. -/
theorem IsInfinityTopos.exists_geometricMorphism_slice {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (y : X _⦋0⦌) :
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) X,
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
          π.inverseImage ∧
      PreservesSmallColimits.{u} π.inverseImage := by
  obtain ⟨g, h, hg, hl, hc, hh⟩ := hX.exists_rightAdjoints_slice y
  exact ⟨⟨isInfinityTopos_simplicialOvercategory hX y, hX, h, g, hh, hl⟩, hg, hc⟩

end

end HigherToposTheory
