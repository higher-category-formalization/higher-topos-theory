module

public import HigherToposTheory.Chapter6.AccessibleReflectivePreimages
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.ToposFilteredColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Functors to an ∞-topos which send given cones to limit cones

Let `X` be an ∞-topos, let `B` be a simplicial set and let `c j` be a small family of cones in `B`
on finite simplicial sets. We show that the functors `B ⟶ X` which send every `c j` to a limit cone
form an accessible subcategory of `Fun(B, X)` if `B` is small, and more generally of every
accessible ∞-category with an accessible functor to `Fun(B, X)`. For `B = K◁` and the identity cone,
with `K` finite, this is [HTT Example
5.4.7.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470) (April 9, 2017) for `X`.

The limit cones form a reflective subcategory of `Fun(K◁, X)` for every finite simplicial set `K`,
by the first part of HTT Lemma 5.5.4.19. It is closed under small filtered colimits, because these
are left exact in `X` (HTT Example 7.3.4.7). So the theorem on preimages of reflective
subcategories applies to the restrictions along the cones `c j`.

## Main results

* `IsInfinityTopos.functorSimplicialSet_of_small`: `Fun(K, X)` is an ∞-topos for every small
  simplicial set `K`.
* `IsInfinityTopos.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram`:
  the main result.
* `IsInfinityTopos.isIndAccessible_functorsSendingToLimitCones`: the case of `Fun(B, X)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Diagrams on an arbitrary small simplicial set in an ∞-topos form an ∞-topos. -/
theorem IsInfinityTopos.functorSimplicialSet_of_small {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    IsInfinityTopos.{u, u + 1} ((ihom K).obj X) := by
  have := hX.quasicategory_ambient
  let S : SSet.{u} := FunctorToTypes.shrink.{u} K
  let R : SSet.{u} := smallQuasicategoryReplacement S
  have : R.Quasicategory := inferInstance
  let f : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj R :=
    (IndAmbient.shrinkLiftIso.{u, u + 1} K).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (smallQuasicategoryReplacementUnit S)
  have hf : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences_uliftFunctor_map
      (innerAnodyneExtensions_smallQuasicategoryReplacementUnit S).categoricalEquivalence)
  have := functorSimplicialSet_quasicategory K X
  have hR := FilteredDiagonalBaseChange.isInfinityTopos_functorSimplicialSet_ulift hX R
  exact hR.of_categoricalEquivalences ((categoricalEquivalences_iff_pre f).1 hf X)

/-- Restriction of functors along a map commutes with all small colimits. -/
theorem preservesSmallColimits_pre {A B D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsSmallColimits.{u, v} D) (f : A ⟶ B) :
    PreservesSmallColimits.{u, v} ((pre f).app D) := by
  intro K _ c hc
  refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ (pre f).app D) fun s ↦
    hD (K := K) _).2 fun s ↦ ?_
  have h := (isColimitDiagram_functorSimplicialSet_iff c fun s ↦ hD (K := K) _).1 hc
    (f.app (op ⦋0⦌) s)
  have h' : (c ≫ (pre f).app D) ≫ (evalAtVertex s D : (ihom A).obj D ⟶ D) =
      c ≫ evalAtVertex (f.app (op ⦋0⦌) s) D := by
    rw [Category.assoc, evalAtVertex_pre]
  exact (congrArg IsColimitDiagram h').mpr h

private theorem exists_limitCone {C : SSet.{v}} (hC : AdmitsFiniteColimits C.op)
    {K : SSet.{v}} [K.Finite] (p : K ⟶ C) : ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

/-- **Functors which send given finite cones to limit cones.** Let `X` be an ∞-topos, let
`Φ : E ⟶ Fun(B, X)` be an accessible functor from an accessible ∞-category, and let `c j` be a small
family of cones in `B` on finite simplicial sets. The objects `x` of `E` such that `Φ x` sends every
`c j` to a limit cone form an accessible full subcategory, whose inclusion is an accessible
functor. Accessibility is that of HTT Definitions 5.4.2.1 and 5.4.2.5. -/
theorem IsInfinityTopos.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {E B : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsIndAccessible.{u} E) {Φ : E ⟶ (ihom B).obj X}
    (hΦ : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} Φ) {J : Type u}
    {K : J → SSet.{u + 1}} [∀ j, (K j).Finite] (c : ∀ j, simplicialLeftCone (K j) ⟶ B)
    {P : ObjectProperty E.HomotopyCategory}
    (hP : ∀ x : E _⦋0⦌, P (HomotopyCategory.mk x) ↔ ∀ j,
      IsLimitDiagram (c j ≫ (functionSpaceVertexEquiv B X).symm (Φ.app (op ⦋0⦌) x))) :
    IsIndAccessible.{u} (fullSubcategory E P : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory E P).ι := by
  have := hX.quasicategory_ambient
  have hXc : AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  have (j : J) : ((ihom (simplicialLeftCone (K j))).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have (j : J) : FunctorToTypes.Small.{u} (simplicialLeftCone (K j)) := by
    have h₀ (n) : Finite ((Δ[0] : SSet.{u + 1}).obj n) := inferInstance
    have h₁ (n) : Finite ((K j).obj n) := inferInstance
    exact smallJoin (fun n ↦ @Countable.toSmall _ (h₀ n).to_countable)
      fun n ↦ @Countable.toSmall _ (h₁ n).to_countable
  let Q (j : J) : ObjectProperty ((ihom (simplicialLeftCone (K j))).obj X).HomotopyCategory :=
    limitConeObjects (K j) X
  have hL (j : J) : ∃ L : (ihom (simplicialLeftCone (K j))).obj X ⟶
      (fullSubcategory _ (Q j) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory _ (Q j)).ι := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := exists_fixedShapeLimitCompletion (K := K j) (C := X)
      fun f ↦ exists_limitCone hX.admitsFiniteColimits_op f
    exact ⟨_, h⟩
  choose L adj using hL
  have (j : J) : (Q j).IsClosedUnderIsomorphisms := by
    obtain ⟨s, _, _, _, _, _, _, _, h, _⟩ := exists_fixedShapeLimitCompletion (K := K j) (C := X)
      fun f ↦ exists_limitCone hX.admitsFiniteColimits_op f
    change (limitConeObjects (K j) X).IsClosedUnderIsomorphisms
    rw [← h]
    infer_instance
  refine isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_reflective hE
    (fun j ↦ isIndAccessible_iff.2
      (hX.functorSimplicialSet_of_small (simplicialLeftCone (K j))).isPresentableQuasicategory.1)
    (Φ := fun j ↦ Φ ≫ (pre (c j)).app X) (Q := Q) (fun j ↦ ⟨hΦ.1, ?_⟩) adj
    (fun j ↦ ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun {I} _ hI q hq hb ↦ ?_⟩) fun x ↦ ?_
  · obtain ⟨κ, h⟩ := hΦ.2
    exact ⟨κ, ⟨h.domain, inferInstance, fun hK q hq ↦
      preservesSmallColimits_pre hXc (c j) (q ≫ Φ) (h.preserves_colimit hK q hq)⟩⟩
  · have hI' : IsFiltered I := by
      have h := (isKappaFiltered_lift_iff.{u + 1, u, u + 1} I Cardinal.aleph0).2 hI
      rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u, u + 1}] at h
      exact (isKappaFiltered_lift_iff.{u + 1, u + 1, u} I Cardinal.aleph0).1 h
    obtain ⟨M⟩ := hX.hasLeftExactFilteredColimits I hI'
    have hid (f : simplicialLeftCone (K j) ⟶ X) :
        IsLimitDiagram (𝟙 (simplicialLeftCone (K j)) ≫ f) ↔ IsLimitDiagram f :=
      iff_of_eq (congrArg IsLimitDiagram (Category.id_comp f))
    exact (hid _).1 (M.isLimitDiagram_comp_of_pointwise_colimitDiagram (𝟙 _) q
      (fun x ↦ (isColimitDiagram_functorSimplicialSet_iff q fun s ↦ hXc (K := I) _).1 hq _)
      fun i ↦ (hid _).2 (hb i))
  · refine (hP x).trans (forall_congr' fun j ↦ ?_)
    obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv B X).surjective (Φ.app (op ⦋0⦌) x)
    have h : (Φ ≫ (pre (c j)).app X).app (op ⦋0⦌) x = functionSpaceVertexEquiv _ X (c j ≫ f) := by
      rw [← functionSpaceVertexEquiv_pre, hf]
      rfl
    rw [h, ← hf, Equiv.symm_apply_apply]
    exact iff_of_eq (congrArg IsLimitDiagram ((functionSpaceVertexEquiv
      (simplicialLeftCone (K j)) X).symm_apply_apply (c j ≫ f)).symm)

/-- **Functors to an ∞-topos which send given finite cones to limit cones.** Let `X` be an ∞-topos,
let `B` be a small simplicial set, and let `c j` be a small family of cones in `B` on finite
simplicial sets. The functors `B ⟶ X` which send every `c j` to a limit cone form an accessible
full subcategory of `Fun(B, X)`, whose inclusion is an accessible functor. -/
theorem IsInfinityTopos.isIndAccessible_functorsSendingToLimitCones {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {B : SSet.{u + 1}} [FunctorToTypes.Small.{u} B]
    {J : Type u} {K : J → SSet.{u + 1}} [∀ j, (K j).Finite]
    (c : ∀ j, simplicialLeftCone (K j) ⟶ B) :
    let P : ObjectProperty ((ihom B).obj X).HomotopyCategory := fun f ↦ ∀ j, IsLimitDiagram
      (c j ≫ (functionSpaceVertexEquiv B X).symm (HomotopyCategory.objEquiv f))
    IsIndAccessible.{u} (fullSubcategory _ P : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory _ P).ι := by
  have := hX.quasicategory_ambient
  have : ((ihom B).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hB := (hX.functorSimplicialSet_of_small B).isPresentableQuasicategory
  have hB' := isIndAccessible_iff.2 hB.1
  refine hX.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram hB'
    (Φ := 𝟙 _) ⟨AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hB', _,
      AccessibleFunctorsDefinition.isSmallKappaContinuous_id
        ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ d ↦ hB.2 d⟩⟩ c fun _ ↦ Iff.rfl

end

end HigherToposTheory
