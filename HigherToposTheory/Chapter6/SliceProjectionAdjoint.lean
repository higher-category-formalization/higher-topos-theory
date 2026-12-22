module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.UniversalColimits

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder

/-!
# The right adjoint of the projection of a slice

Let `C` be an ∞-category with pullbacks and a final object, and let `y` be an object of `C`. The
projection `C_{/y} ⟶ C` has a right adjoint, which sends `x` to the product `x × y` with its
projection to `y`. We obtain it from the pullback functor along an edge `e : y ⟶ z` whose target is
final: the slice `C_{/z}` is equivalent to `C`, and composition with `e` is left adjoint to the
pullback along `e`. In particular, the right adjoint preserves all colimits of a given shape if such
colimits are universal in `C`.

This is the part of
[HTT Proposition 6.3.5.1(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=634) which holds in
general.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_rightAdjoint_of_edge {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (e : (Δ[1] : SSet.{u}) ⟶ C)
    (he : IsFinal C (edgeVertex e 1)) :
    ∃ G : C ⟶ simplicialOvercategory (edgeEndpointPoint e 0),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (edgeEndpointPoint e 0)) G ∧
        ∀ {K : SSet.{u}}, HasUniversalColimitsOfShape K C →
          ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ G) := by
  let M := slicePullbackCorrespondence e
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hC
  have hc : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_arrowEndpoint_one C)
  let a := overEdgeToSource e
  let f := overEdgeToTarget e
  let p₀ := simplicialOvercategoryProjection (edgeEndpointPoint e 0)
  let p₁ := simplicialOvercategoryProjection (edgeEndpointPoint e 1)
  have hap : a ≫ p₀ = f ≫ p₁ :=
    (simplicialOvercategoryRestrict_projection _ _).trans
      (simplicialOvercategoryRestrict_projection _ _).symm
  have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource e
  have hb : categoricalEquivalences (𝟙 (simplicialOvercategory (edgeEndpointPoint e 1))) :=
    categoricalEquivalences.id_mem _
  have := quasicategory_simplicialOvercategory e
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint e 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint e 1)
  let N := M.rechart a (𝟙 _) ha hb
  have hf : N.IsAssociatedLeft f :=
    isAssociatedLeft_rechart_of_overEdge e (𝟙 _) a (𝟙 _) ha hb f (Category.id_comp _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hN : IsCartesianFibration N.projection := hp
  have : InnerFibration N.projection := hN.innerFibration
  obtain ⟨r, hr⟩ := N.exists_isAssociatedRight hN
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hC e
  have hfr : IsQuasicategoryLeftAdjoint f r :=
    ⟨{ toIntervalCorrespondence := N
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hN
       cocartesian := hc }, hf, hr⟩
  have hrg : AreHomotopic (r ≫ a) g := by
    have h := M.areHomotopic_rechart_right hp ha hb hg hr
    rwa [Category.id_comp] at h
  have hp₁ : categoricalEquivalences p₁ := categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 he)
  obtain ⟨s₁, h₁, h₁'⟩ := exists_homotopyInverse hp₁
  obtain ⟨s, h, h'⟩ := exists_homotopyInverse ha
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨a,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h',
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h⟩
  have hs₁ : categoricalEquivalences s₁ := (categoricalEquivalences_iff_exists_inverse s₁).2 ⟨p₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁',
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hfr
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₁')
  refine ⟨s₁ ≫ r ≫ a, adj.of_categoricalEquivalences hs (categoricalEquivalences.id_mem _) ?_ ?_,
    fun {K} hK c hc ↦ ?_⟩
  · rw [← hap, ← Category.assoc]
    exact (h'.comp_right p₀).symm
  · have h₂ := h.comp_left (s₁ ≫ r)
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h₂
  · have h₂ := (hasUniversalColimitsOfShape_iff_slicePullback.1 hK).2 e g hg (c ≫ s₁)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences hs₁ c).2 hc)
    refine (isColimitDiagram_iff_of_areHomotopic ((hrg.comp_left s₁).comp_left c)).2 ?_
    exact (congrArg IsColimitDiagram (Category.assoc c s₁ g)).mp h₂

/-- **The right adjoint of the projection of a slice.** Let `C` be an ∞-category with pullbacks and
a final object, and let `y` be an object of `C`. The projection `C_{/y} ⟶ C` has a right adjoint
`G`. If colimits of shape `K` are universal in `C`, then `G` preserves them. -/
theorem exists_rightAdjoint_simplicialOvercategoryProjection {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (hz : ∃ z, IsFinal C z) (y : C _⦋0⦌) :
    ∃ G : C ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) G ∧
        ∀ {K : SSet.{u}}, HasUniversalColimitsOfShape K C →
          ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ G) := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨e, he₀, he₁⟩ := hz.exists_hom y
  have h₀ : edgeVertex (SSet.yonedaEquiv.symm e) 0 = y := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, he₀]
  have h₁ : edgeVertex (SSet.yonedaEquiv.symm e) 1 = z := by
    rw [← edge_δ_zero, Equiv.apply_symm_apply, he₁]
  subst h₀
  exact exists_rightAdjoint_of_edge hC (SSet.yonedaEquiv.symm e) (h₁ ▸ hz)

end

end HigherToposTheory
