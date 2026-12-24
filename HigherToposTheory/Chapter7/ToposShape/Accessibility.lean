module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter7.ToposShape.ProSpaces
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter5.AdjointCompactObjects

/-!
# Accessibility of right adjoints with values in spaces

Let `X` be an ∞-topos and let `G : X ⟶ 𝒮` be a functor with a left adjoint `F`. Then `G` is
accessible (`isAccessibleFunctor_of_isQuasicategoryLeftAdjoint`). Indeed `G` is corepresented by the
object `F(pt)`, and every object of an ∞-topos is `κ`-compact for some small regular cardinal `κ`
(`exists_isKappaCompactObject`). For a presheaf this holds because it is a small colimit of
representable presheaves.

* `isProSpace_shapeFunctor`: for a geometric morphism `q` from `X` to `𝒮`, the functor `q_* q^*` is
  accessible and left exact, as claimed in
  [HTT Definition 7.1.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732).
* `isProSpace_of_isQuasicategoryLeftAdjoint`: the functors `𝒮 ⟶ 𝒮` which are corepresented by
  a space are accessible and left exact. They are the constant pro-spaces.

HTT uses the general fact that adjoints between accessible ∞-categories are accessible (HTT
Proposition 5.4.7.7). The direct argument here does not need presentable ∞-categories.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private theorem onePointSpaceVertex_eq :
    onePointSpaceVertex.{u} = (SSet.const point.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Let `F : 𝒮 ⟶ D` be left adjoint to `G`. If the object `F(pt)` is `κ`-compact, then `G` is
`κ`-continuous. Indeed `G` is the functor corepresented by `F(pt)`. -/
theorem isKappaContinuousOfSize_of_isKappaCompactObject {D : SSet.{u + 1}} {F : spaces.{u} ⟶ D}
    {G : D ⟶ spaces.{u}} (h : IsQuasicategoryLeftAdjoint F G) {κ : Cardinal.{u}}
    (hF : IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) point)) :
    IsKappaContinuousOfSize G κ := by
  have : D.Quasicategory := hF.1.quasicategory
  refine ⟨inferInstance, inferInstance, hF.1.isRegular, fun hK d ↦ hF.1.exists_colimit hK d,
    fun {K} _ hK c hc ↦ ?_⟩
  have h₁ := (compactTestCone_iff_geometric _ c).1 (hF.2 hK c hc)
  have h₂ := (LeftFibrationCovariantZigzag.geometric_restriction_iff
    (adjunctionSliceComparison h point c) (simplicialRightConeDiagram.app _)).1 h₁
  refine (isColimitDiagram_iff_geometric_pointedBaseInclusion (c ≫ G)).2 ?_
  rw [pointedSpacesProjection, onePointSpaceVertex_eq]
  exact h₂

/-- Every object of an ∞-category of presheaves of spaces is `κ`-compact for some `κ ≥ κ₀`. -/
theorem exists_isKappaCompactObject_presheaves (A : SSet.{u}) (κ₀ : Cardinal.{u})
    (x : (PresheafAmbient.presheaves.{u, u + 1} A) _⦋0⦌) :
    ∃ κ : Cardinal.{u}, κ₀ ≤ κ ∧ IsKappaCompactObject.{u + 1, u, u} κ x := by
  let K := PresheafAmbient.densityIndex.{u, u + 1} A x
  let c := PresheafAmbient.densityCone.{u, u + 1} A x
  have hSmallK : FunctorToTypes.Small.{u} K := PresheafAmbient.densityIndex_small A x
  have hSmallN : Small.{u} K.N := by
    have : Small.{u} (Σ n : ℕ, K _⦋n⦌) :=
      @small_sigma ℕ (fun n ↦ K _⦋n⦌) inferInstance (fun n ↦ hSmallK (op ⦋n⦌))
    refine small_of_injective (f := fun s : K.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) ?_
    intro s₁ s₂ h
    cases s₁ with | mk n₁ x₁ => ?_
    cases s₂ with | mk n₂ x₂ => ?_
    obtain rfl : n₁ = n₂ := (Sigma.mk.inj_iff.mp h).1
    obtain rfl : x₁ = x₂ := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rfl
  let μ : Cardinal.{u} := max (max κ₀ Cardinal.aleph0) (Cardinal.mk (Shrink.{u} K.N))
  have hμ : Cardinal.aleph0 ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have hKN : HasCardinalLT K.N (Order.succ μ) := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} K.N), hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_right _ _).trans_lt (Order.lt_succ μ)
  have hcol : HasSmallKappaFilteredColimits.{u + 1, u, u}
      (PresheafAmbient.presheaves.{u, u + 1} A) (Order.succ μ) :=
    ⟨inferInstance, hreg, fun _ p ↦ admitsSmallColimits_presheaves A p⟩
  refine ⟨Order.succ μ, ((le_max_left _ _).trans (le_max_left _ _)).trans (Order.le_succ μ), ?_⟩
  have h := IsKappaCompactObject.of_isColimitDiagram_smallCardinal hcol hKN c
    (PresheafAmbient.isColimitDiagram_densityCone A x) fun k ↦ by
      have hk : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
          (PresheafAmbient.yoneda.{u, u + 1} A).app (op ⦋0⦌)
            ((PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, u + 1} A)
              (SSet.const (X := Δ[0]) x)).app (op ⦋0⦌) k) :=
        ConcreteCategory.congr_hom (congr_app (PointwiseKanExtension.linkEvaluation_inl
          (PresheafAmbient.yoneda.{u, u + 1} A) (SSet.const (X := Δ[0]) x)) (op ⦋0⦌)) k
      rw [hk]
      exact ⟨hcol, fun _ b hb ↦ ((isCompletelyCompact_iff_covariantYoneda _).1
        (isCompletelyCompact_ambientYoneda.{u, u + 1} A _) b hb)⟩
  have hx : colimitConeApex c = x := by
    rw [colimitConeApex]
    exact (congrArg SSet.yonedaEquiv (PointwiseKanExtension.linkEvaluation_inr
      (PresheafAmbient.yoneda.{u, u + 1} A) (SSet.const (X := Δ[0]) x))).trans
        (SSet.yonedaEquiv_const x)
  exact hx ▸ h

/-- **Objects of ∞-topoi are compact.** Every object of an ∞-topos is `κ`-compact for some small
regular cardinal `κ`. -/
theorem exists_isKappaCompactObject {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (x : X _⦋0⦌) : ∃ κ : Cardinal.{u}, IsKappaCompactObject.{u + 1, u, u} κ x := by
  have hcolim : PresheafAmbient.AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  obtain ⟨C, _, L, R, adj, hR, hL, κ₀, hκ₀⟩ := hX
  have : X.Quasicategory := hL.2.1
  obtain ⟨κ, hκ, hc⟩ := exists_isKappaCompactObject_presheaves C κ₀ (R.app (op ⦋0⦌) x)
  have hRκ : IsSmallKappaContinuous.{u + 1, u, u} R κ :=
    ⟨⟨inferInstance, hc.1.isRegular, fun _ p ↦ hcolim p⟩, inferInstance, fun hK c hc' ↦
      adj.isColimitDiagram_comp_right hR (admitsSmallColimits_presheaves C)
        (fun b hb ↦ hκ₀.preserves_colimit (hK.of_le hκ₀.isRegular hκ) b hb) c hc'⟩
  -- The counit `L(R(x)) ⟶ x` is an equivalence.
  obtain ⟨adj'⟩ := adj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  have := ff.full
  have := ff.faithful
  exact ⟨κ, (adj.isKappaCompactObject_image hRκ hc).of_iso
    ((asIso adj'.counit).app (HomotopyCategory.mk x))⟩

/-- **Right adjoints with values in spaces are accessible.** Let `X` be an ∞-topos. If a functor
`G : X ⟶ 𝒮` has a left adjoint, then `G` is accessible. This applies to the global sections. -/
theorem isAccessibleFunctor_of_isQuasicategoryLeftAdjoint {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {F : spaces.{u} ⟶ X} {G : X ⟶ spaces.{u}}
    (h : IsQuasicategoryLeftAdjoint F G) :
    IsAccessibleFunctor.{u} G := by
  obtain ⟨κ, hκ⟩ := exists_isKappaCompactObject hX (F.app (op ⦋0⦌) point)
  exact ⟨κ, isKappaContinuousOfSize_of_isKappaCompactObject h hκ⟩

/-- The composite of a left adjoint `𝒮 ⟶ X` with an accessible functor is accessible. -/
theorem IsAccessibleFunctor.comp_leftAdjoint {X Y : SSet.{u + 1}} {F : spaces.{u} ⟶ X}
    {R : X ⟶ spaces.{u}} (h : IsQuasicategoryLeftAdjoint F R) {G : X ⟶ Y}
    (hG : IsAccessibleFunctor.{u} G) : IsAccessibleFunctor.{u} (F ≫ G) := by
  obtain ⟨κ, hκ⟩ := hG
  refine ⟨κ, inferInstance, hκ.targetQuasicategory, hκ.isRegular,
    fun _ d ↦ admitsSmallColimits_spaces d, fun hK c hc ↦ ?_⟩
  exact (congrArg IsColimitDiagram (Category.assoc c F G)).mp
    (hκ.preserves_colimit hK _ (h.isColimitDiagram_comp c hc))

/-- **HTT Definition 7.1.6.3.** Let `(q_*, q^*)` be a geometric morphism from an ∞-topos `X` to
`𝒮`. The composite `q_* q^* : 𝒮 ⟶ 𝒮` is left exact and accessible. -/
theorem isProSpace_shapeFunctor {X : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsProSpace (q.inverseImage ≫ q.pushforward) where
  isLeftExact := q.leftExact.comp
    (q.adjunction.isLeftExact_right q.sourceTopos.admitsFiniteColimits_op)
  isAccessible := IsAccessibleFunctor.comp_leftAdjoint q.adjunction
    (isAccessibleFunctor_of_isQuasicategoryLeftAdjoint q.sourceTopos q.adjunction)

/-- **Corepresentable pro-spaces.** Let `G : 𝒮 ⟶ 𝒮` have a left adjoint `F`, so that `G` is the
functor corepresented by the space `F(pt)`. Then `G` is accessible and left exact. -/
theorem isProSpace_of_isQuasicategoryLeftAdjoint {F G : spaces.{u} ⟶ spaces.{u}}
    (h : IsQuasicategoryLeftAdjoint F G) : IsProSpace G where
  isLeftExact := h.isLeftExact_right isInfinityTopos_spaces.admitsFiniteColimits_op
  isAccessible := isAccessibleFunctor_of_isQuasicategoryLeftAdjoint isInfinityTopos_spaces h

end

end HigherToposTheory.ToposShape
