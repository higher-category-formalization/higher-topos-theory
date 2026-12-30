module

public import HigherToposTheory.Chapter6.GroupoidRealizationSquare
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange

/-!
# Giraud's axioms from colimit descent

[HTT Proposition 6.1.3.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573),
printed p. 555. The hypothesis is condition (4) of HTT Theorem 6.1.3.9
(`HasColimitDescent`): for a Cartesian transformation of small diagrams
`α : p → q` whose target extends to a colimit cone `q̄`, an extension
`ᾱ : p̄ → q̄` has `p̄` a colimit cone exactly when `ᾱ` is Cartesian.

* Universality (axiom (ii)) is criterion (5) of HTT Lemma 6.1.3.3.
* Effectiveness (axiom (iv)) follows the printed proof: the actual terminal
  shift of HTT Lemma 6.1.3.17 is a colimit with Cartesian restriction, so
  descent makes its square over degree zero a pullback, which is the
  criterion of HTT Proposition 6.1.2.11.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory

/-- **HTT Theorem 6.1.3.9, condition (4)**, at smallness universe `u`. Let `K`
be small and `ᾱ : p̄ → q̄` a transformation of diagrams `K▷ → X` (a map
`K▷ → Fun(Δ¹, X)` with source `p̄` at `0` and target `q̄` at `1`). If `q̄` is a
colimit diagram and the restriction of `ᾱ` to `K` is Cartesian, then `p̄` is a
colimit diagram if and only if `ᾱ` is Cartesian. -/
@[expose] def HasColimitDescent.{u, v} (X : SSet.{v}) : Prop :=
  ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X),
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)

/-- The opposite simplex nerve has degreewise `u`-small simplices at every
ambient level. -/
theorem small_simplexCategoryNerve_op.{u, v} :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{v} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{v} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun F := F ⋙ AsSmall.down
      invFun G := G ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }
  exact small_of_injective e.injective

/-- Colimit vertices for diagrams of `u`-small shape from the ambient
existence of colimit cones. -/
theorem exists_isInfinityColimit_of_admitsSmallColimits.{u, v} {X : SSet.{v}}
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, v} X) (K : SSet.{v})
    [FunctorToTypes.Small.{u} K] (d : K ⟶ X) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨c, hBase, hc⟩ := hColim d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hBase⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-! ### Axiom (ii): universality -/

/-- **HTT Proposition 6.1.3.19 (ii).** Under pullbacks and small colimits,
colimit descent makes small colimits universal, by criterion (5) of HTT
Lemma 6.1.3.3. -/
theorem HasColimitDescent.hasSmallUniversalColimits.{u, v} {X : SSet.{v}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, v} X)
    (hDesc : HasColimitDescent.{u, v} X) : HasSmallUniversalColimits.{v, u} X := by
  refine ((hasSmallUniversalColimits_tfae.{v, u} hp
    (fun K _ d ↦ exists_isInfinityColimit_of_admitsSmallColimits hColim K d)).out 1 5).2 ?_
  intro K _ α hα h₁
  exact (hDesc K α h₁ (hα.precomp _)).2 hα

/-! ### Axiom (iv): effectiveness -/

/-- The printed effectiveness argument. Every geometric realization of a
groupoid object is a Čech nerve when colimit descent holds. -/
theorem IsGeometricRealization.isCechNerve_of_hasColimitDescent.{u, v} {C : SSet.{v}}
    [C.Quasicategory] (hDesc : HasColimitDescent.{u, v} C)
    {U : SimplicialObjectIn C} {V : AugmentedSimplicialObjectIn C}
    (hV : IsGeometricRealization U V) (hU : IsGroupoidObject U) : IsCechNerve V := by
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op :=
    small_simplexCategoryNerve_op.{u, v}
  let α : simplicialRightCone (simplexCategoryNerve.{v}).op ⟶
      (ihom (Δ[1] : SSet.{v})).obj C :=
    simplicialObjectAugmentationIso.hom ≫ V.decalageTransformation
  have h₁ : IsColimitDiagram (α ≫ arrowEndpoint C 1) := by
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫
      V.decalageTransformation ≫ arrowEndpoint C 1)
    rw [V.decalageTransformation_comp_arrowEndpoint_one, ← augmentedSimplicialObjectConeEquiv_apply]
    exact hV.2
  have h₀ : IsColimitDiagram (α ≫ arrowEndpoint C 0) := by
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫
      V.decalageTransformation ≫ arrowEndpoint C 0)
    rw [V.decalageTransformation_comp_arrowEndpoint_zero,
      ← augmentedSimplicialObjectConeEquiv_apply]
    exact V.isGeometricRealization_decalage.2
  have hK : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ α) := by
    change IsCartesianTransformation (simplicialJoinInl _ _ ≫
      simplicialObjectAugmentationIso.hom ≫ V.decalageTransformation)
    rw [simplicialObjectAugmentationIso_inl_assoc, V.decalageTransformation_restrict]
    exact SimplicialObjectIn.isCartesianTransformation_terminalShift (hV.1.symm ▸ hU)
  have hα : IsCartesianTransformation α := (hDesc _ α h₁ hK).1 h₀
  have he := (isCartesianTransformation_iff_cartesianEdges α).1 hα
    (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
      simplicialObjectAugmentationIso.inv)
  have hEdge : (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
      simplicialObjectAugmentationIso.inv) ≫ α =
        augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
          V.decalageTransformation := by
    change (_ ≫ simplicialObjectAugmentationIso.inv) ≫ simplicialObjectAugmentationIso.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (isCechNerve_iff V).2
    ⟨hV.1.symm ▸ hU, (V.isCartesianEdge_decalage_augmentation_iff).1 (hEdge ▸ he)⟩

/-- **HTT Proposition 6.1.3.19 (iv).** If `C` admits small colimits and
satisfies colimit descent, every groupoid object of `C` is effective. -/
theorem HasColimitDescent.isEffectiveGroupoid.{u, v} {C : SSet.{v}} [C.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    (hDesc : HasColimitDescent.{u, v} C) (U : SimplicialObjectIn C) (hU : IsGroupoidObject U) :
    IsEffectiveGroupoid U := by
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op :=
    small_simplexCategoryNerve_op.{u, v}
  obtain ⟨q, hq, hcolim⟩ := hColim U
  let V := (augmentedSimplicialObjectConeEquiv C).symm q
  have hqV : augmentedSimplicialObjectConeEquiv C V = q := Equiv.apply_symm_apply _ _
  have hV : IsGeometricRealization U V := by
    refine ⟨?_, hqV.symm ▸ hcolim⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hqV]
    exact hq
  exact ⟨V, hV, hV.isCechNerve_of_hasColimitDescent hDesc hU⟩

end HigherToposTheory
