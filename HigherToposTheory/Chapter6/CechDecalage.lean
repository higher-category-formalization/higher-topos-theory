module

public import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
public import HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The shifted Čech nerve

For an augmented simplicial object `W : N(Δ₊)ᵒᵖ ⟶ C`, the *shift* (décalage) `W.decalage` has
`W.decalage_n = W_{n+1}` and `W.decalage_{-1} = W₀`. It is `W` restricted along the endomorphism
`a ↦ a ⋆ [0]` of `Δ₊`, which factors through the endpoint simplex category `Δ∞` of
[HTT Lemma 6.1.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=571). So the shift is
split, and it is a colimit diagram by that lemma (`isGeometricRealization_decalage`). This needs
no hypothesis on `W` or `C` beyond `C` being a quasicategory.

The inclusions `a ⟶ a ⋆ [0]` give a transformation `W.decalage ⟶ W` in `Fun(Δ¹, C)`
(`AugmentedSimplicialObjectIn.decalageTransformation`). Its target is `W`, its source is the shift,
and its component at `[-1]` is the augmentation edge `W₀ → W₋₁`. By HTT Proposition 2.4.1.7 it is
a Cartesian transformation as soon as its squares over the edges `[n] → [-1]` are pullbacks
(`isCartesianEdge_mk₁_comp_iff_augmentedEdgeToEmpty_comp`,
`isCartesianTransformation_decalageTransformation_of_forall`).

When `W` is a Čech nerve of `p : U₀ → X`, these squares are `U_{n+1} → U_n` over `p`. With them,
`CechTruncation.isTruncation_of_isCechNerveOf_of_forall` proves HTT Proposition 6.2.3.4 for the
printed data, through `CechTruncation.isTruncatedObject_apex_of_isCechNerveOf`. The effective
groupoid hypothesis of the source is not used.

These squares are pullbacks for every Čech nerve: `Chapter6/CechShiftedSquares` pastes the
groupoid face square of `U_{n+1}` for `{0, …, n}` and `{n, n + 1}` with the degree-one square of
HTT Proposition 6.1.2.11, and states HTT Proposition 6.2.3.4 without the hypothesis
(`CechTruncation.isTruncation_of_isCechNerveOf`).

Under Mathlib's ordinal-sum monoidal structure on `AugmentedSimplexCategory`, `shift` is
`- ⊗ ⦋0⦌` and `shiftInclusion` is the inclusion of the first summand. It is defined here through
`EndpointSimplexCategory`, `EndpointSimplexCategory.inclusion` and a new
`EndpointSimplexCategory.forget`, so that
`AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension` of
`Chapter6/SplitAugmentedSimplicialColimits` (Book #1009) applies by `rfl`. The naturality proof
uses #1009's `EndpointSimplexCategory.extendLast_castSucc` and the fields `size` and `Hom.val`.

Private declarations reached through `import all`: `subsingleton_augIdx_hom` and
`augmentationEdge_obj_degree` (`Chapter6/EffectiveEpimorphisms`, Book #1014). The module also
unfolds the non-exposed `nerveProdComparison` (`Chapter4/NerveHomotopyTheorems`) through
`import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace EndpointSimplexCategory

/-- Forget the marked endpoint: the ordinal `Fin (n + 1)` with a marked last element is the
ordinary ordinal `[n]`. -/
@[expose] def forget : EndpointSimplexCategory ⥤ AugmentedSimplexCategory where
  obj a := WithInitial.of ⦋a.size⦌
  map f := SimplexCategory.Hom.mk f.val
  map_id _ := rfl
  map_comp _ _ := rfl

end EndpointSimplexCategory

namespace AugmentedSimplexCategory

/-- The shift `a ↦ a ⋆ [0]` of the augmented simplex category, through the endpoint simplex
category. -/
@[expose] def shift : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory :=
  EndpointSimplexCategory.inclusion ⋙ EndpointSimplexCategory.forget

/-- The inclusion `a ⟶ a ⋆ [0]` of `a` as the initial segment. -/
@[expose] def shiftInclusionApp (a : AugmentedSimplexCategory) : a ⟶ shift.obj a :=
  match a with
  | WithInitial.star => WithInitial.starInitial.to _
  | WithInitial.of _ => SimplexCategory.Hom.mk Fin.castSuccOrderEmb.toOrderHom

/-- The inclusions `a ⟶ a ⋆ [0]` are natural in `a`. -/
@[expose] def shiftInclusion : 𝟭 AugmentedSimplexCategory ⟶ shift where
  app := shiftInclusionApp
  naturality a b f := by
    cases a with
    | star => exact WithInitial.starInitial.hom_ext _ _
    | of a =>
      cases b with
      | star => exact f.elim
      | of b =>
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        change (f.toOrderHom i).castSucc = (EndpointSimplexCategory.extendLast
          (Fin.castSuccOrderEmb.toOrderHom.comp f.toOrderHom)).val i.castSucc
        exact (EndpointSimplexCategory.extendLast_castSucc
          (Fin.castSuccOrderEmb.toOrderHom.comp f.toOrderHom) i).symm

end AugmentedSimplexCategory

/-- The shift of `N(Δ₊)ᵒᵖ`, `a ↦ a ⋆ [0]`. -/
abbrev augmentedShift : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤
    (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  (AsSmall.down ⋙ AugmentedSimplexCategory.shift ⋙ AsSmall.up).op

/-- The projections `a ⋆ [0] ⟶ a` of `N(Δ₊)ᵒᵖ`, opposite to the inclusions. -/
@[expose] def augmentedShiftProjection :
    augmentedShift.{u} ⟶ 𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ where
  app a := (AsSmall.up.map (AugmentedSimplexCategory.shiftInclusion.app (AsSmall.down.obj a.unop))).op
  naturality a b f := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    exact (AugmentedSimplexCategory.shiftInclusion.naturality f.unop.down).symm

namespace AugmentedSimplicialObjectIn

variable {C : SSet.{u}}

/-- The shift (décalage) of an augmented simplicial object: `n ↦ W_{n+1}`, augmented over `W₀`. -/
@[expose] def decalage (W : AugmentedSimplicialObjectIn C) : AugmentedSimplicialObjectIn C :=
  nerveMap augmentedShift.{u} ≫ W

/-- **The shift is a colimit diagram.** The shift of any augmented simplicial object in a
quasicategory is a geometric realization of its underlying simplicial object: it extends to the
endpoint simplex category, so HTT Lemma 6.1.3.16 applies. -/
theorem isGeometricRealization_decalage [C.Quasicategory] (W : AugmentedSimplicialObjectIn C) :
    IsGeometricRealization W.decalage.forget W.decalage :=
  W.decalage.isGeometricRealization_of_endpointExtension
    (nerveMap (AsSmall.down ⋙ EndpointSimplexCategory.forget ⋙ AsSmall.up).op ≫ W) rfl

end AugmentedSimplicialObjectIn

/-- The arrow `a ⋆ [0] ⟶ a` of `N(Δ₊)ᵒᵖ` as a functor from `[1]` to endofunctors: the shift at
`0`, the identity at `1`. -/
@[expose] def augmentedShiftArrowCurried :
    ULift.{u} (Fin 2) ⥤ ((AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤
      (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ augmentedShiftProjection.{u}

/-- The arrow `a ⋆ [0] ⟶ a` of `N(Δ₊)ᵒᵖ` as a map `Δ¹ ⊗ N(Δ₊)ᵒᵖ ⟶ N(Δ₊)ᵒᵖ`: pair the two chains
(`nerveProdComparison`) and apply `augmentedShiftArrowCurried`. -/
@[expose] def augmentedShiftArrow :
    (Δ[1] : SSet.{u}) ⊗ augmentedSimplicialObjectIndex.{u} ⟶ augmentedSimplicialObjectIndex.{u} :=
  ((stdSimplex.isoNerve.{u} 1).hom ▷ augmentedSimplicialObjectIndex.{u}) ≫
    nerveProdComparison _ _ ≫ nerveMap (Functor.uncurry.obj augmentedShiftArrowCurried.{u})

private theorem lift_const_comp_augmentedShiftArrow (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      augmentedShiftArrow.{u} = nerveMap (augmentedShiftArrowCurried.{u}.obj (ULift.up i)) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun k ↦ ?_) (fun a ha ↦ ?_)
  · rfl
  · have h1 : ∀ g : (ULift.up i : ULift.{u} (Fin 2)) ⟶ ULift.up i,
        augmentedShiftArrowCurried.{u}.map g = 𝟙 _ := fun g ↦ by
      rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    change (augmentedShiftArrowCurried.{u}.map (_ : ULift.up i ⟶ ULift.up i)).app _ ≫
      (augmentedShiftArrowCurried.{u}.obj (ULift.up i)).map _ = _
    erw [h1, NatTrans.id_app, Category.id_comp, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl

/-- The empty ordinal is a final object of `N(Δ₊)ᵒᵖ`. -/
@[expose] def augmentedEmptyIsTerminal :
    IsTerminal (op (AsSmall.up.obj WithInitial.star) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :=
  (IsInitial.ofUniqueHom (fun a ↦ AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj a)))
    (fun _ f ↦ ULift.ext (WithInitial.starInitial.hom_ext f.down _))).op

/-- The edge `a ⟶ [-1]` of `N(Δ₊)ᵒᵖ`. -/
abbrev augmentedEdgeToEmpty (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (augmentedEmptyIsTerminal.from a))

/-- **Pasting over `[-1]`.** Let `T : N(Δ₊)ᵒᵖ ⟶ Fun(Δ¹, C)`, let `g : a ⟶ b` be an edge of
`N(Δ₊)ᵒᵖ`, and suppose that `T` sends the edge `b ⟶ [-1]` to a Cartesian edge for target
evaluation. Then `T` sends `g` to a Cartesian edge exactly when it sends `a ⟶ [-1]` to one. The
three edges bound the 2-simplex `a → b → [-1]`, so this is HTT Proposition 2.4.1.7. -/
theorem isCartesianEdge_mk₁_comp_iff_augmentedEdgeToEmpty_comp {C : SSet.{u}} [C.Quasicategory]
    (T : augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b)
    (hb : IsCartesianEdge (arrowEndpoint C 1) (augmentedEdgeToEmpty b ≫ T)) :
    IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ g : augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ T) ↔
      IsCartesianEdge (arrowEndpoint C 1) (augmentedEdgeToEmpty a ≫ T) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let σ : (Δ[2] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ g (augmentedEmptyIsTerminal.from b))
  have h0 : stdSimplex.δ 0 ≫ σ = augmentedEdgeToEmpty b :=
    (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 0).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq _ _))
  have h1 : stdSimplex.δ 1 ≫ σ = augmentedEdgeToEmpty a := by
    refine (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 1).trans
      (congrArg SSet.yonedaEquiv.symm ((nerve.δ₁_mk₂_eq _ _).trans ?_))
    rw [augmentedEmptyIsTerminal.hom_ext (g ≫ augmentedEmptyIsTerminal.from b)
      (augmentedEmptyIsTerminal.from a)]
  have h2 : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g :
      augmentedSimplicialObjectIndex.{u} _⦋1⦌) :=
    (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 2).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq _ _))
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
    (σ ≫ T) (by rw [← Category.assoc, h0]; exact hb)
  rwa [← Category.assoc, h2, ← Category.assoc, h1] at key

namespace AugmentedSimplicialObjectIn

variable {C : SSet.{u}}

/-- **The comparison of the shift with `W`.** The edge of `Fun(Δ¹, C)` at `a` is `W` applied to the
projection `a ⋆ [0] ⟶ a` of `N(Δ₊)ᵒᵖ`. Its source is `W.decalage` and its target is `W`. -/
@[expose] def decalageTransformation (W : AugmentedSimplicialObjectIn C) :
    augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (augmentedShiftArrow ≫ W)

theorem decalageTransformation_comp_arrowEndpoint_one (W : AugmentedSimplicialObjectIn C) :
    W.decalageTransformation ≫ arrowEndpoint C 1 = W := by
  rw [decalageTransformation, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ augmentedShiftArrow) ≫ W = W
  rw [lift_const_comp_augmentedShiftArrow]
  rfl

theorem decalageTransformation_comp_arrowEndpoint_zero (W : AugmentedSimplicialObjectIn C) :
    W.decalageTransformation ≫ arrowEndpoint C 0 = W.decalage := by
  rw [decalageTransformation, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ augmentedShiftArrow) ≫ W = _
  rw [lift_const_comp_augmentedShiftArrow]
  rfl

private theorem lift_augmentedEmptyVertex_comp_augmentedShiftArrow :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const augmentedEmptyVertex.{u}) ≫ augmentedShiftArrow.{u} =
      augmentationEdgeMap := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (subsingleton_augIdx_hom _ _ (augmentationEdge_obj_degree.{u} 0)
    (augmentationEdge_obj_degree.{u} 1)).elim _ _

/-- The arrow of `W.decalageTransformation` at `[-1]` is the augmentation edge `W₀ → W₋₁`. -/
theorem arrowVertexEquiv_decalageTransformation_augmentation (W : AugmentedSimplicialObjectIn C) :
    arrowVertexEquiv C (SSet.yonedaEquiv
      (simplicialObjectAugmentationPoint ≫ W.decalageTransformation)) = augmentationEdgeMap ≫ W := by
  rw [decalageTransformation, ← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry,
    ← Category.assoc, ← Category.assoc, lift_whiskerLeft]
  change (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
    SSet.const augmentedEmptyVertex.{u}) ≫ augmentedShiftArrow) ≫ W = _
  rw [SSet.comp_const, lift_augmentedEmptyVertex_comp_augmentedShiftArrow]

/-- **Reduction to the squares over `[n] → [-1]`.** Let `C` admit pullbacks. If the squares of
`W.decalageTransformation` over the edges `[n] → [-1]` are pullbacks, then all its squares are:
every edge `a → b` of `N(Δ₊)ᵒᵖ` is the first edge of the 2-simplex `a → b → [-1]`, so HTT
Proposition 2.4.1.7 applies. -/
theorem isCartesianTransformation_decalageTransformation_of_forall [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (W : AugmentedSimplicialObjectIn C)
    (h : ∀ n : ℕ, IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ W.decalageTransformation)) :
    IsCartesianTransformation W.decalageTransformation := by
  let T := W.decalageTransformation
  have hobj (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
      IsCartesianEdge (arrowEndpoint C 1) (augmentedEdgeToEmpty a ≫ T) := by
    obtain ⟨⟨a⟩⟩ := a
    cases a with
    | of m => exact h m.len
    | star =>
      change IsCartesianEdge _ (augmentedEdgeToEmpty (op (AsSmall.up.obj WithInitial.star)) ≫ T)
      have hc : augmentedEdgeToEmpty (op (AsSmall.up.obj WithInitial.star)) =
          (SSet.const augmentedEmptyVertex.{u} :
            (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u}) := by
        apply SSet.yonedaEquiv.injective
        simp only [augmentedEdgeToEmpty]
        refine ComposableArrows.ext₁ rfl rfl ?_
        exact (subsingleton_augIdx_hom _ _ (augmentationEdge_obj_degree.{u} 1)
          (augmentationEdge_obj_degree.{u} 1)).elim _ _
      rw [hc, SSet.const_comp]
      exact hp.isCartesianEdge_const _
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  obtain ⟨X₀, X₁, g, hg⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  obtain rfl : e = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g) := by
    rw [← hg, Equiv.symm_apply_apply]
  exact (isCartesianEdge_mk₁_comp_iff_augmentedEdgeToEmpty_comp T g (hobj X₁)).2 (hobj X₀)

end AugmentedSimplicialObjectIn

namespace CechTruncation

variable {C : SSet.{u}}

/-- **HTT Proposition 6.2.3.4, first part, for a Čech nerve, from its shifted squares.** Let `C` have
universal `N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits, let `W` be a Čech nerve of
`p : U₀ → X`, and let `Φ` be a diagram `U• → V → X` whose inner cone is a colimit diagram and whose
outer cone is the cone of `W`. If the squares `W_{n+1} → W_n` over `W₀ → W₋₁` of
`W.decalageTransformation` are pullbacks, then `p₀ : V → X` is `(-1)`-truncated in `C_{/X}`.
The shift is a colimit diagram by HTT Lemma 6.1.3.16; effectiveness is not used. -/
theorem isTruncatedObject_apex_of_isCechNerveOf_of_forall [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W)
    (hsq : ∀ n : ℕ, IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ W.decalageTransformation)) :
    IsTruncatedObject (-1) (apex Φ) := by
  have hT := W.isCartesianTransformation_decalageTransformation_of_forall hU.1 hsq
  refine isTruncatedObject_apex_of_isCechNerveOf hU hColim hW hΦ hout
    ⟨simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation, fun e ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using hT (e ≫ simplicialObjectAugmentationIso.hom)
  · rw [Category.assoc, W.decalageTransformation_comp_arrowEndpoint_one,
      augmentedSimplicialObjectConeEquiv_apply]
  · rw [Category.assoc, W.decalageTransformation_comp_arrowEndpoint_zero,
      ← augmentedSimplicialObjectConeEquiv_apply]
    exact (W.isGeometricRealization_decalage).2
  · rw [← Category.assoc, simplicialObjectAugmentationIso_inr,
      W.arrowVertexEquiv_decalageTransformation_augmentation, augmentationEdgeMap_comp, hW.2]

/-- **HTT Proposition 6.2.3.4 for a Čech nerve, from its shifted squares.** In the setting of
`isTruncatedObject_apex_of_isCechNerveOf_of_forall`, the cone point `p₀ : V → X` is
`(-1)`-truncated in `C_{/X}`, and for every `(-1)`-truncated object `q` of `C_{/X}` it maps to `q`
exactly when `p : U₀ → X` does. So `p₀` is a `(-1)`-truncation of `p`. The objects are the edges
`p₀` and `p` by `apex_eq_overcategoryVertex` and
`base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf`. -/
theorem isTruncation_of_isCechNerveOf_of_forall [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W)
    (hsq : ∀ n : ℕ, IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ W.decalageTransformation)) :
    IsTruncatedObject (-1) (apex Φ) ∧
      ∀ {q : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌},
        IsTruncatedObject (-1) q →
          (Nonempty (SSet.Edge (apex Φ) q) ↔ Nonempty (SSet.Edge (base Φ (degreeVertex 0)) q)) :=
  ⟨isTruncatedObject_apex_of_isCechNerveOf_of_forall hU hColim hW hΦ hout hsq,
    fun hq ↦ nonempty_edge_apex_iff hΦ hq⟩

end CechTruncation

end

end HigherToposTheory
