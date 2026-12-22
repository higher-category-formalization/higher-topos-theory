module

public import HigherToposTheory.Chapter6.CechShiftedSquares
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Locality of the augmentation of a simplicial resolution

Let `V` be an augmented simplicial object of a quasicategory `C` which is a simplicial resolution,
so that `V₋₁` is the geometric realization of the simplicial object `V₀, V₁, …`. Let `w` be an
object such that for every `n` precomposition with the degeneracy `V₀ ⟶ Vₙ` is an equivalence on
mapping spaces into `w`. Then precomposition with the augmentation `V₀ ⟶ V₋₁` is an equivalence
`Map(V₋₁, w) ⟶ Map(V₀, w)` (`isIso_nativePrecomposition_augmentation`).

The ordinal `[0]` is an initial object of `N(Δ₊)ᵒᵖ`. The morphisms out of it give a transformation
from the constant diagram at `V₀` to `V`. This is a colimit diagram of arrows: the constant diagram
is a colimit diagram because `N(Δ)ᵒᵖ` is weakly contractible. The class of arrows `f` such that
precomposition with `f` is an equivalence on mapping spaces into `w` is closed under colimits, and
the value of the diagram at the cone point is the augmentation.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinal `[0]` as an object of `N(Δ₊)ᵒᵖ`. -/
abbrev augmentedZero : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋0⦌))

/-- The ordinal `[0]` is a final object of `Δ₊`. -/
private def augmentedZeroIsTerminal :
    IsTerminal (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) :=
  IsTerminal.ofUniqueHom
    (fun a ↦ match a with
      | WithInitial.star => WithInitial.starInitial.to (WithInitial.of ⦋0⦌)
      | WithInitial.of b => SimplexCategory.isTerminalZero.from b)
    (fun a f ↦ by
      cases a with
      | star => exact WithInitial.starInitial.hom_ext _ _
      | of a =>
        exact IsTerminal.hom_ext (C := SimplexCategory) SimplexCategory.isTerminalZero (Y := a) _ _)

/-- The ordinal `[0]` is an initial object of `N(Δ₊)ᵒᵖ`. -/
def augmentedZeroIsInitial : IsInitial augmentedZero.{u} :=
  IsInitial.ofUniqueHom
    (fun a ↦ (AsSmall.up.map (augmentedZeroIsTerminal.from (AsSmall.down.obj a.unop))).op)
    (fun _ _ ↦ Quiver.Hom.unop_inj (ULift.ext (augmentedZeroIsTerminal.hom_ext _ _)))

/-- The vertex of `N(Δ₊)ᵒᵖ` given by an ordinal. -/
@[expose] def augmentedOrdinalVertex (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    augmentedSimplicialObjectIndex.{u} _⦋0⦌ :=
  nerveVertex a

/-- The edge of `N(Δ₊)ᵒᵖ` given by a morphism of ordinals. -/
@[expose] def augmentedOrdinalEdge {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    Edge (augmentedOrdinalVertex a) (augmentedOrdinalVertex b) :=
  nerve.edgeMk g

/-- The morphisms `[0] ⟶ a` of `N(Δ₊)ᵒᵖ` as a natural transformation. -/
private def contractionTransformation :
    (Functor.const (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).obj augmentedZero.{u} ⟶
      𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ where
  app a := augmentedZeroIsInitial.to a
  naturality _ _ _ := augmentedZeroIsInitial.hom_ext _ _

/-- The contraction of `N(Δ₊)ᵒᵖ` from its initial object. -/
private def contraction :
    (Δ[1] : SSet.{u}) ⊗ augmentedSimplicialObjectIndex.{u} ⟶ augmentedSimplicialObjectIndex.{u} :=
  (β_ _ _).hom ≫ nerveNatTransCylinder contractionTransformation.{u}

/-- The edge `[0] ⟶ a` of `N(Δ₊)ᵒᵖ`. -/
abbrev augmentedEdgeFromZero (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (augmentedZeroIsInitial.to a))

private theorem lift_const_comp_contraction (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (augmentedOrdinalVertex a)) ≫ contraction.{u} =
      augmentedEdgeFromZero a := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact ComposableArrows.ext₁ rfl rfl (augmentedZeroIsInitial.hom_ext _ _)

private theorem contraction_zero :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      contraction.{u} = SSet.const (augmentedOrdinalVertex augmentedZero) := by
  refine Eq.trans ?_ ((ι₀_nerveNatTransCylinder contractionTransformation).trans ?_)
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ augmentedZeroIsInitial.hom_ext _ _)

private theorem contraction_one :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      contraction.{u} = 𝟙 _ := by
  refine Eq.trans ?_ ((ι₁_nerveNatTransCylinder contractionTransformation).trans ?_)
  · rfl
  · rfl

/-- Let `V` be a simplicial resolution such that precomposition with each degeneracy `V₀ ⟶ Vₙ` is an
equivalence on mapping spaces into `w`. Then precomposition with the augmentation is an equivalence
`Map(V₋₁, w) ⟶ Map(V₀, w)`. -/
theorem isIso_nativePrecomposition_augmentation {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {V : AugmentedSimplicialObjectIn C} (hV : IsSimplicialResolution V) (w : C _⦋0⦌)
    (h : ∀ n : ℕ, IsIso (nativePrecomposition w
      (augmentedEdgeFromZero (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ V))) :
    IsIso (nativePrecomposition w (augmentationEdgeMap ≫ V)) := by
  let T : augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry (contraction ≫ V)
  let q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    simplicialObjectAugmentationIso.hom ≫ T
  have hT (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
      edgeOfArrowVertex (T.app (op ⦋0⦌) (augmentedOrdinalVertex a)) =
        augmentedEdgeFromZero a ≫ V := by
    have h₁ : SSet.yonedaEquiv.symm (T.app (op ⦋0⦌) (augmentedOrdinalVertex a)) =
        curry ((Δ[1] : SSet.{u}) ◁ SSet.const (augmentedOrdinalVertex a) ≫ contraction ≫ V) := by
      rw [curry_natural_left, SSet.const_comp]
      rfl
    rw [edgeOfArrowVertex, h₁, uncurry_curry, ← Category.assoc, ← Category.assoc, lift_whiskerLeft,
      SSet.comp_const, ← lift_const_comp_contraction]
  have hq : IsColimitDiagram q := by
    refine colimitDiagram_of_pointwise fun s ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    have hi : T ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C =
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ contraction.{u}) ≫ V := by
      rw [comp_evalAtVertex, uncurry_curry, Category.assoc]
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫
      T ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C)
    rw [hi]
    fin_cases i
    · refine (congrArg (fun k ↦ IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ k ≫ V))
        contraction_zero).mpr ?_
      rw [SSet.const_comp]
      have := isSimplicialResolution_const (V.app (op ⦋0⦌) (augmentedOrdinalVertex augmentedZero))
      rwa [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at this
    · refine (congrArg (fun k ↦ IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ k ≫ V))
        contraction_one).mpr ?_
      exact (congrArg (fun k ↦ IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ k))
        (Category.id_comp V)).mpr
          (by rwa [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at hV)
  have hv (x : (simplexCategoryNerve.{u}).op _⦋0⦌) : ∃ n : ℕ,
      simplicialObjectAugmentationInclusion.app (op ⦋0⦌) x =
        augmentedOrdinalVertex (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) := by
    rw [simplicialObjectAugmentationInclusion_eq]
    exact ⟨(AsSmall.down.obj (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app
      (op ⦋0⦌) x).obj 0).unop).len, ComposableArrows.ext₀ rfl⟩
  have key := representedEquivalences_colimit w (fun p ↦ by
    obtain ⟨c, hc⟩ := hC p
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩) hq (fun x ↦ by
    obtain ⟨n, hn⟩ := hv x
    have hx : (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) x =
        T.app (op ⦋0⦌) (augmentedOrdinalVertex (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)))) := by
      rw [← hn, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← simplicialObjectAugmentationIso_inl, Category.assoc]
      rfl
    dsimp only [arrowAt]
    rw [hx, hT]
    exact (isIso_nativePrecomposition_iff_representedEdge w _).1 (h n))
  have hx : q.app (op ⦋0⦌) (simplicialRightConeVertex _) =
      T.app (op ⦋0⦌) (augmentedOrdinalVertex (op (AsSmall.up.obj WithInitial.star))) := by
    have h₀ : simplicialRightConePoint.app _ ≫ q = simplicialObjectAugmentationPoint ≫ T := by
      rw [← simplicialObjectAugmentationIso_inr, Category.assoc]
      rfl
    rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp, h₀, SSet.yonedaEquiv_comp]
    exact congrArg (T.app (op ⦋0⦌)) (SSet.yonedaEquiv_const (augmentedOrdinalVertex _))
  dsimp only [arrowAt] at key
  rw [hx, hT] at key
  have ha : augmentedEdgeFromZero.{u} (op (AsSmall.up.obj WithInitial.star)) =
      augmentationEdgeMap := by
    refine congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl ?_)
    exact augmentedZeroIsInitial.hom_ext _ _
  rw [← ha]
  exact (isIso_nativePrecomposition_iff_representedEdge w _).2 key

end

end HigherToposTheory
