module

public import HigherToposTheory.Chapter6.CechAugmentationLocality
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter6.CechDecalage
import HigherToposTheory.Chapter6.SquareShapeComparison

/-!
# Connectivity of the structure maps of a Čech nerve

Let `V` be a Čech nerve of an `n`-connective morphism `f : x ⟶ y`, so that `Vₘ` is the
`(m + 1)`-fold fiber product of `x` over `y`. We show that for every `m` there is an `n`-connective
structure map `Vₘ ⟶ V₀` (`ConnectivityAmbient.exists_isNConnective_structureEdge`).

The projection `Vₘ₊₁ ⟶ Vₘ` which omits the first factor is a base change of `f`, because the
décalage of a Čech nerve is a Cartesian transformation. So it is `n`-connective
(`ConnectivityAmbient.isNConnective_structureEdge_shiftProjection`), and one composes these maps.

We write `V.value a` for the value of an augmented simplicial object at an ordinal `a` and
`V.structureEdge g` for the structure map of a morphism `g` of `(Δ₊)ᵒᵖ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The vertex of `N(Δ₊)ᵒᵖ` given by the ordinal `[n]`. -/
abbrev augmentedOrdinal (n : ℕ) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋n⦌))

namespace AugmentedSimplicialObjectIn

variable {C : SSet.{u}}

/-- The value of an augmented simplicial object at an ordinal. -/
@[expose] def value (V : AugmentedSimplicialObjectIn C)
    (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) : C _⦋0⦌ :=
  V.app (op ⦋0⦌) (augmentedOrdinalVertex a)

/-- The structure map of an augmented simplicial object for a morphism of ordinals. -/
@[expose] def structureEdge (V : AugmentedSimplicialObjectIn C)
    {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) : Edge (V.value a) (V.value b) :=
  (augmentedOrdinalEdge g).map V

/-- The structure map as a map `Δ[1] ⟶ C`. -/
theorem yonedaEquiv_symm_structureEdge (V : AugmentedSimplicialObjectIn C)
    {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    SSet.yonedaEquiv.symm (V.structureEdge g).edge =
      SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge ≫ V := by
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

/-- The structure map of an identity is an identity in the homotopy category. -/
theorem homMk_structureEdge_id [C.Quasicategory] (V : AugmentedSimplicialObjectIn C)
    (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) : homMk (V.structureEdge (𝟙 a)) = 𝟙 _ := by
  have h : augmentedOrdinalEdge (𝟙 a) = Edge.id (augmentedOrdinalVertex a) := nerve.edgeMk_id a
  rw [structureEdge, h, Edge.map_id]
  exact HomotopyCategory.homMk_id _

/-- The structure map of a composite is the composite in the homotopy category. -/
theorem homMk_structureEdge_comp [C.Quasicategory] (V : AugmentedSimplicialObjectIn C)
    {a b c : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) (h : b ⟶ c) :
    homMk (V.structureEdge g) ≫ homMk (V.structureEdge h) = homMk (V.structureEdge (g ≫ h)) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl
  have t' : Edge.CompStruct (augmentedOrdinalEdge g) (augmentedOrdinalEdge h)
      (augmentedOrdinalEdge (g ≫ h)) := t
  exact HomotopyCategory.homMk_comp_homMk (t'.map V)

private theorem lift_const_comp_shiftArrow (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (augmentedOrdinalVertex a)) ≫ augmentedShiftArrow.{u} =
      SSet.yonedaEquiv.symm (augmentedOrdinalEdge (augmentedShiftProjection.app a)).edge := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (augmentedShiftProjection.{u}.app a) ≫ (𝟭 _).map (𝟙 a) = augmentedShiftProjection.app a
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end AugmentedSimplicialObjectIn

open AugmentedSimplicialObjectIn

namespace ConnectivityAmbient

variable {C : SSet.{u}} {V : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {f : Edge c d}
  {k : WithBot (WithTop ℕ)}

/-- In a Čech nerve of a `k`-connective morphism, the projection `Vₙ₊₁ ⟶ Vₙ` which omits the first
factor is `k`-connective. -/
theorem isNConnective_structureEdge_shiftProjection (hC : ConnectivityAmbient C)
    (hV : IsCechNerveOf V f) (hf : IsNConnective k f) (n : ℕ) :
    IsNConnective k (V.structureEdge (augmentedShiftProjection.app (augmentedOrdinal n))) := by
  let := hC.quasicategory
  have hs := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
    (isCartesianEdge_decalageTransformation_of_isCechNerve hV.1 n)
  let g : augmentedOrdinal.{u} n ⟶ op (AsSmall.up.obj WithInitial.star) :=
    augmentedEmptyIsTerminal.from _
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge) ≫
      augmentedShiftArrow ≫ V
  have hs' : IsPullbackSquare s := by
    refine (congrArg IsPullbackSquare ?_).mp hs
    rw [uncurry_natural_left, decalageTransformation, uncurry_curry]
    rfl
  have hfirst (i : Fin 2) (b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
      (hb : (SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) = augmentedOrdinalVertex b) :
      SSet.yonedaEquiv.symm (V.structureEdge (augmentedShiftProjection.app b)).edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
    dsimp only [s]
    rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp, hb, ← Category.assoc,
      lift_const_comp_shiftArrow, yonedaEquiv_symm_structureEdge]
  have hsecond (i : Fin 2) :
      SSet.yonedaEquiv.symm
          (V.structureEdge ((augmentedShiftArrowCurried.{u}.obj (ULift.up i)).map g)).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ s := by
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge) =
          SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := by
      rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
    dsimp only [s]
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc _ augmentedShiftArrow,
      lift_const_comp_augmentedShiftArrow, yonedaEquiv_symm_structureEdge]
    refine Eq.trans (congrArg (· ≫ V) ?_) (Category.assoc _ _ V)
    apply SSet.yonedaEquiv.injective
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm)
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  refine hC.isNConnective_of_isPullbackSquare hs' ⟨hfirst 0 _ rfl, hsecond 0, hsecond 1,
    hfirst 1 (op (AsSmall.up.obj WithInitial.star)) rfl⟩ ?_
  refine (isNConnective_iff_of_edge_eq ?_ k).1 hf
  refine hV.2.symm.trans (congrArg (V.app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl
    (augmentedEmptyIsTerminal.hom_ext _ _)

/-- In a Čech nerve of a `k`-connective morphism, there is a `k`-connective structure map
`Vₙ ⟶ V₀` for every `n`. -/
theorem exists_isNConnective_structureEdge (hC : ConnectivityAmbient C)
    (hV : IsCechNerveOf V f) (hf : IsNConnective k f) (n : ℕ) :
    ∃ g : augmentedOrdinal.{u} n ⟶ augmentedOrdinal 0, IsNConnective k (V.structureEdge g) := by
  let := hC.quasicategory
  induction n with
  | zero =>
    exact ⟨𝟙 _, isNConnective_of_isIso _ (by rw [homMk_structureEdge_id]; infer_instance) _⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨augmentedShiftProjection.app (augmentedOrdinal n) ≫ g,
      hC.isNConnective_comp (homMk_structureEdge_comp V _ _)
        (hC.isNConnective_structureEdge_shiftProjection hV hf n) hg⟩

end ConnectivityAmbient

end

end HigherToposTheory
