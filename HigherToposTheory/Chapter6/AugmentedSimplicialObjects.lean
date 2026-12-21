module

public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import LeanFormalizations.Quasicategories.JoinWithTerminal
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Augmented simplicial objects and geometric realizations

Use the opposite nerve of the simplex category for simplicial objects, and
the nerve of the opposite augmented simplex category for augmented objects.
The empty ordinal gives the cone point of the augmented diagram.

See [HTT Definition 6.1.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=554)
and [Notation 6.1.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=561).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

namespace HigherToposTheory

open LeanFormalizations.Quasicategories.JoinWithTerminal

universe u

noncomputable section

private abbrev OrdinaryIndex := (AsSmall.{u} SimplexCategory)ᵒᵖ
private abbrev AugmentedIndex := (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ
private abbrev PointIndex := ULift.{u} (Fin 1)

private def raisedInclusion : OrdinaryIndex.{u} ⥤ AugmentedIndex.{u} :=
  (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op

private def augmentedIndexToTerminal : AugmentedIndex.{u} ⥤ WithTerminal OrdinaryIndex.{u} :=
  AsSmall.down.op ⋙ (WithInitial.opEquiv SimplexCategory).functor ⋙
    WithTerminal.map AsSmall.up.op

private def terminalToAugmentedIndex : WithTerminal OrdinaryIndex.{u} ⥤ AugmentedIndex.{u} :=
  WithTerminal.map AsSmall.down.op ⋙ (WithInitial.opEquiv SimplexCategory).inverse ⋙
    AsSmall.up.op

private def augmentedIndexIso :
    Cat.of (WithTerminal OrdinaryIndex.{u}) ≅ Cat.of AugmentedIndex.{u} where
  hom := terminalToAugmentedIndex.toCatHom
  inv := augmentedIndexToTerminal.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change terminalToAugmentedIndex ⋙ augmentedIndexToTerminal = 𝟭 _
    refine Functor.hext (by rintro (_ | ⟨_⟩) <;> rfl) ?_
    rintro (_ | ⟨_⟩) (_ | ⟨_⟩) f
    all_goals (first | rfl | exact (WithTerminal.false_of_from_star f).elim)
  inv_hom_id := by
    apply Cat.Hom.ext
    change augmentedIndexToTerminal ⋙ terminalToAugmentedIndex = 𝟭 _
    refine Functor.hext (by rintro ⟨⟨a⟩⟩; cases a <;> rfl) ?_
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    cases a <;> cases b
    all_goals (first | rfl | exact (f.unop.down : PEmpty).elim)

private def joinTerminalIso : Cat.of (Join OrdinaryIndex.{u} PointIndex.{u}) ≅
    Cat.of (WithTerminal OrdinaryIndex.{u}) where
  hom := (collapse _ _).toCatHom
  inv := (insert OrdinaryIndex.{u} (ULift.up (0 : Fin 1))).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (collapse_insert _ _)
  inv_hom_id := congrArg Functor.toCatHom (insert_collapse _ _)

/-- The augmented diagram index, using the literal augmented simplex category. -/
@[expose] def augmentedSimplicialObjectIndex : SSet.{u} :=
  nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ

/-- Inclusion of the ordinary diagram index into the augmented diagram index. -/
def simplicialObjectAugmentationInclusion :
    (simplexCategoryNerve.{u}).op ⟶ augmentedSimplicialObjectIndex.{u} :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap raisedInclusion

/-- Explicit formula for `simplicialObjectAugmentationInclusion` as the opposite nerve of
`Δ ↪ Δ_+`. -/
theorem simplicialObjectAugmentationInclusion_eq :
    simplicialObjectAugmentationInclusion.{u} =
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
        nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op := by
  rfl

/-- The vertex of the augmented index belonging to the empty ordinal. -/
@[expose] def simplicialObjectAugmentationPoint :
    (Δ[0] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.const (nerveVertex (op ⟨WithInitial.star⟩ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ))

private def ordinaryIndexIso : (simplexCategoryNerve.{u}).op ≅ nerve OrdinaryIndex.{u} :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).symm

/-- The opposite augmented simplex nerve is the right cone on the ordinary index. -/
def simplicialObjectAugmentationIso :
    simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≅
      augmentedSimplicialObjectIndex.{u} :=
  (simplicialJoinBifunctor.mapIso
    (Iso.prod ordinaryIndexIso (stdSimplex.isoNerve.{u} 0))) ≪≫
    (HigherToposTheory.nerveJoinIso OrdinaryIndex.{u} PointIndex.{u}).symm ≪≫
    nerveFunctor.mapIso (joinTerminalIso ≪≫ augmentedIndexIso)

/-- The cone comparison restricts to the original ordinary inclusion. -/
@[reassoc]
theorem simplicialObjectAugmentationIso_inl :
    simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫
      simplicialObjectAugmentationIso.hom = simplicialObjectAugmentationInclusion := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (ordinaryIndexIso.hom ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
    nerveMap (collapse _ _ ⋙ terminalToAugmentedIndex) = _
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
    LeanFormalizations.Quasicategories.nerveJoinIso_inl]
  rfl

private theorem pointIndexIso_hom :
    (stdSimplex.isoNerve.{u} 0).hom = SSet.const (nerveVertex (ULift.up (0 : Fin 1))) := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 0).inv).1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext
    ((stdSimplex.isoNerve.{u} 0).hom ≫ (stdSimplex.isoNerve.{u} 0).inv)
    (SSet.const (nerveVertex (ULift.up (0 : Fin 1))) ≫
      (stdSimplex.isoNerve.{u} 0).inv)

/-- The cone point comparison is the vertex of the empty ordinal. -/
@[reassoc]
theorem simplicialObjectAugmentationIso_inr :
    simplicialJoinInr (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫
      simplicialObjectAugmentationIso.hom = simplicialObjectAugmentationPoint := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (ordinaryIndexIso.hom ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
    nerveMap (collapse _ _ ⋙ terminalToAugmentedIndex) = _
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
    LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointIndexIso_hom, SSet.const_comp]
  rfl

/-- A simplicial object of an infinity-category is a diagram on the opposite simplex nerve. -/
abbrev SimplicialObjectIn (C : SSet.{u}) := (simplexCategoryNerve.{u}).op ⟶ C

/-- An augmented simplicial object is a diagram on the opposite augmented simplex nerve. -/
abbrev AugmentedSimplicialObjectIn (C : SSet.{u}) := augmentedSimplicialObjectIndex.{u} ⟶ C

/-- The function simplicial set of simplicial objects in the given target. -/
abbrev simplicialObjectCategory (C : SSet.{u}) : SSet.{u} :=
  (ihom (simplexCategoryNerve.{u}).op).obj C

/-- The function simplicial set of augmented simplicial objects in the given target. -/
abbrev augmentedSimplicialObjectCategory (C : SSet.{u}) : SSet.{u} :=
  (ihom augmentedSimplicialObjectIndex.{u}).obj C

/-- Evaluation at the vertex of the ordinary index corresponding to degree `n`. -/
def SimplicialObjectIn.degree {C : SSet.{u}} (U : SimplicialObjectIn C) (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ C :=
  SSet.const (nerveVertex (op ⟨⦋n⦌⟩ : OrdinaryIndex.{u})) ≫ ordinaryIndexIso.inv ≫ U

/-- The degree-`n` term of `U` is the value of `U` at the vertex `[n]` of `N(Δ)ᵒᵖ`. -/
theorem SimplicialObjectIn.yonedaEquiv_degree {C : SSet.{u}} (U : SimplicialObjectIn C) (n : ℕ) :
    SSet.yonedaEquiv (U.degree n) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))) := by
  rw [SimplicialObjectIn.degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  refine congrArg (U.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

/-- Forget the augmentation by restriction along the ordinary inclusion. -/
def AugmentedSimplicialObjectIn.forget {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    SimplicialObjectIn C :=
  simplicialObjectAugmentationInclusion ≫ V

/-- Explicit formula for forgetting the augmentation. -/
theorem AugmentedSimplicialObjectIn.forget_eq {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    V.forget = simplicialObjectAugmentationInclusion ≫ V := by
  rfl

/-- Restricting the diagram leaves each ordinary degree at its original ordinal. -/
theorem AugmentedSimplicialObjectIn.forget_degree {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (n : ℕ) : V.forget.degree n =
      SSet.const (nerveVertex (op ⟨WithInitial.of ⦋n⦌⟩ :
        (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)) ≫ V := by
  change SSet.const (nerveVertex (op ⟨⦋n⦌⟩ : OrdinaryIndex.{u})) ≫
    ordinaryIndexIso.inv ≫ ordinaryIndexIso.hom ≫ nerveMap raisedInclusion ≫ V = _
  rw [Iso.inv_hom_id_assoc]
  let point : OrdinaryIndex.{u} := op ⟨⦋n⦌⟩
  calc
    SSet.const (nerveVertex point) ≫ nerveMap raisedInclusion ≫ V =
        (SSet.const (nerveVertex point) ≫ nerveMap raisedInclusion) ≫ V :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ V) (SSet.const_comp (nerveVertex point) (nerveMap raisedInclusion))

/-- Evaluation of an augmented object at the empty ordinal, or degree `-1`. -/
@[expose] def AugmentedSimplicialObjectIn.augmentationVertex {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) : (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialObjectAugmentationPoint ≫ V

/-- The canonical conversion between augmented diagrams and cones on the ordinary nerve. -/
def augmentedSimplicialObjectConeEquiv (C : SSet.{u}) :
    AugmentedSimplicialObjectIn C ≃ (simplicialJoin (simplexCategoryNerve.{u}).op Δ[0] ⟶ C) where
  toFun V := simplicialObjectAugmentationIso.hom ≫ V
  invFun p := simplicialObjectAugmentationIso.inv ≫ p
  left_inv V := by simp [← Category.assoc]
  right_inv p := by simp [← Category.assoc]

/-- Explicit formula for the cone associated to an augmented simplicial object. -/
theorem augmentedSimplicialObjectConeEquiv_apply {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    augmentedSimplicialObjectConeEquiv C V = simplicialObjectAugmentationIso.hom ≫ V := by
  rfl

/-- The base of the converted cone is the underlying simplicial object. -/
@[reassoc]
theorem augmentedSimplicialObjectConeEquiv_inl {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv C V = V.forget := by
  change simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom ≫ V = _
  rw [simplicialObjectAugmentationIso_inl_assoc]
  rfl

/-- The apex of the converted cone is the value at the empty ordinal. -/
@[reassoc]
theorem augmentedSimplicialObjectConeEquiv_inr {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialJoinInr _ _ ≫ augmentedSimplicialObjectConeEquiv C V = V.augmentationVertex := by
  change simplicialJoinInr _ _ ≫ simplicialObjectAugmentationIso.hom ≫ V = _
  rw [simplicialObjectAugmentationIso_inr_assoc]
  rfl

/-- A geometric realization is an augmented extension that is a colimit diagram. -/
@[expose] def IsGeometricRealization {C : SSet.{u}} (U : SimplicialObjectIn C)
    (V : AugmentedSimplicialObjectIn C) : Prop :=
  V.forget = U ∧ IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)

end

end HigherToposTheory
