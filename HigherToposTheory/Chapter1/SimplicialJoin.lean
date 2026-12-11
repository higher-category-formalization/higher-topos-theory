module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Joins of simplicial sets

The construction extends both inputs to the augmented simplex category,
where the empty ordinal takes a singleton value. It forms the pointwise
left Kan extension of their external product along opposite ordinal sum.
The inclusions specialize the unit of that extension to a block with
empty complement.

For standard simplices the external product is represented by a pair of
ordinals. The comparison is the representable left Kan extension of this
pair along opposite ordinal sum. Its two components on the distinguished
blocks give the comparison of HTT Definition 1.2.8.1 for nonempty standard
simplices (April 9, 2017, printed page 40, PDF page 58).

The representable comparison uses Mathlib's Yoneda left Kan extension
isomorphism. For a related presentation, see
[Keima Akasaka's construction in lean-formalizations](https://github.com/higher-category-formalization/lean-formalizations/blob/65e183689279a388deaae07f6ea64efb4b58df2c/LeanFormalizations/Quasicategories/SimplicialJoin.lean).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace HigherToposTheory

noncomputable section

/-- Augmented simplicial sets with values in `Type u`. -/
abbrev AugmentedSSet := AugmentedSimplexCategoryᵒᵖ ⥤ Type u

private def augmentationFunctor : SSet.{u} ⥤ SimplicialObject.Augmented (Type u) where
  obj X := X.augmentOfIsTerminal Types.isTerminalPUnit
  map f :=
    { left := f
      right := 𝟙 _
      w := by ext d x; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Augment an ordinary simplicial set with a singleton at the empty ordinal. -/
def terminalAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} :=
  augmentationFunctor ⋙ AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse

/-- The empty ordinal contributes exactly one augmented simplex. -/
theorem terminalAugmentation_empty (X : SSet.{u}) :
    (terminalAugmentation.obj X).obj (op (WithInitial.star : AugmentedSimplexCategory)) =
      PUnit.{u + 1} := by
  unfold terminalAugmentation augmentationFunctor
  rfl

/-- Opposite ordinal sum, with the product taken before forming the opposite. -/
abbrev augmentedOrdinalSum :=
  (tensor AugmentedSimplexCategory).op

private abbrev pairOppositeFunctor :=
  (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).functor

local notation "restrictOrd" => AugmentedSimplexCategory.inclusion.op

/-- The input presheaf for the join is the external product on opposite pairs. -/
abbrev augmentedJoinInput (X Y : AugmentedSSet.{u}) :=
  (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).functor ⋙ (X ⊠ Y)

/-- Day convolution of augmented simplicial sets for ordinal sum. -/
@[expose]
def augmentedJoinBifunctor : AugmentedSSet.{u} × AugmentedSSet.{u} ⥤ AugmentedSSet.{u} :=
  externalProductBifunctor _ _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).functor ⋙
    augmentedOrdinalSum.lan

/-- The augmented join is the pointwise left Kan extension of its input diagram. -/
def augmentedJoinIsPointwiseLeftKanExtension (X Y : AugmentedSSet.{u}) :
    (Functor.LeftExtension.mk (augmentedJoinBifunctor.obj (X, Y)) (L := augmentedOrdinalSum)
      (F := augmentedJoinInput X Y)
      (augmentedOrdinalSum.lanUnit.app (augmentedJoinInput X Y))).IsPointwiseLeftKanExtension :=
  augmentedOrdinalSum.isPointwiseLeftKanExtensionLeftKanExtensionUnit _

/-- The ordinary simplicial join, functorial in both factors. -/
def simplicialJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  terminalAugmentation.prod terminalAugmentation ⋙ augmentedJoinBifunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj restrictOrd

/-- The join of two ordinary simplicial sets. -/
abbrev simplicialJoin (X Y : SSet.{u}) := simplicialJoinBifunctor.obj (X, Y)

private abbrev combinedBlockMap {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y) ⟶
      augmentedJoinInput (terminalAugmentation.obj X') (terminalAugmentation.obj Y') :=
  Functor.whiskerLeft pairOppositeFunctor ((externalProductBifunctor _ _ _).map (terminalAugmentation.map f ×ₘ terminalAugmentation.map g))

/-- The ordinary join with the right factor held fixed. -/
abbrev simplicialJoinFixedRight (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  (𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj K) ⋙ simplicialJoinBifunctor

private theorem terminalAugmentation_preservesConnectedColimits
    (J : Type*) [Category* J] [Small.{u} J] [IsConnected J] :
    PreservesColimitsOfShape J (terminalAugmentation.{u}) := by
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨d⟩
  cases d with
  | star =>
    let e : terminalAugmentation.{u} ⋙ (evaluation _ _).obj (op WithInitial.star) ≅
        (Functor.const SSet.{u}).obj PUnit.{u + 1} :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
    let : PreservesColimitsOfShape J ((Functor.const SSet.{u}).obj PUnit.{u + 1}) :=
      ⟨fun {F} ↦ ⟨fun {_} _ ↦ ⟨isColimitConstCocone J PUnit.{u + 1}⟩⟩⟩
    exact preservesColimitsOfShape_of_natIso e.symm
  | of d =>
    let e : terminalAugmentation.{u} ⋙ (evaluation _ _).obj (op (WithInitial.of d)) ≅
        (evaluation _ _).obj (op d) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
    exact preservesColimitsOfShape_of_natIso e.symm

private abbrev augmentedJoinInputFixedRight (K : AugmentedSSet.{u}) :
    AugmentedSSet.{u} ⥤ (AugmentedSimplexCategory × AugmentedSimplexCategory)ᵒᵖ ⥤ Type u :=
  (𝟭 AugmentedSSet.{u}).prod' ((Functor.const AugmentedSSet.{u}).obj K) ⋙
    externalProductBifunctor _ _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj pairOppositeFunctor

private theorem augmentedJoinInputFixedRight_preservesColimits
    (J : Type*) [Category* J] [Small.{u} J] (K : AugmentedSSet.{u}) :
    PreservesColimitsOfShape J (augmentedJoinInputFixedRight K) := by
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨⟨a, b⟩⟩
  let e : augmentedJoinInputFixedRight K ⋙ (evaluation _ _).obj (op (a, b)) ≅
      (evaluation _ _).obj (op a) ⋙ tensorRight (K.obj (op b)) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  exact preservesColimitsOfShape_of_natIso e.symm

/-- Joining with a fixed right factor preserves connected colimits of simplicial sets. -/
theorem simplicialJoinFixedRight_preservesConnectedColimits
    (J : Type*) [Category* J] [Small.{u} J] [IsConnected J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinFixedRight K) := by
  let T := terminalAugmentation.{u}
  let P := augmentedJoinInputFixedRight (T.obj K)
  let W := (Functor.whiskeringLeft _ _ (Type u)).obj restrictOrd
  let : PreservesColimitsOfShape J T := terminalAugmentation_preservesConnectedColimits J
  let : PreservesColimitsOfShape J P := augmentedJoinInputFixedRight_preservesColimits J _
  let e : simplicialJoinFixedRight K ≅ T ⋙ P ⋙ augmentedOrdinalSum.lan ⋙ W :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro X Y f
      change W.map (augmentedOrdinalSum.lan.map
        (combinedBlockMap f (𝟙 K))) ≫ 𝟙 _ =
          𝟙 _ ≫ W.map (augmentedOrdinalSum.lan.map (P.map (T.map f)))
      rw [Category.comp_id, Category.id_comp]
      dsimp only [combinedBlockMap]
      rw [CategoryTheory.Functor.map_id]
      rfl)
  exact preservesColimitsOfShape_of_natIso e.symm

private abbrev leftBlock :=
  (AugmentedSimplexCategory.inclusion.prod'
    ((Functor.const SimplexCategory).obj (WithInitial.star : AugmentedSimplexCategory))).op

private abbrev rightBlock :=
  (((Functor.const SimplexCategory).obj (WithInitial.star : AugmentedSimplexCategory)).prod'
    AugmentedSimplexCategory.inclusion).op

private abbrev augmentedRightBlock :=
  (((Functor.const AugmentedSimplexCategory).obj (WithInitial.star : AugmentedSimplexCategory)).prod'
    (𝟭 AugmentedSimplexCategory)).op

private abbrev ordinaryJoinUnit (X Y : SSet.{u}) :=
  augmentedOrdinalSum.lanUnit.app (augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y))

/-- Include the first factor by adjoining the empty ordinal on the right. -/
def simplicialJoinInl (X Y : SSet.{u}) : X ⟶ simplicialJoin X Y :=
  let into : X ⟶ leftBlock ⋙ augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y) :=
    { app := fun _ ↦ ↾fun x ↦ (x, PUnit.unit)
      naturality := by intros; rfl }
  into ≫ Functor.whiskerLeft leftBlock (ordinaryJoinUnit X Y)

/-- Include the second factor by adjoining the empty ordinal on the left. -/
def simplicialJoinInr (X Y : SSet.{u}) : Y ⟶ simplicialJoin X Y :=
  let into : Y ⟶ rightBlock ⋙ augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y) :=
    { app := fun _ ↦ ↾fun y ↦ (PUnit.unit, y)
      naturality := by intros; rfl }
  into ≫ Functor.whiskerLeft rightBlock (ordinaryJoinUnit X Y)

/-- Inclusion of the first factor commutes with the join of two maps. -/
theorem simplicialJoinInl_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      f ≫ simplicialJoinInl X' Y' := by
  ext d x
  exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (augmentedOrdinalSum.lanUnit.naturality (combinedBlockMap f g)).symm
      (leftBlock.obj d))
    (x, PUnit.unit))

/-- Inclusion of the second factor commutes with the join of two maps. -/
theorem simplicialJoinInr_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInr X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      g ≫ simplicialJoinInr X' Y' := by
  ext d y
  exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (augmentedOrdinalSum.lanUnit.naturality (combinedBlockMap f g)).symm
      (rightBlock.obj d))
    (PUnit.unit, y))

private theorem initial_has_no_simplex {E : SSet.{u}} (hE : IsInitial E)
    (d : SimplexCategoryᵒᵖ) (x : E.obj d) : False :=
  PEmpty.elim ((hE.to ((Functor.const _).obj PEmpty)).app d x)

private theorem tensorMap_left_empty {a b : AugmentedSimplexCategory} (f : a ⟶ b) :
    (tensor AugmentedSimplexCategory).map (𝟙 WithInitial.star ×ₘ f) = f := by
  cases a <;> cases b <;> first | rfl | cases f

private def emptyJoinProjection {E K : SSet.{u}} (hE : IsInitial E) :
    augmentedJoinInput (terminalAugmentation.obj E) (terminalAugmentation.obj K) ⟶
      augmentedOrdinalSum ⋙ terminalAugmentation.obj K where
  app := by
    rintro ⟨⟨a, b⟩⟩
    cases a with
    | star => exact ↾fun p ↦ p.2
    | of d => exact ↾fun p ↦ (initial_has_no_simplex hE (op d) p.1).elim
  naturality := by
    rintro ⟨⟨a, b⟩⟩ ⟨⟨a', b'⟩⟩ f
    apply ConcreteCategory.hom_ext
    intro x
    cases a with
    | of d => exact (initial_has_no_simplex hE (op d) x.1).elim
    | star =>
      cases a' with
      | of d => exact (initial_has_no_simplex hE (op d) ((augmentedJoinInput
          (terminalAugmentation.obj E) (terminalAugmentation.obj K)).map f x).1).elim
      | star =>
        have h : augmentedOrdinalSum.map f = f.unop.2.op := by
          apply congrArg Quiver.Hom.op
          exact (congrArg (tensor AugmentedSimplexCategory).map (show f.unop =
            𝟙 WithInitial.star ×ₘ f.unop.2 from Prod.ext (Subsingleton.elim _ _) rfl)).trans
            (tensorMap_left_empty f.unop.2)
        change (terminalAugmentation.obj K).map f.unop.2.op x.2 =
          (terminalAugmentation.obj K).map (augmentedOrdinalSum.map f) x.2
        exact congrArg (fun m ↦ (terminalAugmentation.obj K).map m x.2) h.symm

private def augmentedJoinInr (E K : SSet.{u}) :
    terminalAugmentation.obj K ⟶
      augmentedJoinBifunctor.obj (terminalAugmentation.obj E, terminalAugmentation.obj K) where
  app d := ↾fun y ↦ (ordinaryJoinUnit E K).app (augmentedRightBlock.obj d) (PUnit.unit, y)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro y
    have h := (ordinaryJoinUnit E K).naturality (augmentedRightBlock.map f)
    have hf : augmentedOrdinalSum.map (augmentedRightBlock.map f) = f := by
      exact congrArg Quiver.Hom.op (tensorMap_left_empty f.unop)
    have h' := ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X) h (PUnit.unit, y)
    change (ordinaryJoinUnit E K).app (augmentedRightBlock.obj e)
        (PUnit.unit, (terminalAugmentation.obj K).map f y) =
          (augmentedJoinBifunctor.obj (terminalAugmentation.obj E, terminalAugmentation.obj K)).map
            (augmentedOrdinalSum.map (augmentedRightBlock.map f))
            ((ordinaryJoinUnit E K).app (augmentedRightBlock.obj d) (PUnit.unit, y)) at h'
    rw [hf] at h'
    exact h'

/-- Joining an initial simplicial set on the left leaves the canonical right factor. -/
def simplicialJoinLeftUnitIso {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    K ≅ simplicialJoin E K := by
  let F := augmentedJoinInput (terminalAugmentation.obj E) (terminalAugmentation.obj K)
  let L := augmentedOrdinalSum
  let G := terminalAugmentation.obj K
  let η := L.lanUnit.app F
  let back := (L.lan.obj F).descOfIsLeftKanExtension η G (emptyJoinProjection hE)
  have back_fac (d) : η.app d ≫ back.app (L.obj d) = (emptyJoinProjection hE).app d :=
    (L.lan.obj F).descOfIsLeftKanExtension_fac_app η G _ d
  let e : G ≅ L.lan.obj F :=
    { hom := augmentedJoinInr E K
      inv := back
      hom_inv_id := by
        ext d y
        have h := ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X)
          (back_fac (augmentedRightBlock.obj d)) (PUnit.unit, y)
        change back.app d (η.app (augmentedRightBlock.obj d) (PUnit.unit, y)) = y at h ⊢
        exact h
      inv_hom_id := by
        apply (L.lan.obj F).hom_ext_of_isLeftKanExtension η
        ext ⟨⟨a, b⟩⟩ x
        cases a with
        | of d => exact (initial_has_no_simplex hE (op d) x.1).elim
        | star =>
          obtain ⟨⟨⟩, y⟩ := x
          have h := ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X)
            (back_fac (op (WithInitial.star, b))) (PUnit.unit, y)
          change back.app (op b) (η.app (op (WithInitial.star, b)) (PUnit.unit, y)) = y at h
          change (augmentedJoinInr E K).app (op b)
              (back.app (op b) (η.app (op (WithInitial.star, b)) (PUnit.unit, y))) = _
          rw [h]
          rfl }
  exact Functor.isoWhiskerLeft restrictOrd e

/-- The forward map of the left-unit isomorphism is the canonical right inclusion. -/
@[simp]
theorem simplicialJoinLeftUnitIso_hom {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    (simplicialJoinLeftUnitIso hE K).hom = simplicialJoinInr E K := by
  ext d x
  rfl

private def representableAtEmpty (p : SimplexCategory) :
    IsTerminal ((uliftYoneda.{u}.obj (WithInitial.of p)).obj
      (op (WithInitial.star : AugmentedSimplexCategory))) := by
  refine IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ ULift.up (WithInitial.starInitial.to _)) ?_
  intro T f
  ext x
  apply ULift.ext
  exact WithInitial.starInitial.hom_ext _ _

private def augmentedRepresentable (p : SimplexCategory) :
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ≅ uliftYoneda.{u}.obj (WithInitial.of p) := by
  refine NatIso.ofComponents ?_ ?_
  · rintro ⟨d⟩
    cases d with
    | of d => exact Iso.refl _
    | star => exact Types.isTerminalPUnit.uniqueUpToIso (representableAtEmpty p)
  · rintro ⟨d⟩ ⟨e⟩ f
    cases e with
    | star => exact (representableAtEmpty p).hom_ext _ _
    | of e =>
      cases d with
      | star => cases f.unop
      | of d => rfl

private def pairRepresentable (p q : AugmentedSimplexCategory) :
    augmentedJoinInput (uliftYoneda.{u}.obj p) (uliftYoneda.{u}.obj q) ≅
      uliftYoneda.{u}.obj (p, q) :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso ((Equiv.prodCongr Equiv.ulift Equiv.ulift).trans Equiv.ulift.symm))
    (fun _ ↦ rfl)

private def joinInputRepresentable (p q : SimplexCategory) :
    augmentedJoinInput (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p))
      (terminalAugmentation.obj (SSet.stdSimplex.obj q)) ≅
    uliftYoneda.{u}.obj
      ((WithInitial.of p, WithInitial.of q) : AugmentedSimplexCategory × AugmentedSimplexCategory) :=
  Functor.isoWhiskerLeft pairOppositeFunctor
    ((externalProductBifunctor _ _ _).mapIso ((augmentedRepresentable p).prod (augmentedRepresentable q))) ≪≫
    pairRepresentable _ _

private abbrev ordinalTensor := tensor AugmentedSimplexCategory

private def joinedRepresentable (p q : SimplexCategory) :
    augmentedJoinBifunctor.{u}.obj (terminalAugmentation.obj (SSet.stdSimplex.obj p),
      terminalAugmentation.obj (SSet.stdSimplex.obj q)) ≅
    uliftYoneda.{u}.obj (WithInitial.of p ⊗ WithInitial.of q) :=
  augmentedOrdinalSum.lan.mapIso (joinInputRepresentable p q) ≪≫
    (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} ordinalTensor).symm.app
      (WithInitial.of p, WithInitial.of q)

private theorem augmentedRepresentable_naturality {p p' : SimplexCategory} (f : p ⟶ p') :
    terminalAugmentation.{u}.map (SSet.stdSimplex.map f) ≫ (augmentedRepresentable p').hom =
      (augmentedRepresentable p).hom ≫ uliftYoneda.map (AugmentedSimplexCategory.inclusion.map f) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨d⟩ := d
  cases d with
  | star =>
    apply ULift.ext
    exact WithInitial.starInitial.hom_ext _ _
  | of d => rfl

private theorem joinInputRepresentable_naturality {p q p' q' : SimplexCategory}
    (f : p ⟶ p') (g : q ⟶ q') :
    combinedBlockMap (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.map g) ≫
        (joinInputRepresentable p' q').hom =
      (joinInputRepresentable p q).hom ≫ uliftYoneda.map
        (AugmentedSimplexCategory.inclusion.map f ×ₘ AugmentedSimplexCategory.inclusion.map g) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (augmentedRepresentable_naturality.{u} f) (op d.unop.1)) x)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (augmentedRepresentable_naturality.{u} g) (op d.unop.2)) y)

private theorem joinedRepresentable_naturality {p q p' q' : SimplexCategory}
    (f : p ⟶ p') (g : q ⟶ q') :
    augmentedOrdinalSum.lan.map (combinedBlockMap (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.map g)) ≫
        (joinedRepresentable p' q').hom =
      (joinedRepresentable p q).hom ≫ uliftYoneda.map
        (ordinalTensor.map
          (AugmentedSimplexCategory.inclusion.map f ×ₘ AugmentedSimplexCategory.inclusion.map g)) := by
  let k : ((WithInitial.of p, WithInitial.of q) : AugmentedSimplexCategory × AugmentedSimplexCategory) ⟶
      ((WithInitial.of p', WithInitial.of q') : AugmentedSimplexCategory × AugmentedSimplexCategory) :=
    AugmentedSimplexCategory.inclusion.map f ×ₘ AugmentedSimplexCategory.inclusion.map g
  let j := (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} ordinalTensor).inv
  change augmentedOrdinalSum.lan.map
      (combinedBlockMap (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.map g)) ≫
        (augmentedOrdinalSum.lan.map (joinInputRepresentable p' q').hom ≫ j.app _) =
      (augmentedOrdinalSum.lan.map (joinInputRepresentable p q).hom ≫ j.app _) ≫
        uliftYoneda.map (ordinalTensor.map k)
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, joinInputRepresentable_naturality]
  change augmentedOrdinalSum.lan.map ((joinInputRepresentable p q).hom ≫ uliftYoneda.map k) ≫
      j.app _ = (augmentedOrdinalSum.lan.map (joinInputRepresentable p q).hom ≫ j.app _) ≫
        uliftYoneda.map (ordinalTensor.map k)
  rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun h ↦ augmentedOrdinalSum.lan.map (joinInputRepresentable p q).hom ≫ h)
    (j.naturality k)

private theorem representableUnit (s : AugmentedSimplexCategory × AugmentedSimplexCategory) :
    augmentedOrdinalSum.lanUnit.app (uliftYoneda.{u}.obj s) ≫
        Functor.whiskerLeft augmentedOrdinalSum
          ((Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} ordinalTensor).inv.app s) =
      uliftYonedaMap.{u} ordinalTensor s := by
  apply uliftYonedaEquiv.injective
  change _ = ULift.up (ordinalTensor.map (𝟙 s))
  rw [CategoryTheory.Functor.map_id ordinalTensor]
  exact Presheaf.compULiftYonedaIsoULiftYonedaCompLan_inv_app_app_apply_eq_id.{u} ordinalTensor s

private theorem joinedRepresentable_unit (p q : ℕ) :
    ordinaryJoinUnit (Δ[p] : SSet.{u}) Δ[q] ≫
        Functor.whiskerLeft augmentedOrdinalSum (joinedRepresentable ⦋p⦌ ⦋q⦌).hom =
      (joinInputRepresentable ⦋p⦌ ⦋q⦌).hom ≫
        uliftYonedaMap.{u} ordinalTensor (WithInitial.of ⦋p⦌, WithInitial.of ⦋q⦌) := by
  let k := (joinInputRepresentable.{u} ⦋p⦌ ⦋q⦌).hom
  have h :
      ordinaryJoinUnit (Δ[p] : SSet.{u}) Δ[q] ≫
        Functor.whiskerLeft augmentedOrdinalSum (augmentedOrdinalSum.lan.map k) =
      k ≫ augmentedOrdinalSum.lanUnit.app (uliftYoneda.{u}.obj (WithInitial.of ⦋p⦌, WithInitial.of ⦋q⦌)) :=
    (augmentedOrdinalSum.lanUnit.naturality k).symm
  change ordinaryJoinUnit (Δ[p] : SSet.{u}) Δ[q] ≫
    Functor.whiskerLeft augmentedOrdinalSum (augmentedOrdinalSum.lan.map k ≫
      (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} ordinalTensor).inv.app
        (WithInitial.of ⦋p⦌, WithInitial.of ⦋q⦌)) = _
  rw [Functor.whiskerLeft_comp, ← Category.assoc, h, Category.assoc, representableUnit]

/-- The join of two nonempty standard simplices is their ordered sum. -/
def simplicialJoinStdIso (p q : ℕ) :
    simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ≅ Δ[p + q + 1] :=
  Functor.isoWhiskerLeft restrictOrd (joinedRepresentable ⦋p⦌ ⦋q⦌)

/-- The comparison with ordered sum intertwines the two simplex operators. -/
theorem simplicialJoinStdIso_naturality {p q p' q' : ℕ}
    (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    simplicialJoinBifunctor.{u}.map (SSet.stdSimplex.map f ×ₘ SSet.stdSimplex.map g) ≫
        (simplicialJoinStdIso p' q').hom =
      (simplicialJoinStdIso p q).hom ≫ SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f g) := by
  exact congrArg (Functor.whiskerLeft restrictOrd) (joinedRepresentable_naturality.{u} f g)

/-- The canonical first inclusion is the first block of the ordered sum. -/
theorem simplicialJoinStdIso_inl (p q : ℕ) :
    simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  have unitAt := congrArg (fun k ↦ k.app (leftBlock.obj d) (z, PUnit.unit))
    (joinedRepresentable_unit.{u} p q)
  refine unitAt.trans ?_
  apply ULift.ext
  let f : WithInitial.of d.unop ⟶ WithInitial.of ⦋p⦌ := SSet.stdSimplex.objEquiv z
  let g : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋q⦌ :=
    WithInitial.starInitial.to _
  change (f ⊗ₘ g) = f ≫ AugmentedSimplexCategory.inl _ _
  have h : AugmentedSimplexCategory.inl (WithInitial.of d.unop) WithInitial.star =
      𝟙 (WithInitial.of d.unop ⊗ WithInitial.star) := by
    simp [AugmentedSimplexCategory.inl, AugmentedSimplexCategory.whiskerLeft_id_star]
    rfl
  have naturality := AugmentedSimplexCategory.inl_comp_tensorHom f g
  rw [h] at naturality
  exact (Category.id_comp (f ⊗ₘ g)).symm.trans naturality

/-- The canonical second inclusion is the second block of the ordered sum. -/
theorem simplicialJoinStdIso_inr (p q : ℕ) :
    simplicialJoinInr (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  have unitAt := congrArg (fun k ↦ k.app (rightBlock.obj d) (PUnit.unit, z))
    (joinedRepresentable_unit.{u} p q)
  refine unitAt.trans ?_
  apply ULift.ext
  let f : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋p⦌ :=
    WithInitial.starInitial.to _
  let g : WithInitial.of d.unop ⟶ WithInitial.of ⦋q⦌ := SSet.stdSimplex.objEquiv z
  change (f ⊗ₘ g) = g ≫ AugmentedSimplexCategory.inr _ _
  have h : AugmentedSimplexCategory.inr WithInitial.star (WithInitial.of d.unop) =
      𝟙 (WithInitial.star ⊗ WithInitial.of d.unop) := by
    simp [AugmentedSimplexCategory.inr]
    rfl
  have naturality := AugmentedSimplexCategory.inr_comp_tensorHom f g
  rw [h] at naturality
  exact (Category.id_comp (f ⊗ₘ g)).symm.trans naturality

end

end HigherToposTheory
