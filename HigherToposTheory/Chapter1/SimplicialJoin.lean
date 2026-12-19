module

public import LeanFormalizations.Quasicategories.SimplicialJoin
import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Joins of simplicial sets

The ordinary join, its two inclusions and its standard simplex comparison
come from Keima Akasaka's shared implementation of HTT Definition 1.2.8.1
(April 9, 2017, printed p. 40). We keep the Book augmented ordinal sum
and its Kan extension for the comparison of the two indexing conventions.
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

/-- At a nonempty ordinal the augmentation has the original simplices. -/
theorem terminalAugmentation_obj_of (X : SSet.{u}) (d : SimplexCategory) :
    (terminalAugmentation.obj X).obj (op (WithInitial.of d)) = X.obj (op d) := by
  unfold terminalAugmentation augmentationFunctor
  rfl

/-- At a nonempty ordinal the augmented range is the range of the original map. -/
theorem terminalAugmentation_mem_range_of {X Y : SSet.{u}} (f : X ⟶ Y) (d : SimplexCategory)
    (y : (terminalAugmentation.obj Y).obj (op (WithInitial.of d))) :
    y ∈ Set.range ((terminalAugmentation.map f).app (op (WithInitial.of d))) ↔
      cast (terminalAugmentation_obj_of Y d) y ∈ Set.range (f.app (op d)) := by
  unfold terminalAugmentation augmentationFunctor
  exact Iff.rfl

/-- Singleton augmentation preserves monomorphisms. -/
theorem mono_terminalAugmentation_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (terminalAugmentation.map f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨d⟩
  cases d with
  | star =>
    change Mono (𝟙 PUnit.{u + 1})
    infer_instance
  | of d =>
    change Mono (f.app (op d))
    infer_instance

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
@[expose]
def simplicialJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor

/-- The join of two ordinary simplicial sets. -/
abbrev simplicialJoin (X Y : SSet.{u}) := simplicialJoinBifunctor.obj (X, Y)

/-- The ordinary join with the right factor held fixed. -/
abbrev simplicialJoinFixedRight (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  (𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj K) ⋙ simplicialJoinBifunctor

/-- The ordinary join with the left factor held fixed. -/
abbrev simplicialJoinFixedLeft (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  ((Functor.const SSet.{u}).obj K).prod' (𝟭 SSet.{u}) ⋙ simplicialJoinBifunctor

/-- Joining with a fixed right factor preserves connected colimits of simplicial sets. -/
theorem simplicialJoinFixedRight_preservesConnectedColimits
    (J : Type*) [Category* J] [Small.{u} J] [IsConnected J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinFixedRight K) :=
  LeanFormalizations.Quasicategories.simplicialJoinRight_preservesConnectedColimits J K

/-- Joining with a fixed left factor preserves connected colimits of simplicial sets. -/
theorem simplicialJoinFixedLeft_preservesConnectedColimits
    (J : Type*) [Category* J] [Small.{u} J] [IsConnected J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinFixedLeft K) :=
  LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesConnectedColimits J K

/-- Include the first factor by adjoining the empty ordinal on the right. -/
@[expose]
def simplicialJoinInl (X Y : SSet.{u}) : X ⟶ simplicialJoin X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinInl X Y

/-- Include the second factor by adjoining the empty ordinal on the left. -/
@[expose]
def simplicialJoinInr (X Y : SSet.{u}) : Y ⟶ simplicialJoin X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinInr X Y

/-- Inclusion of the first factor commutes with the join of two maps. -/
theorem simplicialJoinInl_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      f ≫ simplicialJoinInl X' Y' :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f g

/-- Inclusion of the second factor commutes with the join of two maps. -/
theorem simplicialJoinInr_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInr X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      g ≫ simplicialJoinInr X' Y' :=
  LeanFormalizations.Quasicategories.simplicialJoinInr_naturality f g

/-- Joining an initial simplicial set on the left leaves the canonical right factor. -/
@[expose]
def simplicialJoinLeftUnitIso {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    K ≅ simplicialJoin E K := by
  let e := (initialIsInitial (C := SSet.{u})).uniqueUpToIso hE
  letI : IsIso (simplicialJoinInr (⊥_ SSet.{u}) K) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial K
  refine @asIso _ _ _ _ (simplicialJoinInr E K) ?_
  have h := simplicialJoinInr_naturality e.hom (𝟙 K)
  rw [Category.id_comp] at h
  rw [← h]
  let : IsIso (e.hom ×ₘ 𝟙 K) := (e.prod (Iso.refl K)).isIso_hom
  infer_instance

/-- The forward map of the left-unit isomorphism is the canonical right inclusion. -/
@[simp]
theorem simplicialJoinLeftUnitIso_hom {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    (simplicialJoinLeftUnitIso hE K).hom = simplicialJoinInr E K := rfl

/-- Joining an initial simplicial set on the right leaves the canonical left factor. -/
@[expose]
def simplicialJoinRightUnitIso {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    K ≅ simplicialJoin K E := by
  let e := (initialIsInitial (C := SSet.{u})).uniqueUpToIso hE
  letI : IsIso (simplicialJoinInl K (⊥_ SSet.{u})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial K
  refine @asIso _ _ _ _ (simplicialJoinInl K E) ?_
  have h := simplicialJoinInl_naturality (𝟙 K) e.hom
  rw [Category.id_comp] at h
  rw [← h]
  let : IsIso (𝟙 K ×ₘ e.hom) := ((Iso.refl K).prod e).isIso_hom
  infer_instance

/-- The forward map of the right-unit isomorphism is the canonical left inclusion. -/
@[simp]
theorem simplicialJoinRightUnitIso_hom {E : SSet.{u}} (hE : IsInitial E) (K : SSet.{u}) :
    (simplicialJoinRightUnitIso hE K).hom = simplicialJoinInl K E := rfl

/-- The join of two nonempty standard simplices is their ordered sum. -/
def simplicialJoinStdIso (p q : ℕ) :
    simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ≅ Δ[p + q + 1] :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso p q

/-- The comparison with ordered sum intertwines the two simplex operators. -/
theorem simplicialJoinStdIso_naturality {p q p' q' : ℕ}
    (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    simplicialJoinBifunctor.{u}.map (SSet.stdSimplex.map f ×ₘ SSet.stdSimplex.map g) ≫
        (simplicialJoinStdIso p' q').hom =
      (simplicialJoinStdIso p q).hom ≫ SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f g) :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality f g

/-- An ordinal map joined with the identity of a point acts on the prefix by the original map. -/
theorem joinPointMap_castSucc {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i.castSucc =
      (f.toOrderHom i).castSucc := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      f ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ at h
  exact congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a i) h

/-- An ordinal map joined with the identity of a point preserves the final vertex. -/
theorem joinPointMap_last {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1)) =
      Fin.last (n + 1) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ at h
  rw [Category.id_comp] at h
  exact congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a 0) h

/-- The canonical first inclusion is the first block of the ordered sum. -/
theorem simplicialJoinStdIso_inl (p q : ℕ) :
    simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl p q

/-- The canonical second inclusion is the second block of the ordered sum. -/
theorem simplicialJoinStdIso_inr (p q : ℕ) :
    simplicialJoinInr (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr p q

/- The original restriction of the Book Kan extension is used only
to state and prove the comparison in SimplicialJoinComparison. -/
namespace LegacyJoin

/-- The ordinary simplicial join, functorial in both factors. -/
@[expose]
def simplicialJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  terminalAugmentation.prod terminalAugmentation ⋙ augmentedJoinBifunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj restrictOrd

/-- The join of two ordinary simplicial sets. -/
abbrev simplicialJoin (X Y : SSet.{u}) := simplicialJoinBifunctor.obj (X, Y)

private abbrev leftBlock :=
  (AugmentedSimplexCategory.inclusion.prod'
    ((Functor.const SimplexCategory).obj (WithInitial.star : AugmentedSimplexCategory))).op

private abbrev rightBlock :=
  (((Functor.const SimplexCategory).obj (WithInitial.star : AugmentedSimplexCategory)).prod'
    AugmentedSimplexCategory.inclusion).op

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

end LegacyJoin

end

end HigherToposTheory
