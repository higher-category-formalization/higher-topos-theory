module

public import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
public import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise

import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import all LeanFormalizations.Quasicategories.JoinCutIndex

/-!
# Comparison with the shared simplicial join

The original Book construction and the [shared join](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/SimplicialJoin.lean)
both implement the ordered cuts of HTT Definition 1.2.8.1 (April 9, 2017,
printed p. 40, PDF p. 58). The Book takes the opposite of the product
before the left Kan extension. Keima Akasaka's shared construction takes
the product of opposites. Reindexing the Kan extension unit along the
product equivalence gives the natural comparison. It preserves the two
inclusions and every canonical cut leg.
-/

public section

open CategoryTheory Opposite MonoidalCategory
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace HigherToposTheory

noncomputable section

private abbrev productOpposite :=
  prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory

private def reindexedJoinUnit (X Y : AugmentedSSet.{u}) :
    augmentedJoinInput X Y ⟶
      augmentedOrdinalSum ⋙ LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (X, Y) :=
  CategoryTheory.Functor.whiskerLeft productOpposite.functor
    (LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app (X ⊠ Y))

private theorem isLeftKanExtension_reindexedJoinUnit (X Y : AugmentedSSet.{u}) :
    (LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (X, Y)).IsLeftKanExtension
      (reindexedJoinUnit X Y) := by
  let F := LeanFormalizations.Quasicategories.augmentedOrdinalSum
  let B := LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (X, Y)
  let α : (X ⊠ Y) ⟶ F ⋙ B := F.lanUnit.app (X ⊠ Y)
  have h : B.IsLeftKanExtension α :=
    (LeanFormalizations.Quasicategories.augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  have : (𝟭 AugmentedSimplexCategoryᵒᵖ).IsEquivalence := inferInstance
  exact (CategoryTheory.Functor.isLeftKanExtension_iff_precomp_equivalence
    (reindexedJoinUnit X Y) α
    (G := productOpposite.functor) (G' := 𝟭 _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
      ext d x
      simp [reindexedJoinUnit, α, CategoryTheory.Functor.associator, CategoryTheory.Functor.whiskerRight]
      let c := productOpposite.functor.obj d
      change α.app c x = B.map (𝟙 (F.obj c)) (α.app c x)
      rw [B.map_id]
      rfl)).1 h

/-- The two augmented joins at a pair of augmented simplicial sets. -/
def augmentedJoinComparison (X Y : AugmentedSSet.{u}) :
    augmentedJoinBifunctor.obj (X, Y) ≅
      LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (X, Y) :=
  letI := isLeftKanExtension_reindexedJoinUnit X Y
  letI : (augmentedJoinBifunctor.obj (X, Y)).IsLeftKanExtension
      (augmentedOrdinalSum.lanUnit.app (augmentedJoinInput X Y)) :=
    (augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  (augmentedJoinBifunctor.obj (X, Y)).leftKanExtensionUnique
    (augmentedOrdinalSum.lanUnit.app (augmentedJoinInput X Y)) _ (reindexedJoinUnit X Y)

/-- The comparison intertwines the two Kan extension units after reindexing. -/
theorem augmentedJoinComparison_unit (X Y : AugmentedSSet.{u}) :
    augmentedOrdinalSum.lanUnit.app (augmentedJoinInput X Y) ≫
      CategoryTheory.Functor.whiskerLeft augmentedOrdinalSum (augmentedJoinComparison X Y).hom =
        CategoryTheory.Functor.whiskerLeft
          (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).functor
          (LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app (X ⊠ Y)) := by
  let := isLeftKanExtension_reindexedJoinUnit X Y
  let : (augmentedJoinBifunctor.obj (X, Y)).IsLeftKanExtension
      (augmentedOrdinalSum.lanUnit.app (augmentedJoinInput X Y)) :=
    (augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  simp only [augmentedJoinComparison, CategoryTheory.Functor.leftKanExtensionUnique,
    CategoryTheory.Functor.leftKanExtensionUniqueOfIso, Iso.refl_hom, Category.id_comp]
  exact CategoryTheory.Functor.descOfIsLeftKanExtension_fac _ _ _ _

private theorem augmentedJoinComparison_naturality
    {X Y X' Y' : AugmentedSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    augmentedJoinBifunctor.map (f ×ₘ g) ≫ (augmentedJoinComparison X' Y').hom =
      (augmentedJoinComparison X Y).hom ≫
        LeanFormalizations.Quasicategories.augmentedJoinBifunctor.map (f ×ₘ g) := by
  let L := augmentedOrdinalSum
  let α := L.lanUnit.app (augmentedJoinInput X Y)
  let α' := L.lanUnit.app (augmentedJoinInput X' Y')
  let β := reindexedJoinUnit X Y
  let β' := reindexedJoinUnit X' Y'
  let F := externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ (Type u)
  let m := F.map (f ×ₘ g)
  let wm := CategoryTheory.Functor.whiskerLeft productOpposite.functor m
  let : (augmentedJoinBifunctor.obj (X, Y)).IsLeftKanExtension α :=
    (augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  apply (augmentedJoinBifunctor.obj (X, Y)).hom_ext_of_isLeftKanExtension α
  have h₁ : wm ≫ α' = α ≫
      CategoryTheory.Functor.whiskerLeft L (augmentedJoinBifunctor.map (f ×ₘ g)) :=
    L.lanUnit.naturality wm
  have h₂ : wm ≫ β' = β ≫ CategoryTheory.Functor.whiskerLeft L
      (LeanFormalizations.Quasicategories.augmentedJoinBifunctor.map (f ×ₘ g)) := by
    exact congrArg (CategoryTheory.Functor.whiskerLeft productOpposite.functor)
      (LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.naturality m)
  rw [CategoryTheory.Functor.whiskerLeft_comp, CategoryTheory.Functor.whiskerLeft_comp]
  let hX := CategoryTheory.Functor.whiskerLeft L (augmentedJoinComparison X Y).hom
  let hX' := CategoryTheory.Functor.whiskerLeft L (augmentedJoinComparison X' Y').hom
  let b := CategoryTheory.Functor.whiskerLeft L (augmentedJoinBifunctor.map (f ×ₘ g))
  let a := CategoryTheory.Functor.whiskerLeft L
    (LeanFormalizations.Quasicategories.augmentedJoinBifunctor.map (f ×ₘ g))
  have hU : α ≫ hX = β := augmentedJoinComparison_unit X Y
  have hU' : α' ≫ hX' = β' := augmentedJoinComparison_unit X' Y'
  change α ≫ b ≫ hX' = α ≫ hX ≫ a
  calc
    _ = (α ≫ b) ≫ hX' := (Category.assoc _ _ _).symm
    _ = wm ≫ β' := (congrArg (· ≫ hX') h₁.symm).trans
      ((Category.assoc wm α' hX').trans (congrArg (wm ≫ ·) hU'))
    _ = β ≫ a := h₂
    _ = (α ≫ hX) ≫ a := congrArg (· ≫ a) hU.symm
    _ = _ := Category.assoc _ _ _

/-- The augmented comparison is natural in both inputs. -/
def augmentedJoinBifunctorComparison : augmentedJoinBifunctor.{u} ≅
    LeanFormalizations.Quasicategories.augmentedJoinBifunctor.{u} :=
  NatIso.ofComponents (fun xy ↦ augmentedJoinComparison xy.1 xy.2)
    (fun f ↦ augmentedJoinComparison_naturality f.1 f.2)

/-- The comparison restricts to the ordinary joins of simplicial sets. -/
def simplicialJoinBifunctorComparison : LegacyJoin.simplicialJoinBifunctor.{u} ≅
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u} :=
  CategoryTheory.Functor.isoWhiskerRight
    (CategoryTheory.Functor.isoWhiskerLeft (terminalAugmentation.prod terminalAugmentation)
      augmentedJoinBifunctorComparison)
    ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op)

/-- The comparison preserves the actual first inclusion. -/
theorem simplicialJoinComparison_inl (X Y : SSet.{u}) :
    LegacyJoin.simplicialJoinInl X Y ≫ simplicialJoinBifunctorComparison.hom.app (X, Y) =
      LeanFormalizations.Quasicategories.simplicialJoinInl X Y := by
  ext d x
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (congr_app (augmentedJoinComparison_unit (terminalAugmentation.obj X)
      (terminalAugmentation.obj Y)) (op (WithInitial.of d.unop, WithInitial.star))) (x, PUnit.unit)

/-- The comparison preserves the actual second inclusion. -/
theorem simplicialJoinComparison_inr (X Y : SSet.{u}) :
    LegacyJoin.simplicialJoinInr X Y ≫ simplicialJoinBifunctorComparison.hom.app (X, Y) =
      LeanFormalizations.Quasicategories.simplicialJoinInr X Y := by
  ext d y
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (congr_app (augmentedJoinComparison_unit (terminalAugmentation.obj X)
      (terminalAugmentation.obj Y)) (op (WithInitial.star, WithInitial.of d.unop))) (PUnit.unit, y)

/-- The same cut index, counted using the length of the ordinary simplex. -/
def simplicialJoinSharedCutIndex (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) : Fin (d.unop.len + 2) :=
  Fin.cast (by rfl) k

/-- Both models attach the same pair of augmented input values to a cut. -/
theorem simplicialJoinCutTerms_eq_shared (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
    simplicialJoinCutTerms X Y d k = LeanFormalizations.Quasicategories.simplicialJoinCutTerms
      X Y d (simplicialJoinSharedCutIndex d k) := by
  rfl

/-- The two degreewise equivalences send each cut and its augmented values
to the same simplex under the comparison. This includes either empty block. -/
theorem simplicialJoinComparison_degreeEquiv_mk (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) (z : simplicialJoinCutTerms X Y d k) :
    (simplicialJoinBifunctorComparison.hom.app (X, Y)).app d (LegacyJoin.simplicialJoinDegreeEquiv X Y d ⟨k, z⟩) =
      LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d
        ⟨simplicialJoinSharedCutIndex d k, cast (simplicialJoinCutTerms_eq_shared X Y d k) z⟩ := by
  have hBook := LegacyJoin.simplicialJoinDegreeEquiv_mk X Y d k z
  have hLib := LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk X Y d
    (simplicialJoinSharedCutIndex d k) (cast (simplicialJoinCutTerms_eq_shared X Y d k) z)
  let D : AugmentedSimplexCategory := WithInitial.of d.unop
  let j := (augmentedJoinCutIndex D).obj ⟨k⟩
  let U := terminalAugmentation.obj X
  let V := terminalAugmentation.obj Y
  let α := augmentedOrdinalSum.lanUnit.app (augmentedJoinInput U V)
  let β := reindexedJoinUnit U V
  let J := augmentedJoinBifunctor.obj (U, V)
  let J' := LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (U, V)
  let η := (augmentedJoinComparison U V).hom
  have hu : α.app j.left ≫ η.app (augmentedOrdinalSum.obj j.left) = β.app j.left :=
    congr_app (augmentedJoinComparison_unit U V) j.left
  have hc : (α.app j.left ≫ J.map j.hom) ≫ η.app (op D) =
      β.app j.left ≫ J'.map j.hom := calc
    _ = α.app j.left ≫ (J.map j.hom ≫ η.app (op D)) := Category.assoc _ _ _
    _ = α.app j.left ≫ (η.app _ ≫ J'.map j.hom) :=
      congrArg (α.app j.left ≫ ·) (η.naturality j.hom)
    _ = (α.app j.left ≫ η.app _) ≫ J'.map j.hom := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ J'.map j.hom) hu
  exact (congrArg (fun v ↦ (simplicialJoinBifunctorComparison.hom.app (X, Y)).app d v)
    hBook).trans ((ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) hc z).trans hLib.symm)

end

end HigherToposTheory
