module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import Mathlib.CategoryTheory.Yoneda

/-!
# Simplicial sets as a simplicial model category

The Cartesian product and the internal hom are tensors and cotensors for the enrichment of
simplicial sets over themselves, and they are compatible with the Kan–Quillen model structure.
The Cartesian monoidal model is
[HTT Example A.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869), April 2017,
printed p. 851. This gives an actual `SimplicialTensorCotensor` to which theorems on simplicial
model categories apply.

The two enriched universal properties hold in every braided closed monoidal category. They
are checked on maps out of a test object `L`, after transposing twice.
-/

public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MonoidalCategory
open MonoidalClosed MorphismProperty Opposite SSet

universe u v

namespace HigherToposTheory

noncomputable section

section Closed

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

private theorem isIso_of_twice_uncurry {A K M X : V} (D : V → V)
    (φ : M ⟶ (ihom K).obj ((ihom A).obj X))
    (r : ∀ L : V, D L ≅ A ⊗ K ⊗ L) (t : ∀ L : V, (L ⟶ M) ≃ (D L ⟶ X))
    (h : ∀ (L : V) (g : L ⟶ M), uncurry (uncurry (g ≫ φ)) = (r L).inv ≫ t L g) : IsIso φ := by
  apply isIso_of_yoneda_map_bijective
  intro L
  let e : (L ⟶ (ihom K).obj ((ihom A).obj X)) ≃ (A ⊗ K ⊗ L ⟶ X) :=
    ((ihom.adjunction K).homEquiv L _).symm.trans ((ihom.adjunction A).homEquiv _ X).symm
  have he : (fun g : L ⟶ M ↦ g ≫ φ) =
      ((t L).trans (((r L).homCongr (Iso.refl X)).trans e.symm)) := by
    funext g
    apply e.injective
    refine Eq.trans ?_ (e.apply_symm_apply _).symm
    refine (h L g).trans ?_
    rw [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [he]
  exact Equiv.bijective _

private theorem whiskerLeft_comp_ev (A B X K : V) (a : K ⟶ (ihom A).obj B) :
    A ◁ ((a ⊗ₘ 𝟙 ((ihom B).obj X)) ≫ MonoidalClosed.comp A B X) ≫ (ihom.ev A).app X =
      (α_ A K _).inv ≫ uncurry a ▷ _ ≫ (ihom.ev B).app X := by
  rw [← uncurry_eq, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq, tensorHom_id,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, uncurry_eq]

private theorem isIso_tensorComparison (A X K : V) :
    IsIso (curry ((curry (𝟙 (A ⊗ K)) ⊗ₘ 𝟙 ((ihom (A ⊗ K)).obj X)) ≫
      MonoidalClosed.comp A (A ⊗ K) X)) := by
  refine isIso_of_twice_uncurry (fun L ↦ (A ⊗ K) ⊗ L) _ (fun L ↦ α_ A K L)
    (fun L ↦ ((ihom.adjunction (A ⊗ K)).homEquiv L X).symm) (fun L g ↦ ?_)
  change _ = _ ≫ uncurry g
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_eq, whiskerLeft_comp_ev,
    uncurry_curry, id_whiskerRight, Category.id_comp, associator_inv_naturality_right_assoc,
    uncurry_eq]

private theorem uncurry_whisker_comp {A B X K L : V} (a : L ⟶ (ihom A).obj B)
    (c : K ⟶ (ihom B).obj X) :
    uncurry (a ▷ K ≫ _ ◁ c ≫ MonoidalClosed.comp A B X) =
      (α_ A L K).inv ≫ uncurry a ▷ K ≫ B ◁ c ≫ (ihom.ev B).app X := by
  rw [← tensorHom_def_assoc, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_right_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
    whisker_exchange_assoc]
  rfl

private theorem curry_whiskerRight {A B K X : V} (i : A ⟶ B) (g : B ⊗ K ⟶ X) :
    curry (i ▷ K ≫ g) = curry g ≫ (pre i).app X := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry]

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

variable (V) in
/-- The tensor–hom adjunction, with the enriched mapping objects of `V` as right adjoint. -/
private def selfTensorHom : curriedTensor V ⊣₂ eHomFunctor V V :=
  ParametrizedAdjunction.mk'
    (fun A ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun K X ↦ (ihom.adjunction A).homEquiv K X
        homEquiv_naturality_left_symm := (ihom.adjunction A).homEquiv_naturality_left_symm
        homEquiv_naturality_right := fun f g ↦
          ((ihom.adjunction A).homEquiv_naturality_right f g).trans
            (congrArg (_ ≫ ·) (enrichedOrdinaryCategorySelf_eHomWhiskerLeft V A g).symm) })
    (by
      intro A B i K X g
      rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      exact (curry_whiskerRight i g).trans
        (congrArg (_ ≫ ·) (enrichedOrdinaryCategorySelf_eHomWhiskerRight V i X).symm))

private theorem selfTensorHom_homEquiv {A K X : V} (g : A ⊗ K ⟶ X) :
    (selfTensorHom V).homEquiv g = curry g :=
  congrFun (congrArg (fun e : (A ⊗ K ⟶ X) ≃ (K ⟶ (ihom A).obj X) ↦ (e : _ → _))
    (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) K) X)) g

private theorem isIso_selfTensor (A X K : V) :
    IsIso (curry ((((selfTensorHom V).adj A).unit.app K ⊗ₘ
      𝟙 (EnrichedCategory.Hom (((curriedTensor V).obj A).obj K) X : V)) ≫
        eComp V A (((curriedTensor V).obj A).obj K) X)) :=
  isIso_tensorComparison A X K

variable [BraidedCategory V]

private theorem isIso_cotensorComparison (X Y K : V) :
    IsIso (curry ((β_ K ((ihom X).obj ((ihom K).obj Y))).hom ≫
      (ihom X).obj ((ihom K).obj Y) ◁
        curry ((β_ ((ihom K).obj Y) K).hom ≫ uncurry (𝟙 ((ihom K).obj Y))) ≫
          MonoidalClosed.comp X ((ihom K).obj Y) Y)) := by
  refine isIso_of_twice_uncurry (fun L ↦ K ⊗ X ⊗ L) _
    (fun L ↦ (whiskerLeftIso X (β_ K L) ≪≫ (α_ X L K).symm ≪≫ β_ (X ⊗ L) K).symm)
    (fun L ↦ ((ihom.adjunction X).homEquiv L _).symm.trans
      ((ihom.adjunction K).homEquiv _ Y).symm) (fun L g ↦ ?_)
  change _ = _ ≫ uncurry (uncurry g)
  rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
    uncurry_natural_left, uncurry_whisker_comp, ← uncurry_eq, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, Category.comp_id]
  simp

/-- Maps out of `X ⊗ K` correspond to maps into the internal hom out of `K`. -/
private def tensorRightAdjunction (K : V) : tensorRight K ⊣ ihom K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        ((β_ X K).homCongr (Iso.refl Y)).trans ((ihom.adjunction K).homEquiv X Y)
      homEquiv_naturality_left_symm := by
        intro X X' Y f g
        change (β_ X K).hom ≫ uncurry (f ≫ g) ≫ 𝟙 _ = f ▷ K ≫ (β_ X' K).hom ≫ uncurry g ≫ 𝟙 _
        rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc, Category.assoc]
      homEquiv_naturality_right := by
        intro X Y Y' f g
        change curry ((β_ X K).inv ≫ (f ≫ g) ≫ 𝟙 _) = curry ((β_ X K).inv ≫ f ≫ 𝟙 _) ≫ _
        rw [Category.comp_id, Category.comp_id, ← curry_natural_right, Category.assoc] }

private theorem tensorRightAdjunction_naturality {K L X Y : V} (k : K ⟶ L) (g : X ⊗ L ⟶ Y) :
    (tensorRightAdjunction K).homEquiv X Y (X ◁ k ≫ g) =
      (tensorRightAdjunction L).homEquiv X Y g ≫ (pre k).app Y := by
  rw [tensorRightAdjunction, tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
    Adjunction.mkOfHomEquiv_homEquiv]
  change curry ((β_ X K).inv ≫ (X ◁ k ≫ g) ≫ 𝟙 _) = curry ((β_ X L).inv ≫ g ≫ 𝟙 _) ≫ _
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry, Category.comp_id, Category.comp_id,
    ← BraidedCategory.braiding_inv_naturality_left_assoc]

variable (V) in
/-- The internal hom, as a cotensor for the enrichment of `V` over itself. -/
private def selfTensorCotensor : (curriedTensor V).flip ⊣₂ internalHom :=
  ParametrizedAdjunction.mk' (fun K ↦ tensorRightAdjunction K)
    (fun k _ _ g ↦ tensorRightAdjunction_naturality k g)

private theorem isIso_selfCotensor (X Y K : V) :
    IsIso (curry ((β_ K (EnrichedCategory.Hom X ((internalHom.obj (op K)).obj Y) : V)).hom ≫
      (EnrichedCategory.Hom X ((internalHom.obj (op K)).obj Y) : V) ◁
        (selfTensorHom V).homEquiv (((selfTensorCotensor V).adj K).counit.app Y) ≫
          eComp V X ((internalHom.obj (op K)).obj Y) Y)) := by
  rw [selfTensorHom_homEquiv]
  have h : ((selfTensorCotensor V).adj K).counit.app Y =
      (β_ ((ihom K).obj Y) K).hom ≫ uncurry (𝟙 ((ihom K).obj Y)) :=
    congrArg ((β_ ((ihom K).obj Y) K).hom ≫ ·) (Category.comp_id _)
  rw [h]
  exact isIso_cotensorComparison X Y K

end Closed

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf kanQuillenModelCategory

/-- The Cartesian product and the internal hom of simplicial sets, as tensors and cotensors for the
enrichment of simplicial sets over themselves. -/
def simplicialSetTensorCotensor : letI := enrichedOrdinaryCategorySelf SSet.{u}
    SimplicialTensorCotensor (C := SSet.{u}) where
  tensor := curriedTensor SSet.{u}
  cotensor := internalHom
  tensorHom := selfTensorHom SSet.{u}
  tensorCotensor := selfTensorCotensor SSet.{u}
  isIso_tensor A X K := isIso_selfTensor A X K
  isIso_cotensor X Y K := isIso_selfCotensor X Y K

/-- Simplicial sets form a simplicial model category for the Kan–Quillen model structure and the
enrichment over themselves. -/
theorem simplicialSetTensorCotensor_isModelCompatible :
    letI := enrichedOrdinaryCategorySelf SSet.{u}
    (simplicialSetTensorCotensor.{u}).IsModelCompatible := by
  refine ⟨fun A B K L i j hi hj ↦ ?_, fun A B K L i j hi hj ht ↦ ?_⟩
  · exact (kanQuillen_cartesian_pushoutProduct _ hi
      ((SSet.modelCategoryQuillen.cofibration_iff j).2 hj)).1
  · refine (kanQuillen_cartesian_pushoutProduct _ hi
      ((SSet.modelCategoryQuillen.cofibration_iff j).2 hj)).2 (ht.imp id fun h ↦ ?_)
    exact (weakEquivalence_iff j).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 h).2

end

end HigherToposTheory
