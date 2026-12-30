module

public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter6.LeftFibrationUniqueness

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedMappingSpaces
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-! Maps and base change of coefficient cotensors. -/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

private local instance instOpFunctorIsEquivCoeff : SSet.opFunctor.{v}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

private local instance instMarkedCorePreservesLimitsCoeff :
    PreservesLimits MarkedSSet.markedCoreFunctor.{v} :=
  MarkedSSet.sharpCoreAdjunction.rightAdjoint_preservesLimits

/-! ### Functoriality and fiber identification of `MarkedSSet.coefficientProjection` -/

section CoefficientFunctoriality

variable {S : SSet.{v}}

private theorem pre_comp_app {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (MonoidalClosed.pre (f ≫ g)).app W =
      (MonoidalClosed.pre g).app W ≫ (MonoidalClosed.pre f).app W := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, whisker_exchange, Category.assoc,
    show Y ◁ (MonoidalClosed.pre g).app W ≫ (ihom.ev Y).app W =
      MonoidalClosed.uncurry ((MonoidalClosed.pre g).app W) from rfl,
    MonoidalClosed.uncurry_pre, ← Category.assoc, comp_whiskerRight]

/-- Contravariant functoriality of `MarkedSSet.coefficientCotensor` in the coefficient `C`. -/
def coefficientCotensorPre {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂) (Z : MarkedSSetOver S) :
    MarkedSSet.coefficientCotensor C₂ Z ⟶ MarkedSSet.coefficientCotensor C₁ Z :=
  Over.homMk
    (pullback.lift
      (pullback.fst _ _ ≫ (MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, ← (MonoidalClosed.pre (MarkedSSet.flat.map k)).naturality Z.hom,
          ← Category.assoc, pullback.condition, Category.assoc]
        congr 1))
    (pullback.lift_snd _ _ _)

theorem coefficientCotensorPre_left_fst {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂) (Z : MarkedSSetOver S) :
    (coefficientCotensorPre k Z).left ≫
        pullback.fst ((ihom (MarkedSSet.flat.obj C₁)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C₁) (MarkedSSet.sharp.obj S))) =
      pullback.fst ((ihom (MarkedSSet.flat.obj C₂)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C₂) (MarkedSSet.sharp.obj S))) ≫
        (MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left :=
  pullback.lift_fst _ _ _

theorem coefficientCotensorPre_left_snd {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂) (Z : MarkedSSetOver S) :
    (coefficientCotensorPre k Z).left ≫
        pullback.snd ((ihom (MarkedSSet.flat.obj C₁)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C₁) (MarkedSSet.sharp.obj S))) =
      pullback.snd ((ihom (MarkedSSet.flat.obj C₂)).map Z.hom)
        (curry (snd (MarkedSSet.flat.obj C₂) (MarkedSSet.sharp.obj S))) :=
  pullback.lift_snd _ _ _

/-- Contravariant functoriality of `MarkedSSet.coefficientProjection` in the coefficient `C`. -/
def coefficientProjectionPre {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂) (Z : MarkedSSetOver S) :
    Over.mk (MarkedSSet.coefficientProjection C₂ Z) ⟶
      Over.mk (MarkedSSet.coefficientProjection C₁ Z) :=
  Over.homMk
    (MarkedSSet.markedCoreMap (coefficientCotensorPre k Z).left)
    (by
      change (MarkedSSet.markedCoreMap (coefficientCotensorPre k Z).left) ≫
          (MarkedSSet.markedCore _).ι ≫ _ =
        (MarkedSSet.markedCore _).ι ≫ _
      rw [MarkedSSet.markedCoreMap_ι_assoc]
      exact congrArg ((MarkedSSet.markedCore _).ι ≫ ·)
        (congrArg MarkedSSet.Hom.hom (Over.w (coefficientCotensorPre k Z))))

theorem coefficientProjectionPre_left_ι {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂) (Z : MarkedSSetOver S) :
    (coefficientProjectionPre k Z).left ≫ (MarkedSSet.markedCore _).ι =
      (MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPre k Z).left.hom :=
  MarkedSSet.markedCoreMap_ι (coefficientCotensorPre k Z).left

theorem rightFibrations_coefficientProjectionPre {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂)
    (Z : MarkedSSetOver S)
    (h : MarkedSSet.markedAnodyne.rlp (coefficientCotensorPre k Z).left) :
    rightFibrations (coefficientProjectionPre k Z).left :=
  MarkedSSet.rightFibrations_markedCoreMap h

theorem coefficientProjectionPre_id (C : SSet.{v}) (Z : MarkedSSetOver S) :
    coefficientProjectionPre (𝟙 C) Z = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (MarkedSSet.markedCore _).ι).1
  change MarkedSSet.markedCoreMap (coefficientCotensorPre (𝟙 C) Z).left ≫ _ =
    𝟙 _ ≫ (MarkedSSet.markedCore _).ι
  rw [MarkedSSet.markedCoreMap_ι, Category.id_comp]
  have hid : (coefficientCotensorPre (𝟙 C) Z).left = 𝟙 _ := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.id_comp]
      have hflat : MarkedSSet.flat.map (𝟙 C) = 𝟙 (MarkedSSet.flat.obj C) :=
        MarkedSSet.flat.map_id C
      rw [hflat]
      have hpre : (MonoidalClosed.pre (𝟙 (MarkedSSet.flat.obj C))).app Z.left = 𝟙 _ := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre, id_whiskerRight, Category.id_comp,
          MonoidalClosed.uncurry_id_eq_ev]
      rw [hpre, Category.comp_id]
    · simp [coefficientCotensorPre]
  rw [hid]
  exact Category.comp_id _

theorem coefficientProjectionPre_comp {C₁ C₂ C₃ : SSet.{v}} (k₁ : C₁ ⟶ C₂) (k₂ : C₂ ⟶ C₃)
    (Z : MarkedSSetOver S) :
    coefficientProjectionPre (k₁ ≫ k₂) Z =
      coefficientProjectionPre k₂ Z ≫ coefficientProjectionPre k₁ Z := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (MarkedSSet.markedCore _).ι).1
  change MarkedSSet.markedCoreMap (coefficientCotensorPre (k₁ ≫ k₂) Z).left ≫ _ =
    (MarkedSSet.markedCoreMap (coefficientCotensorPre k₂ Z).left ≫
      MarkedSSet.markedCoreMap (coefficientCotensorPre k₁ Z).left) ≫ _
  rw [MarkedSSet.markedCoreMap_ι, Category.assoc, MarkedSSet.markedCoreMap_ι,
    MarkedSSet.markedCoreMap_ι_assoc]
  have hcomp : (coefficientCotensorPre (k₁ ≫ k₂) Z).left =
      (coefficientCotensorPre k₂ Z).left ≫ (coefficientCotensorPre k₁ Z).left := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
        (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        MarkedSSet.flat.map_comp, pre_comp_app, Category.assoc]
    · simp [coefficientCotensorPre]
  rw [hcomp]
  rfl

/-- Covariant functoriality of `MarkedSSet.coefficientCotensor` in the marked fibration `Z`. -/
def coefficientCotensorPost (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    MarkedSSet.coefficientCotensor C Z₁ ⟶ MarkedSSet.coefficientCotensor C Z₂ :=
  Over.homMk
    (pullback.lift
      (pullback.fst _ _ ≫ (ihom (MarkedSSet.flat.obj C)).map f.left)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, ← Functor.map_comp, Over.w f, pullback.condition]))
    (pullback.lift_snd _ _ _)

theorem coefficientCotensorPost_left_fst (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    (coefficientCotensorPost C f).left ≫
        pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) =
      pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) ≫
        (ihom (MarkedSSet.flat.obj C)).map f.left :=
  pullback.lift_fst _ _ _

theorem coefficientCotensorPost_left_snd (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    (coefficientCotensorPost C f).left ≫
        pullback.snd ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) =
      pullback.snd ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom)
        (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) :=
  pullback.lift_snd _ _ _

/-- Covariant functoriality of `MarkedSSet.coefficientProjection` in the marked fibration `Z`. -/
def coefficientProjectionPost (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    Over.mk (MarkedSSet.coefficientProjection C Z₁) ⟶
      Over.mk (MarkedSSet.coefficientProjection C Z₂) :=
  Over.homMk
    (MarkedSSet.markedCoreMap (coefficientCotensorPost C f).left)
    (by
      change (MarkedSSet.markedCoreMap (coefficientCotensorPost C f).left) ≫
          (MarkedSSet.markedCore _).ι ≫ _ =
        (MarkedSSet.markedCore _).ι ≫ _
      rw [MarkedSSet.markedCoreMap_ι_assoc]
      exact congrArg ((MarkedSSet.markedCore _).ι ≫ ·)
        (congrArg MarkedSSet.Hom.hom (Over.w (coefficientCotensorPost C f))))

theorem coefficientProjectionPost_left_ι (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    (coefficientProjectionPost C f).left ≫ (MarkedSSet.markedCore _).ι =
      (MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPost C f).left.hom :=
  MarkedSSet.markedCoreMap_ι (coefficientCotensorPost C f).left

theorem rightFibrations_coefficientProjectionPost (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S}
    (f : Z₁ ⟶ Z₂)
    (h : MarkedSSet.markedAnodyne.rlp (coefficientCotensorPost C f).left) :
    rightFibrations (coefficientProjectionPost C f).left :=
  MarkedSSet.rightFibrations_markedCoreMap h

theorem coefficientProjectionPost_left_ι_fst (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S}
    (f : Z₁ ⟶ Z₂) :
    (coefficientProjectionPost C f).left ≫ (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom =
      (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom ≫
        ((ihom (MarkedSSet.flat.obj C)).map f.left).hom := by
  change (MarkedSSet.markedCoreMap (coefficientCotensorPost C f).left ≫
      (MarkedSSet.markedCore _).ι) ≫ _ = _
  rw [MarkedSSet.markedCoreMap_ι, Category.assoc]
  congr 1
  exact congrArg MarkedSSet.Hom.hom
    (show (coefficientCotensorPost C f).left ≫
        pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) =
        pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) ≫
          (ihom (MarkedSSet.flat.obj C)).map f.left from
      pullback.lift_fst _ _ _)

theorem coefficientProjectionPre_post_comm {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂)
    {Z₁ Z₂ : MarkedSSetOver S} (f : Z₁ ⟶ Z₂) :
    coefficientProjectionPre k Z₁ ≫ coefficientProjectionPost C₁ f =
      coefficientProjectionPost C₂ f ≫ coefficientProjectionPre k Z₂ := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (MarkedSSet.markedCore _).ι).1
  change (MarkedSSet.markedCoreMap _ ≫ MarkedSSet.markedCoreMap _) ≫ _ =
    (MarkedSSet.markedCoreMap _ ≫ MarkedSSet.markedCoreMap _) ≫ _
  rw [Category.assoc, MarkedSSet.markedCoreMap_ι, MarkedSSet.markedCoreMap_ι_assoc,
    Category.assoc, MarkedSSet.markedCoreMap_ι, MarkedSSet.markedCoreMap_ι_assoc]
  have hcomm : (coefficientCotensorPre k Z₁).left ≫ (coefficientCotensorPost C₁ f).left =
      (coefficientCotensorPost C₂ f).left ≫ (coefficientCotensorPre k Z₂).left := by
    apply pullback.hom_ext
    · change ((coefficientCotensorPre k Z₁).left ≫ (coefficientCotensorPost C₁ f).left) ≫
          pullback.fst _ _ =
        ((coefficientCotensorPost C₂ f).left ≫ (coefficientCotensorPre k Z₂).left) ≫
          pullback.fst _ _
      simp only [coefficientCotensorPre, coefficientCotensorPost, Over.homMk_left,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← (MonoidalClosed.pre (MarkedSSet.flat.map k)).naturality f.left]
    · simp [coefficientCotensorPre, coefficientCotensorPost]
  exact congrArg ((MarkedSSet.markedCore _).ι ≫ ·) (congrArg MarkedSSet.Hom.hom hcomm)

/-- Strict base change of `MarkedSSet.coefficientCotensor` along `b : T ⟶ S`. -/
def coefficientCotensorBaseChangeIso {T : SSet.{v}} (C : SSet.{v}) (Z : MarkedSSetOver S)
    (b : T ⟶ S) :
    (Over.pullback (MarkedSSet.sharp.map b)).obj (MarkedSSet.coefficientCotensor C Z) ≅
      MarkedSSet.coefficientCotensor C ((Over.pullback (MarkedSSet.sharp.map b)).obj Z) := by
  let F := ihom (MarkedSSet.flat.obj C)
  let Zb := (Over.pullback (MarkedSSet.sharp.map b)).obj Z
  let cS := curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))
  let cT := curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj T))
  have hc : MarkedSSet.sharp.map b ≫ cS = cT ≫ F.map (MarkedSSet.sharp.map b) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
  let pbFZ := (IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map F
  let toFZb : pullback (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ⟶
      F.obj Zb.left :=
    pbFZ.lift
      (pullback.fst _ _ ≫ pullback.fst (F.map Z.hom) cS)
      (pullback.snd _ _ ≫ cT)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        have hcond : pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ≫
            pullback.snd (F.map Z.hom) cS =
            pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ≫
              MarkedSSet.sharp.map b :=
          pullback.condition
        rw [hcond, Category.assoc, hc, Category.assoc])
  let homL : pullback (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ⟶
      (MarkedSSet.coefficientCotensor C Zb).left :=
    pullback.lift toFZb (pullback.snd _ _) (pbFZ.lift_snd _ _ _)
  let invL : (MarkedSSet.coefficientCotensor C Zb).left ⟶
      pullback (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) :=
    pullback.lift
      (pullback.lift
        (pullback.fst (F.map Zb.hom) cT ≫ F.map (pullback.fst Z.hom (MarkedSSet.sharp.map b)))
        (pullback.snd (F.map Zb.hom) cT ≫ MarkedSSet.sharp.map b)
        (by
          have hZb : Zb.hom ≫ MarkedSSet.sharp.map b =
              pullback.fst Z.hom (MarkedSSet.sharp.map b) ≫ Z.hom :=
            pullback.condition.symm
          rw [Category.assoc, ← F.map_comp, ← hZb, F.map_comp, pullback.condition_assoc,
            Category.assoc, hc]))
      (pullback.snd (F.map Zb.hom) cT)
      (pullback.lift_snd _ _ _)
  refine Over.isoMk { hom := homL, inv := invL, hom_inv_id := ?_, inv_hom_id := ?_ }
    (pullback.lift_snd _ _ _)
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · change (homL ≫ invL) ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
        rw [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
        change (homL ≫ pullback.fst (F.map Zb.hom) cT) ≫ F.map (pullback.fst Z.hom _) = _
        rw [pullback.lift_fst]
        exact pbFZ.lift_fst _ _ _
      · change (homL ≫ invL) ≫ pullback.fst _ _ ≫ pullback.snd _ _ = _
        rw [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp,
          pullback.lift_snd_assoc]
        exact pullback.condition.symm
    · change (homL ≫ invL) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · apply pbFZ.hom_ext
      · change (invL ≫ homL) ≫ pullback.fst (F.map Zb.hom) cT ≫ F.map (pullback.fst _ _) = _
        rw [Category.assoc, pullback.lift_fst_assoc, pbFZ.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_fst, Category.id_comp]
      · change (invL ≫ homL) ≫ pullback.fst (F.map Zb.hom) cT ≫ F.map (pullback.snd _ _) = _
        rw [Category.assoc, pullback.lift_fst_assoc]
        have hsnd : toFZb ≫ F.map (pullback.snd Z.hom (MarkedSSet.sharp.map b)) =
            pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ≫ cT :=
          pbFZ.lift_snd _ _ _
        rw [hsnd, pullback.lift_snd_assoc, Category.id_comp]
        exact pullback.condition.symm
    · change (invL ≫ homL) ≫ pullback.snd (F.map Zb.hom) cT = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

private theorem coefficientCotensorBaseChangeIso_hom_fst {T : SSet.{v}} (C : SSet.{v})
    (Z : MarkedSSetOver S) (b : T ⟶ S) :
    (coefficientCotensorBaseChangeIso C Z b).hom.left ≫
        pullback.fst ((ihom (MarkedSSet.flat.obj C)).map
          ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj T))) ≫
        (ihom (MarkedSSet.flat.obj C)).map (pullback.fst Z.hom (MarkedSSet.sharp.map b)) =
      pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b) ≫
        pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S))) := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
  rw [pullback.lift_fst_assoc]
  exact IsPullback.lift_fst _ _ _ _

/-- Strict base change of `MarkedSSet.coefficientProjection` along `b : T ⟶ S`. -/
def coefficientProjectionBaseChangeIso {T : SSet.{v}} (C : SSet.{v}) (Z : MarkedSSetOver S)
    (b : T ⟶ S) :
    (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection C Z)) ≅
      Over.mk (MarkedSSet.coefficientProjection C ((Over.pullback (MarkedSSet.sharp.map b)).obj Z)) := by
  let G := MarkedSSet.markedCoreFunctor.{v}
  have hCoreSharp (X : SSet.{v}) : MarkedSSet.markedCore (MarkedSSet.sharp.obj X) = ⊤ := by
    ext; simp [MarkedSSet.markedCore]
  let eSharp (X : SSet.{v}) : G.obj (MarkedSSet.sharp.obj X) ≅ X :=
    Subcomplex.eqToIso (hCoreSharp X) ≪≫ Subcomplex.topIso X
  have heSharp_ι (X : SSet.{v}) : (eSharp X).hom = (MarkedSSet.markedCore (MarkedSSet.sharp.obj X)).ι :=
    rfl
  let pbM := (IsPullback.of_hasPullback (MarkedSSet.coefficientCotensor C Z).hom
    (MarkedSSet.sharp.map b)).map G
  have heNat : G.map (MarkedSSet.sharp.map b) ≫ (eSharp S).hom = (eSharp T).hom ≫ b := by
    rw [heSharp_ι, heSharp_ι, MarkedSSet.markedCoreMap_ι]
  have hProjEq : G.map (MarkedSSet.coefficientCotensor C Z).hom ≫ (eSharp S).hom =
      MarkedSSet.coefficientProjection C Z := by
    rw [heSharp_ι, MarkedSSet.markedCoreMap_ι]
  let pbG : IsPullback
      (G.map (pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)))
      (G.map (pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)) ≫
        (eSharp T).hom)
      (MarkedSSet.coefficientProjection C Z) b :=
    IsPullback.of_iso pbM (Iso.refl _) (Iso.refl _) (eSharp T) (eSharp S)
      (by simp) (by simp) (by simpa using hProjEq) (by simpa using heNat)
  let e1 : (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection C Z)) ≅
      Over.mk (G.map (pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)) ≫
        (eSharp T).hom) :=
    Over.isoMk pbG.isoPullback.symm (by
      have h := pbG.isoPullback_hom_snd
      change pbG.isoPullback.inv ≫
        (G.map (pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)) ≫
          (eSharp T).hom) = pullback.snd _ b
      rw [Iso.inv_comp_eq, h])
  let e2 : Over.mk (G.map (pullback.snd (MarkedSSet.coefficientCotensor C Z).hom
        (MarkedSSet.sharp.map b)) ≫ (eSharp T).hom) ≅
      Over.mk (MarkedSSet.coefficientProjection C
        ((Over.pullback (MarkedSSet.sharp.map b)).obj Z)) :=
    Over.isoMk (G.mapIso ((Over.forget _).mapIso (coefficientCotensorBaseChangeIso C Z b))) (by
      change MarkedSSet.markedCoreMap (coefficientCotensorBaseChangeIso C Z b).hom.left ≫
        (MarkedSSet.markedCore _).ι ≫
          (MarkedSSet.coefficientCotensor C ((Over.pullback (MarkedSSet.sharp.map b)).obj Z)).hom.hom =
        MarkedSSet.markedCoreMap _ ≫ (MarkedSSet.markedCore (MarkedSSet.sharp.obj T)).ι
      rw [MarkedSSet.markedCoreMap_ι_assoc, MarkedSSet.markedCoreMap_ι]
      exact congrArg ((MarkedSSet.markedCore _).ι ≫ ·)
        (congrArg MarkedSSet.Hom.hom (Over.w (coefficientCotensorBaseChangeIso C Z b).hom)))
  exact e1 ≪≫ e2

set_option backward.isDefEq.respectTransparency false in
theorem coefficientProjectionBaseChangeIso_hom_fst {T : SSet.{v}} (C : SSet.{v})
    (Z : MarkedSSetOver S) (b : T ⟶ S) :
    ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso C Z b)).hom ≫
        (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map
          ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj T)))).hom ≫
        ((ihom (MarkedSSet.flat.obj C)).map (pullback.fst Z.hom (MarkedSSet.sharp.map b))).hom =
      pullback.fst (MarkedSSet.coefficientProjection C Z) b ≫
        (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom := by
  let G := MarkedSSet.markedCoreFunctor.{v}
  have hCoreSharp (X : SSet.{v}) : MarkedSSet.markedCore (MarkedSSet.sharp.obj X) = ⊤ := by
    ext; simp [MarkedSSet.markedCore]
  let eSharp (X : SSet.{v}) : G.obj (MarkedSSet.sharp.obj X) ≅ X :=
    Subcomplex.eqToIso (hCoreSharp X) ≪≫ Subcomplex.topIso X
  let pbM := (IsPullback.of_hasPullback (MarkedSSet.coefficientCotensor C Z).hom
    (MarkedSSet.sharp.map b)).map G
  let pbG : IsPullback
      (G.map (pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)))
      (G.map (pullback.snd (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)) ≫
        (eSharp T).hom)
      (MarkedSSet.coefficientProjection C Z) b :=
    IsPullback.of_iso pbM (Iso.refl _) (Iso.refl _) (eSharp T) (eSharp S)
      (by simp) (by simp)
      (by simp only [Iso.refl_hom, Category.id_comp]; exact MarkedSSet.markedCoreMap_ι _)
      (by exact MarkedSSet.markedCoreMap_ι _)
  have hDef : ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso C Z b)).hom =
      pbG.isoPullback.inv ≫
        MarkedSSet.markedCoreMap (coefficientCotensorBaseChangeIso C Z b).hom.left := rfl
  rw [hDef, Category.assoc, MarkedSSet.markedCoreMap_ι_assoc]
  have hCot := congrArg MarkedSSet.Hom.hom (coefficientCotensorBaseChangeIso_hom_fst C Z b)
  change (coefficientCotensorBaseChangeIso C Z b).hom.left.hom ≫ _ ≫ _ =
    (pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)).hom ≫
      (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
        (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom at hCot
  rw [hCot, ← MarkedSSet.markedCoreMap_ι_assoc]
  have hInv : pbG.isoPullback.inv ≫
      G.map (pullback.fst (MarkedSSet.coefficientCotensor C Z).hom (MarkedSSet.sharp.map b)) =
      pullback.fst (MarkedSSet.coefficientProjection C Z) b := by
    rw [Iso.inv_comp_eq]
    exact pbG.isoPullback_hom_fst.symm
  exact congrArg (· ≫ (MarkedSSet.markedCore _).ι ≫
    (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom) hInv

end CoefficientFunctoriality

end

end HigherToposTheory.ToposShape
