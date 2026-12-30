module

public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCore
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

import HigherToposTheory.Chapter1.PerfectModelRecognition

/-!
# Cartesian monoidal structure and strong Cartesian comparison for continuous presheaves

For an ordinary `κ`-locally presentable category `C` in universe `w`, the enlarged continuous
presheaf category `(isContinuous.{w, max (w + 1) v} C κ).FullSubcategory` from
`PresentableUniverseCore` is locally `Cardinal.lift.{max (w + 1) v} κ`-presentable, hence complete
at all `(max (w + 1) v)`-small shapes (in particular all `w`-small shapes, all finite limits, and
all finite products).

We construct:
1. The actual `CartesianMonoidalCategory` (hence `MonoidalCategory`), `BraidedCategory`, and
   `SymmetricCategory` structures on `(isContinuous.{w, max (w + 1) v} C κ).FullSubcategory` via
   `CartesianMonoidalCategory.ofHasFiniteProducts` (`ofChosenFiniteProducts` on chosen terminal and
   binary-product cones). Because their universe parameter `max (w + 1) v` is non-injective under
   typeclass unification at specialized universes (such as `w = 0, v = 0`, where `max 1 0 = 1`),
   they are provided as `@[instance_reducible]` definitions and also exposed as `scoped instance`s
   under `HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances`.
2. Preservation of all limits that exist in both `C` and `(isContinuous.{w, v} C κ).FullSubcategory`
   by `toContinuousPresheaves.{w, v} C κ`—using only full faithfulness and the strong generator
   `inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ`—giving `PreservesLimitsOfSize.{w, w}`,
   `PreservesFiniteLimits`, and `PreservesFiniteProducts`.
3. For any `CartesianMonoidalCategory` structures on `C` and `(isContinuous.{w, v} C κ).FullSubcategory`,
   the canonical strong Cartesian monoidal (`Functor.Monoidal`) and (when braided/symmetric) braided
   (`Functor.Braided`) structures on `toContinuousPresheaves.{w, v} C κ`, together with explicit
   terminal and binary-product comparison isomorphisms and projection/pairing/braiding identities.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory.PresentableUniverseCore

namespace HigherToposTheory.PresentableUniverseCartesian

universe w v u u' v'

noncomputable section

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-! ### General limit preservation of `toContinuousPresheaves` -/

/-- Whenever a diagram `D : J ⥤ C` admits limits in both `C` and
`(isContinuous.{w, v} C κ).FullSubcategory`, the ordinary comparison functor
`toContinuousPresheaves.{w, v} C κ` preserves its limit. -/
theorem preservesLimit_toContinuousPresheaves {J : Type u'} [Category.{v'} J]
    (D : J ⥤ C) [HasLimit D]
    [HasLimit (D ⋙ toContinuousPresheaves.{w, v} C κ)] :
    PreservesLimit D (toContinuousPresheaves.{w, v} C κ) := by
  let F := toContinuousPresheaves.{w, v} C κ
  let ff := fullyFaithful_toContinuousPresheaves.{w, v} C κ
  let k : F.obj (limit D) ⟶ limit (D ⋙ F) := limit.post D F
  have hbij (X : C) : Function.Bijective (fun f : F.obj X ⟶ F.obj (limit D) ↦ f ≫ k) := by
    constructor
    · intro f g e
      apply ff.homEquiv.symm.injective
      apply limit.hom_ext
      intro i
      apply ff.map_injective
      have hi := congrArg (fun l ↦ l ≫ limit.π (D ⋙ F) i) e
      simpa only [Functor.map_comp, Functor.FullyFaithful.homEquiv_symm_apply,
        Functor.FullyFaithful.map_preimage, Category.assoc, k, limit.post_π] using hi
    · intro f
      let c : Cone D :=
        { pt := X
          π :=
            { app := fun i ↦ ff.preimage (f ≫ limit.π (D ⋙ F) i)
              naturality := by
                intro i j e
                apply ff.map_injective
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                  Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc]
                exact congrArg (f ≫ ·) (limit.w (D ⋙ F) e).symm } }
      refine ⟨F.map (limit.lift D c), ?_⟩
      apply limit.hom_ext
      intro i
      rw [Category.assoc, limit.post_π, ← F.map_comp, limit.lift_π]
      exact ff.map_preimage _
  have hgen := isStrongGenerator_coreImage.{w, v} C κ
  have : Mono k := (hgen.isSeparating.mono_iff k).2 (by
    rintro _ ⟨A⟩
    exact (hbij ((inclusion C κ).obj A)).1)
  have : IsIso k := hgen.isIso_of_mono k (by
    rintro _ ⟨A⟩
    exact (hbij ((inclusion C κ).obj A)).2)
  exact preservesLimit_of_isIso_post (F := D) (G := F)

/-- Whenever both `C` and `(isContinuous.{w, v} C κ).FullSubcategory` have limits of shape `J`,
`toContinuousPresheaves.{w, v} C κ` preserves limits of shape `J`. -/
theorem preservesLimitsOfShape_toContinuousPresheaves (J : Type u') [Category.{v'} J]
    [HasLimitsOfShape J C]
    [HasLimitsOfShape J (isContinuous.{w, v} C κ).FullSubcategory] :
    PreservesLimitsOfShape J (toContinuousPresheaves.{w, v} C κ) where
  preservesLimit {D} := preservesLimit_toContinuousPresheaves.{w, v} C κ D

/-- Whenever `(isContinuous.{w, v} C κ).FullSubcategory` has finite limits, the comparison functor
`toContinuousPresheaves.{w, v} C κ` preserves all finite limits. -/
instance preservesFiniteLimits_toContinuousPresheaves
    [HasFiniteLimits (isContinuous.{w, v} C κ).FullSubcategory] :
    PreservesFiniteLimits (toContinuousPresheaves.{w, v} C κ) := by
  let : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  let : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0, w, w} _
  let : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize _
  exact { preservesFiniteLimits := fun J _ _ ↦
    preservesLimitsOfShape_toContinuousPresheaves.{w, v} C κ J }

/-- Whenever `(isContinuous.{w, v} C κ).FullSubcategory` has finite products, the comparison
functor `toContinuousPresheaves.{w, v} C κ` preserves all finite products. -/
instance preservesFiniteProducts_toContinuousPresheaves
    [HasFiniteProducts (isContinuous.{w, v} C κ).FullSubcategory] :
    PreservesFiniteProducts (toContinuousPresheaves.{w, v} C κ) := by
  let : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  let : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0, w, w} _
  let : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact { preserves := fun n ↦
    preservesLimitsOfShape_toContinuousPresheaves.{w, v} C κ (Discrete (Fin n)) }

/-! ### Completeness and Cartesian/symmetric monoidal structure on the enlarged target -/

/-- The enlarged continuous presheaf category is locally presentable in universe `max (w + 1) v`. -/
theorem isLocallyPresentable_continuousPresheaves :
    IsLocallyPresentable.{max (w + 1) v}
      (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  exact ⟨Cardinal.lift.{max (w + 1) v} κ, inferInstance,
    isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ⟩

/-- The enlarged continuous presheaf category has all `(max (w + 1) v)`-small limits. -/
theorem hasLimitsOfSize_continuousPresheaves :
    HasLimitsOfSize.{max (w + 1) v, max (w + 1) v}
      (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory := by
  let := isLocallyPresentable_continuousPresheaves.{w, v} C κ
  exact hasLimitsOfSize_of_isLocallyPresentable

/-- The enlarged continuous presheaf category has all original-universe `w`-small limits. -/
theorem hasLimitsOfSize_small_continuousPresheaves :
    HasLimitsOfSize.{w, w}
      (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory := by
  let := hasLimitsOfSize_continuousPresheaves.{w, v} C κ
  exact hasLimitsOfSizeShrink.{w, w, max (w + 1) v, max (w + 1) v} _

/-- The enlarged continuous presheaf category has all finite limits. -/
theorem hasFiniteLimits_continuousPresheaves :
    HasFiniteLimits (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory := by
  let := hasLimitsOfSize_continuousPresheaves.{w, v} C κ
  let : HasLimitsOfSize.{0, 0} (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
    hasLimitsOfSizeShrink.{0, 0, max (w + 1) v, max (w + 1) v} _
  exact hasFiniteLimits_of_hasLimitsOfSize _

/-- The enlarged continuous presheaf category has all finite products. -/
theorem hasFiniteProducts_continuousPresheaves :
    HasFiniteProducts (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory := by
  let := hasLimitsOfSize_continuousPresheaves.{w, v} C κ
  let : HasLimitsOfSize.{0, 0} (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
    hasLimitsOfSizeShrink.{0, 0, max (w + 1) v, max (w + 1) v} _
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- The actual Cartesian monoidal structure (and hence `MonoidalCategory` structure) on the
enlarged continuous presheaf category, built via `CartesianMonoidalCategory.ofHasFiniteProducts`
(`ofChosenFiniteProducts` on chosen terminal and binary-product cones). -/
@[instance_reducible]
def cartesianMonoidalCategory_continuousPresheaves :
    CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  letI := hasFiniteProducts_continuousPresheaves.{w, v} C κ
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- The canonical braided structure on the enlarged continuous presheaf category induced by its
Cartesian monoidal structure. -/
@[instance_reducible]
def braidedCategory_continuousPresheaves :
    letI := cartesianMonoidalCategory_continuousPresheaves.{w, v} C κ
    BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  letI := cartesianMonoidalCategory_continuousPresheaves.{w, v} C κ
  .ofCartesianMonoidalCategory

/-- The canonical symmetric monoidal structure on the enlarged continuous presheaf category. -/
@[instance_reducible]
def symmetricCategory_continuousPresheaves :
    letI := cartesianMonoidalCategory_continuousPresheaves.{w, v} C κ
    SymmetricCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  letI := cartesianMonoidalCategory_continuousPresheaves.{w, v} C κ
  letI := braidedCategory_continuousPresheaves.{w, v} C κ
  CartesianMonoidalCategory.toSymmetricCategory

/-! Opt-in `scoped instance`s for the symbolic enlarged universe `max (w + 1) v`. -/
namespace EnlargedInstances

scoped instance instHasFiniteLimits_continuousPresheaves :
    HasFiniteLimits (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  hasFiniteLimits_continuousPresheaves.{w, v} C κ

scoped instance instHasFiniteProducts_continuousPresheaves :
    HasFiniteProducts (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  hasFiniteProducts_continuousPresheaves.{w, v} C κ

scoped instance instCartesianMonoidalCategory_continuousPresheaves :
    CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  cartesianMonoidalCategory_continuousPresheaves.{w, v} C κ

scoped instance instBraidedCategory_continuousPresheaves :
    BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  braidedCategory_continuousPresheaves.{w, v} C κ

scoped instance instSymmetricCategory_continuousPresheaves :
    SymmetricCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
  symmetricCategory_continuousPresheaves.{w, v} C κ

end EnlargedInstances

/-- The ordinary comparison functor preserves all original-universe `w`-small limits. -/
theorem preservesLimitsOfSize_toContinuousPresheaves :
    PreservesLimitsOfSize.{w, w} (toContinuousPresheaves.{w, max (w + 1) v} C κ) := by
  let : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  let : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{w, w} (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory :=
    hasLimitsOfSize_small_continuousPresheaves.{w, v} C κ
  exact { preservesLimitsOfShape := fun {J} _ ↦
    preservesLimitsOfShape_toContinuousPresheaves.{w, max (w + 1) v} C κ J }

/-! ### Strong Cartesian monoidal structure on `toContinuousPresheaves` -/

section StrongCartesianComparison

variable [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory (isContinuous.{w, v} C κ).FullSubcategory]

/-- For any Cartesian monoidal structures on `C` and `(isContinuous.{w, v} C κ).FullSubcategory`,
the ordinary comparison functor `toContinuousPresheaves.{w, v} C κ` is canonically strong monoidal
(`Functor.Monoidal`). -/
instance monoidal_toContinuousPresheaves :
    (toContinuousPresheaves.{w, v} C κ).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- Uniqueness of the monoidal structure on `toContinuousPresheaves.{w, v} C κ`. -/
theorem monoidal_toContinuousPresheaves_unique
    (M : (toContinuousPresheaves.{w, v} C κ).Monoidal) :
    M = monoidal_toContinuousPresheaves.{w, v} C κ :=
  Subsingleton.elim _ _

/-- When `C` and `(isContinuous.{w, v} C κ).FullSubcategory` are braided (in particular symmetric),
`toContinuousPresheaves.{w, v} C κ` is canonically a braided strong monoidal functor. -/
instance braided_toContinuousPresheaves
    [BraidedCategory C] [BraidedCategory (isContinuous.{w, v} C κ).FullSubcategory] :
    (toContinuousPresheaves.{w, v} C κ).Braided :=
  Functor.Braided.ofChosenFiniteProducts _

/-- Uniqueness of the braided monoidal structure on `toContinuousPresheaves.{w, v} C κ`. -/
theorem braided_toContinuousPresheaves_unique
    [BraidedCategory C] [BraidedCategory (isContinuous.{w, v} C κ).FullSubcategory]
    (B : (toContinuousPresheaves.{w, v} C κ).Braided) :
    B = braided_toContinuousPresheaves.{w, v} C κ :=
  Subsingleton.elim _ _

/-- The terminal comparison morphism of `toContinuousPresheaves.{w, v} C κ` is an isomorphism. -/
theorem isIso_terminalComparison_toContinuousPresheaves :
    IsIso (CartesianMonoidalCategory.terminalComparison
      (toContinuousPresheaves.{w, v} C κ)) :=
  inferInstance

/-- The binary-product comparison morphism of `toContinuousPresheaves.{w, v} C κ` is an
isomorphism for every pair of objects `X, Y : C`. -/
theorem isIso_prodComparison_toContinuousPresheaves (X Y : C) :
    IsIso (CartesianMonoidalCategory.prodComparison
      (toContinuousPresheaves.{w, v} C κ) X Y) :=
  inferInstance

/-- The lax unit morphism `ε` of `toContinuousPresheaves.{w, v} C κ` is an isomorphism. -/
theorem isIso_ε_toContinuousPresheaves :
    IsIso (Functor.LaxMonoidal.ε (toContinuousPresheaves.{w, v} C κ)) :=
  inferInstance

/-- The lax tensor morphism `μ` of `toContinuousPresheaves.{w, v} C κ` is an isomorphism. -/
theorem isIso_μ_toContinuousPresheaves (X Y : C) :
    IsIso (Functor.LaxMonoidal.μ (toContinuousPresheaves.{w, v} C κ) X Y) :=
  inferInstance

/-- The strong monoidal unit comparison isomorphism
`𝟙_ (isContinuous C κ).FullSubcategory ≅ (toContinuousPresheaves C κ).obj (𝟙_ C)`. -/
def unitComparison_toContinuousPresheaves :
    (𝟙_ (isContinuous.{w, v} C κ).FullSubcategory) ≅
      (toContinuousPresheaves.{w, v} C κ).obj (𝟙_ C) :=
  Functor.Monoidal.εIso (toContinuousPresheaves.{w, v} C κ)

/-- The strong monoidal binary-product comparison isomorphism `J X ⊗ J Y ≅ J (X ⊗ Y)` for
`J = toContinuousPresheaves.{w, v} C κ`. -/
def tensorComparison_toContinuousPresheaves (X Y : C) :
    ((toContinuousPresheaves.{w, v} C κ).obj X ⊗
        (toContinuousPresheaves.{w, v} C κ).obj Y) ≅
      (toContinuousPresheaves.{w, v} C κ).obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (toContinuousPresheaves.{w, v} C κ) X Y

@[reassoc]
theorem tensorComparison_toContinuousPresheaves_hom_fst (X Y : C) :
    (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).hom ≫
        (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.fst X Y) =
      CartesianMonoidalCategory.fst _ _ :=
  Functor.Monoidal.μ_fst (toContinuousPresheaves.{w, v} C κ) X Y

@[reassoc]
theorem tensorComparison_toContinuousPresheaves_hom_snd (X Y : C) :
    (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).hom ≫
        (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.snd X Y) =
      CartesianMonoidalCategory.snd _ _ :=
  Functor.Monoidal.μ_snd (toContinuousPresheaves.{w, v} C κ) X Y

@[reassoc]
theorem tensorComparison_toContinuousPresheaves_inv_fst (X Y : C) :
    (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).inv ≫
        CartesianMonoidalCategory.fst _ _ =
      (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.fst X Y) :=
  Functor.OplaxMonoidal.δ_fst (toContinuousPresheaves.{w, v} C κ) X Y

@[reassoc]
theorem tensorComparison_toContinuousPresheaves_inv_snd (X Y : C) :
    (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).inv ≫
        CartesianMonoidalCategory.snd _ _ =
      (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.snd X Y) :=
  Functor.OplaxMonoidal.δ_snd (toContinuousPresheaves.{w, v} C κ) X Y

@[reassoc]
theorem lift_tensorComparison_toContinuousPresheaves_hom {Z X Y : C}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    CartesianMonoidalCategory.lift
        ((toContinuousPresheaves.{w, v} C κ).map f)
        ((toContinuousPresheaves.{w, v} C κ).map g) ≫
      (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).hom =
      (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.lift f g) :=
  Functor.Monoidal.lift_μ (toContinuousPresheaves.{w, v} C κ) f g

@[reassoc]
theorem map_lift_tensorComparison_toContinuousPresheaves_inv {Z X Y : C}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.lift f g) ≫
      (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).inv =
      CartesianMonoidalCategory.lift
        ((toContinuousPresheaves.{w, v} C κ).map f)
        ((toContinuousPresheaves.{w, v} C κ).map g) :=
  Functor.OplaxMonoidal.lift_δ (toContinuousPresheaves.{w, v} C κ) f g

@[reassoc]
theorem toUnit_unitComparison_toContinuousPresheaves_hom (X : C) :
    CartesianMonoidalCategory.toUnit ((toContinuousPresheaves.{w, v} C κ).obj X) ≫
      (unitComparison_toContinuousPresheaves.{w, v} C κ).hom =
      (toContinuousPresheaves.{w, v} C κ).map (CartesianMonoidalCategory.toUnit X) :=
  Functor.Monoidal.toUnit_ε (toContinuousPresheaves.{w, v} C κ) X

@[reassoc]
theorem braiding_tensorComparison_toContinuousPresheaves_hom
    [BraidedCategory C] [BraidedCategory (isContinuous.{w, v} C κ).FullSubcategory]
    (X Y : C) :
    (tensorComparison_toContinuousPresheaves.{w, v} C κ X Y).hom ≫
        (toContinuousPresheaves.{w, v} C κ).map (β_ X Y).hom =
      (β_ ((toContinuousPresheaves.{w, v} C κ).obj X)
          ((toContinuousPresheaves.{w, v} C κ).obj Y)).hom ≫
        (tensorComparison_toContinuousPresheaves.{w, v} C κ Y X).hom :=
  Functor.LaxBraided.braided (F := toContinuousPresheaves.{w, v} C κ) X Y

end StrongCartesianComparison

end

end HigherToposTheory.PresentableUniverseCartesian
