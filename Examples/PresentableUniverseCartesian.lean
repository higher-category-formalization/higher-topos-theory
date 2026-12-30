module

import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesian
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! Moving witness for the Cartesian monoidal structure and strong Cartesian comparison on the
continuous presheaf enlargement of `Type 0` in `Type 1`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian

namespace HigherToposTheory.Examples.PresentableUniverseCartesian

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

local instance : CartesianMonoidalCategory Enlarged :=
  cartesianMonoidalCategory_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

local instance : BraidedCategory Enlarged :=
  braidedCategory_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

/-- The enlarged continuous presheaf category of `Type 0` carries symmetric Cartesian monoidal
structure and `J` is strong braided monoidal preserving all `0`-small limits. -/
theorem typeEnlargement_monoidal_data :
    Nonempty (SymmetricCategory Enlarged) ∧
      Nonempty J.Monoidal ∧
      Nonempty J.Braided ∧
      PreservesLimitsOfSize.{0, 0} J :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    preservesLimitsOfSize_toContinuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0⟩

/-- Concrete moving witness on `Bool` and `PUnit`:
1. The terminal comparison `𝟙_ Enlarged ≅ J.obj (𝟙_ (Type 0))` is an isomorphism compatible with
   `toUnit`, and `J.obj Bool` receives two distinct points from `𝟙_ Enlarged`.
2. The binary-product comparison `J.obj Bool ⊗ J.obj Bool ≅ J.obj (Bool ⊗ Bool)` is an isomorphism
   sending the two distinct paired points `(true, false)` and `(false, true)` to the images of the
   corresponding products in `Type 0`, intertwining projections and the non-trivial braiding swap. -/
theorem bool_product_and_terminal_comparison_witness :
    let unitIso := unitComparison_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0
    let prodIso := tensorComparison_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0 Bool Bool
    let t : PUnit ⟶ Bool := ↾fun _ ↦ true
    let f : PUnit ⟶ Bool := ↾fun _ ↦ false
    let pTF : J.obj PUnit ⟶ J.obj Bool ⊗ J.obj Bool :=
      CartesianMonoidalCategory.lift (J.map t) (J.map f)
    let pFT : J.obj PUnit ⟶ J.obj Bool ⊗ J.obj Bool :=
      CartesianMonoidalCategory.lift (J.map f) (J.map t)
    (unitIso.hom ≫ J.map t ≠ unitIso.hom ≫ J.map f) ∧
      (CartesianMonoidalCategory.toUnit (J.obj Bool) ≫ unitIso.hom =
        J.map (CartesianMonoidalCategory.toUnit Bool)) ∧
      (pTF ≠ pFT) ∧
      (pTF ≫ prodIso.hom = J.map (CartesianMonoidalCategory.lift t f)) ∧
      (pFT ≫ prodIso.hom = J.map (CartesianMonoidalCategory.lift f t)) ∧
      (pTF ≫ prodIso.hom ≫ J.map (CartesianMonoidalCategory.fst Bool Bool) = J.map t) ∧
      (pTF ≫ prodIso.hom ≫ J.map (CartesianMonoidalCategory.snd Bool Bool) = J.map f) ∧
      (pTF ≫ (β_ (J.obj Bool) (J.obj Bool)).hom = pFT) ∧
      (pTF ≫ (β_ (J.obj Bool) (J.obj Bool)).hom ≫ prodIso.hom =
        J.map (CartesianMonoidalCategory.lift t f) ≫ J.map (β_ Bool Bool).hom) := by
  dsimp only
  let unitIso := unitComparison_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0
  let prodIso := tensorComparison_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0 Bool Bool
  let t : PUnit ⟶ Bool := ↾fun _ ↦ true
  let f : PUnit ⟶ Bool := ↾fun _ ↦ false
  let pTF : J.obj PUnit ⟶ J.obj Bool ⊗ J.obj Bool :=
    CartesianMonoidalCategory.lift (J.map t) (J.map f)
  let pFT : J.obj PUnit ⟶ J.obj Bool ⊗ J.obj Bool :=
    CartesianMonoidalCategory.lift (J.map f) (J.map t)
  have htf : J.map t ≠ J.map f := by
    intro h
    have e := (fullyFaithful_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0).map_injective h
    exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact htf ((cancel_epi unitIso.hom).1 h)
  · exact toUnit_unitComparison_toContinuousPresheaves_hom.{0, 1} (Type 0) Cardinal.aleph0 Bool
  · intro h
    have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst (J.obj Bool) (J.obj Bool)) h
    simp only [CartesianMonoidalCategory.lift_fst] at h1
    exact htf h1
  · exact lift_tensorComparison_toContinuousPresheaves_hom.{0, 1} (Type 0) Cardinal.aleph0 t f
  · exact lift_tensorComparison_toContinuousPresheaves_hom.{0, 1} (Type 0) Cardinal.aleph0 f t
  · rw [tensorComparison_toContinuousPresheaves_hom_fst.{0, 1} (Type 0) Cardinal.aleph0 Bool Bool]
    exact CartesianMonoidalCategory.lift_fst (J.map t) (J.map f)
  · rw [tensorComparison_toContinuousPresheaves_hom_snd.{0, 1} (Type 0) Cardinal.aleph0 Bool Bool]
    exact CartesianMonoidalCategory.lift_snd (J.map t) (J.map f)
  · exact CartesianMonoidalCategory.lift_braiding_hom (J.map t) (J.map f)
  · rw [← braiding_tensorComparison_toContinuousPresheaves_hom.{0, 1}
        (Type 0) Cardinal.aleph0 Bool Bool,
      ← Category.assoc,
      lift_tensorComparison_toContinuousPresheaves_hom.{0, 1} (Type 0) Cardinal.aleph0 t f]

section SymbolicEnlargedScope

open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

universe w v u

example (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [CartesianMonoidalCategory C] [SymmetricCategory C] :
    Nonempty (CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) ∧
      Nonempty (SymmetricCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) ∧
      Nonempty (toContinuousPresheaves.{w, max (w + 1) v} C κ).Monoidal ∧
      Nonempty (toContinuousPresheaves.{w, max (w + 1) v} C κ).Braided :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end SymbolicEnlargedScope

end

end HigherToposTheory.Examples.PresentableUniverseCartesian
