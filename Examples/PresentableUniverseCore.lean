module

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction
import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreMonoFactorization
import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseMonoLifting

/-! The continuous presheaf enlargement of `Type 0` in `Type 1`. -/

open CategoryTheory
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.PresentableUniverseCore

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
local instance : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
  ⟨Cardinal.IsRegular.lift Fact.out⟩

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

example : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} Cardinal.aleph0.{0}) :=
  isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

example : (MorphismProperty.monomorphisms Enlarged).IsStableUnderFilteredColimits.{1, 1} :=
  monomorphisms_stableUnderFilteredColimits_continuousPresheaves_of_aleph0.{0, 0}
    (Type 0) Cardinal.aleph0 rfl

example :
    (∃ f g : J.obj PUnit ⟶ J.obj Bool, f ≠ g) ∧
      ∃ (I : Type 1) (_ : SmallCategory I)
        (_ : IsCardinalFiltered I (Cardinal.lift.{1} Cardinal.aleph0.{0})),
        Nonempty (J.essImage.ColimitOfShape I (J.obj Bool)) := by
  constructor
  · let f : PUnit ⟶ Bool := ↾fun _ ↦ true
    let g : PUnit ⟶ Bool := ↾fun _ ↦ false
    refine ⟨J.map f, J.map g, fun h ↦ ?_⟩
    have e := (fullyFaithful_toContinuousPresheaves (Type 0) Cardinal.aleph0).map_injective h
    exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)
  · obtain ⟨I, _, _, ⟨p⟩⟩ :=
      exists_cardinalFilteredCoreImagePresentation (Type 0) Cardinal.aleph0 (J.obj Bool)
    refine ⟨I, inferInstance, inferInstance, ⟨p.ofLE ?_⟩⟩
    rintro _ ⟨A⟩
    exact ⟨(inclusion (Type 0) Cardinal.aleph0).obj A, ⟨Iso.refl _⟩⟩

example : Limits.PreservesColimitsOfSize.{0, 0} J :=
  preservesColimitsOfSize_toContinuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

example :
    letI := isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0
    ∃ h : SharedSmallCore J, h.rank = Cardinal.aleph0 :=
  ⟨sharedSmallCore.{0, 0} (Type 0) Cardinal.aleph0, sharedSmallCore_rank.{0, 0} (Type 0) Cardinal.aleph0⟩

/-- A constant map out of the original `Bool` into an enlarged object has an original
image factorization whose first map identifies the two Boolean points. -/
theorem boolFold_oldImage_witness (Z : Enlarged) (p : J.obj PUnit ⟶ Z) :
    let collapse : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit
    ∃ (T : Enlarged) (q : J.obj Bool ⟶ T) (m : T ⟶ Z),
      J.essImage T ∧ StrongEpi q ∧ Mono m ∧ q ≫ m = J.map collapse ≫ p ∧ ¬ Mono q := by
  let collapse : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit
  let : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} Cardinal.aleph0.{0}) :=
    isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0
  let : IsLocallyPresentable.{1} Enlarged :=
    ⟨⟨Cardinal.lift.{1} Cardinal.aleph0.{0}, inferInstance, inferInstance⟩⟩
  let : Limits.HasColimitsOfSize.{1, 1} Enlarged := inferInstance
  let h := sharedSmallCore.{0, 0} (Type 0) Cardinal.aleph0
  obtain ⟨T, q, m, hT, hq, hm, heq⟩ :=
    h.exists_strongEpi_mono_factorization_of_mem_essImage (J.map collapse ≫ p)
      ⟨Bool, ⟨Iso.refl _⟩⟩
  refine ⟨T, q, m, hT, hq, hm, heq, fun hMono ↦ ?_⟩
  let t : PUnit ⟶ Bool := ↾fun _ ↦ true
  let f : PUnit ⟶ Bool := ↾fun _ ↦ false
  have hc : t ≫ collapse = f ≫ collapse := rfl
  let : Mono q := hMono
  let : Mono m := hm
  have hEq : J.map t ≫ q ≫ m = J.map f ≫ q ≫ m := by
    rw [heq, ← Category.assoc, ← Category.assoc, ← J.map_comp, ← J.map_comp, hc]
  have hPts : J.map t = J.map f :=
    (cancel_mono q).1 ((cancel_mono m).1 (by simpa only [Category.assoc] using hEq))
  have e := (fullyFaithful_toContinuousPresheaves (Type 0) Cardinal.aleph0).map_injective hPts
  exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)

end

end HigherToposTheory.Examples.PresentableUniverseCore
