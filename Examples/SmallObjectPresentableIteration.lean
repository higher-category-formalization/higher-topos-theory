module

import HigherToposTheory.Chapter1.SmallObjectPresentableIteration
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits SmallObject Cardinal

namespace HigherToposTheory.Examples.SmallObjectPresentableIteration

private abbrev endpoint : Unit ⟶ Bool := ↾fun _ ↦ false

private abbrev generators : MorphismProperty (Type) :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ endpoint)

private abbrev receivingArrow : Bool ⟶ Unit := ↾fun _ ↦ ()

local instance : Fact (ℵ₀ : Cardinal.{0}).IsRegular := Cardinal.fact_isRegular_aleph0

noncomputable local instance : OrderBot (ℵ₀ : Cardinal.{0}).ord.ToType :=
  letI := Cardinal.nonempty_ord_toType (Cardinal.isRegular_aleph0.ne_zero)
  WellFoundedLT.toOrderBot _

local instance : generators.IsCardinalForSmallObjectArgument (ℵ₀ : Cardinal.{0}) where
  preservesColimit {A _ _ _} i hi _ d := by
    have hA : IsCardinalPresentable A (ℵ₀ : Cardinal.{0}) := by
      rcases hi with ⟨⟨⟩⟩
      exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Unit _ le_rfl)
    let := preservesColimitsOfShape_of_isCardinalPresentable A (ℵ₀ : Cardinal.{0})
      (ℵ₀ : Cardinal.{0}).ord.ToType
    infer_instance

/-- Both literal factors of the infinite small-object construction for the
Boolean endpoint have presentable endpoints at any regular rank sharply above
the finite-presentability rank. -/
example (μ : Cardinal.{0}) [Fact μ.IsRegular] (hμ : (ℵ₀ : Cardinal.{0}).SharplyLT μ) :
    IsCardinalPresentable (Arrow.mk (ιObj generators ℵ₀ receivingArrow)) μ ∧
      IsCardinalPresentable (Arrow.mk (πObj generators ℵ₀ receivingArrow)) μ := by
  let : IsCardinalPresentable Bool μ :=
    (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ hμ.le)
  let : IsCardinalPresentable Unit μ :=
    (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Unit _ hμ.le)
  have hgenerators : HasCardinalLT generators.toSet μ :=
    (hasCardinalLT_of_finite Unit μ hμ.le).of_surjective
      (fun i ↦ (⟨Arrow.mk endpoint, ⟨i⟩⟩ : generators.toSet)) (by
        rintro ⟨⟨_, _, _⟩, ⟨i⟩⟩
        exact ⟨i, rfl⟩)
  apply HigherToposTheory.isCardinalPresentable_smallObjectFactorArrows_of_sharplyLT hμ
    generators hgenerators _ _ _ receivingArrow
  · rintro ⟨⟨_, _, _⟩, ⟨_⟩⟩
    exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Unit _ le_rfl)
  · rintro ⟨⟨_, _, _⟩, ⟨_⟩⟩
    exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ le_rfl)
  · intro P Q hP hQ
    let : Finite P := (hasCardinalLT_aleph0_iff P).1 ((Types.isCardinalPresentable_iff _).1 hP)
    let : Finite Q := (hasCardinalLT_aleph0_iff Q).1 ((Types.isCardinalPresentable_iff _).1 hQ)
    exact (hasCardinalLT_iff_of_equiv TypeCat.homEquiv μ).2
      (hasCardinalLT_of_finite (P → Q) μ hμ.le)

end HigherToposTheory.Examples.SmallObjectPresentableIteration
