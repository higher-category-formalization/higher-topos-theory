module

import HigherToposTheory.Chapter1.CardinalFilteredLiftingClasses
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits Cardinal

namespace HigherToposTheory.Examples.CardinalFilteredLiftingClasses

private def stages : ℕ ⥤ Arrow (Type) where
  obj n := Arrow.mk (↾fun _ : Fin (n + 1) ↦ ())
  map e := Arrow.homMk (↾fun x ↦ Fin.castLE (Nat.succ_le_succ (leOfHom e)) x) (𝟙 Unit)
    (by ext; rfl)
  map_id _ := Arrow.hom_ext _ _ (by ext; rfl) rfl
  map_comp _ _ := Arrow.hom_ext _ _ (by ext; rfl) (by simp)

private abbrev endpoint : Unit ⟶ Bool := ↾fun _ ↦ false

private abbrev generators : MorphismProperty (Type) :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ endpoint)

private theorem stage_lifts (n : ℕ) : generators.rlp (stages.obj n).hom := by
  rintro X Y i ⟨generator⟩
  constructor
  intro f g sq
  refine CommSq.HasLift.mk' ⟨↾fun _ ↦ f (), ?_, ?_⟩
  · ext x
    cases x
    rfl
  · ext x
    cases g x
    rfl

/-- The inclusion `Fin 1 → Fin 2` genuinely changes the lifting target. The actual
colimit of the infinite sequence still lifts against the specified endpoint. -/
example : ¬ Function.Surjective (stages.map (homOfLE (Nat.zero_le 1))).left ∧
    generators.rlp (colimit stages).hom := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h (1 : Fin 2)
    exact (Nat.ne_of_lt x.isLt) (congrArg Fin.val hx)
  · let : Fact (ℵ₀ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    let : IsCardinalFiltered ℕ (ℵ₀ : Cardinal.{0}) :=
      (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
    let : ObjectProperty.IsClosedUnderColimitsOfShape
        (fun p : Arrow (Type) ↦ generators.rlp p.hom) ℕ :=
      HigherToposTheory.isClosedUnderColimitsOfShape_rlp_of_isCardinalPresentable generators ℵ₀
        (by
          rintro ⟨⟨_, _, _⟩, ⟨_⟩⟩
          exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl))
        (by
          rintro ⟨⟨_, _, _⟩, ⟨_⟩⟩
          exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)) ℕ
    exact ObjectProperty.prop_of_isColimit (fun p : Arrow (Type) ↦ generators.rlp p.hom)
      (colimit.isColimit stages) stage_lifts

end HigherToposTheory.Examples.CardinalFilteredLiftingClasses
