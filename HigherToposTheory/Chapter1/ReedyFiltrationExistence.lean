module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.Order.Extension.Well

/-!
# Existence of good Reedy filtrations

[HTT Remark A.2.9.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855) identifies
a good filtration with a well-ordering of the objects that extends the strict Reedy order.
The ordinal stage of each object gives the stage data of Notation A.2.9.11.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v

/-- A relation is well founded exactly when its transitive closure strictly increases along an
enumeration of its underlying type by an ordinal initial segment. -/
theorem wellFounded_iff_exists_ordinalStages {A : Type u} (r : A → A → Prop) :
    WellFounded r ↔
      ∃ (length : Ordinal.{u}) (stage : A ≃ Set.Iio length),
        ∀ ⦃a b⦄, Relation.TransGen r a b → (stage a).val < (stage b).val := by
  constructor
  · intro hr
    let : WellFounded r := hr
    obtain ⟨s, hrs, hs⟩ := WellFounded.exists_well_order_ge r
    let : IsWellOrder A s := hs
    let e := (Ordinal.enum s).symm
    refine ⟨Ordinal.type s, e.toEquiv, ?_⟩
    intro a b hab
    change e a < e b
    induction hab with
    | single h => exact e.map_rel_iff.mpr (hrs _ _ h)
    | tail _ h ih => exact lt_trans ih (e.map_rel_iff.mpr (hrs _ _ h))
  · rintro ⟨length, stage, hstage⟩
    exact Subrelation.wf (fun h ↦ hstage (.single h))
      (InvImage.wf (fun a ↦ (stage a).val) Ordinal.lt_wf)

/-- The exact good-filtration stage data for the Book's strict Reedy step. The reverse implication
only requires the two morphism properties. -/
theorem wellFounded_reedyStep_iff_exists_ordinalStages {J : Type u} [Category.{v} J]
    (left right : MorphismProperty J) :
    WellFounded (reedyStep left right) ↔
      ∃ (length : Ordinal.{u}) (stage : J ≃ Set.Iio length),
        ∀ ⦃a b⦄, Relation.TransGen (reedyStep left right) a b →
          (stage a).val < (stage b).val :=
  wellFounded_iff_exists_ordinalStages (reedyStep left right)

/-- An object belongs to the union of the earlier stages exactly when its assigned stage is
strictly earlier. -/
theorem ordinalStages_earlier_iff {A : Type u} {length : Ordinal.{u}}
    (stage : A ≃ Set.Iio length) (a : A) (β : Set.Iio length) :
    (∃ γ : Set.Iio length, γ < β ∧ stage a ≤ γ) ↔ stage a < β := by
  constructor
  · rintro ⟨γ, hγ, ha⟩
    exact lt_of_le_of_lt ha hγ
  · intro h
    exact ⟨stage a, h, le_rfl⟩

/-- The stage indexed by `β` adjoins exactly one object to the union of the earlier stages. -/
theorem ordinalStages_unique_adjoined {A : Type u} {length : Ordinal.{u}}
    (stage : A ≃ Set.Iio length) (β : Set.Iio length) :
    ∃! a, stage a ≤ β ∧ ¬ ∃ γ : Set.Iio length, γ < β ∧ stage a ≤ γ := by
  refine ⟨stage.symm β, ?_, ?_⟩
  · change stage (stage.symm β) ≤ β ∧ ¬ ∃ γ < β, stage (stage.symm β) ≤ γ
    rw [ordinalStages_earlier_iff, stage.apply_symm_apply]
    exact ⟨le_rfl, lt_irrefl _⟩
  · intro a ha
    apply stage.injective
    rw [stage.apply_symm_apply]
    exact le_antisymm ha.1 (le_of_not_gt fun h ↦ ha.2 ((ordinalStages_earlier_iff stage a β).2 h))

end HigherToposTheory
