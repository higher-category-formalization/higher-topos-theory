module

import HigherToposTheory.Chapter1.DiagramModelStructures
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits MorphismProperty
open HigherToposTheory

namespace HigherToposTheory.Examples.DiagramGeneratorsAtRank

private abbrev Shape := Discrete Bool

private abbrev source : Shape ⥤ Type := Discrete.functor fun j ↦ if j then Bool else Unit

private abbrev target : Shape ⥤ Type := Discrete.functor fun j ↦ Option (if j then Bool else Unit)

private def inclusion : source ⟶ target := Discrete.natTrans fun _ ↦ ↾some

/-- The bounded generating class contains the diagram map that adds an option
value to a singleton at one vertex and to the booleans at the other. -/
example :
    ∃ H : MorphismProperty (Shape ⥤ Type), H.isoClosure inclusion ∧
      weakSaturation.{0} H = (weakSaturation.{0} (ofHoms inclusion.app)).functorCategory Shape := by
  let κ := Order.succ Cardinal.aleph0.{0}
  let : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
  have hω : Cardinal.aleph0 < κ := Order.lt_succ _
  have hJ : HasCardinalLT (Arrow Shape) κ := hasCardinalLT_of_finite _ _ hω.le
  let G := ofHoms inclusion.app
  have hSource (k : Shape) : IsCardinalPresentable (source.obj k) κ := by
    rcases k with ⟨_|_⟩
    · exact (hasCardinalLT_of_finite Unit κ hω.le).isCardinalPresentable
    · exact (hasCardinalLT_of_finite Bool κ hω.le).isCardinalPresentable
  have hTarget (k : Shape) : IsCardinalPresentable (target.obj k) κ := by
    rcases k with ⟨_|_⟩
    · exact (hasCardinalLT_of_finite (Option Unit) κ hω.le).isCardinalPresentable
    · exact (hasCardinalLT_of_finite (Option Bool) κ hω.le).isCardinalPresentable
  have hG : ∀ a : G.toSet, IsCardinalPresentable a.val.left κ ∧
      IsCardinalPresentable a.val.right κ := by
    rintro ⟨⟨X, Y, i⟩, hi⟩
    change G i at hi
    obtain ⟨k⟩ := hi
    exact ⟨hSource k, hTarget k⟩
  obtain ⟨H, _, hsat, hH⟩ := exists_diagramWeakSaturationGenerators_at_rank Shape κ hω hJ G hG
  exact ⟨H, (hH inclusion).2 ⟨isCardinalPresentable_of_eval Shape κ hJ source hSource,
    isCardinalPresentable_of_eval Shape κ hJ target hTarget,
    fun k ↦ le_weakSaturation G _ (ofHoms.mk k)⟩, hsat⟩

end HigherToposTheory.Examples.DiagramGeneratorsAtRank
