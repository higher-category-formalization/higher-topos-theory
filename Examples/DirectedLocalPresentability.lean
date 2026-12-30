module

import HigherToposTheory.Chapter1.DirectedLocalPresentability
import Mathlib.CategoryTheory.Presentable.Type

/-! Types form a presentable category, so they are locally presentable in the directed sense.
The directed presentation of the two-element type has a stage point mapping to `true`. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory

example : ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular) (P : ObjectProperty Type)
    (_ : ObjectProperty.Small.{0} P) (I : Type) (_ : PartialOrder I)
    (_ : IsCardinalFiltered I κ) (p : P.ColimitOfShape I Bool) (i : I) (x : p.diag.obj i),
    p.ι.app i x = true := by
  have h := (isOrdinaryPresentable_iff_isLocallyPresentable.{0} Type).2 inferInstance
  obtain ⟨κ, _, hκ⟩ := (isOrdinaryPresentable_iff_exists_isDirectedLocallyPresentable Type).1 h
  obtain ⟨P, hP, -, hpresent⟩ := hκ.directedGenerators
  obtain ⟨I, _, _, ⟨p⟩⟩ := hpresent Bool
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit p.isColimit true
  exact ⟨κ, inferInstance, P, hP, I, inferInstance, inferInstance, p, i, x, hx⟩
