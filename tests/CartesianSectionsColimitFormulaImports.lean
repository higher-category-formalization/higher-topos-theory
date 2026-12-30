module

import HigherToposTheory.Chapter6.CartesianSectionsColimitFormula

/-! Access to HTT Lemma 6.3.3.7 from its own module. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

-- HTT Lemma 6.3.3.7
example : List Lean.Name :=
  [``exists_isColimitDiagram_id_cartesianSections,
   ``exists_isColimitDiagram_family_cartesianSections,
   ``exists_isColimitDiagram_vertex_cartesianSections]

universe u

/-- Over a base with one vertex `s` and no further hypotheses, every Cartesian section is still the
apex of a colimit diagram whose value at `s` is `L s` of its value. -/
example {X : SSet.{u}} {p : X ⟶ Δ[0]} (hp : IsCartesianFibration p)
    (L : ∀ s : (Δ[0] : SSet.{u}) _⦋0⦌, pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶
      (cartesianSections p : SSet.{u}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s))
    (x : (cartesianSections p : SSet.{u}) _⦋0⦌) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ (cartesianSections p : SSet.{u}),
      IsColimitDiagram c ∧ SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ c) = x :=
  let ⟨c, hc, hx, _⟩ := exists_isColimitDiagram_vertex_cartesianSections p hp L hL x
  ⟨c, hc, hx⟩
