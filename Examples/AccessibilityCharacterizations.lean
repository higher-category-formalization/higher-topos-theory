import HigherToposTheory.Chapter5.AccessibilityCharacterizations
import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Examples for HTT Proposition 5.4.2.2

The ∞-category of spaces and every presheaf ∞-category on a small simplicial set satisfy all three
conditions of HTT Proposition 5.4.2.2 at every small regular cardinal `κ`; for spaces condition (2)
is derived from condition (1) through the proposition. In particular, at every such `κ` the
`κ`-compact spaces form an essentially small ∞-category generating all spaces under small
`κ`-filtered colimits. At a cardinal that is not regular none of the conditions holds.
-/

open HigherToposTheory
open scoped Simplicial

universe u

/-- Spaces satisfy condition (1) at every small regular cardinal, hence condition (2). -/
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleByCompactObjects spaces.{u} κ :=
  isIndKappaAccessible_iff_isKappaAccessibleByCompactObjects.1 (isIndKappaAccessible_spaces hκ)

/-- The `κ`-compact spaces form an essentially small ∞-category, for every small regular `κ`. -/
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsEssentiallySmallQuasicategory.{u}
      (kappaCompactObjects.{u + 1, u, u} spaces.{u} κ : SSet.{u + 1}) :=
  (isIndKappaAccessible_iff_isKappaAccessibleByCompactObjects.1
    (isIndKappaAccessible_spaces hκ)).2.2.1

/-- Every space is a small `κ`-filtered colimit of `κ`-compact spaces. -/
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : spaces.{u} _⦋0⦌) :
    IsFilteredColimitOfCompactObjects.{u + 1, u, u} κ x :=
  (isIndKappaAccessible_iff_isKappaAccessibleByCompactObjects.1
    (isIndKappaAccessible_spaces hκ)).2.2.2 x

/-- Presheaves on `Δ¹` satisfy condition (2) at `ℵ₀` and at `ℵ₁`, and all three conditions agree. -/
example : IsKappaAccessibleByCompactObjects (printedPresheaves (Δ[1] : SSet.{0}))
      Cardinal.aleph0.{0} ∧
    IsKappaAccessibleByCompactObjects (printedPresheaves (Δ[1] : SSet.{0}))
      (Order.succ Cardinal.aleph0.{0}) :=
  ⟨(isKappaAccessibleQuasicategory_printedPresheaves _ Cardinal.isRegular_aleph0)
      |>.isKappaAccessibleByCompactObjects,
    (isKappaAccessibleQuasicategory_printedPresheaves _
      (Cardinal.isRegular_succ le_rfl)).isKappaAccessibleByCompactObjects⟩

/-- Condition (2) forces `κ` to be regular: it fails at the singular cardinal `0`. -/
example (C : SSet.{u + 1}) : ¬ IsKappaAccessibleByCompactObjects C 0 :=
  fun h ↦ by simpa using h.2.1.isRegular.aleph0_le

/-- The three conditions of HTT Proposition 5.4.2.2 for presheaves on a small simplicial set. -/
example (A : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (printedPresheaves A) κ ∧
      IsKappaAccessibleByCompactObjects (printedPresheaves A) κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves A) κ := by
  have h := isKappaAccessibleQuasicategory_printedPresheaves A hκ
  have e := isKappaAccessible_tfae (C := printedPresheaves A) (κ := κ)
  exact ⟨(e.out 1 3).2 h, (e.out 2 3).2 h, h⟩
