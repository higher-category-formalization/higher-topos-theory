module

public import HigherToposTheory.Chapter5.CompactlyGeneratedIndPresentation
public import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Examples for the Ind-presentation of compactly generated ∞-categories (HTT §5.5.7)

1. **Positive witness.** The ∞-category of spaces is presentable and `κ`-accessible for every
   small regular cardinal `κ`, so it is `κ`-compactly generated. The paragraph after
   HTT Definition 5.5.7.1 then gives a small quasicategory `D` with `κ`-small colimits and a
   categorical equivalence `Ind_κ(D) ⟶ S`, and `D` can be taken to be any small model of the
   `κ`-compact spaces, in particular a minimal one.
2. **Negative control.** Presentability cannot be dropped from the hypothesis. The empty
   quasicategory has no initial object, so it is not `κ`-compactly generated, and it is not
   equivalent to `Ind_κ(D)` for any small quasicategory `D` with `κ`-small colimits.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace CompactlyGeneratedIndPresentationExample

noncomputable section

universe u

/-! ### Positive witness: spaces -/

/-- Spaces are `κ`-compactly generated for every small regular cardinal `κ`. -/
theorem isKappaCompactlyGeneratedQuasicategory_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} spaces.{u} κ :=
  ⟨isPresentableQuasicategory_spaces, isKappaAccessibleQuasicategory_spaces hκ⟩

/-- Spaces are equivalent to `Ind_κ(D)` for a small quasicategory `D` with `κ`-small colimits. -/
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ D : SSet.{u}, IsKappaClosed D κ ∧
      ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ spaces.{u}, categoricalEquivalences F :=
  isKappaCompactlyGeneratedQuasicategory_iff_exists_indObjects.1
    (isKappaCompactlyGeneratedQuasicategory_spaces hκ)

/-- The quasicategory `D` can be taken to be a minimal model of the `κ`-compact spaces. -/
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ D : SSet.{u}, IsMinimalQuasicategory D ∧ IsKappaClosed D κ ∧
      ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ spaces.{u}, categoricalEquivalences F := by
  have hS := isKappaCompactlyGeneratedQuasicategory_spaces hκ
  obtain ⟨D, hD, e, hmin, he⟩ := hS.exists_minimal_smallModel_kappaCompactObjects
  obtain ⟨F, hF, -, -⟩ := hS.exists_categoricalEquivalence_indObjects_of_smallModel he
  exact ⟨D, hmin, hS.isKappaClosed_of_smallModel he, F, hF⟩

/-! ### Negative control: the empty quasicategory -/

/-- The empty simplicial set. -/
abbrev empty : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance : (empty.{u}).Quasicategory where
  hornFilling' n i f _ _ := (f.app (op ⦋0⦌) (horn.const n i 0 (op ⦋0⦌))).property.elim

/-- The empty quasicategory is not `κ`-compactly generated: the empty diagram has no cone. -/
theorem not_isKappaCompactlyGeneratedQuasicategory_empty (κ : Cardinal.{u}) :
    ¬ IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} empty.{u + 1} κ := by
  intro h
  have : FunctorToTypes.Small.{u} empty.{u + 1} := fun n ↦
    have : IsEmpty (empty.{u + 1}.obj n) := ⟨fun x ↦ x.property⟩
    inferInstance
  obtain ⟨q, -, -⟩ := h.1.2 (𝟙 empty.{u + 1})
  exact (q.app (op ⦋0⦌) (simplicialRightConeVertex _)).property

/-- The empty quasicategory is not `Ind_κ(D)` for a small `D` with `κ`-small colimits. -/
theorem not_exists_indObjects_empty (κ : Cardinal.{u}) :
    ¬ ∃ D : SSet.{u}, IsKappaClosed D κ ∧
      ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ empty.{u + 1}, categoricalEquivalences F :=
  fun h ↦ not_isKappaCompactlyGeneratedQuasicategory_empty κ
    (isKappaCompactlyGeneratedQuasicategory_iff_exists_indObjects.2 h)

end

end CompactlyGeneratedIndPresentationExample
