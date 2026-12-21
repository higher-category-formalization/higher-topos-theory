module

public import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
import Mathlib.CategoryTheory.Presentable.Uniformization

/-!
# Inverse images of accessible full subcategories

[HTT Corollary A.2.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=838)
(April 2017, printed p. 820). A functor preserving `κ`-filtered colimits between
locally presentable ordinary categories pulls back a `κ`-accessible full
subcategory to a `κ`-accessible full subcategory.

Mathlib's `Cardinal.IsRegular` includes infinitude. In HTT Definition A.2.6.2,
`κ` bounds the filtered colimits for closure and generation. The small
generating family itself may have larger presentability ranks. The proof
derives preservation of presentable objects at a separate regular rank `τ`.
-/

public section

open CategoryTheory Limits Cardinal

universe w v₁ v₂ u₁ u₂

namespace HigherToposTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace CellTree

variable {A : Type w} [PartialOrder A] (G : A ⥤ C) (B : Set A) (F : C ⥤ D)
  [HasColimit (restrict G B)] [HasColimit (restrict (G ⋙ F) B)]
  [PreservesColimit (restrict G B) F]

/-- The colimit comparison for the same restriction before and after applying `F`. -/
noncomputable def restrictCompColimitIso :
    F.obj (colimit (restrict G B)) ≅ colimit (restrict (G ⋙ F) B) :=
  preservesColimitIso F (restrict G B)

/-- The restricted-colimit comparison identifies the actual cocone legs. -/
@[reassoc (attr := simp)]
theorem ι_restrictCompColimitIso_hom (b : B) :
    F.map (colimit.ι (restrict G B) b) ≫ (restrictCompColimitIso G B F).hom =
      colimit.ι (restrict (G ⋙ F) B) b :=
  ι_preservesColimitIso_hom F (restrict G B) b

end CellTree

variable {P : ObjectProperty D} {κ : Cardinal.{w}} [Fact κ.IsRegular]
  (F : C ⥤ D) [F.IsCardinalAccessible κ]

/-- The local restricted-colimit condition pulls back at a rank where `F`
preserves presentable objects. The source and target use the same seed and
the same restricted index set. -/
theorem ContainsSmallFilteredSubcolimits.inverseImage
    [HasColimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} D]
    {τ : Cardinal.{w}} [Fact τ.IsRegular] (hκτ : κ ≤ τ)
    [F.PreservesCardinalPresentable τ] [P.IsClosedUnderIsomorphisms]
    (hP : ContainsSmallFilteredSubcolimits P κ τ) :
    ContainsSmallFilteredSubcolimits (P.inverseImage F) κ τ := by
  intro A _ _ G hG c hc hcP S hS
  let : IsCardinalFiltered A κ := IsCardinalFiltered.of_le A hκτ
  let := F.preservesColimitsOfShape_of_isCardinalAccessible κ A
  obtain ⟨B, hSB, hB, hBκ, hBP⟩ := hP A (G ⋙ F)
    (fun a ↦ F.le_inverseImage_isCardinalPresentable τ _ (hG a))
    (F.mapCocone c) (isColimitOfPreserves F hc) hcP S hS
  let := F.preservesColimitsOfShape_of_isCardinalAccessible κ B
  refine ⟨B, hSB, hB, hBκ, ?_⟩
  exact P.prop_of_iso (CellTree.restrictCompColimitIso G B F).symm hBP

variable [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]

private theorem exists_inverseImageRank (θ : Cardinal.{w}) :
    ∃ (τ : Cardinal.{w}) (_ : Fact τ.IsRegular), θ < τ ∧ κ < τ ∧
      HasSharpCardinalBound κ τ ∧ IsCardinalAccessibleCategory C τ ∧
      F.PreservesCardinalPresentable τ := by
  obtain ⟨ρC, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨ρD, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} D
  obtain ⟨σ, _, hC, hD, hκσ⟩ := SharplyLT.exists_of_triple ρC ρD κ
  let := hC.isCardinalAccessibleCategory C
  let := hD.isCardinalAccessibleCategory D
  let := F.isCardinalAccessible_of_le hκσ.le
  obtain ⟨ρ, _, hρ⟩ := ((isCardinalPresentable C σ).map F).le_isCardinalPresentable
  let μ := max σ (max θ ρ)
  have hσμ : σ ≤ μ := le_max_left _ _
  have hθμ : θ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hρμ : ρ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ : ℵ₀ ≤ μ := (Fact.out : σ.IsRegular).aleph0_le.trans hσμ
  let τ : Cardinal.{w} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (cantor μ).trans (Order.lt_succ _)
  let : Fact τ.IsRegular := ⟨isRegular_succ (hμ.trans (cantor μ).le)⟩
  have hκμ := hκσ.le.trans hσμ
  have hSharp := SharplyLT.succ_two_pow_of_le hσμ hμ
  refine ⟨τ, inferInstance, hθμ.trans_lt hμτ, hκμ.trans_lt hμτ,
    hasSharpCardinalBound_succ_two_pow hκμ hμ, hSharp.isCardinalAccessibleCategory C,
    IsCardinalAccessibleCategory.uniformization_aux F hSharp (fun X hX ↦ ?_)⟩
  exact isCardinalPresentable_monotone D (hρμ.trans hμτ.le) _
    (hρ _ (ObjectProperty.prop_map_obj _ F hX))

/-- HTT Corollary A.2.6.7, at the original rank `κ`. -/
theorem IsKappaAccessibleSubcategory.inverseImage (hP : IsKappaAccessibleSubcategory P κ) :
    IsKappaAccessibleSubcategory (P.inverseImage F) κ := by
  have hClosed (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
      (P.inverseImage F).IsClosedUnderColimitsOfShape J := by
    let := hP.closedUnderColimits J
    let := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact ⟨fun X ⟨p⟩ ↦ P.prop_of_isColimit (isColimitOfPreserves F p.isColimit)
      p.prop_diag_obj⟩
  obtain ⟨θ, _, hLocal⟩ := hP.eventually_containsSmallFilteredSubcolimits
  obtain ⟨τ, _, hθτ, hκτ, hSharp, _, _⟩ := exists_inverseImageRank (κ := κ) F θ
  let := isClosedUnderIsomorphisms_of_filteredColimits hP.closedUnderColimits
  have h := isKappaAccessibleSubcategory_of_containsSmallFilteredSubcolimits hκτ.le hClosed
    ((hLocal τ hθτ hSharp).inverseImage F hκτ.le)
  obtain ⟨G, hSmall, hGP, hG⟩ := h.generators
  exact ⟨hClosed, G, hSmall, hGP, fun X hX ↦ by
    obtain ⟨J, _, hJ, p⟩ := hG X hX
    exact ⟨J, inferInstance, IsCardinalFiltered.of_le J hκτ.le, p⟩⟩

end HigherToposTheory
