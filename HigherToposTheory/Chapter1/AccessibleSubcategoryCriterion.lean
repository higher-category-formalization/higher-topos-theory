/-
The cardinal-power estimate adapts Mathlib's `Cardinal.SharplyLT.succ_two_pow_of_le`
from `Mathlib/CategoryTheory/Presentable/SharplyLT/Lemmas.lean` at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2026 Joël Riou. All rights reserved.
Used under Apache 2.0, see LICENSES/Mathlib-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.AccessibleSubcategoryLocalGeneration
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import HigherToposTheory.Chapter1.MatchingFilteredSubcolimits
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# The accessible-subcategory criterion

[HTT Proposition A.2.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=837)
(April 2017, printed pp. 819–820). In a locally presentable ordinary category,
a full subcategory closed under `κ`-filtered colimits is `κ`-accessible exactly
when the restricted-colimit condition holds for all sufficiently large regular
`τ` satisfying the printed cardinal-power bound.

The criterion is used for inverse images in HTT Corollary A.2.6.7 and
for accessibility of the classes of arrows in HTT Corollary A.2.6.8.
-/

public section

open CategoryTheory Limits Cardinal

universe w v u

namespace HigherToposTheory

open CellTree

variable {C : Type u} [Category.{v} C]
  {P : ObjectProperty C} {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- Closure under `κ`-filtered colimits includes closure under isomorphisms,
by testing a one-object index category. -/
theorem isClosedUnderIsomorphisms_of_filteredColimits
    (hClosed : ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
      P.IsClosedUnderColimitsOfShape J) :
    P.IsClosedUnderIsomorphisms := by
  let J := PUnit.{w + 1}
  let : IsCardinalFiltered J κ := isCardinalFiltered_of_hasTerminal J κ
  let := hClosed J
  refine ⟨fun {X Y} e hX ↦ ?_⟩
  let p : P.ColimitOfShape J X :=
    { ColimitPresentation.self X with prop_diag_obj := fun _ ↦ hX }
  exact (p.ofIso e).prop

variable [IsLocallyPresentable.{w} C]

private theorem containsSmallFilteredSubcolimits_of_generators {τ : Cardinal.{w}}
    [Fact τ.IsRegular] (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ)
    (hP : IsKappaAccessibleSubcategory P κ)
    {G : ObjectProperty C} (hGP : G ≤ P) (hCompact : G ≤ isCardinalPresentable C τ)
    (hG : ∀ X : C, P X → ∃ (B : Type w) (_ : PartialOrder B) (_ : IsCardinalFiltered B κ),
      G.colimitsOfShape B X) :
    ContainsSmallFilteredSubcolimits P κ τ := by
  intro A _ _ F hF c hc hcP S hS
  obtain ⟨B, _, _, ⟨p⟩⟩ := hG c.pt hcP
  let J := SmallFilteredSubposet B κ τ
  let : IsCardinalFiltered J τ := isCardinalFiltered_smallFilteredSubposet hSharp
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let : IsDirectedOrder J := IsFiltered.isDirectedOrder J
  let s : J → Set B := Subtype.val
  let hs : Monotone s := fun _ _ h ↦ h
  let H := stageDiagram p.diag s hs
  let d := stageCocone p.diag s hs (fun j ↦ Set.subset_univ (s j))
  have hd : IsColimit d :=
    isColimit_stageCocone p.diag s hs _ (fun b ↦ Set.mem_iUnion.mp (by
      rw [iUnion_smallFilteredSubposet hSharp]
      exact Set.mem_univ b.val))
  let π : (Set.univ : Set B) ≃o B :=
    { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ Set.mem_univ _)
      map_rel_iff' := Iff.rfl }
  have hp := (Functor.Final.isColimitWhiskerEquiv π.equivalence.functor p.cocone).symm p.isColimit
  let eF := (colimit.isColimit F).coconePointUniqueUpToIso hc
  let eB := hp.coconePointUniqueUpToIso (colimit.isColimit (restrict p.diag Set.univ))
  let eH := hd.coconePointUniqueUpToIso (colimit.isColimit H)
  let e : colimit F ≅ colimit H := eF ≪≫ eB ≪≫ eH
  let (j : J) : IsCardinalPresentable (H.obj j) τ := by
    let (b : s j) : IsCardinalPresentable ((restrict p.diag (s j)).obj b) τ :=
      hCompact _ (p.prop_diag_obj b.val)
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) τ
      ((hasCardinalLT_arrow_iff_of_isThin _ τ (Fact.out : τ.IsRegular).aleph0_le).2 j.2.2)
  have hHP (j : J) : P (H.obj j) := by
    let : IsCardinalFiltered (s j) κ := j.2.1
    let := hP.closedUnderColimits (s j)
    exact P.prop_colimit (restrict p.diag (s j)) (fun b ↦ hGP _ (p.prop_diag_obj b.val))
  let : ∀ a, IsCardinalPresentable (F.obj a) τ := hF
  obtain ⟨U, V, hSU, _, hU, _, hUκ, hVκ, eUV, heUV⟩ :=
    exists_matching_filtered_subcolimits hκτ F H e hS
      (hasCardinalLT_of_finite (∅ : Set J) τ (Fact.out : τ.IsRegular).aleph0_le)
  let comparison : Over.mk (colimit.pre F U.mono_coe.functor ≫ e.hom) ≅
      Over.mk (colimit.pre H V.mono_coe.functor) :=
    Over.isoMk eUV heUV
  let := hP.closedUnderColimits V
  let := isClosedUnderIsomorphisms_of_filteredColimits hP.closedUnderColimits
  refine ⟨U, hSU, hU, hUκ, ?_⟩
  exact P.prop_of_iso ((Over.forget _).mapIso comparison).symm
    (P.prop_colimit (restrict H V) (fun j ↦ hHP j.val))

/-- Necessity in HTT A.2.6.5, with a single threshold for the presentability
of the whole small generating family. -/
theorem IsKappaAccessibleSubcategory.eventually_containsSmallFilteredSubcolimits
    (hP : IsKappaAccessibleSubcategory P κ) :
    ∃ θ : Cardinal.{w}, κ ≤ θ ∧
      ∀ (τ : Cardinal.{w}) [Fact τ.IsRegular], θ < τ →
        HasSharpCardinalBound κ τ → ContainsSmallFilteredSubcolimits P κ τ := by
  obtain ⟨G, hSmall, hGP, hG⟩ := ((isKappaAccessibleSubcategory_iff_posets P κ).1 hP).2
  obtain ⟨ρ, _, hρ⟩ := G.le_isCardinalPresentable
  refine ⟨max κ ρ, le_max_left _ _, fun τ _ hτ hSharp ↦ ?_⟩
  exact containsSmallFilteredSubcolimits_of_generators
    ((le_max_left κ ρ).trans_lt hτ) hSharp hP hGP
    (fun X hX ↦ isCardinalPresentable_monotone C ((le_max_right κ ρ).trans hτ.le) X
      (hρ X hX)) hG

/-- The printed power bound at the successor of a power of two. This is
the cardinal arithmetic in Mathlib's `Cardinal.SharplyLT.succ_two_pow_of_le`. -/
theorem hasSharpCardinalBound_succ_two_pow {κ μ : Cardinal.{w}}
    (hκμ : κ ≤ μ) (hμ : ℵ₀ ≤ μ) :
    HasSharpCardinalBound κ (Order.succ (2 ^ μ)) := by
  intro a ha b hb
  simp only [Order.lt_succ_iff] at ha ⊢
  refine (power_le_power_right ha).trans ?_
  rw [← power_mul]
  refine power_le_power_left (by simp) ?_
  calc
    μ * b ≤ μ * μ := mul_le_mul_right (hb.le.trans hκμ) _
    _ = μ := mul_eq_self hμ

/-- HTT Proposition A.2.6.5. Given closure under `κ`-filtered colimits,
`κ`-accessibility is equivalent to condition `(2′τ)` for all sufficiently
large regular `τ` sharply above `κ` in the printed cardinal-power sense. -/
theorem isKappaAccessibleSubcategory_iff_eventually_containsSmallFilteredSubcolimits
    (hClosed : ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
      P.IsClosedUnderColimitsOfShape J) :
    IsKappaAccessibleSubcategory P κ ↔
      ∃ θ : Cardinal.{w}, κ ≤ θ ∧
        ∀ (τ : Cardinal.{w}) [Fact τ.IsRegular], θ < τ →
          HasSharpCardinalBound κ τ → ContainsSmallFilteredSubcolimits P κ τ := by
  refine ⟨fun hP ↦ hP.eventually_containsSmallFilteredSubcolimits, ?_⟩
  rintro ⟨θ, hκθ, hLocal⟩
  obtain ⟨ρ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let μ := max (max θ ρ) (ℵ₀ : Cardinal.{w})
  have hθμ : θ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hρμ : ρ ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hμ : ℵ₀ ≤ μ := le_max_right _ _
  let τ : Cardinal.{w} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (cantor μ).trans (Order.lt_succ _)
  let : Fact τ.IsRegular := ⟨isRegular_succ (hμ.trans (cantor μ).le)⟩
  let : IsCardinalAccessibleCategory C τ :=
    (SharplyLT.succ_two_pow_of_le hρμ hμ).isCardinalAccessibleCategory C
  have hκμ := hκθ.trans hθμ
  have hκτ := hκμ.trans hμτ.le
  have hP := isKappaAccessibleSubcategory_of_containsSmallFilteredSubcolimits hκτ hClosed
    (hLocal τ (hθμ.trans_lt hμτ) (hasSharpCardinalBound_succ_two_pow hκμ hμ))
  obtain ⟨G, hSmall, hGP, hG⟩ := hP.generators
  exact ⟨hClosed, G, hSmall, hGP, fun X hX ↦ by
    obtain ⟨J, _, _, p⟩ := hG X hX
    exact ⟨J, inferInstance, IsCardinalFiltered.of_le J hκτ, p⟩⟩

end HigherToposTheory
