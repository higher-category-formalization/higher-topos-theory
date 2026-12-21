module

public import HigherToposTheory.Chapter1.GoodResidualExtension
public import HigherToposTheory.Chapter1.InitialPrefixTree
import all HigherToposTheory.Chapter1.CompactArrowGenerators
import all HigherToposTheory.Chapter1.GoodResidualExtension
import all HigherToposTheory.Chapter1.GoodSubtreeExhaustion
import HigherToposTheory.Chapter3.MarkedCofibrations
import all HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Small generation of the intersection

[HTT Lemma A.2.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=839)
(April 2017, printed pp. 821–823). In a presentable ordinary category, a
small-generated weakly saturated class and an accessible two-out-of-three
class have small-generated intersection whenever the intersection is weakly
saturated. The Book's weak saturation agrees with the source weak saturation
by `isWeaklySaturated_iff_sourceWeaklySaturated`.

To apply the restricted-colimit criterion in the arrow category, present
the original root as a lower subtree in a tree rooted at the initial object.
Restrict both ends of the inclusion together. The actual lower-union pushout
recovers the restricted map under the original root. In observation (ii),
the extension is good, as recorded in Hub #2910.
-/

public section

open CategoryTheory Limits MorphismProperty Set Cardinal

universe w v u

namespace HigherToposTheory

open CellTree

variable {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]

local instance : HasColimitsOfSize.{w,w} (Arrow C) where
  has_colimits_of_shape _ := Arrow.hasColimitsOfShape

private instance : IsLocallyPresentable.{w} (Arrow C) where
  exists_cardinal := by
    obtain ⟨ρ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
    let : IsCardinalAccessibleCategory (Arrow C) ρ := inferInstance
    exact ⟨ρ, inferInstance, ⟨⟩⟩

variable {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]
  [IsCardinalAccessibleCategory.{w} C τ]

private theorem mem_of_compactRootTreePresentation {S W : MorphismProperty C}
    [IsWeaklySaturated.{w} S] [IsWeaklySaturated.{w} (S ⊓ W)]
    [W.HasTwoOutOfThreeProperty] [W.RespectsIso]
    (hτ : Cardinal.aleph0 < τ)
    (hW : ContainsSmallFilteredSubcolimits (fun a : Arrow C ↦ W a.hom) κ τ)
    (G : MorphismProperty C) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hGc : G ≤ compactArrows S τ)
    {f : Arrow C} (P : CompactRootTreePresentation S τ f) (hf : W f.hom) :
    weakSaturation.{w} (compactArrows (S ⊓ W) τ) f.hom := by
  let U := P.tree.residualOfCells P.lower P.cell_mem
  have hU : U.IsKappaGood τ := by
    refine ⟨fun a ↦ P.good.cellSource a.val, fun a ↦ P.good.cellTarget a.val, fun a ↦ ?_⟩
    exact (P.good.predecessors a.val).of_injective
      (fun b ↦ (⟨b.val.val, b.property⟩ : Set.Iio a.val))
      (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun (a : Set.Iio a.val) ↦ a.val) e)))
  have he : absolute P.base (Set.univ : Set ↥(P.baseᶜ)) = Set.univ := by
    ext a
    by_cases ha : a ∈ P.base
    · simp [absolute, ha]
    · refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Or.inr ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩⟩
  have hGood : U.Good W Set.univ := by
    apply (P.tree.good_residual_iff P.lower P.cell_mem isLowerSet_univ).2
    exact (P.tree.inclusionMem_congr _ _ he).2 ((W.arrow_iso_iff P.iso).2 hf)
  have h := U.root_mem_generated_of_good_extension hU hτ G hG hGc hW
    (P.tree.residual_extendGood P.lower P.cell_mem P.good P.compactRoot hW) hGood
  let K := weakSaturation.{w} (compactArrows (S ⊓ W) τ)
  let e := P.tree.residualAbsoluteIso P.lower P.cell_mem
    (isLowerSet_univ : IsLowerSet (Set.univ : Set ↥(P.baseᶜ)))
  let : IsIso e.hom.right := (Under.forget _).map_isIso e.hom
  have h' : K (inclusion P.tree.diagram
      (Set.subset_union_left : P.base ⊆ absolute P.base (Set.univ : Set ↥(P.baseᶜ)))).right := by
    change K (Under.mk _).hom
    rw [← Under.w e.hom]
    exact (K.cancel_right_of_respectsIso _ e.hom.right).2 h
  exact (K.arrow_iso_iff P.iso).1 ((P.tree.inclusionMem_congr _ _ he).1 h')

omit [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalAccessibleCategory C τ] in
private theorem exists_common_rank {S W : MorphismProperty C} [IsSmall.{w} S]
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom)) :
    ∃ (κ τ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : Fact τ.IsRegular)
      (_ : IsCardinalAccessibleCategory.{w} C τ),
      Cardinal.aleph0 < τ ∧ S ≤ compactArrows S τ ∧
      ContainsSmallFilteredSubcolimits (fun a : Arrow C ↦ W a.hom) κ τ := by
  obtain ⟨κ, _, hWκ⟩ := hW
  obtain ⟨θ, hκθ, hθ⟩ := hWκ.eventually_containsSmallFilteredSubcolimits
  obtain ⟨ρ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let P : ObjectProperty (Arrow C) := fun a ↦ S a.hom
  let : ObjectProperty.Small.{w} P := (inferInstance : Small.{w} S.toSet)
  let : ObjectProperty.EssentiallySmall.{w} P := inferInstance
  obtain ⟨ρ', _, hρ'⟩ := P.le_isCardinalPresentable
  let μ := max (max θ ρ) (max ρ' (ℵ₀ : Cardinal.{w}))
  have hθμ : θ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hρμ : ρ ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hρ'μ : ρ' ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hμ : ℵ₀ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  let τ : Cardinal.{w} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (cantor μ).trans (Order.lt_succ _)
  let : Fact τ.IsRegular := ⟨isRegular_succ (hμ.trans (cantor μ).le)⟩
  let : IsCardinalAccessibleCategory C τ :=
    (SharplyLT.succ_two_pow_of_le hρμ hμ).isCardinalAccessibleCategory C
  refine ⟨κ, τ, inferInstance, inferInstance, inferInstance, hμ.trans_lt hμτ,
    ?_, hθ τ (hθμ.trans_lt hμτ) (hasSharpCardinalBound_succ_two_pow (hκθ.trans hθμ) hμ)⟩
  intro X Y f hf
  let : IsCardinalPresentable (Arrow.mk f) τ :=
    isCardinalPresentable_monotone (Arrow C) (hρ'μ.trans hμτ.le) _ (hρ' _ hf)
  exact ⟨hf, inferInstanceAs (IsCardinalPresentable (Arrow.mk f).left τ),
    inferInstanceAs (IsCardinalPresentable (Arrow.mk f).right τ)⟩

/-- HTT Lemma A.2.6.9. In an ordinary presentable category, the intersection
of a small-generated weakly saturated class with an accessible two-out-of-three
class of arrows is small-generated if the intersection is weakly saturated. -/
theorem exists_small_generators_intersection
    (S W I : MorphismProperty C) [IsSmall.{w} I]
    (hI : weakSaturation.{w} I = S)
    (hSat : IsSourceWeaklySaturated.{w} (S ⊓ W))
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (hTwo : W.HasTwoOutOfThreeProperty) :
    ∃ (K : MorphismProperty C) (_ : IsSmall.{w} K),
      K ≤ S ⊓ W ∧ weakSaturation.{w} K = S ⊓ W := by
  let : IsWeaklySaturated.{w} S := hI ▸ (inferInstance : IsWeaklySaturated.{w} (weakSaturation.{w} I))
  let : IsWeaklySaturated.{w} (S ⊓ W) := (isWeaklySaturated_iff_sourceWeaklySaturated _).2 hSat
  let : W.HasTwoOutOfThreeProperty := hTwo
  let : W.RespectsIso := respectsIso_of_isStableUnderComposition (fun _ _ f hf ↦ by
    let : IsIso f := hf
    exact (MorphismProperty.of_isIso (S ⊓ W) f).2)
  obtain ⟨κ, τ, _, _, _, hτ, hIτ, hWτ⟩ := exists_common_rank (C := C) (S := I) hW
  have hcI : I ≤ compactArrows S τ := fun _ _ f hf ↦
    ⟨hI ▸ le_weakSaturation I f hf, (hIτ f hf).2⟩
  obtain ⟨K, _, hK, hKs⟩ := exists_small_compactArrows_generators (τ := τ) (S ⊓ W)
  obtain ⟨G, _, hG, hGs⟩ := exists_small_compactArrows_generators (τ := τ) (⊤ : MorphismProperty C)
  rw [weakSaturation_compactArrows_top] at hGs
  refine ⟨K, inferInstance, hK.trans (fun _ _ _ hf ↦ hf.1), le_antisymm
    (weakSaturation_le (hK.trans (fun _ _ _ hf ↦ hf.1))) ?_⟩
  intro X Y f hf
  rw [hKs]
  obtain ⟨L⟩ := exists_compactPushoutSequence hτ G hGs hG (f := initial.to X) (by trivial)
  obtain ⟨P⟩ := exists_compactPushoutSequence hτ I hI hcI (f := f) hf.1
  exact mem_of_compactRootTreePresentation hτ hWτ I hI hcI
    (compactRootTreePresentation_of_sequences initialIsInitial L P
      (initial_isCardinalPresentable initialIsInitial)) hf.2

end HigherToposTheory
