module

import HigherToposTheory.Chapter6.SpacesVsSetSheaves

/-!
# Examples for HTT Warning 6.5.4.1 (`Shv(X)` versus `Shv_Set(X)`)

Concrete positive and negative witnesses exercising `HigherToposTheory.SpacesVsSetSheaves`:

1. **One-point space `X = PUnit.{u + 2}` (nonempty separation)**:
   - `N(Shv_Set(PUnit)) ≃ τ≤0 Shv(PUnit)` and `Shv_Set(PUnit) ≌ Disc(Shv(PUnit))`.
   - The skyscraper sheaf with stalk `B(ℤ/2)` is an explicit non-`0`-truncated object of
     `Shv(PUnit)` whose global sections equal `B(ℤ/2)`.
   - `N(Shv_Set(PUnit)) ⟶ Shv(PUnit)` is fully faithful with essential image the discrete sheaves,
     but is *not* a categorical equivalence.
   - `Shv(PUnit)` is not categorically equivalent to `nerve 𝒞` for any ordinary category `𝒞`, and
     in particular not to `N(Shv_Set(PUnit))` in either direction.

2. **Two-point discrete space `X = ULift.{u + 1} Bool` (nontrivial topology separation)**:
   - The skyscraper sheaf at `⟨true⟩` with stalk `B(ℤ/2)` has sections `B(ℤ/2)` over `{⟨true⟩}` and
     a contractible space over `{⟨false⟩}`, is not discrete, and separates `Shv(ULift Bool)` from
     `N(Shv_Set(ULift Bool))`.

3. **Empty space `X = PEmpty.{u + 2}` (positive boundary contrast)**:
   - Every sheaf on `PEmpty` is final and discrete, `τ≤0 Shv(PEmpty) = ⊤`, `Shv(PEmpty)` is
     contractible (`Shv(PEmpty) ≃ Δ[0]`), and `N(Shv_Set(PEmpty)) ⟶ Shv(PEmpty)` *is* a
     categorical equivalence, showing that nonemptiness is sharp.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.SpacesVsSetSheaves Opposite SSet
  TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace SpacesVsSetSheavesExamples

noncomputable section

/-! ### 1. One-point space `X = PUnit.{u + 2}` -/

/-- On the one-point space, `Shv_Set(PUnit) ≌ h(τ≤0 Shv(PUnit))`. -/
def pointSetSheavesEquiv :
    SetSheaves PUnit.{u + 2} ≌
      discreteObjectsCategory (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) :=
  setSheavesEquivalenceDiscreteObjects (X := PUnit.{u + 2})

/-- On the one-point space, `N(Shv_Set(PUnit)) ⟶ τ≤0 Shv(PUnit)` is a categorical equivalence. -/
theorem point_setSheavesToTruncated_equiv :
    SimplicialMap.IsCategoricalEquivalence (setSheavesToTruncated PUnit.{u + 2}) :=
  isCategoricalEquivalence_setSheavesToTruncated

/-- On the one-point space, `N(Shv_Set(PUnit)) ⟶ Shv(PUnit)` is fully faithful. -/
theorem point_setSheavesInclusion_fullyFaithful :
    SimplicialMap.IsFullyFaithful (setSheavesInclusion PUnit.{u + 2}) :=
  isFullyFaithful_setSheavesInclusion

/-- Explicit non-`0`-truncated sheaf on the one-point space: global sections `B(ℤ/2)`. -/
def pointBZ2Sheaf : (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  skyscraperSpaceSheaf PUnit.unit classifyingSpaceZMod2.{u}

/-- The global sections of `pointBZ2Sheaf` equal `B(ℤ/2)`. -/
theorem pointBZ2Sheaf_top :
    sheafValue (pointBZ2Sheaf.{u}) ⊤ = spaces.ofKan classifyingSpaceZMod2.{u} :=
  sheafValue_skyscraperSpaceSheaf_top PUnit.unit classifyingSpaceZMod2.{u}

/-- `pointBZ2Sheaf` is not `0`-truncated (not discrete) in `Shv(PUnit)`. -/
theorem pointBZ2Sheaf_not_discrete : ¬ IsDiscreteObject pointBZ2Sheaf.{u} :=
  not_isTruncatedObject_zero_skyscraperSpaceSheaf PUnit.unit classifyingSpaceZMod2.{u}
    not_isHomotopyTruncated_zero_classifyingSpaceZMod2

/-- `pointBZ2Sheaf` does not lie in the essential image of `N(Shv_Set(PUnit)) ⟶ Shv(PUnit)`. -/
theorem pointBZ2Sheaf_not_mem_essImage :
    ¬ (mapHomotopyCategory (setSheavesInclusion PUnit.{u + 2})).essImage
        (HomotopyCategory.mk pointBZ2Sheaf.{u}) := fun h ↦
  pointBZ2Sheaf_not_discrete ((mem_essImage_setSheavesInclusion_iff pointBZ2Sheaf.{u}).1 h)

/-- On the one-point space, `N(Shv_Set(PUnit)) ⟶ Shv(PUnit)` is not a categorical equivalence. -/
theorem point_setSheavesInclusion_not_equiv :
    ¬ SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion PUnit.{u + 2}) :=
  not_isCategoricalEquivalence_setSheavesInclusion

/-- On the one-point space, `Shv(PUnit)` is not equivalent to the nerve of any ordinary category
(in particular, not to `N(Shv_Set(PUnit))`). -/
theorem point_not_equiv_nerve (𝒞 : Type (u + 1)) [SmallCategory 𝒞] :
    (¬ ∃ e : (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) ⟶ nerve 𝒞,
      SimplicialMap.IsCategoricalEquivalence e) ∧
    (¬ ∃ e : nerve 𝒞 ⟶ (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence e) :=
  ⟨not_exists_categoricalEquivalence_to_nerve 𝒞,
   not_exists_categoricalEquivalence_from_nerve 𝒞⟩

/-! ### 2. Two-point discrete space `X = ULift.{u + 1} Bool` -/

/-- The two-point discrete space in `Type (u + 1)`. -/
abbrev TwoPoints : Type (u + 1) := ULift.{u + 1} Bool

/-- Singleton open subset `{⟨b⟩}` in `TwoPoints`. -/
def singletonOpen (b : Bool) : Opens TwoPoints.{u} :=
  ⟨{ULift.up b}, isOpen_discrete _⟩

/-- Skyscraper sheaf at `⟨true⟩` with stalk `B(ℤ/2)` on `TwoPoints`. -/
def twoPointsBZ2Sheaf : (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  skyscraperSpaceSheaf (ULift.up true) classifyingSpaceZMod2.{u}

theorem twoPointsBZ2Sheaf_at_true :
    sheafValue (twoPointsBZ2Sheaf.{u}) (singletonOpen true) =
      spaces.ofKan classifyingSpaceZMod2.{u} :=
  sheafValue_skyscraperSpaceSheaf_of_mem _ _ rfl

theorem twoPointsBZ2Sheaf_not_discrete : ¬ IsDiscreteObject twoPointsBZ2Sheaf.{u} :=
  not_isTruncatedObject_zero_skyscraperSpaceSheaf _ _
    not_isHomotopyTruncated_zero_classifyingSpaceZMod2

theorem twoPoints_not_equiv_setSheaves :
    (¬ ∃ e : (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}) ⟶
        nerve (SetSheaves TwoPoints.{u}),
      SimplicialMap.IsCategoricalEquivalence e) ∧
    (¬ ∃ e : nerve (SetSheaves TwoPoints.{u}) ⟶
        (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence e) :=
  not_exists_categoricalEquivalence_setSheaves

/-! ### 3. Empty space `X = PEmpty.{u + 2}` (positive boundary contrast) -/

/-- On the empty space, every sheaf of spaces is final. -/
theorem empty_every_sheaf_final
    (F : (sheavesOfSpace PEmpty.{u + 2} spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsFinal (sheavesOfSpace PEmpty.{u + 2} spaces.{u} : SSet.{u + 1}) F :=
  isFinal_sheavesOfSpace_of_isEmpty F

/-- On the empty space, `τ≤0 Shv(∅) = ⊤`. -/
theorem empty_truncatedObjects_eq_top :
    truncatedObjects 0 (sheavesOfSpace PEmpty.{u + 2} spaces.{u} : SSet.{u + 1}) = ⊤ :=
  truncatedObjects_zero_sheavesOfSpace_eq_top_of_isEmpty

/-- On the empty space, `Shv(∅)` is contractible (`Shv(∅) ≃ Δ[0]`). -/
theorem empty_sheaves_contractible :
    SimplicialMap.IsCategoricalEquivalence
      (stdSimplex.isTerminalObj₀.from (sheavesOfSpace PEmpty.{u + 2} spaces.{u} : SSet.{u + 1})) :=
  isCategoricalEquivalence_toTerminal_of_isEmpty

/-- On the empty space, `N(Shv_Set(∅)) ⟶ Shv(∅)` *is* a categorical equivalence. -/
theorem empty_setSheavesInclusion_equiv :
    SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion PEmpty.{u + 2}) :=
  isCategoricalEquivalence_setSheavesInclusion_of_isEmpty

/-- The sharp dichotomy instantiated on `PEmpty` and `PUnit`. -/
theorem dichotomy_contrast :
    SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion PEmpty.{u + 2}) ∧
    ¬ SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion PUnit.{u + 2}) :=
  ⟨(isCategoricalEquivalence_setSheavesInclusion_iff_isEmpty (X := PEmpty.{u + 2})).2 inferInstance,
   fun h ↦ ((isCategoricalEquivalence_setSheavesInclusion_iff_isEmpty (X := PUnit.{u + 2})).1 h).false
     PUnit.unit⟩

end

end SpacesVsSetSheavesExamples
