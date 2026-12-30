module

public import HigherToposTheory.Chapter7.FrameSubterminalTopos

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Moving Examples and Counterexamples for Subterminal Frame Sheaves (HTT Theorem 6.4.2.1)

Concrete tests of `HigherToposTheory.Chapter7.FrameSubterminalTopos` on the four-element Boolean
frame `U = Set Bool` (`∅`, `{false}`, `{true}`, `Set.univ`) with its powerset inclusion order:

1. **Nonprincipal lower set `L = {∅, {false}, {true}}` fails the frame-sheaf covering cone**:
   - `nonprincipalBoolLowerSet` contains `∅`, `{false}`, and `{true}`, whose supremum in
     `ULift.{1, 0} (Set Bool)` is `ULift.up Set.univ ∉ nonprincipalBoolLowerSet`.
   - Its subterminal presheaf `nonprincipalBoolPresheaf` has final (contractible, nonempty) space
     values at `∅`, `{false}`, and `{true}`, an empty space value at `Set.univ`, and explicitly
     **fails** both `IsLimitDiagram` on the covering cone with apex `Set.univ` and base `L` and
     `latticeSheafObjects`.
2. **Empty-support negative control vs. final value at `⊥ = ∅`**:
   - The empty-support subterminal presheaf `emptySupportBoolPresheaf` (`L = ⊥`) has empty value at
     `∅` and fails the empty-base (`T = ⊥`) covering cone.
   - By contrast, every subterminal frame sheaf on `Set Bool` — including the initial subterminal
     frame sheaf `initialBoolFrameSheaf` with principal support `↓∅ = {∅}` — has a final
     (nonempty) space value at `⊥ = ∅`.
3. **Principal supports `↓{false}`, `↓{true}`, `↓Set.univ`, distinct support images, and morphisms**:
   - `initialBoolFrameSheaf`, `falseBoolFrameSheaf`, `trueBoolFrameSheaf`, and `topBoolFrameSheaf`
     are genuine vertices of `(truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet` with
     distinct values under `subterminalFrameSheafSupport (Set Bool)` satisfying `{false} < Set.univ`.
   - Edges in `(truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet` exist from `↓∅` to
     `↓{false}` and from `↓{false}` to `↓Set.univ`, whereas no edge exists from `↓Set.univ` to
     `↓{false}` or in either direction between the incomparable opens `↓{false}` and `↓{true}`.
4. **Unconditional HTT Theorem 6.4.2.1 on `ulift (nerve (Set Bool))`**:
   - Instantiates `zeroTopos_theorem_6421_unconditional_tfae` on
     `(SSet.uliftFunctor.{1, 0}).obj (nerve (Set Bool))` with no `hSheafTopos` premise, witnessing
     Clause (2) (`∃ Y, IsInfinityTopos Y ∧ X ≃ τ_{≤ -1} Y`) and Clause (4)
     (`HasSmallUniversalColimits`).
-/

public section

open CategoryTheory Opposite Order SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.FrameSubterminalToposExamples

noncomputable section

/-! ### 1. The four-element Boolean frame `Set Bool` and nonprincipal lower set `L` -/

/-- `FrameSheaves (Set Bool)` is an `∞`-topos in `SSet.{1}` whose inclusion into diagram spaces
admits a left-exact left adjoint. -/
theorem isInfinityTopos_frameSheaves_setBool :
    IsInfinityTopos.{0, 1} (FrameSheaves (Set Bool)) ∧
      ∃ a : (ihom (nerve (ULift.{1, 0} (Set Bool))ᵒᵖ)).obj spaces.{0} ⟶
          FrameSheaves (Set Bool),
        IsQuasicategoryLeftAdjoint a
          (fullSubcategory ((ihom (nerve (ULift.{1, 0} (Set Bool))ᵒᵖ)).obj spaces.{0})
            (latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0})).ι ∧
        IsLeftExact a :=
  ⟨isInfinityTopos_frameSheaves (Set Bool), exists_leftAdjoint_frameSheaves_ι (Set Bool)⟩

/-- The three proper subsets `{∅, {false}, {true}}` of `Bool` form a lower set in
`ULift.{1, 0} (Set Bool)`. -/
def nonprincipalBoolLowerSet : LowerSet (ULift.{1, 0} (Set Bool)) where
  carrier := Set.ofPred fun p ↦ p.down ≠ Set.univ
  lower' {_ _} hab ha hUniv := ha (Set.eq_univ_of_univ_subset (hUniv ▸ hab))

theorem mem_nonprincipalBoolLowerSet_iff (S : Set Bool) :
    ULift.up S ∈ nonprincipalBoolLowerSet ↔ S ≠ Set.univ :=
  Iff.rfl

/-- `∅`, `{false}`, and `{true}` belong to `nonprincipalBoolLowerSet`, while `Set.univ` does not. -/
theorem nonprincipalBoolLowerSet_members :
    ULift.up (∅ : Set Bool) ∈ nonprincipalBoolLowerSet ∧
      ULift.up ({false} : Set Bool) ∈ nonprincipalBoolLowerSet ∧
      ULift.up ({true} : Set Bool) ∈ nonprincipalBoolLowerSet ∧
      ULift.up (Set.univ : Set Bool) ∉ nonprincipalBoolLowerSet := by
  simp only [mem_nonprincipalBoolLowerSet_iff]
  refine ⟨?_, ?_, ?_, fun h ↦ h rfl⟩
  · intro h
    have hf : false ∈ (∅ : Set Bool) := h.symm ▸ Set.mem_univ false
    exact Set.notMem_empty false hf
  · intro h
    have ht : true ∈ ({false} : Set Bool) := h.symm ▸ Set.mem_univ true
    exact Bool.noConfusion (Set.mem_singleton_iff.1 ht)
  · intro h
    have hf : false ∈ ({true} : Set Bool) := h.symm ▸ Set.mem_univ false
    exact Bool.noConfusion (Set.mem_singleton_iff.1 hf)

/-- The join of `nonprincipalBoolLowerSet` in `ULift.{1, 0} (Set Bool)` is `ULift.up Set.univ`. -/
theorem lowerSetSup_nonprincipalBoolLowerSet :
    lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet = ULift.up Set.univ := by
  apply le_antisymm le_top
  have hFalse : ULift.up ({false} : Set Bool) ≤
      lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet :=
    le_sSup nonprincipalBoolLowerSet_members.2.1
  have hTrue : ULift.up ({true} : Set Bool) ≤
      lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet :=
    le_sSup nonprincipalBoolLowerSet_members.2.2.1
  intro b _
  cases b with
  | false => exact hFalse (Set.mem_singleton false)
  | true => exact hTrue (Set.mem_singleton true)

/-- `nonprincipalBoolLowerSet` is not a principal lower set in `ULift.{1, 0} (Set Bool)`. -/
theorem not_isPrincipalLowerSet_nonprincipalBoolLowerSet :
    ¬ IsPrincipalLowerSet nonprincipalBoolLowerSet := by
  rintro ⟨p, hp⟩
  have hSup : lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet = p := by
    rw [← hp, lowerSetSup_principalLowerSet]
  have hMem : p ∈ nonprincipalBoolLowerSet := by
    rw [← hp]
    exact (le_rfl : p ≤ p)
  rw [← hSup, lowerSetSup_nonprincipalBoolLowerSet] at hMem
  exact nonprincipalBoolLowerSet_members.2.2.2 hMem

/-- The subterminal space-valued presheaf on `Set Bool` with support `{∅, {false}, {true}}`. -/
abbrev nonprincipalBoolPresheaf : nerve (ULift.{1, 0} (Set Bool))ᵒᵖ ⟶ spaces.{0} :=
  lowerSetFramePresheaf (Set Bool) nonprincipalBoolLowerSet

/-- `nonprincipalBoolPresheaf` assigns final (contractible, nonempty) spaces to `∅`, `{false}`, and
`{true}`, and an empty space to `Set.univ`. -/
theorem nonprincipalBoolPresheaf_values :
    IsFinal spaces.{0}
      (nonprincipalBoolPresheaf.app (op ⦋0⦌) (posetOpVertex (ULift.up (∅ : Set Bool)))) ∧
    IsFinal spaces.{0}
      (nonprincipalBoolPresheaf.app (op ⦋0⦌) (posetOpVertex (ULift.up ({false} : Set Bool)))) ∧
    IsFinal spaces.{0}
      (nonprincipalBoolPresheaf.app (op ⦋0⦌) (posetOpVertex (ULift.up ({true} : Set Bool)))) ∧
    IsEmpty ((spaces.vertexEquiv
      (nonprincipalBoolPresheaf.app (op ⦋0⦌)
        (posetOpVertex (ULift.up (Set.univ : Set Bool))))).obj _⦋0⦌) := by
  have hMem (S : Set Bool) :
      Nonempty ((spaces.vertexEquiv
        (nonprincipalBoolPresheaf.app (op ⦋0⦌) (posetOpVertex (ULift.up S)))).obj _⦋0⦌) ↔
        ULift.up S ∈ nonprincipalBoolLowerSet := by
    rw [← mem_posetSupportLowerSet, posetSupportLowerSet_lowerSetFramePresheaf]
  refine ⟨isFinal_of_isTruncatedObject_neg_one
      (isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _ _)
      ((hMem ∅).2 nonprincipalBoolLowerSet_members.1),
    isFinal_of_isTruncatedObject_neg_one
      (isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _ _)
      ((hMem {false}).2 nonprincipalBoolLowerSet_members.2.1),
    isFinal_of_isTruncatedObject_neg_one
      (isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _ _)
      ((hMem {true}).2 nonprincipalBoolLowerSet_members.2.2.1),
    not_nonempty_iff.1 fun h ↦ nonprincipalBoolLowerSet_members.2.2.2 ((hMem Set.univ).1 h)⟩

/-- `nonprincipalBoolPresheaf` explicitly fails the covering limit cone with apex
`Set.univ = ⋁ L` and base `L = {∅, {false}, {true}}`, and therefore fails `latticeSheafObjects`. -/
theorem nonprincipalBoolPresheaf_fails_coveringCone_and_sheaf :
    ¬ IsLimitDiagram
        (posetCone (· ∈ nonprincipalBoolLowerSet)
          (lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet) ≫
          nonprincipalBoolPresheaf) ∧
      ¬ latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0}
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ nonprincipalBoolPresheaf)) := by
  have hNotShv : ¬ latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ nonprincipalBoolPresheaf)) := by
    rw [latticeSheafObjects_lowerSetFramePresheaf_iff]
    exact not_isPrincipalLowerSet_nonprincipalBoolLowerSet
  refine ⟨fun hLim ↦ ?_, hNotShv⟩
  let K := nerve (posetSubBelow (· ∈ nonprincipalBoolLowerSet)
    (lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet))ᵒᵖ
  let q := posetCone (· ∈ nonprincipalBoolLowerSet)
    (lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet) ≫ nonprincipalBoolPresheaf
  have hApexEq : (simplicialJoinInl (Δ[0] : SSet.{1}) K ≫ q).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      nonprincipalBoolPresheaf.app (op ⦋0⦌)
        (posetOpVertex (ULift.up (Set.univ : Set Bool))) := by
    change ((simplicialJoinInl (Δ[0] : SSet.{1}) K ≫
      posetCone (· ∈ nonprincipalBoolLowerSet)
        (lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet)) ≫
      nonprincipalBoolPresheaf).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [posetCone_inl, ← lowerSetSup_nonprincipalBoolLowerSet]
    rfl
  have hBaseEq (k : K _⦋0⦌) :
      (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k =
        nonprincipalBoolPresheaf.app (op ⦋0⦌) (posetOpVertex (nerveEquiv k).unop.1) := by
    change ((simplicialJoinInr (Δ[0] : SSet.{1}) K ≫
      posetCone (· ∈ nonprincipalBoolLowerSet)
        (lowerSetSup (ULift.{1, 0} (Set Bool)) nonprincipalBoolLowerSet)) ≫
      nonprincipalBoolPresheaf).app (op ⦋0⦌) k = _
    rw [posetCone_inr]
    exact congrArg (nonprincipalBoolPresheaf.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hIff := (isLimitDiagram_spaces_of_subterminalValues_iff q
    (hApexEq ▸ isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _ _)
    (fun k ↦ hBaseEq k ▸ isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _ _)).1 hLim
  have hAllBase : ∀ k : K _⦋0⦌,
      Nonempty ((spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)).obj _⦋0⦌) := by
    intro k
    rw [hBaseEq, ← mem_posetSupportLowerSet, posetSupportLowerSet_lowerSetFramePresheaf]
    exact (nerveEquiv k).unop.2.2
  have hApexNe : Nonempty ((spaces.vertexEquiv
      ((simplicialJoinInl (Δ[0] : SSet.{1}) K ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).obj _⦋0⦌) := hIff.2 hAllBase
  rw [hApexEq] at hApexNe
  exact nonprincipalBoolPresheaf_values.2.2.2.false hApexNe.some

/-! ### 2. Empty-support failure vs. mandatory final value at `⊥ = ∅` -/

/-- The empty-support subterminal presheaf (`L = ⊥`) on `Set Bool`. -/
abbrev emptySupportBoolPresheaf : nerve (ULift.{1, 0} (Set Bool))ᵒᵖ ⟶ spaces.{0} :=
  lowerSetFramePresheaf (Set Bool) ⊥

/-- `emptySupportBoolPresheaf` has an empty space value even at `⊥ = ∅` and fails
`latticeSheafObjects` (whereas `lowerSetFramePresheaf (Set Bool) (principalLowerSet _ (ULift.up ∅))`
is final at `∅` and satisfies `latticeSheafObjects`). -/
theorem emptySupport_vs_initialFrameSheaf_at_bot :
    IsEmpty ((spaces.vertexEquiv
      (emptySupportBoolPresheaf.app (op ⦋0⦌)
        (posetOpVertex (ULift.up (∅ : Set Bool))))).obj _⦋0⦌) ∧
    ¬ latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0}
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ emptySupportBoolPresheaf)) ∧
    IsFinal spaces.{0}
      ((lowerSetFramePresheaf (Set Bool)
        (principalLowerSet (ULift.{1, 0} (Set Bool)) (ULift.up (∅ : Set Bool)))).app (op ⦋0⦌)
          (posetOpVertex (⊥ : ULift.{1, 0} (Set Bool)))) ∧
    IsEmpty ((spaces.vertexEquiv
      ((lowerSetFramePresheaf (Set Bool)
        (principalLowerSet (ULift.{1, 0} (Set Bool)) (ULift.up (∅ : Set Bool)))).app (op ⦋0⦌)
          (posetOpVertex (ULift.up ({false} : Set Bool))))).obj _⦋0⦌) := by
  have hEmptyBot : ¬ Nonempty ((spaces.vertexEquiv
      (emptySupportBoolPresheaf.app (op ⦋0⦌)
        (posetOpVertex (ULift.up (∅ : Set Bool))))).obj _⦋0⦌) := by
    rw [← mem_posetSupportLowerSet, posetSupportLowerSet_lowerSetFramePresheaf]
    exact fun h ↦ h
  have hNotShv : ¬ latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ emptySupportBoolPresheaf)) :=
    fun hShv ↦ hEmptyBot ((mem_posetSupportLowerSet _ _).1
      (bot_mem_posetSupportLowerSet_of_latticeSheafObjects emptySupportBoolPresheaf
        (isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) ⊥) hShv))
  let F₀ := lowerSetFramePresheaf (Set Bool)
    (principalLowerSet (ULift.{1, 0} (Set Bool)) (ULift.up (∅ : Set Bool)))
  have hShv₀ : latticeSheafObjects (ULift.{1, 0} (Set Bool)) spaces.{0}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F₀)) :=
    (latticeSheafObjects_lowerSetFramePresheaf_iff (Set Bool) _).2 ⟨ULift.up ∅, rfl⟩
  have hFinal₀ : IsFinal spaces.{0} (F₀.app (op ⦋0⦌) (posetOpVertex ⊥)) :=
    isFinal_bot_of_latticeSheafObjects_subterminal F₀
      (isTruncatedObject_lowerSetFramePresheaf_app (Set Bool) _) hShv₀
  have hEmptyFalse : ¬ Nonempty ((spaces.vertexEquiv
      (F₀.app (op ⦋0⦌) (posetOpVertex (ULift.up ({false} : Set Bool))))).obj _⦋0⦌) := by
    rw [← mem_posetSupportLowerSet, posetSupportLowerSet_lowerSetFramePresheaf]
    intro hLe
    have hf : false ∈ (∅ : Set Bool) := hLe (Set.mem_singleton false)
    exact Set.notMem_empty false hf
  exact ⟨not_nonempty_iff.1 hEmptyBot, hNotShv, hFinal₀, not_nonempty_iff.1 hEmptyFalse⟩

/-! ### 3. Distinct principal subterminal frame sheaves and support-inclusion morphisms -/

/-- The four principal subterminal frame sheaves corresponding to `∅`, `{false}`, `{true}`, and
`Set.univ` in `(truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet`. -/
abbrev initialBoolFrameSheaf :
    ((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet) _⦋0⦌ :=
  principalSubterminalFrameSheaf (Set Bool) (ULift.up ∅)

abbrev falseBoolFrameSheaf :
    ((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet) _⦋0⦌ :=
  principalSubterminalFrameSheaf (Set Bool) (ULift.up {false})

abbrev trueBoolFrameSheaf :
    ((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet) _⦋0⦌ :=
  principalSubterminalFrameSheaf (Set Bool) (ULift.up {true})

abbrev topBoolFrameSheaf :
    ((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet) _⦋0⦌ :=
  principalSubterminalFrameSheaf (Set Bool) (ULift.up Set.univ)

/-- Under `subterminalFrameSheafSupport (Set Bool)`, `falseBoolFrameSheaf` maps strictly below
`topBoolFrameSheaf` (`{false} < Set.univ`), and all four principal subterminal frame sheaves are
distinct. -/
theorem principalBoolFrameSheaves_distinct_and_ordered :
    nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌) falseBoolFrameSheaf) <
      nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌) topBoolFrameSheaf) ∧
    initialBoolFrameSheaf ≠ falseBoolFrameSheaf ∧
    falseBoolFrameSheaf ≠ topBoolFrameSheaf ∧
    falseBoolFrameSheaf ≠ trueBoolFrameSheaf := by
  have hFalse : nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌)
      falseBoolFrameSheaf) = ULift.up ({false} : Set Bool) := by
    rw [subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
    rfl
  have hTop : nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌)
      topBoolFrameSheaf) = ULift.up (Set.univ : Set Bool) := by
    rw [subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
    rfl
  have hInit : nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌)
      initialBoolFrameSheaf) = ULift.up (∅ : Set Bool) := by
    rw [subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
    rfl
  have hTrue : nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌)
      trueBoolFrameSheaf) = ULift.up ({true} : Set Bool) := by
    rw [subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
    rfl
  have hLt : ULift.up ({false} : Set Bool) < ULift.up (Set.univ : Set Bool) := by
    refine lt_of_le_of_ne (Set.subset_univ _) fun h ↦ ?_
    have hEq : ({false} : Set Bool) = Set.univ := congrArg ULift.down h
    have ht : true ∈ ({false} : Set Bool) := hEq.symm ▸ Set.mem_univ true
    exact Bool.noConfusion (Set.mem_singleton_iff.1 ht)
  refine ⟨hFalse.symm ▸ hTop.symm ▸ hLt, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hEq : (∅ : Set Bool) = {false} :=
      congrArg ULift.down (hInit.symm.trans
        ((congrArg (fun x ↦ nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌) x))
          h).trans hFalse))
    have hf : false ∈ (∅ : Set Bool) := hEq.symm ▸ Set.mem_singleton false
    exact Set.notMem_empty false hf
  · exact hLt.ne (hFalse.symm.trans
      ((congrArg (fun x ↦ nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌) x))
        h).trans hTop))
  · have hEq : ({false} : Set Bool) = {true} :=
      congrArg ULift.down (hFalse.symm.trans
        ((congrArg (fun x ↦ nerveEquiv ((subterminalFrameSheafSupport (Set Bool)).app (op ⦋0⦌) x))
          h).trans hTrue))
    have hf : false ∈ ({true} : Set Bool) := hEq ▸ Set.mem_singleton false
    exact Bool.noConfusion (Set.mem_singleton_iff.1 hf)

/-- Edges in `(truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet` match exact support
inclusions: edges exist for `∅ ⊆ {false}` and `{false} ⊆ Set.univ`, while no edge exists for
`Set.univ ⊈ {false}` or in either direction between `{false}` and `{true}`. -/
theorem principalBoolFrameSheaves_edges :
    Nonempty (((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet).Edge
      initialBoolFrameSheaf falseBoolFrameSheaf) ∧
    Nonempty (((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet).Edge
      falseBoolFrameSheaf topBoolFrameSheaf) ∧
    ¬ Nonempty (((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet).Edge
      topBoolFrameSheaf falseBoolFrameSheaf) ∧
    ¬ Nonempty (((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet).Edge
      falseBoolFrameSheaf trueBoolFrameSheaf) ∧
    ¬ Nonempty (((truncatedObjects (-1) (FrameSheaves (Set Bool))).toSSet).Edge
      trueBoolFrameSheaf falseBoolFrameSheaf) := by
  simp only [nonempty_edge_principalSubterminalFrameSheaf_iff]
  refine ⟨Set.empty_subset _, Set.subset_univ _, ?_, ?_, ?_⟩
  · intro h
    have ht : true ∈ ({false} : Set Bool) := h (Set.mem_univ true)
    exact Bool.noConfusion (Set.mem_singleton_iff.1 ht)
  · intro h
    have hf : false ∈ ({true} : Set Bool) := h (Set.mem_singleton false)
    exact Bool.noConfusion (Set.mem_singleton_iff.1 hf)
  · intro h
    have ht : true ∈ ({false} : Set Bool) := h (Set.mem_singleton true)
    exact Bool.noConfusion (Set.mem_singleton_iff.1 ht)

/-! ### 4. Unconditional HTT Theorem 6.4.2.1 on `ulift (nerve (Set Bool))` -/

/-- The universe-lifted nerve of the four-element Boolean frame `Set Bool` in `SSet.{1}`. -/
abbrev setBoolSSet : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve (Set Bool))

/-- `setBoolSSet` is a quasicategory. -/
theorem setBoolSSet_quasicategory : setBoolSSet.Quasicategory :=
  (quasicategory_ulift_iff (nerve (Set Bool))).2 inferInstance

/-- `setBoolSSet` satisfies all four clauses of `zeroTopos_theorem_6421_unconditional_tfae` with no
auxiliary `hSheafTopos` premise, in particular realizing `setBoolSSet` as `τ_{≤ -1} Y` for an
`∞`-topos `Y : SSet.{1}`. -/
theorem setBool_unconditional_theorem_6421 :
    let _ : setBoolSSet.Quasicategory := setBoolSSet_quasicategory
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (e : setBoolSSet ⟶ (subterminalGrothendieckSheaves J).toSSet),
        categoricalEquivalences e) ∧
    (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
      ∃ e : setBoolSSet ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e) ∧
    IsLiteralZeroTopos setBoolSSet ∧
    HasSmallUniversalColimits.{1, 0} setBoolSSet := by
  have : setBoolSSet.Quasicategory := setBoolSSet_quasicategory
  have h0 : IsNCategory 0 setBoolSSet :=
    (isNCategory_zero_nerve (ULift.{1, 0} (Set Bool))).of_iso
      (EndpointChain.posetNerveULiftIso (Set Bool)).symm
  have hPres : IsPresentableQuasicategory.{0, 1} setBoolSSet :=
    (isPresentableQuasicategory_iff_exists_completeLattice h0).2
      ⟨Set Bool, inferInstance, fun s ↦ ⟨sSup s, isLUB_sSup s⟩, ⟨Iso.refl _⟩⟩
  have hLit : IsLiteralZeroTopos setBoolSSet :=
    isLiteralZeroTopos_iff_exists_locale.2
      ⟨Set Bool, inferInstance, Order.Frame.isLocale (Set Bool), 𝟙 _,
        categoricalEquivalences.id_mem _⟩
  have hTFAE := zeroTopos_theorem_6421_unconditional_tfae hPres h0
  exact ⟨(hTFAE.out 3 1).1 hLit, (hTFAE.out 3 2).1 hLit, hLit, (hTFAE.out 3 4).1 hLit⟩

end

end HigherToposTheory.FrameSubterminalToposExamples
