import HigherToposTheory.Chapter6.LiteralAccessibility
import Examples.AccessibleCoproducts
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart

/-!
# Examples of accessible ∞-categories in the sense of HTT Definition 5.4.2.1

* For a space `x`, the ∞-category of spaces under `x` is accessible: it is equivalent to `Ind_κ(C₀)`
  for some small ∞-category `C₀` and some small regular cardinal `κ`. If `x` is `κ`-compact, then
  this holds for the given `κ`, and a space under `x` is `κ`-compact if and only if the underlying
  space is. For the one-point space these are the pointed spaces.
* The nerve of a small partially ordered set is accessible. For the finite subsets of `ℕ` this gives
  an ∞-category that is accessible and does not have small colimits, so it is not presentable. The
  nerve of the partially ordered set of all subsets of `ℕ` is presentable.
* The discrete category on the class of all small sets is not equivalent to any `Ind_κ(C₀)`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LiteralAccessibility

/-- Spaces under a fixed space `x` form an accessible ∞-category. For the one-point space these are
the pointed spaces. -/
theorem isIndAccessible_spacesUnder (x : spaces.{u} _⦋0⦌) :
    IsIndAccessible.{u}
      (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  isIndAccessible_spaces.simplicialUndercategory _

/-- Every regular cardinal `κ` satisfies `ℵ₀ ≪ κ`. -/
private theorem hasSharpCardinalBound_aleph0 {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSharpCardinalBound Cardinal.aleph0 κ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  by_cases ha₀ : a < Cardinal.aleph0
  · exact (Cardinal.power_lt_aleph0 ha₀ hb).trans_le hκ.aleph0_le
  · exact (Cardinal.power_nat_le (not_lt.1 ha₀)).trans_lt ha

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  simp [SimplexCategory.const_eq_id]

/-- The ∞-category of spaces under `x`. -/
private noncomputable abbrev SpacesUnder (x : spaces.{u} _⦋0⦌) : SSet.{u + 1} :=
  simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})

/-- Let `x` be a `κ`-compact space. Spaces under `x` form a `κ`-accessible ∞-category, and such an
object is `κ`-compact if and only if the underlying space is `κ`-compact. -/
theorem isIndKappaAccessible_spacesUnder {κ : Cardinal.{u}} (x : spaces.{u} _⦋0⦌)
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (SpacesUnder x) κ ∧
      ∀ y : (SpacesUnder x) _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ y ↔
        IsKappaCompactObject.{u + 1, u, u} κ
          ((simplicialUndercategoryProjection _).app (op ⦋0⦌) y) := by
  have hK : HasCardinalLT (Δ[0] : SSet.{u + 1}).N Cardinal.aleph0.{u} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance
  exact (isIndKappaAccessible_spaces hκ).simplicialUndercategory
    (hasSharpCardinalBound_aleph0 hκ) hK (SSet.const x) fun k ↦
      (const_app_zero x k).symm ▸ hx

/-- The nerve of a small partially ordered set is accessible. -/
theorem isIndAccessible_nerve (A : Type u) [PartialOrder A] :
    IsIndAccessible.{u} (nerve (ULift.{u + 1} A)) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact isIndAccessible_iff.2 (((IsAccessibleQuasicategory.ulift_iff.{u, u} (nerve A)).2
    (isAccessibleQuasicategory_nerve_poset A)).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (EndpointChain.posetNerveULiftIso A).hom))

/-- The finite subsets of `ℕ` form an accessible ∞-category that does not have small colimits: there
is no largest finite subset. -/
theorem nerve_finset_nat_accessible_not_admitsSmallColimits :
    IsIndAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Finset ℕ))) := by
  refine ⟨isIndAccessible_nerve _, fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Finset ℕ)).1
    ⟨isIndAccessible_nerve _, h⟩ Set.univ
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  exact hn (Finset.singleton_subset_iff.1 (ht.1 (Set.mem_univ ({n} : Finset ℕ))))

/-- The subsets of `ℕ` form a presentable ∞-category. -/
theorem nerve_set_nat_accessible_admitsSmallColimits :
    IsIndAccessible.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Set ℕ))) :=
  (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Set ℕ)).2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- The discrete category on all small sets is not equivalent to `Ind_κ(C₀)` for any small
∞-category `C₀` and any small regular cardinal `κ`. -/
theorem not_isIndAccessible_nerve_discrete_type : ¬ IsIndAccessible.{0} (nerve (Discrete Type)) :=
  fun h ↦ AccessibleCoproducts.not_isAccessible_discreteType (isIndAccessible_iff.1 h)

end HigherToposTheory.Examples.LiteralAccessibility
