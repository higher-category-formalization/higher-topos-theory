module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Examples for HTT Definition 6.4.1.1

The ∞-category `τ≤0 𝒮` of discrete spaces is the ∞-categorical version of the category of sets.

1. It is a `1`-topos.
2. It is not a `0`-topos, because the space with two points is not `(-1)`-truncated.
3. The full subcategory of its `(-1)`-truncated objects is a `0`-topos.

The two-point space also shows that the ∞-category of all spaces is not a `0`-topos.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.NTopoi

noncomputable section

/-- The ∞-category of discrete spaces. -/
abbrev Sets : SSet.{u + 1} := (truncatedObjects 0 spaces.{u}).toSSet

private local instance : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0

/-- The ∞-category of discrete spaces is a `1`-topos. -/
theorem isNTopos_one_sets : IsNTopos.{u, u + 1} 1 Sets.{u} := by
  let e : PresheafAmbient.presheaves.{u, u + 1} (Δ[0] : SSet.{u}) ≅ spaces.{u} :=
    (uliftFunctorSelfIso.{u + 1} (printedPresheaves _) : _ ≅ printedPresheaves _) ≪≫
      presheaves.pointIso
  let : Sets.{u}.Quasicategory := fullSubcategory_quasicategory _
  exact (isNTopos_truncatedPresheaves.{u, u + 1} (Δ[0] : SSet.{u}) 1).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (truncatedObjectsIsoOfIso e 0).hom)

/-- The space with two points. -/
abbrev TwoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

private theorem not_isHomotopyTruncated_twoPoints : ¬ IsHomotopyTruncated (-1) TwoPoints := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |TwoPoints|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let e := realizationComponentEquiv TwoPoints
  let label : π₀ TwoPoints → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  exact Bool.false_ne_true (congrArg label
    (e.injective (h₀.elim (e (π₀.mk false)) (e (π₀.mk true)))))

/-- The two-point space as an object of `𝒮`. -/
def twoPoints : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of TwoPoints)

private theorem isTruncatedObject_twoPoints :
    IsTruncatedObject 0 twoPoints ∧ ¬ IsTruncatedObject (-1) twoPoints :=
  ⟨(isTruncatedObject_spaces_iff _ _).2 (isHomotopyTruncated_zero_const Bool),
    fun h ↦ not_isHomotopyTruncated_twoPoints ((isTruncatedObject_spaces_iff _ _).1 h)⟩

/-- The ∞-category of all spaces is not a `0`-topos. -/
theorem not_isNTopos_zero_spaces : ¬ IsNTopos.{0, 1} 0 spaces.{0} :=
  fun h ↦ isTruncatedObject_twoPoints.2 (h.isTruncatedObject twoPoints)

/-- The ∞-category of discrete spaces is not a `0`-topos. -/
theorem not_isNTopos_zero_sets : ¬ IsNTopos.{0, 1} 0 Sets.{0} := by
  intro h
  let x : Sets.{0} _⦋0⦌ :=
    ⟨twoPoints, (mem_fullSubcategory_obj_zero _ _).2 isTruncatedObject_twoPoints.1⟩
  -- Truncatedness in `τ≤0 𝒮` is truncatedness in `𝒮`.
  exact isTruncatedObject_twoPoints.2
    ((isTruncatedObject_truncatedObjects_iff admitsFiniteColimits_op_spaces x).1
      (h.isTruncatedObject x))

/-- The `(-1)`-truncated discrete spaces form a `0`-topos, in the sense of locales. -/
example : IsLiteralZeroTopos (truncatedObjects (-1) Sets.{0}).toSSet :=
  isNTopos_zero_iff_isLiteralZeroTopos.1 (isNTopos_one_sets.truncatedObjects_of_le zero_le_one)

end

end HigherToposTheoryExamples.NTopoi
