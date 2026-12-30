module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Examples and Negative Controls for HTT Remark 6.4.1.7

Concrete positive witnesses, site-sheaf satisfiability witnesses, and negative controls exercising
`HigherToposTheory.Chapter6.NToposRemarks`:

1. **Rank `n = 0` (non-Boolean 3-element Sierpiński locale `LowerSet (Fin 2)`)**:
   - `nerve (ULift.{1} (LowerSet (Fin 2)))` is a `0`-topos with 3 distinct elements
     `⊥ < LowerSet.Iic 0 < ⊤`.
   - By `IsNTopos.exists_siteSheafEquivalence_with_finiteLimits` and
     `IsNTopos.exists_infinityTopos_truncatedObjects_equivalence`, it arises as
     `truncatedSiteSheaves 0 J` on a small `0`-category `C` with finite limits and Grothendieck
     topology `J`, and as `(truncatedObjects (-1) Y).toSSet` for an `∞`-topos `Y`.
2. **Rank `n = 1` (discrete spaces `Sets = (truncatedObjects 0 spaces.{0}).toSSet`)**:
   - Positive witness: `Sets` is a `1`-topos, hence arises as `truncatedSiteSheaves 1 J` on a
     small `1`-category `C` admitting finite limits equipped with a Grothendieck topology `J`, and
     as `(truncatedObjects 0 Y).toSSet` for an `∞`-topos `Y`.
   - Negative control: `Sets` contains the two-point space `twoPoints`, which is `0`-truncated
     and not `(-1)`-truncated; hence `Sets` is not a `0`-topos, and by
     `isNTopos_iff_exists_siteSheafEquivalence` cannot be categorically equivalent to
     `truncatedSiteSheaves 0 J` for any small `0`-category `C` and Grothendieck topology `J`.
3. **Rank `n = 2` (1-truncated spaces `Groupoids = (truncatedObjects 1 spaces.{0}).toSSet`)**:
   - Positive witness: `Groupoids` is a `2`-topos (genuinely higher-categorical, `n > 1`), hence
     arises as `truncatedSiteSheaves 2 J` on a small `2`-category `C` admitting finite limits
     equipped with a Grothendieck topology `J`.
   - Negative control: `Groupoids` contains `twoPoints`, so it is not a `0`-topos and cannot be
     categorically equivalent to `truncatedSiteSheaves 0 J` for any small `0`-category site `(C, J)`.
4. **Concrete site-sheaf satisfiability witnesses (`opensPUnitTopology` and `nerve (Fin 2)`)**:
   - For the open-cover topology `opensPUnitTopology` on `nerve (Opens PUnit.{1})` (where `⊥ < ⊤`
     and `⊥` is covered by the empty sieve), `SiteSheaves.sheavesOnSite opensPUnitTopology` is
     a topological localization of `presheaves (nerve (Opens PUnit.{1}))` and an `∞`-topos
     (`exists_topologicalLocalization_sheavesOnSite`, `isInfinityTopos_sheavesOnSite`), and
     `truncatedSiteSheaves n opensPUnitTopology` is an `n`-topos for every `n : ℕ`
     (`isNTopos_truncatedSiteSheaves`).
   - Similarly, `truncatedSiteSheaves n (trivialInfinityGrothendieckTopology (nerve (Fin 2)))` is
     an `n`-topos for every `n : ℕ`.
5. **Contrast at `n = ∞` (`spaces.{0}`)**:
   - `spaces.{0}` is an `∞`-topos (`isInfinityTopos_spaces`), yet not a `0`-topos, and therefore
     by `isNTopos_iff_exists_siteSheafEquivalence` is not categorically equivalent to
     `truncatedSiteSheaves 0 J` for any small `0`-category site `(C, J)`.
-/

open CategoryTheory Limits Opposite Order SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.GrothendieckSiteSheaves
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheoryExamples.NToposRemarks

noncomputable section

/-! ### Part 1: Rank `n = 0` (3-element Sierpiński locale `LowerSet (Fin 2)`) -/

/-- The 3-element non-Boolean Sierpiński locale `LowerSet (Fin 2)`. -/
abbrev Sierpinski : Type 0 := LowerSet (Fin 2)

/-- The universe-lifted nerve of the Sierpiński locale in `SSet.{1}`. -/
abbrev SierpinskiNerve : SSet.{1} := nerve (ULift.{1} Sierpinski)

/-- `Sierpinski` has three distinct elements `⊥ < LowerSet.Iic 0 < ⊤`. -/
theorem sierpinski_three_distinct :
    (⊥ : Sierpinski) < LowerSet.Iic (0 : Fin 2) ∧
      LowerSet.Iic (0 : Fin 2) < (⊤ : Sierpinski) := by
  constructor
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have h0 : (0 : Fin 2) ∈ LowerSet.Iic (0 : Fin 2) := LowerSet.mem_Iic_iff.2 le_rfl
    rw [← h] at h0
    exact h0
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have h1 : (1 : Fin 2) ∈ (⊤ : Sierpinski) := trivial
    rw [← h] at h1
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h1

private def posetNerveToULiftIso (P : Type 0) [PartialOrder P] :
    nerve (ULift.{1} P) ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve P) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun F ↦ ULift.up (F ⋙ (show Monotone (ULift.down : ULift.{1} P → P) from
        fun _ _ h ↦ h).functor)
      invFun := fun F ↦ F.down ⋙ (show Monotone (ULift.up : P → ULift.{1} P) from
        fun _ _ h ↦ h).functor
      left_inv := fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      right_inv := fun _ ↦ ULift.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)) })
    (fun _ ↦ rfl)

/-- `SierpinskiNerve` is a `0`-topos (`IsNTopos.{0, 1} 0`). -/
theorem isNTopos_zero_sierpinski : IsNTopos.{0, 1} 0 SierpinskiNerve := by
  rw [isNTopos_zero_iff_isLiteralZeroTopos, isLiteralZeroTopos_iff_exists_locale]
  exact ⟨Sierpinski, inferInstance, Order.Frame.isLocale Sierpinski,
    (posetNerveToULiftIso Sierpinski).hom, categoricalEquivalences.of_isIso _⟩

/-- **Positive `n = 0` witness (HTT Remark 6.4.1.7)**: `SierpinskiNerve` arises as
`truncatedSiteSheaves 0 J` for a small `0`-category `C` with finite limits and Grothendieck
topology `J`, and as `(truncatedObjects (-1) Y).toSSet` for an `∞`-topos `Y`. -/
theorem sierpinski_exists_siteSheafEquivalence_with_finiteLimits :
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : SierpinskiNerve ⟶ truncatedSiteSheaves 0 J),
        categoricalEquivalences e) ∧
    (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
      ∃ e : SierpinskiNerve ⟶ (truncatedObjects (-1) Y).toSSet,
        categoricalEquivalences e) :=
  ⟨isNTopos_zero_sierpinski.exists_siteSheafEquivalence_with_finiteLimits,
    by simpa using isNTopos_zero_sierpinski.exists_infinityTopos_truncatedObjects_equivalence⟩

/-! ### Part 2: Rank `n = 1` (discrete spaces `Sets = τ_{≤0} 𝒮`) -/

/-- The ∞-category of discrete spaces `τ_{≤0} 𝒮`. -/
abbrev Sets : SSet.{1} := (truncatedObjects 0 spaces.{0}).toSSet

private local instance : Sets.Quasicategory := fullSubcategory_quasicategory _

/-- `Sets` is a `1`-topos (`IsNTopos.{0, 1} 1`). -/
theorem isNTopos_one_sets : IsNTopos.{0, 1} 1 Sets := by
  simpa using (isInfinityTopos_spaces.{0}).isNTopos_truncatedObjects 1

/-- **Positive `n = 1` witness (HTT Remark 6.4.1.7)**: `Sets` arises as `truncatedSiteSheaves 1 J`
for a small `1`-category `C` admitting finite limits equipped with a Grothendieck topology `J`,
and as `(truncatedObjects 0 Y).toSSet` for an `∞`-topos `Y`. -/
theorem sets_exists_siteSheafEquivalence_with_finiteLimits :
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 1 C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : Sets ⟶ truncatedSiteSheaves 1 J),
        categoricalEquivalences e) ∧
    (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
      ∃ e : Sets ⟶ (truncatedObjects 0 Y).toSSet, categoricalEquivalences e) :=
  ⟨isNTopos_one_sets.exists_siteSheafEquivalence_with_finiteLimits,
    by simpa using isNTopos_one_sets.exists_infinityTopos_truncatedObjects_equivalence⟩

/-- The discrete two-point space in `SSet.{0}`. -/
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

/-- The two-point space as an object of `spaces.{0}`. -/
def twoPoints : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of TwoPoints)

private theorem isTruncatedObject_twoPoints :
    IsTruncatedObject 0 twoPoints ∧ ¬ IsTruncatedObject (-1) twoPoints :=
  ⟨(isTruncatedObject_spaces_iff _ _).2 (isHomotopyTruncated_zero_const Bool),
    fun h ↦ not_isHomotopyTruncated_twoPoints ((isTruncatedObject_spaces_iff _ _).1 h)⟩

/-- **Negative control (`n = 1` vs `n = 0`)**: `Sets` is not a `0`-topos, and therefore by
`isNTopos_iff_exists_siteSheafEquivalence` cannot be categorically equivalent to
`truncatedSiteSheaves 0 J` for any small `0`-category `C` and Grothendieck topology `J`. -/
theorem sets_not_siteSheafEquivalence_zero :
    ¬ ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : Sets ⟶ truncatedSiteSheaves 0 J),
        categoricalEquivalences e := by
  intro hEq
  have h : IsNTopos.{0, 1} 0 Sets :=
    (isNTopos_iff_exists_siteSheafEquivalence (n := 0)).2 hEq
  let x : Sets _⦋0⦌ :=
    ⟨twoPoints, (mem_fullSubcategory_obj_zero _ _).2 isTruncatedObject_twoPoints.1⟩
  exact isTruncatedObject_twoPoints.2
    ((isTruncatedObject_truncatedObjects_iff admitsFiniteColimits_op_spaces x).1
      (h.isTruncatedObject x))

/-! ### Part 3: Rank `n = 2` (1-truncated spaces `Groupoids = τ_{≤1} 𝒮`) -/

/-- The ∞-category of 1-truncated spaces `τ_{≤1} 𝒮`. -/
abbrev Groupoids : SSet.{1} := (truncatedObjects 1 spaces.{0}).toSSet

private local instance : Groupoids.Quasicategory := fullSubcategory_quasicategory _

/-- `Groupoids` is a `2`-topos (`IsNTopos.{0, 1} 2`). -/
theorem isNTopos_two_groupoids : IsNTopos.{0, 1} 2 Groupoids := by
  simpa using (isInfinityTopos_spaces.{0}).isNTopos_truncatedObjects 2

/-- **Positive `n = 2` witness (HTT Remark 6.4.1.7)**: `Groupoids` is a genuinely
higher-categorical `2`-topos, and arises as `truncatedSiteSheaves 2 J` for a small `2`-category
`C` admitting finite limits equipped with a Grothendieck topology `J`. -/
theorem groupoids_exists_siteSheafEquivalence_with_finiteLimits :
    ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 2 C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : Groupoids ⟶ truncatedSiteSheaves 2 J),
        categoricalEquivalences e :=
  isNTopos_two_groupoids.exists_siteSheafEquivalence_with_finiteLimits

/-- **Negative control (`n = 2` vs `n = 0`)**: `Groupoids` is not a `0`-topos (it contains
`twoPoints`), hence cannot be categorically equivalent to `truncatedSiteSheaves 0 J` for any
small `0`-category site `(C, J)`. -/
theorem groupoids_not_siteSheafEquivalence_zero :
    ¬ ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : Groupoids ⟶ truncatedSiteSheaves 0 J),
        categoricalEquivalences e := by
  intro hEq
  have h : IsNTopos.{0, 1} 0 Groupoids :=
    (isNTopos_iff_exists_siteSheafEquivalence (n := 0)).2 hEq
  have h1 : IsTruncatedObject 1 twoPoints :=
    isTruncatedObject_twoPoints.1.mono (by omega)
  let x : Groupoids _⦋0⦌ := ⟨twoPoints, (mem_fullSubcategory_obj_zero _ _).2 h1⟩
  exact isTruncatedObject_twoPoints.2
    ((isTruncatedObject_truncatedObjects_iff admitsFiniteColimits_op_spaces x).1
      (h.isTruncatedObject x))

/-! ### Part 4: Concrete site-sheaf satisfiability witnesses -/

/-- The open-cover ∞-Grothendieck topology on `nerve (Opens PUnit)` (`⊥ < ⊤`, with `⊥` covered by
the empty sieve). -/
abbrev opensPUnitTopology : InfinityGrothendieckTopology (nerve (Opens PUnit.{1})) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens PUnit.{1})).symm
    (Opens.grothendieckTopology PUnit.{1})

/-- **Site-sheaf satisfiability witness**: on `(nerve (Opens PUnit), opensPUnitTopology)`,
`SiteSheaves.sheavesOnSite opensPUnitTopology` is a topological localization of
`presheaves (nerve (Opens PUnit))` and an `∞`-topos, and `truncatedSiteSheaves n opensPUnitTopology`
is an `n`-topos for every `n : ℕ`. -/
theorem opensPUnit_siteSheaves_topos_and_nTopos (n : ℕ) :
    (∃ L : presheaves (nerve (Opens PUnit.{1})) ⟶
        (SiteSheaves.sheavesOnSite opensPUnitTopology : SSet.{1}),
        IsAccessibleLeftExactLocalization
          (localObjectsFor (SiteSheaves.coveringSubobjectMaps opensPUnitTopology)) L ∧
        IsTopologicalLocalization.{1, 0} L) ∧
    IsInfinityTopos.{0, 1} (SiteSheaves.sheavesOnSite opensPUnitTopology : SSet.{1}) ∧
    IsNTopos.{0, 1} n (truncatedSiteSheaves n opensPUnitTopology) :=
  ⟨exists_topologicalLocalization_sheavesOnSite opensPUnitTopology,
    isInfinityTopos_sheavesOnSite opensPUnitTopology,
    isNTopos_truncatedSiteSheaves n opensPUnitTopology⟩

/-- **Second site-sheaf satisfiability witness**: on `nerve (Fin 2)` with the trivial topology,
`truncatedSiteSheaves n` is an `n`-topos for every `n : ℕ`. -/
theorem fin2_trivial_isNTopos_truncatedSiteSheaves (n : ℕ) :
    IsNTopos.{0, 1} n
      (truncatedSiteSheaves n (trivialInfinityGrothendieckTopology (nerve (Fin 2)))) :=
  isNTopos_truncatedSiteSheaves n (trivialInfinityGrothendieckTopology (nerve (Fin 2)))

/-! ### Part 5: Contrast at `n = ∞` (`spaces.{0}`) -/

/-- **Contrast witness (`n = ∞` vs `n = 0`)**: `spaces.{0}` is an `∞`-topos, yet not a `0`-topos,
and therefore by `isNTopos_iff_exists_siteSheafEquivalence` cannot be categorically equivalent to
`truncatedSiteSheaves 0 J` for any small `0`-category site `(C, J)`. -/
theorem spaces_isInfinityTopos_and_not_siteSheafEquivalence_zero :
    IsInfinityTopos.{0, 1} spaces.{0} ∧
    ¬ ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : spaces.{0} ⟶ truncatedSiteSheaves 0 J),
        categoricalEquivalences e := by
  refine ⟨isInfinityTopos_spaces.{0}, ?_⟩
  intro hEq
  have h : IsNTopos.{0, 1} 0 spaces.{0} :=
    (isNTopos_iff_exists_siteSheafEquivalence (n := 0)).2 hEq
  exact isTruncatedObject_twoPoints.2 (h.isTruncatedObject twoPoints)

end

end HigherToposTheoryExamples.NToposRemarks
