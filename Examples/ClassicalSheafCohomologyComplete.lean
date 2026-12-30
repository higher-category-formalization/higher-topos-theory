module

import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Witnesses for Dold–Kan, Moore homotopy-group, connecting-map, and connectivity-direction continuation (HTT Remark 7.2.2.17)

This file provides concrete positive witnesses, a moving test, and a discriminating negative
control exercising the exported theorems of
`HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete`:

1. **Dold–Kan Eilenberg–MacLane space `K(ℤ/2, 1)` (positive witness)**:
   Instantiates `isEilenbergMacLaneObject_emKanSpace`, `emKanSpaceHomotopyGroupMulEquiv`, and
   `doldKanPiZeroEquivHomologyZero` on `AddCommGrpCat.of (ZMod 2)`, proving `K(ℤ/2, 1)` is an
   Eilenberg–MacLane object of degree `1` in `spaces` with `π₁(K(ℤ/2, 1), 0) ≃* Multiplicative (ZMod 2)`
   (nontrivial).
2. **Clause (2) connectivity-direction counterexample (negative control, `@Yonoha` `#3920#issuecomment-8021637646`)**:
   Applies `not_isNConnective_one_emKanBasepoint` to `AddCommGrpCat.of (ZMod 2)` to show that even
   though `emKanBasepoint (AddCommGrpCat.of (ZMod 2)) 1 : * ⟶ K(ℤ/2, 1)` is an Eilenberg–MacLane
   object of degree `1`, the basepoint morphism itself is **not** `1`-connective in `spaces`
   (connectivity is tested on `K(ℤ/2, 1) ⟶ *`, not on `* ⟶ K(ℤ/2, 1)`).
3. **Arbitrary-site `B(C₂)` without terminal object and sign-vs-trivial moving test (`@Yonoha` `#3920#issuecomment-8040434721`)**:
   Verifies `¬ HasTerminal BC2` (`not_hasTerminal_BC2`), exercises `doldKanGlobalSectionsPiZeroEquivSheafH`
   and `sheafCohomologyIsoRightDerived_arbitrarySite` on `(BC2, ⊥)`, and contrasts the two short
   exact sequences `0 → C₂ → ℤ/4 → C₂ → 0` on `B(C₂)`:
   - **Sign action** (`bc2SignSES`): no `C₂`-invariant lift in the literal fibre `{1, 3}`,
     `δ⁰(1) ≠ 0` (`bc2SignSES_connecting_nonzero`), witnessing `Nontrivial (Sheaf.H bc2ConstZMod2 1)`
     (`bc2_H1_nontrivial`).
   - **Trivial action** (`bc2TrivSES`): equivariant sections `1, 3` in the fibre and `δ⁰ = 0`
     (`bc2TrivSES_connecting_zero`).
4. **Nonzero horseshoe twist, strict path-pullback fibre isomorphism, and splitting-change homotopy**:
   Constructs a nonzero `HorseshoeData` twist `t^0 = (ℚ ↠ ℚ/ℤ) ≠ 0` on the explicit injective
   resolution `0 → ℤ → ℚ → ℚ/ℤ → 0`, exercises `HorseshoeData.strictFiberIso`,
   `fibration_doldKanSSetMap_pathComplexProj`, `pathComplexContraction`, and
   `HorseshoeData.connectingChainMap_homotopy_of_splitting_change`.
-/

namespace HigherToposTheory.Examples.ClassicalSheafCohomologyComplete

open CategoryTheory Category Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.ClassicalSheafCohomologyComplete
open LeanFormalizations.Quasicategories (arrowVertexOfEdge)
open scoped ZeroObject Simplicial SSet.modelCategoryQuillen

noncomputable section

/-! ### 1. Positive witness: Dold–Kan `K(ℤ/2, 1)` and its homotopy groups -/

/-- `K(ℤ/2, 1)` is an Eilenberg–MacLane object of degree `1` in `spaces`. -/
theorem zmod2_emKanSpace_isEM :
    IsEilenbergMacLaneObject 1
      (arrowVertexOfEdge (spacesEdgeOfHom (emKanBasepoint (AddCommGrpCat.of (ZMod 2)) 1))) :=
  isEilenbergMacLaneObject_emKanSpace (AddCommGrpCat.of (ZMod 2)) 1

/-- `π₁(K(ℤ/2, 1), 0) ≃* Multiplicative (ZMod 2)`. -/
def zmod2_emKanSpace_pi1 :
    letI : (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 1)).KanComplex :=
      kanComplex_doldKanSSet _
    SimplicialHomotopyGroup (emKanSpace (AddCommGrpCat.of (ZMod 2)) 1).obj 1
      (0 : (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 1)) _⦋0⦌) ≃*
      Multiplicative (ZMod 2) :=
  emKanSpaceHomotopyGroupMulEquiv (AddCommGrpCat.of (ZMod 2)) 0

/-- `π₁(K(ℤ/2, 1), 0)` is nontrivial (has a non-identity element corresponding to `1 ∈ ZMod 2`). -/
theorem zmod2_emKanSpace_pi1_nontrivial :
    letI : (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 1)).KanComplex :=
      kanComplex_doldKanSSet _
    Nontrivial (SimplicialHomotopyGroup (emKanSpace (AddCommGrpCat.of (ZMod 2)) 1).obj 1
      (0 : (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 1)) _⦋0⦌)) := by
  let _ : (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 1)).KanComplex :=
    kanComplex_doldKanSSet _
  exact zmod2_emKanSpace_pi1.symm.injective.nontrivial

/-- Degree-0 Dold–Kan witness: `π₀(K(ℤ/2, 0)) ≃ ZMod 2`. -/
def zmod2_emKanSpace_pi0 :
    SSet.π₀ (doldKanSSet (singleChainObj (AddCommGrpCat.of (ZMod 2)) 0)) ≃ ZMod 2 :=
  (doldKanPiZeroEquivHomologyZero (singleChainObj (AddCommGrpCat.of (ZMod 2)) 0)).trans
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0
      (AddCommGrpCat.of (ZMod 2))).addCommGroupIsoToAddEquiv.toEquiv

/-! ### 2. Negative control: Clause (2) connectivity direction (`* ⟶ K(ℤ/2, 1)` is NOT `1`-connective) -/

/-- Even though `emKanBasepoint (AddCommGrpCat.of (ZMod 2)) 1 : * ⟶ K(ℤ/2, 1)` is a degree-`1`
Eilenberg–MacLane object (`zmod2_emKanSpace_isEM`), the basepoint morphism itself is **not**
`1`-connective in `spaces`. -/
theorem zmod2_emKanBasepoint_not_one_connective :
    ¬ IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (emKanBasepoint (AddCommGrpCat.of (ZMod 2)) 1)) :=
  not_isNConnective_one_emKanBasepoint (AddCommGrpCat.of (ZMod 2))

/-! ### 3. Arbitrary-site `B(C₂)` without terminal object and `@Yonoha`'s moving test -/

/-- The one-object groupoid site `B(C₂)` has no terminal object. -/
theorem bc2_no_terminal : ¬ HasTerminal BC2 :=
  not_hasTerminal_BC2

/-- Arbitrary-site Dold–Kan global-sections cohomology equivalence on `B(C₂)` (no terminal object):
`π₀(DK(Γ_1(D₁(C₂)))) ≃ H¹(B(C₂); C₂)`. -/
def bc2_doldKan_pi0_equiv_H1 :
    letI := arbitrarySiteGlobalSectionsFunctor_additive (⊥ : GrothendieckTopology BC2)
    SSet.π₀ (doldKanSSet
      (((arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).mapHomologicalComplex _).obj
        (truncatedResolutionChain (injectiveResolution bc2ConstZMod2) 1))) ≃
      Sheaf.H bc2ConstZMod2 1 :=
  doldKanGlobalSectionsPiZeroEquivSheafH (⊥ : GrothendieckTopology BC2)
    (injectiveResolution bc2ConstZMod2) 0

/-- Arbitrary-site right-derived comparison on `(BC2, ⊥)`: `H¹(B(C₂); -) ≅ R¹(Γ_1)`. -/
def bc2_H1_iso_rightDerived :
    letI := arbitrarySiteGlobalSectionsFunctor_additive (⊥ : GrothendieckTopology BC2)
    Sheaf.functorH (⊥ : GrothendieckTopology BC2) 1 ≅
      (arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).rightDerived 1 :=
  sheafCohomologyIsoRightDerived_arbitrarySite (⊥ : GrothendieckTopology BC2) 1

/-- **Moving test contrast (sign vs trivial action on `0 → C₂ → ℤ/4 → C₂ → 0` over `B(C₂)`):**
1. Sign action: no `C₂`-invariant section in `{1, 3}`, `δ⁰(1) ≠ 0`, and `H¹(B(C₂); C₂)` is nontrivial.
2. Trivial action: `1, 3` are equivariant sections in the fibre and `δ⁰ = 0`. -/
theorem bc2_moving_test_sign_vs_triv :
    (¬ ∃ x : ZMod 4, -x = x ∧ (x.val : ZMod 2) = 1) ∧
    (Sheaf.H.δ shortExact_bc2SignSES 0 1 rfl bc2ConstZMod2OneH0 ≠ 0) ∧
    Nontrivial (Sheaf.H bc2ConstZMod2 1) ∧
    (((1 : ZMod 4).val : ZMod 2) = 1 ∧ ((3 : ZMod 4).val : ZMod 2) = 1) ∧
    (∀ z : Sheaf.H bc2ConstZMod2 0, Sheaf.H.δ shortExact_bc2TrivSES 0 1 rfl z = 0) :=
  ⟨bc2SignSES_no_equivariant_section_over_one,
   bc2SignSES_connecting_nonzero,
   bc2_H1_nontrivial,
   bc2TrivSES_equivariant_sections_over_one,
   bc2TrivSES_connecting_zero⟩

/-! ### 4. Explicit nonzero horseshoe twist, strict path-pullback fibre, and splitting-change homotopy -/

/-- The divisible quotient group `ℚ / ℤ`. -/
private abbrev QModZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private def intToRat : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ :=
  AddCommGrpCat.ofHom (Int.castAddHom ℚ)

private def ratToQModZ : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of QModZ :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))

private theorem intToRat_comp_ratToQModZ : intToRat ≫ ratToQModZ = 0 := by
  ext
  change QuotientAddGroup.mk (1 : ℚ) = (0 : QModZ)
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨1, by simp⟩

private def zInjCocomplex : CochainComplex AddCommGrpCat.{0} ℕ where
  X
    | 0 => AddCommGrpCat.of ℚ
    | 1 => AddCommGrpCat.of QModZ
    | _ + 2 => 0
  d
    | 0, 1 => ratToQModZ
    | _, _ => 0
  shape i j hij := by
    match i, j with
    | 0, 1 => exact absurd rfl hij
    | 0, 0 => rfl
    | 0, _ + 2 => rfl
    | _ + 1, _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 0, 1, _ => exact comp_zero
    | 0, 0, _ => exact zero_comp
    | 0, _ + 2, _ => exact zero_comp
    | _ + 1, _, _ => exact zero_comp

private def zInjRes : InjectiveResolution (AddCommGrpCat.of ℤ) where
  cocomplex := zInjCocomplex
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨intToRat, intToRat_comp_ratToQModZ⟩
  injective n := by
    match n with
    | 0 => exact AddCommGrpCat.injective_of_divisible ℚ
    | 1 =>
      let _ : DivisibleBy QModZ ℤ :=
        Function.Surjective.divisibleBy
          (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
          (QuotientAddGroup.mk'_surjective _)
          (fun q n ↦ map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) n q)
      exact AddCommGrpCat.injective_of_divisible QModZ
    | _ + 2 =>
      change Injective (0 : AddCommGrpCat.{0})
      infer_instance
  quasiIso := ⟨fun n ↦ by
    match n with
    | 0 =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · let S₂ : ShortComplex AddCommGrpCat.{0} :=
          ShortComplex.mk intToRat ratToQModZ intToRat_comp_ratToQModZ
        have e : _ ≅ S₂ :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by ext; rfl) (by simp [S₂])
        refine (ShortComplex.exact_and_mono_f_iff_of_iso e).2 ⟨?_, ?_⟩
        · rw [ShortComplex.ab_exact_iff]
          intro q hq
          change (QuotientAddGroup.mk q : QModZ) = 0 at hq
          rw [QuotientAddGroup.eq_zero_iff] at hq
          rcases hq with ⟨k, hk⟩
          exact ⟨k, by simpa [S₂, intToRat] using hk⟩
        · rw [AddCommGrpCat.mono_iff_injective]
          intro a b hab
          exact Int.cast_injective hab
      · rfl
      · rfl
      · rfl
    | 1 =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
        rw [ShortComplex.ab_exact_iff]
        intro y _
        exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) y
      · exact CochainComplex.exactAt_succ_single_obj _ 0
    | n + 2 =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
        exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
      · exact CochainComplex.exactAt_succ_single_obj _ (n + 1)⟩

/-- Zero-twist horseshoe data on `zInjRes`. -/
def zeroHorseshoeZ : HorseshoeData zInjRes zInjRes where
  t _ := 0
  t_comp _ := by simp

/-- Nonzero horseshoe twist `t^0 = (ℚ ↠ ℚ/ℤ) ≠ 0`, `t^{j+1} = 0` on `zInjRes`. -/
def nonzeroHorseshoeZ : HorseshoeData zInjRes zInjRes where
  t
    | 0 => ratToQModZ
    | _ + 1 => 0
  t_comp j := by
    cases j with
    | zero => exact (isZero_zero AddCommGrpCat.{0}).eq_of_tgt _ _
    | succ k => simp

/-- Witness that `nonzeroHorseshoeZ.t 0 ≠ 0` (witnessed on `1/2 ∈ ℚ`). -/
theorem nonzeroHorseshoeZ_t_zero_ne : nonzeroHorseshoeZ.t 0 ≠ 0 := by
  intro h0
  have hhalf : (QuotientAddGroup.mk (1 / 2 : ℚ) : QModZ) = 0 :=
    ConcreteCategory.congr_hom h0 (1 / 2 : ℚ)
  rw [QuotientAddGroup.eq_zero_iff] at hhalf
  rcases hhalf with ⟨k, hk⟩
  have h2 : (2 * k : ℚ) = 1 := by
    have : (k : ℚ) = 1 / 2 := by simpa using hk
    linarith
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Strict chain isomorphism `nonzeroHorseshoeZ.truncChain 1 ≅ D₁(ℤ) ×_{D₂(ℤ)} P(D₂(ℤ))`. -/
def nonzeroHorseshoeZ_strictFiberIso :
    nonzeroHorseshoeZ.truncChain 1 ≅
      pullback (nonzeroHorseshoeZ.connectingChainMap 0)
        (pathComplexProj (truncatedResolutionChain zInjRes 2)) :=
  nonzeroHorseshoeZ.strictFiberIso 0

/-- The path-complex projection `DK(P(D₂(ℤ))) ⟶ DK(D₂(ℤ))` is a Kan fibration. -/
theorem pathComplexProj_zInjRes_fibration :
    HomotopicalAlgebra.Fibration
      (doldKanSSetMap (pathComplexProj (truncatedResolutionChain zInjRes 2))) :=
  fibration_doldKanSSetMap_pathComplexProj (truncatedResolutionChain zInjRes 2)

/-- Explicit splitting-change chain homotopy between `nonzeroHorseshoeZ.connectingChainMap 0` and
`zeroHorseshoeZ.connectingChainMap 0` via `s^0 = 𝟙 ℚ`, `s^{j+1} = 0`. -/
def nonzeroHorseshoeZ_splittingChangeHomotopy :
    Homotopy (nonzeroHorseshoeZ.connectingChainMap 0) (zeroHorseshoeZ.connectingChainMap 0) :=
  HorseshoeData.connectingChainMap_homotopy_of_splitting_change zeroHorseshoeZ nonzeroHorseshoeZ
    (fun j ↦
      match j with
      | 0 => 𝟙 (AddCommGrpCat.of ℚ)
      | _ + 1 => 0)
    (fun j ↦ by
      cases j with
      | zero =>
        show (ratToQModZ - 0 : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of QModZ) =
          𝟙 (AddCommGrpCat.of ℚ) ≫ ratToQModZ -
            ratToQModZ ≫ (0 : AddCommGrpCat.of QModZ ⟶ AddCommGrpCat.of QModZ)
        simp
      | succ k =>
        show (0 - 0 : zInjRes.cocomplex.X (k + 1) ⟶ zInjRes.cocomplex.X (k + 2)) =
          0 ≫ zInjRes.cocomplex.d (k + 1) (k + 2) - zInjRes.cocomplex.d (k + 1) (k + 2) ≫ 0
        simp)
    0

end

end HigherToposTheory.Examples.ClassicalSheafCohomologyComplete
