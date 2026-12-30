module

import HigherToposTheory.Chapter7.ModuleSheafCohomologyComparison
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-!
# A positive-characteristic witness for the cohomology comparison

On the one-point space with coefficients in the actual field of two
elements, the original unit section gives a nonzero degree-zero class.
The canonical scalar-forgetting comparison carries this class to the
original ordinary cohomology class. In all degrees the stock comparison
is an additive equivalence. The underlying additive group of the field
is not an injective abelian group.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopCat TopologicalSpace Opposite
open HigherToposTheory.FlasqueCohomology HigherToposTheory.OpenExtensionByZero

namespace HigherToposTheory.Examples.FlasqueCohomology

noncomputable section
private abbrev point := TopCat.of PUnit
private abbrev F := sheaf (X := point) (ZMod 2) ⊤
private def scalarUnitHom : moduleCoefficient point (ZMod 2) ⟶ F :=
  (moduleAdj point (ZMod 2)).homEquiv _ _ |>.symm <|
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (supported (ZMod 2) (⊤ : Opens point) ⊤)
      (unitSection (ZMod 2) (⊤ : Opens point)))
private theorem scalarUnitHom_eval :
    ((moduleAdj point (ZMod 2)).homEquiv _ _ scalarUnitHom) 1 =
      unitSection (ZMod 2) (⊤ : Opens point) := by
  let M := ((sheafSections (Opens.grothendieckTopology point) (ModuleCat (ZMod 2))).obj (op ⊤)).obj F
  let f : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ M :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (unitSection (ZMod 2) (⊤ : Opens point)))
  have h := ((moduleAdj point (ZMod 2)).homEquiv _ F).apply_symm_apply f
  exact (congrArg (fun g : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ M => g 1) h).trans (one_smul _ _)
private theorem unit_nonzero : unitSection (ZMod 2) (⊤ : Opens point) ≠ 0 := by
  intro h
  have he := congrArg (fun s : supported (ZMod 2) (⊤ : Opens point) ⊤ => s.val ⟨PUnit.unit, trivial⟩) h
  exact one_ne_zero he

private theorem ordinary_class_eval :
    CategoryTheory.Sheaf.H.equiv₀ ((forgetScalars point (ZMod 2)).obj F) isTerminalTop
      (Ext.mk₀ (homComparison point (ZMod 2) F scalarUnitHom)) =
    unitSection (ZMod 2) (⊤ : Opens point) := by
  unfold CategoryTheory.Sheaf.H.equiv₀
  simp only [AddEquiv.trans_apply]
  have h : Ext.addEquiv₀ (Ext.mk₀ (homComparison point (ZMod 2) F scalarUnitHom)) =
      homComparison point (ZMod 2) F scalarUnitHom :=
    (Ext.addEquiv₀.apply_symm_apply _ : _)
  rw [h, Adjunction.homAddEquiv_apply]
  -- unfold Hom add equivalence and use exact homComparison_adjoint
  change (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    ((abelianAdj point).homEquiv _ _ (homComparison point (ZMod 2) F scalarUnitHom)) = _
  rw [homComparison_adjoint]
  change ((moduleAdj point (ZMod 2)).homEquiv _ _ scalarUnitHom) (integerUnit (ZMod 2) ⟨1⟩) = _
  rw [integerUnit_one]
  exact scalarUnitHom_eval


/-- The comparison evaluated on the original scalar unit class is the original unit section. -/
theorem unitClass_comparison :
    CategoryTheory.Sheaf.H.equiv₀ ((forgetScalars point (ZMod 2)).obj F) isTerminalTop
      (cohomologyComparisonMap F 0 (Ext.mk₀ scalarUnitHom)) =
    unitSection (ZMod 2) (⊤ : Opens point) := by
  rw [cohomologyComparisonMap_mk₀]
  exact ordinary_class_eval

/-- The canonical ordinary cohomology class is nonzero. -/
theorem unitClass_comparison_ne_zero :
    cohomologyComparisonMap F 0 (Ext.mk₀ scalarUnitHom) ≠ 0 := by
  intro h
  have e := unitClass_comparison
  rw [h, map_zero] at e
  exact unit_nonzero e.symm

/-- The scalar-linear degree-zero class is itself nonzero. -/
theorem scalarUnitClass_ne_zero : (Ext.mk₀ scalarUnitHom : moduleH F 0) ≠ 0 := by
  intro h
  exact unitClass_comparison_ne_zero (by rw [h, map_zero])

/-- The same comparison works in every degree for these actual coefficients. -/
example (n : ℕ) : moduleH F n ≃+ CategoryTheory.Sheaf.H ((forgetScalars point (ZMod 2)).obj F) n :=
  cohomologyComparison F n

/-- Over the actual field of two elements, its one-dimensional module is
injective: every injective linear map has a linear left inverse. -/
theorem fieldModule_injective : Injective (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  intro M N g f hf
  obtain ⟨l, hl⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).1 hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
  ext x
  exact congrArg g (DFunLike.congr_fun hl x)

/-- The actual underlying additive group of the field of characteristic two
is not injective: the quotient map from the integers cannot extend along
doubling on the integers. -/
theorem underlyingField_not_injective :
    ¬ Injective ((underlyingAdditive (ZMod 2)).obj (ModuleCat.of (ZMod 2) (ZMod 2))) := by
  intro h
  let := h
  let d : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ)
  have : Mono d := (AddCommGrpCat.mono_iff_injective d).2 (by
    intro a b he
    change (a : ℤ) + a = b + b at he
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) (by simpa only [two_mul] using he))
  let f : AddCommGrpCat.of ℤ ⟶ (underlyingAdditive (ZMod 2)).obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  obtain ⟨g, hg⟩ := Injective.factors f d
  have e := ConcreteCategory.congr_hom hg (1 : ℤ)
  change (g (1 + 1) : ZMod 2) = (1 : ZMod 2) at e
  rw [map_add] at e
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  exact zero_ne_one ((hz (g 1)).symm.trans e)

end

end HigherToposTheory.Examples.FlasqueCohomology
