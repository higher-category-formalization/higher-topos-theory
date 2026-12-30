module

import HigherToposTheory.Chapter4.HomComplexConeFiber
import Mathlib.Algebra.Category.Grp.Biproducts

/-! The sign in the Hom-complex cone/fiber isomorphism of Hub #4097: in degree `-1` the second
coordinate of `descCochain a b` is `-a`, not `a`, for cochain complexes of abelian groups. A
concrete instance: `f = 𝟙` on `ℤ[0]`, tested against `W = ℤ[-2]`, with the nonzero cochain
`α : Hom^{-2}(ℤ[0], ℤ[-2])` given by the identity of `ℤ` from degree `0` to degree `-2`. -/

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace HigherToposTheory.HomComplexConeFiber.Examples

theorem homConeIso_neg_one {U V W : CochainComplex AddCommGrpCat.{0} ℤ} (f : U ⟶ V)
    (a : Cochain U W (-1 - 1)) (b : Cochain V W (-1)) :
    (homConeIso (W := W) f).hom.f (-1) (mappingCone.descCochain f a b (by omega)) = (b, -a) := by
  rw [homConeIso_hom_f_descCochain]
  have : (-1 : ℤ).negOnePow = -1 := by decide
  rw [this, Units.neg_smul, one_smul]

/-- In degree `0` the sign is `+1`. -/
theorem homConeIso_zero {U V W : CochainComplex AddCommGrpCat.{0} ℤ} (f : U ⟶ V)
    (a : Cochain U W (0 - 1)) (b : Cochain V W 0) :
    (homConeIso (W := W) f).hom.f 0 (mappingCone.descCochain f a b (by omega)) = (b, a) := by
  rw [homConeIso_hom_f_descCochain, Int.negOnePow_zero, one_smul]

/-- The underlying subgroup of `ℤ` in degree `q` of `ℤ[n]`. -/
abbrev concentratedX (n q : ℤ) : AddSubgroup ℤ := if q = n then ⊤ else ⊥

/-- `ℤ[n]`: the cochain complex with `ℤ` in degree `n`, `0` elsewhere and zero differentials. -/
abbrev concentrated (n : ℤ) : CochainComplex AddCommGrpCat.{0} ℤ where
  X q := AddCommGrpCat.of (concentratedX n q)
  d _ _ := 0

/-- The generator `1` of `ℤ[n]` in degree `n`. -/
def concentratedOne (n : ℤ) : (concentrated n).X n :=
  (⟨1, by rw [concentratedX, ite_eq_left rfl]; exact AddSubgroup.mem_top _⟩ :
    concentratedX n n)

/-- The identity of `ℤ`, from degree `0` of `ℤ[0]` to degree `-2` of `ℤ[-2]`. -/
def generatorShift : (concentrated 0).X 0 ⟶ (concentrated (-2)).X (-2) :=
  AddCommGrpCat.ofHom
    { toFun x := ⟨x.1, by rw [concentratedX, ite_eq_left rfl]; exact AddSubgroup.mem_top _⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The nonzero cochain `α ∈ Hom^{-2}(ℤ[0], ℤ[-2])` supported in degree `0`. -/
def coneTestCochain : Cochain (concentrated 0) (concentrated (-2)) (-1 - 1) :=
  Cochain.single generatorShift (-1 - 1)

/-- `α` sends the generator of `ℤ[0]` to the generator of `ℤ[-2]`. -/
theorem coneTestCochain_v_one :
    ((coneTestCochain.v 0 (-2) (by omega)).hom (concentratedOne 0)).1 = 1 := by
  rw [coneTestCochain, Cochain.single_v]
  rfl

/-- The sign is visible: `-α ≠ α`. -/
theorem neg_coneTestCochain_ne : -coneTestCochain ≠ coneTestCochain := by
  intro h
  have := congrArg (fun γ : Cochain (concentrated 0) (concentrated (-2)) (-1 - 1) ↦
    ((γ.v 0 (-2) (by omega)).hom (concentratedOne 0)).1) h
  simp only [Cochain.neg_v] at this
  change -((coneTestCochain.v 0 (-2) (by omega)).hom (concentratedOne 0)).1 = _ at this
  rw [coneTestCochain_v_one] at this
  exact absurd this (by decide)

/-- **Concrete sign discriminator.** For `f = 𝟙` on `ℤ[0]` and `W = ℤ[-2]`, the cone cochain
`descCochain α 0` of degree `-1` has second coordinate `-α` under `homConeIso`, and `-α ≠ α`. -/
theorem homConeIso_id_concentrated :
    (homConeIso (W := concentrated (-2)) (𝟙 (concentrated 0))).hom.f (-1)
        (mappingCone.descCochain _ coneTestCochain 0 (by omega)) = (0, -coneTestCochain) ∧
      -coneTestCochain ≠ coneTestCochain :=
  ⟨homConeIso_neg_one _ _ _, neg_coneTestCochain_ne⟩

end HigherToposTheory.HomComplexConeFiber.Examples
