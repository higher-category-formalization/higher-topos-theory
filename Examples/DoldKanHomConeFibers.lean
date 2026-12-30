module

import HigherToposTheory.Chapter4.DoldKanHomConeFibers
import Mathlib.Algebra.Category.Grp.Biproducts

/-! Nonzero witnesses for the Dold–Kan cone and cocone homotopy fibers of Hub #4097.

* **Cone.** For `f = 𝟙` on `ℤ[0]` and `W = ℤ[-2]`, the degree `-1` cone cochain
  `descCochain α 0` with the nonzero `α ∈ Hom^{-2}(ℤ[0], ℤ[-2])` goes to the path object
  `Q(Hom(ℤ[0], ℤ[-2]))` with endpoints `(0, 0)` and path coordinate `-α ≠ α`, and its original
  projection `inr^*` to `Hom(V, W)` is `0`.
* **Cocone.** For `g = 𝟙` on `ℤ[-2]` and `W = ℤ[0]`, the degree `-1` cocone cochain
  `liftCochain 0 α` goes to the path object with path coordinate `-α ≠ α`: the stock `snd` of the
  mapping cocone is the negative of the fiber coordinate `h` of `d(x, h) = (dx, g x - dh)`.
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex
open HigherToposTheory.HomComplexConeFiber

namespace HigherToposTheory.DoldKanHomConeFibers.Examples

/-- The underlying subgroup of `ℤ` in degree `q` of `ℤ[n]`. -/
abbrev concentratedX (n q : ℤ) : AddSubgroup ℤ := if q = n then ⊤ else ⊥

/-- `ℤ[n]`: `ℤ` in degree `n`, `0` elsewhere, zero differentials. -/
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
def coneTestCochain : Cochain (concentrated 0) (concentrated (-2)) (-2) :=
  Cochain.single generatorShift (-2)

theorem coneTestCochain_v_one :
    ((coneTestCochain.v 0 (-2) (by omega)).hom (concentratedOne 0)).1 = 1 := by
  rw [coneTestCochain, Cochain.single_v]
  rfl

/-- `α` is nonzero: `-α ≠ α`. -/
theorem neg_coneTestCochain_ne : -coneTestCochain ≠ coneTestCochain := by
  intro h
  have := congrArg (fun γ : Cochain (concentrated 0) (concentrated (-2)) (-2) ↦
    ((γ.v 0 (-2) (by omega)).hom (concentratedOne 0)).1) h
  simp only [Cochain.neg_v] at this
  change -((coneTestCochain.v 0 (-2) (by omega)).hom (concentratedOne 0)).1 = _ at this
  rw [coneTestCochain_v_one] at this
  exact absurd this (by decide)

/-- The cone cochain `descCochain α 0` of degree `-1` for `f = 𝟙` on `ℤ[0]`, `W = ℤ[-2]`. -/
noncomputable def coneTest : Cochain (mappingCone (𝟙 (concentrated 0))) (concentrated (-2)) (-1) :=
  mappingCone.descCochain _ coneTestCochain 0 (by omega)

/-- **Cone discriminator.** The map into the path object sends `descCochain α 0` to
`(0, 0, -α)`, with `-α ≠ α`, and its projection `inr^*` is `0`. -/
theorem homConeToPath_coneTest :
    (homConeToPath (concentrated (-2)) (𝟙 (concentrated 0))).f (-1) coneTest =
        (0, 0, -coneTestCochain) ∧ -coneTestCochain ≠ coneTestCochain ∧
      (homComplexPrecomp (concentrated (-2)) (mappingCone.inr (𝟙 (concentrated 0)))).f (-1)
        coneTest = 0 := by
  refine ⟨?_, neg_coneTestCochain_ne, ?_⟩
  · rw [coneTest, homConeToPath_f_descCochain, Cochain.comp_zero]
    have : (-1 : ℤ).negOnePow = -1 := by decide
    rw [this, Units.neg_smul, one_smul]
  · change (Cochain.ofHom (mappingCone.inr _)).comp coneTest (zero_add (-1)) = 0
    simp [coneTest]

/-- The cocone cochain `liftCochain 0 α` of degree `-1` for `g = 𝟙` on `ℤ[-2]`, `W = ℤ[0]`. -/
noncomputable def coconeTest :
    Cochain (concentrated 0) (mappingCocone (𝟙 (concentrated (-2)))) (-1) :=
  mappingCocone.liftCochain _ 0 coneTestCochain (by omega)

/-- **Cocone discriminator.** The map into the path object sends `liftCochain 0 α` to
`(0, 0, -α)`, with `-α ≠ α`. -/
theorem homCoconeToPath_coconeTest :
    (homCoconeToPath (concentrated 0) (𝟙 (concentrated (-2)))).f (-1) coconeTest =
        (0, 0, -coneTestCochain) ∧ -coneTestCochain ≠ coneTestCochain := by
  refine ⟨?_, neg_coneTestCochain_ne⟩
  rw [homCoconeToPath_f_apply, coconeTest, mappingCocone.liftCochain_comp_fst,
    mappingCocone.liftCochain_comp_snd, Cochain.zero_comp]

end HigherToposTheory.DoldKanHomConeFibers.Examples
