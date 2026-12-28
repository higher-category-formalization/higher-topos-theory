module

public import HigherToposTheory.Chapter7.BrownGitlerPairing
public import HigherToposTheory.Chapter7.WielandOperationTest
public import HigherToposTheory.Chapter7.WielandTensorWindow
import HigherToposTheory.Chapter7.WielandOperationNaturality

/-!
# Probing the positive tensor by lifted square operations

In the finite windows for the tensor extension problem of HTT Warning 7.2.2.31,
the coefficient of `t^(d-b)` belongs to `J(l)` in degree `b`. We specify it by
pairing with operations from `b` to `l`, lifted to operations from `d` to `e`.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares

/-- A linear lift of operations for each positive polynomial degree in the window. -/
abbrev LiftFamily (B l e : ℕ) :=
  ∀ (d : ℕ), d ≤ B → ∀ (b : ℕ), b < d → OpSpan b l →ₗ[ZMod 2] OpSpan d e

variable {B l e : ℕ}

/-- Assemble the duals of the lifts, with zero constant term and zero outside the window. -/
def probe (U : LiftFamily B l e) (M : UnstableModule)
    (L : M.grade e →ₗ[ZMod 2] ZMod 2) (d : ℕ) :
    M.grade d →ₗ[ZMod 2] (TensorTarget l).grade d :=
  if hd : d ≤ B then
    let dualLift {b : ℕ} (U : OpSpan b l →ₗ[ZMod 2] OpSpan d e) :
        M.grade d →ₗ[ZMod 2] (BrownGitler.representer l).grade b :=
      (BrownGitler.operationEquiv b l).symm.toLinearMap.comp
        (LinearMap.flip {
          toFun := fun T => L.comp ((U T).val M)
          map_add' := by
            intro T S
            rw [map_add]
            exact LinearMap.ext fun _ => map_add L _ _
          map_smul' := by
            intro c T
            rw [map_smul]
            exact LinearMap.ext fun _ => map_smul L _ _ })
    let coeff : M.grade d →ₗ[ZMod 2] TensorGrade (BrownGitler.representer l).toSquareAction d :=
      LinearMap.pi fun b : Fin (d + 1) =>
        if hb : b.val < d then dualLift (U d hd b.val hb) else 0
    coeff.codRestrict (positiveTensorGrade _ d) (by
      intro x
      simp [mem_positiveTensorGrade, coeff])
  else 0

/-- Pairing a positive coefficient with an operation evaluates its lift against `L`. -/
theorem probe_apply (U : LiftFamily B l e) (M : UnstableModule)
    (L : M.grade e →ₗ[ZMod 2] ZMod 2) (d : ℕ) (hd : d ≤ B) (b : ℕ) (hb : b < d)
    (x : M.grade d) (T : OpSpan b l) :
    BrownGitler.operationEquiv b l ((probe U M L d x).val ⟨b, by omega⟩) T =
      L ((U d hd b hb T).val M x) := by
  erw [probe, dite_eq_left hd]
  erw [LinearMap.codRestrict_apply, LinearMap.pi_apply, dite_eq_left hb]
  dsimp only
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- Naturality of the probe holds in every degree, including outside the window. -/
theorem probe_natural (U : LiftFamily B l e) {M N : UnstableModule} (f : M.Hom N)
    (L : N.grade e →ₗ[ZMod 2] ZMod 2) (n : ℕ) (x : M.grade n) :
    probe U N L n (f.map n x) = probe U M (L.comp (f.map e)) n x := by
  by_cases hn : n ≤ B
  · apply Subtype.ext
    funext b
    by_cases hb : b.val < n
    · apply (BrownGitler.operationEquiv b.val l).injective
      apply LinearMap.ext
      intro T
      rw [probe_apply U N L n hn b.val hb, probe_apply U M _ n hn b.val hb,
        opSpan_natural, LinearMap.comp_apply]
    · have h : b = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst b
      exact (probe U N L n (f.map n x)).property.trans
        (probe U M (L.comp (f.map e)) n x).property.symm
  · erw [probe, probe, dite_eq_right hn, dite_eq_right hn]
    rfl

end HigherToposTheory.WielandUnstableSquares
