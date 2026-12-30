module

import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
import HigherToposTheory.Chapter7.StrongCohomologicalDimComplete

/-!
# Witnesses for complete nonabelian band, section, and realizability comparison (HTT Remark 7.2.2.19)

Concrete positive witnesses, moving base changes, and negative controls exercising
`HigherToposTheory.Chapter7.StrongCohomologicalDimComplete`:

1. **Four-way separation of outer band, realizability, and neutrality over `C₂`**:
   - **Neutral (split)**: `GroupExtension.semidirect` for any representable band.
   - **Realized, representable band, yet non-neutral (centerful negative control for the centerless
     converse)**: `zmodTwoFourExtension` (`1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`) has a representable abelian
     band (`GroupBand.isRepresentable_of_commGroup`), yet `¬ zmodTwoFourExtension.HasSection`, and
     its comparison map `zmodTwoFourExtension.comparisonHom` has nontrivial kernel element
     `incl (ofAdd 1) ≠ 1`, proving the centerless hypothesis `Subgroup.center G = ⊥` in
     `GroupExtension.hasSection_iff_band_isRepresentable_of_center_eq_bot` cannot be dropped.
   - **Realized, centerless, non-neutral**: `dihedral5AutExtension`
     (`1 → D₁₀ → Aut(D₁₀) → C₂ → 1`) has `Subgroup.center (DihedralGroup 5) = ⊥`,
     `¬ HasSection`, and `¬ band.IsRepresentable`, with canonical isomorphism
     `comparisonMulEquivOfCenterEqBot`.
   - **Nonrealizable outer band**: `dihedral8Band` on `DihedralGroup 8` has nontrivial central
     obstruction `c2BandObstruction dihedral8Aut (DihedralGroup.r 2) = DihedralGroup.r 4 ≠ 1`, and
     admits no realizing `GroupExtension` in any universe (exercised at both `Type 0` and `Type 1`).
2. **Moving positive base changes along `zmod4To2 : C₄ →* C₂`**:
   - Pulling `dihedral5AutExtension` back along `zmod4To2` produces a split (neutral) extension
     whose pulled-back band is representable.
   - Pulling `dihedral8Band` back along `zmod4To2` yields a representable band realized by a
     split semidirect-product extension.
3. **Bit-product construction witness**: instantiating `c2BitProductExtension` on
   `G = Multiplicative (ZMod 2)` with `φ = 1` and `h = ofAdd 1` produces a concrete non-split
   extension realizing the trivial `C₂`-band (recovering the `C₄` extension mechanism of
   `@Yonoha`'s `#3921#issuecomment-8043438828` §2).
-/

open HigherToposTheory.LowDegreeNonabelianCohomologyDim

namespace HigherToposTheory.Examples.StrongCohomologicalDimComplete

/-! ### 1. Centerful negative control: representable band does NOT imply section when `Z(G) ≠ ⊥` -/

/-- `zmodTwoFourExtension` has a representable band yet admits no section, and its canonical
comparison homomorphism has a nontrivial kernel element coming from the center `Z(ℤ/2) = ℤ/2`. -/
example :
    zmodTwoFourExtension.band.IsRepresentable ∧
      ¬ zmodTwoFourExtension.HasSection ∧
      ∃ e : Multiplicative (ZMod 4),
        e ≠ 1 ∧ e ∈ zmodTwoFourExtension.comparisonHom.ker := by
  refine ⟨zmodTwoFourExtension.band.isRepresentable_of_commGroup,
    zmodTwoFourExtension_not_hasSection,
    zmodTwoFourExtension.incl (Multiplicative.ofAdd (1 : ZMod 2)), ?_, ?_⟩
  · intro h
    have hval := congrArg Multiplicative.toAdd h
    exact absurd hval (by decide)
  · rw [zmodTwoFourExtension.mem_ker_comparisonHom_iff]
    exact ⟨Multiplicative.ofAdd (1 : ZMod 2),
      Subgroup.mem_center_iff.2 (fun y ↦ mul_comm y _), rfl⟩

/-! ### 2. Centerless nonneutral `1`-gerbe (`DihedralGroup 5`) and positive `C₄ → C₂` base change -/

/-- `dihedral5AutExtension` is a centerless nonneutral `1`-gerbe over `C₂` with non-representable
band; its canonical comparison isomorphism preserves `incl`, and pulling back along `C₄ → C₂`
yields a split extension with representable band. -/
example :
    Subgroup.center (DihedralGroup 5) = ⊥ ∧
      ¬ dihedral5AutExtension.HasSection ∧
      ¬ dihedral5AutExtension.band.IsRepresentable ∧
      (dihedral5AutExtension.comparisonMulEquivOfCenterEqBot center_dihedralGroup5_eq_bot
        (dihedral5AutExtension.incl (DihedralGroup.r 1))).1 =
        (MulAut.conj (DihedralGroup.r 1), 1) ∧
      (dihedral5AutExtension.pullback zmod4To2).HasSection ∧
      (dihedral5AutExtension.band.pullback zmod4To2).IsRepresentable := by
  have hsplit := dihedral5AutExtension_pullback_zmod4_hasSection
  have hrep : (dihedral5AutExtension.band.pullback zmod4To2).IsRepresentable := by
    obtain ⟨α, hα⟩ := hsplit.band_isRepresentable
    have heq := dihedral5AutExtension.pullback_band_equiv zmod4To2
    refine ⟨α, fun γ ↦ ?_⟩
    obtain ⟨g₁, hg₁⟩ := heq γ
    obtain ⟨g₂, hg₂⟩ := hα γ
    exact ⟨g₁ * g₂, by rw [hg₁, hg₂, map_mul, mul_assoc]⟩
  exact ⟨center_dihedralGroup5_eq_bot,
    dihedral5AutExtension_not_hasSection,
    dihedral5AutExtension_band_not_isRepresentable,
    by
      rw [GroupExtension.comparisonMulEquivOfCenterEqBot_apply]
      exact dihedral5AutExtension.comparisonHom_incl (DihedralGroup.r 1),
    hsplit, hrep⟩

/-! ### 3. Nonrealizable outer band (`DihedralGroup 8`) and positive `C₄ → C₂` base change -/

/-- `dihedral8Band` has nontrivial central obstruction `r 4 ≠ 1`, admits no realizing extension
in `Type 0` or `Type 1`, yet becomes representable and split-realizable after base change along
`zmod4To2 : C₄ →* C₂`. -/
example :
    c2BandObstruction dihedral8Aut (DihedralGroup.r 2) = DihedralGroup.r 4 ∧
      c2BandObstruction dihedral8Aut (DihedralGroup.r 2) ≠ 1 ∧
      (∀ (E : Type) [Group E]
        (ext : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 8) E),
        ¬ ext.band.Equiv dihedral8Band) ∧
      (∀ (E : Type 1) [Group E]
        (ext : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 8) E),
        ¬ ext.band.Equiv dihedral8Band) ∧
      (dihedral8Band.pullback zmod4To2).IsRepresentable ∧
      ∃ (E : Type) (_ : Group E)
        (ext : GroupExtension (Multiplicative (ZMod 4)) (DihedralGroup 8) E),
        ext.HasSection ∧ ext.band.Equiv (dihedral8Band.pullback zmod4To2) := by
  refine ⟨dihedral8Band_obstruction_eq, ?_, fun _ _ ext ↦ dihedral8Band_not_realizable ext,
    fun _ _ ext ↦ dihedral8Band_not_realizable ext,
    dihedral8Band_pullback_zmod4_isRepresentable,
    dihedral8Band_pullback_zmod4_exists_split_extension⟩
  rw [dihedral8Band_obstruction_eq]
  intro h
  exact absurd (DihedralGroup.r.inj h) (by decide)

/-! ### 4. Bit-product construction witness: non-split `C₂`-extension realizing the trivial band -/

private theorem one_mul_one_eq_conj_zmod2 :
    (1 : MulAut (Multiplicative (ZMod 2))) * 1 =
      MulAut.conj (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [mul_one, conj_eq_one_of_commGroup]

private def zmod2NontrivialBitData : C2BitData (Multiplicative (ZMod 2)) where
  aut := 1
  cocycle := Multiplicative.ofAdd (1 : ZMod 2)
  aut_sq := one_mul_one_eq_conj_zmod2
  aut_cocycle := rfl

/-- Instantiating `c2BitProductExtension` on `G = ℤ/2`, `φ = 1`, `h = 1` recovers a concrete
non-split extension realizing the trivial `C₂`-band. -/
example :
    (c2BitProductExtension zmod2NontrivialBitData).band.Equiv
        (c2Band 1 (Multiplicative.ofAdd (1 : ZMod 2)) one_mul_one_eq_conj_zmod2) ∧
      ¬ (c2BitProductExtension zmod2NontrivialBitData).HasSection := by
  refine ⟨c2BitProductExtension_band_equiv zmod2NontrivialBitData _ one_mul_one_eq_conj_zmod2, ?_⟩
  rintro ⟨s, hs⟩
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hproj : (s u).snd = 1 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hs u)
  have hsq : s u * s u = 1 := by
    rw [← map_mul]
    have hu2 : u * u = 1 := Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) + 1 = 0)
    rw [hu2, map_one]
  have hfst := congrArg C2BitProduct.fst hsq
  change (s u).fst * C2BitProduct.bitAct (1 : MulAut (Multiplicative (ZMod 2))) (s u).snd (s u).fst *
      C2BitProduct.bitCocycle (Multiplicative.ofAdd (1 : ZMod 2)) (s u).snd (s u).snd = 1 at hfst
  simp only [hproj, C2BitProduct.bitAct, C2BitProduct.bitCocycle, one_ne_zero, ↓reduceIte,
    MulAut.one_apply, and_self] at hfst
  have hadd := congrArg Multiplicative.toAdd hfst
  change (Multiplicative.toAdd (s u).fst + Multiplicative.toAdd (s u).fst) + (1 : ZMod 2) = 0 at hadd
  exact (by decide : ∀ x : ZMod 2, (x + x) + (1 : ZMod 2) = 0 → False)
    (Multiplicative.toAdd (s u).fst) hadd

end HigherToposTheory.Examples.StrongCohomologicalDimComplete
