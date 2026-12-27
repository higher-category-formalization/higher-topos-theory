module

import HigherToposTheory.Chapter7.WielandAttachmentHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Discriminating homology consumers for `WielandPowerAttachment.space k`

Concrete witnesses and contrast cases exercising the singular homology of the literal three-cell
pushout `WielandPowerAttachment.space k`:

1. **Non-contractibility for every `k ≠ 1`:** `H₂(space k; ℤ)` is nontrivial for `k = 0` (`≅ ℤ`)
   and for every `k ≥ 2` (`≅ ZMod k`), ruling out `ContractibleSpace (space k)` — contrasted with
   `k = 1`, where `H₂(space 1; ℤ) ≅ ZMod 1` is `Subsingleton`.
2. **Concrete `k = 2` vs. `k = 0` integral and torsion contrasts:**
   - `H₂(space 2; ℤ)` is nontrivial and annihilated by `2`, while `H_n(space 2; ℤ) = 0` for
     `n ≥ 1, n ≠ 2` (in particular `H₃(space 2; ℤ) = 0`);
   - `H₃(space 0; ℤ)` is nontrivial (unlike `k = 2`);
   - over `ZMod 2`, both `H₂(space 2; ZMod 2)` and `H₃(space 2; ZMod 2)` are nontrivial;
   - over `ZMod 3` and `ℚ`, the augmentation to `Δ[0]` is a `QuasiIso`.
3. **Localized augmentation and degree-0 comparison at `k = 2`:**
   - `Localization.Away (2 : ℤ)` is nontrivial;
   - both the literal singular-nerve augmentation `f₂ : TopCat.toSSet.obj (space 2) ⟶ Δ[0]` and
     the literal topological augmentation `t₂ : space 2 ⟶ TopCat.of PUnit.{1}` induce `QuasiIso`
     with `ModuleCat.of (Localization.Away (2 : ℤ)) (Localization.Away (2 : ℤ))` coefficients;
   - on `H₀`, `SSet.homologyMap f₂ M₂ 0` is an isomorphism commuting with `SSet.homology₀ε`;
   - non-vacuity: the same map `f₂` is **not** a `QuasiIso` over `ℤ` (`AddCommGrpCat.of ℤ`) or
     over `ZMod 2`, and `f₀ : TopCat.toSSet.obj (space 0) ⟶ Δ[0]` is **not** a `QuasiIso` over
     `Localization.Away (2 : ℤ)`.
4. **Concrete `k = 3` coprime coefficient contrast:**
   - `H₃(space 3; ZMod 3)` is nontrivial whereas `H₃(space 3; ZMod 2) = 0` (exercising
     `singularHomology_modSelf` and `singularHomology_coprime_acyclic`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet
open HigherToposTheory HigherToposTheory.WielandPowerAttachment
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandAttachmentHomology

noncomputable section

private abbrev H (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

private theorem nontrivial_of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) [Nontrivial B] :
    Nontrivial A :=
  let ⟨x, y, hxy⟩ := exists_pair_ne B
  ⟨⟨e.inv x, e.inv y, fun h => hxy <| by
    have := congrArg e.hom h
    simpa only [Iso.inv_hom_id_apply] using this⟩⟩

private theorem not_quasiIso_of_nontrivial_homology_pos
    {X : SSet.{0}} (f : X ⟶ (Δ[0] : SSet.{0})) (R : AddCommGrpCat.{0})
    {n : ℕ} (hn : 1 ≤ n) (hnt : Nontrivial ↥(X.homology R n)) :
    ¬ QuasiIso (SSet.chainComplexMap f R) := by
  intro _
  have : IsIso (SSet.homologyMap f R n) := inferInstance
  have : (Δ[0] : SSet.{0}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{0}) (0 + 1)
    infer_instance
  have hTgt : IsZero ((Δ[0] : SSet.{0}).homology R n) :=
    SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{0})) (R := R) n 1 hn
  have hSrc : IsZero (X.homology R n) := hTgt.of_iso (asIso (SSet.homologyMap f R n))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥(X.homology R n)
  have h0 : ∀ z : ↥(X.homology R n), z = 0 := fun z => by
    have hid : 𝟙 (X.homology R n) = 0 := hSrc.eq_of_src _ _
    simpa using ConcreteCategory.congr_hom hid z
  exact hxy ((h0 x).trans (h0 y).symm)

/-- For every `k ≠ 1`, `WielandPowerAttachment.space k` has nontrivial integral `H₂` and is
therefore not contractible. By contrast, `H₂(space 1; ℤ)` is subsingleton. -/
theorem not_contractibleSpace_of_ne_one :
    (∀ k : ℕ, k ≠ 1 → ¬ ContractibleSpace (space k)) ∧
      Subsingleton ((H (AddCommGrpCat.of ℤ) 2).obj (space 1)) := by
  constructor
  · intro k hk hC
    have hZero : IsZero ((H (AddCommGrpCat.of ℤ) 2).obj (space k)) :=
      isZero_singularHomology_of_contractible (space k) (AddCommGrpCat.of ℤ) (by decide)
    have hNt : Nontrivial ((H (AddCommGrpCat.of ℤ) 2).obj (space k)) := by
      rcases k with _ | k
      · obtain ⟨_, _, ⟨e2⟩, _, _⟩ := singularHomology_integral_zero
        exact nontrivial_of_iso e2
      · have hgt : 1 < k + 1 := by omega
        have : Fact (1 < k + 1) := ⟨hgt⟩
        obtain ⟨_, ⟨e2⟩, _⟩ := singularHomology_integral (k + 1) (by omega)
        exact nontrivial_of_iso e2
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ((H (AddCommGrpCat.of ℤ) 2).obj (space k))
    have h0 : ∀ z : ((H (AddCommGrpCat.of ℤ) 2).obj (space k)), z = 0 := fun z => by
      have hid : 𝟙 ((H (AddCommGrpCat.of ℤ) 2).obj (space k)) = 0 := hZero.eq_of_src _ _
      simpa using ConcreteCategory.congr_hom hid z
    exact hxy ((h0 x).trans (h0 y).symm)
  · obtain ⟨_, ⟨e2⟩, _⟩ := singularHomology_integral 1 le_rfl
    refine ⟨fun x y => ?_⟩
    have h := congrArg e2.inv (Subsingleton.elim (e2.hom x) (e2.hom y))
    simpa only [Iso.hom_inv_id_apply] using h

/-- Concrete `k = 2` discriminating witness across integral, mod-`2`, mod-`3`, rational, and
localized `ℤ[1/2]` coefficients, contrasted with `k = 0`. -/
theorem concrete_two_and_zero_contrast :
    let f₂ : TopCat.toSSet.obj (space 2) ⟶ (Δ[0] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let t₂ : space 2 ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let f₀ : TopCat.toSSet.obj (space 0) ⟶ (Δ[0] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let M₂ : ModuleCat.{0} (Localization.Away (2 : ℤ)) :=
      ModuleCat.of (Localization.Away (2 : ℤ)) (Localization.Away (2 : ℤ))
    (Nontrivial ((H (AddCommGrpCat.of ℤ) 2).obj (space 2)) ∧
      (∀ x : (H (AddCommGrpCat.of ℤ) 2).obj (space 2), 2 • x = 0) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ 2 → IsZero ((H (AddCommGrpCat.of ℤ) n).obj (space 2))) ∧
      ¬ QuasiIso (SSet.chainComplexMap f₂ (AddCommGrpCat.of ℤ))) ∧
    (Nontrivial ((H (AddCommGrpCat.of (ZMod 2)) 2).obj (space 2)) ∧
      Nontrivial ((H (AddCommGrpCat.of (ZMod 2)) 3).obj (space 2)) ∧
      ¬ QuasiIso (SSet.chainComplexMap f₂ (AddCommGrpCat.of (ZMod 2)))) ∧
    (QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of (ZMod 3) (ZMod 3))) ∧
      QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of ℚ ℚ))) ∧
    (Nontrivial (Localization.Away (2 : ℤ)) ∧
      QuasiIso (SSet.chainComplexMap f₂ M₂) ∧
      QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} (Localization.Away (2 : ℤ)))).obj
        M₂).map t₂) ∧
      (IsIso (SSet.homologyMap f₂ M₂ 0) ∧
        SSet.homologyMap f₂ M₂ 0 ≫ (Δ[0] : SSet.{0}).homology₀ε M₂ =
          (TopCat.toSSet.obj (space 2)).homology₀ε M₂)) ∧
    (Nontrivial ((H (AddCommGrpCat.of ℤ) 3).obj (space 0)) ∧
      ¬ QuasiIso (SSet.chainComplexMap f₀ (AddCommGrpCat.of (Localization.Away (2 : ℤ))))) := by
  intro f₂ t₂ f₀ M₂
  obtain ⟨_, ⟨eℤ2⟩, hZeroℤ2⟩ := singularHomology_integral 2 (by decide)
  obtain ⟨⟨eMod2_2⟩, ⟨eMod2_3⟩⟩ := singularHomology_modSelf 2
  obtain ⟨_, _, _, ⟨e0_3⟩, _⟩ := singularHomology_integral_zero
  have hNtℤ2 : Nontrivial ↥((TopCat.toSSet.obj (space 2)).homology (AddCommGrpCat.of ℤ) 2) :=
    nontrivial_of_iso eℤ2
  have hNtMod2_2 :
      Nontrivial ↥((TopCat.toSSet.obj (space 2)).homology (AddCommGrpCat.of (ZMod 2)) 2) :=
    nontrivial_of_iso eMod2_2
  have hNtLoc2 : Nontrivial (Localization.Away (2 : ℤ)) :=
    nontrivial_localizationAway 2 (by decide)
  refine ⟨⟨hNtℤ2, ?_, hZeroℤ2, not_quasiIso_of_nontrivial_homology_pos f₂ _ (n := 2) (by decide) hNtℤ2⟩,
    ⟨hNtMod2_2, nontrivial_of_iso eMod2_3,
      not_quasiIso_of_nontrivial_homology_pos f₂ _ (n := 2) (by decide) hNtMod2_2⟩,
    ⟨?_, ?_⟩,
    ⟨hNtLoc2, quasiIso_chainComplexMap_toSSet_localized 2 f₂,
      quasiIso_singularChainComplexMap_localized 2 t₂,
      isIso_homologyMap_zero_toSSet 2 f₂ M₂⟩,
    ⟨nontrivial_of_iso e0_3, ?_⟩⟩
  · intro x
    have h : eℤ2.hom (2 • x) = eℤ2.hom 0 := by
      rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h' := congrArg eℤ2.inv h
    simpa only [Iso.hom_inv_id_apply] using h'
  · exact quasiIso_chainComplexMap_toSSet_module_of_isUnit 2 (ModuleCat.of (ZMod 3) (ZMod 3))
      ⟨ZMod.unitOfCoprime 2 (by decide), ZMod.coe_unitOfCoprime 2 (by decide)⟩ f₂
  · exact quasiIso_chainComplexMap_toSSet_module_of_isUnit 2 (ModuleCat.of ℚ ℚ)
      (isUnit_iff_ne_zero.2 (by norm_num)) f₂
  · obtain ⟨_, _, _, ⟨eLoc0_3⟩, _⟩ :=
      singularHomology_universal 0 (AddCommGrpCat.of (Localization.Away (2 : ℤ)))
    have h0 : (0 : ℕ) • 𝟙 (AddCommGrpCat.of (Localization.Away (2 : ℤ))) = 0 := zero_nsmul _
    have : IsIso (kernel.ι ((0 : ℕ) • 𝟙 (AddCommGrpCat.of (Localization.Away (2 : ℤ))))) :=
      KernelFork.IsLimit.isIso_ι
        (KernelFork.ofι (kernel.ι _) (kernel.condition _)) (kernelIsKernel _) h0
    let e3' : (TopCat.toSSet.obj (space 0)).homology
        (AddCommGrpCat.of (Localization.Away (2 : ℤ))) 3 ≅
        AddCommGrpCat.of (Localization.Away (2 : ℤ)) :=
      eLoc0_3 ≪≫ asIso (kernel.ι ((0 : ℕ) • 𝟙 (AddCommGrpCat.of (Localization.Away (2 : ℤ)))))
    exact not_quasiIso_of_nontrivial_homology_pos f₀ _ (n := 3) (by decide)
      (nontrivial_of_iso e3')

/-- Concrete `k = 3` coprime coefficient contrast: `H₃(space 3; ZMod 3)` is nontrivial whereas
`H₃(space 3; ZMod 2) = 0`. -/
theorem concrete_three_mod_contrast :
    Nontrivial ((H (AddCommGrpCat.of (ZMod 3)) 3).obj (space 3)) ∧
      IsZero ((H (AddCommGrpCat.of (ZMod 2)) 3).obj (space 3)) := by
  obtain ⟨_, ⟨e3_3⟩⟩ := singularHomology_modSelf 3
  exact ⟨nontrivial_of_iso e3_3, singularHomology_coprime_acyclic 3 2 (by decide) 3 (by decide)⟩

end

end HigherToposTheoryExamples.WielandAttachmentHomology
