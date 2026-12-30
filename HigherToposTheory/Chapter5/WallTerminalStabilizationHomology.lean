/-
Copyright (c) 2026 The Higher Topos Theory Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.WallRelativeConeStabilization
public import HigherToposTheory.Chapter5.WallTerminalEuler
public import Mathlib.Algebra.Homology.SingleHomology

import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Homology of the stabilized terminal cone

In Wall's argument (HTT Remark 5.4.1.6), extending the source by a stalk in degree
`k` contributes a summand to the cone homology in degree `k + 1`. This leaves
the lower homology unchanged.
-/

public section

noncomputable section

open CategoryTheory Category Limits HomologicalComplex

namespace HigherToposTheory

universe u

variable {V : Type*} [Category* V] [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
  [CategoryWithHomology V] {C D : ChainComplex V ℕ}

local notation "stalk[" k ", " F "]" => Functor.obj (single _ (ComplexShape.down ℕ) k) F

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

private def stabilizedHomologyBiprodIso (f : C ⟶ D) (k : ℕ) (F : V) (i : ℕ) :
    (homotopyCofiber (biprod.fst ≫ f : C ⊞ stalk[k, F] ⟶ D)).homology i ≅
      (homotopyCofiber f).homology i ⊞ (stalk[k + 1, F]).homology i :=
  let H := homologyFunctor V (ComplexShape.down ℕ) i
  H.mapIso (wallStabilizedConeIso f k F) ≪≫ H.mapBiprod _ _

@[reassoc]
private lemma stabilizedHomologyBiprodIso_inclusion (f : C ⟶ D) (k : ℕ) (F : V) (i : ℕ) :
    homologyMap (wallStabilizedConeInclusion f k F) i ≫
      (stabilizedHomologyBiprodIso f k F i).hom = biprod.inl := by
  let H := homologyFunctor V (ComplexShape.down ℕ) i
  change H.map (wallStabilizedConeInclusion f k F) ≫
    H.map (wallStabilizedConeIso f k F).hom ≫ (H.mapBiprod _ _).hom = _
  rw [← H.map_comp_assoc, wallStabilizedConeInclusion_iso_hom]
  rw [← cancel_mono (H.mapBiprod (homotopyCofiber f) (stalk[k + 1, F])).inv,
    assoc, Iso.hom_inv_id, comp_id, Functor.mapBiprod_inv, biprod.inl_desc]

/-- Away from the shifted stalk, the strict inclusion of the old cone induces a
homology isomorphism. -/
theorem isIso_homologyMap_wallStabilizedConeInclusion (f : C ⟶ D) (k : ℕ) (F : V)
    (i : ℕ) (hi : i ≠ k + 1) :
    IsIso (homologyMap (wallStabilizedConeInclusion f k F) i) := by
  let e := stabilizedHomologyBiprodIso f k F i
  have hz := isZero_single_obj_homology (ComplexShape.down ℕ) (k + 1) F i hi
  let e₀ : (homotopyCofiber f).homology i ≅
      (homotopyCofiber f).homology i ⊞ (stalk[k + 1, F]).homology i :=
    isoBiprodZero hz
  have he : homologyMap (wallStabilizedConeInclusion f k F) i = (e₀ ≪≫ e.symm).hom := by
    rw [← cancel_mono e.hom, Iso.trans_hom, assoc, Iso.symm_hom, Iso.inv_hom_id, comp_id]
    exact stabilizedHomologyBiprodIso_inclusion f k F i
  rw [he]
  infer_instance

/-- Exactness is preserved in every degree other than `k + 1`, in particular in the
entire range below the terminal group. -/
theorem wallStabilizedCone_exactAt_iff (f : C ⟶ D) (k : ℕ) (F : V) (i : ℕ) (hi : i ≠ k + 1) :
    (homotopyCofiber (biprod.fst ≫ f : C ⊞ stalk[k, F] ⟶ D)).ExactAt i ↔
      (homotopyCofiber f).ExactAt i := by
  let := isIso_homologyMap_wallStabilizedConeInclusion f k F i hi
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact (asIso (homologyMap (wallStabilizedConeInclusion f k F) i)).isZero_iff.symm

/-- At degree `k + 1` the canonical splitting adds `F` to the old cone homology. -/
def wallStabilizedConeTerminalHomologyIso (f : C ⟶ D) (k : ℕ) (F : V) :
    (homotopyCofiber (biprod.fst ≫ f : C ⊞ stalk[k, F] ⟶ D)).homology (k + 1) ≅
      (homotopyCofiber f).homology (k + 1) ⊞ F :=
  stabilizedHomologyBiprodIso f k F (k + 1) ≪≫
    biprod.mapIso (Iso.refl _) (singleObjHomologySelfIso _ _ _)

/-- The terminal homology splitting identifies the old homology map with the left
inclusion. -/
@[reassoc (attr := simp)]
theorem wallStabilizedConeTerminalHomologyIso_inclusion (f : C ⟶ D) (k : ℕ) (F : V) :
    homologyMap (wallStabilizedConeInclusion f k F) (k + 1) ≫
      (wallStabilizedConeTerminalHomologyIso f k F).hom = biprod.inl := by
  simp [wallStabilizedConeTerminalHomologyIso, stabilizedHomologyBiprodIso_inclusion_assoc]

/-- For a bounded finite projective cone exact below `k + 1`, vanishing of the
terminal Wall Euler class gives a finite free source stalk that makes the stabilized
cone exact below `k + 1` with finite free homology in degree `k + 1`. -/
theorem exists_finite_free_wallStabilizedConeTerminalHomology_of_wallEulerChar_eq_zero
    {R : Type u} [Ring R] {L P : ChainComplex (ModuleCat.{u} R) ℕ} (f : L ⟶ P) (k : ℕ)
    [∀ i, Module.Finite R ((homotopyCofiber f).X i)]
    [∀ i, Module.Projective R ((homotopyCofiber f).X i)]
    (hExact : ∀ i < k + 1, (homotopyCofiber f).ExactAt i)
    (hAbove : ∀ i > k + 1, IsZero ((homotopyCofiber f).X i))
    (hχ : wallEulerChar (homotopyCofiber f) (k + 2) = 0) :
    ∃ F : ModuleCat.{u} R, Module.Finite R F ∧ Module.Free R F ∧
      (∀ i < k + 1, (homotopyCofiber (biprod.fst ≫ f : L ⊞ stalk[k, F] ⟶ P)).ExactAt i) ∧
      Module.Finite R ((homotopyCofiber (biprod.fst ≫ f : L ⊞ stalk[k, F] ⟶ P)).homology (k + 1)) ∧
      Module.Free R ((homotopyCofiber (biprod.fst ≫ f : L ⊞ stalk[k, F] ⟶ P)).homology (k + 1)) := by
  let : Module.IsStablyFree R ((homotopyCofiber f).homology (k + 1)) :=
    (wallEulerChar_eq_zero_iff_stablyFree_homology _ _ hExact hAbove).mp hχ
  let : Module.Finite R ((homotopyCofiber f).homology (k + 1)) :=
    (finite_projective_homology_of_exactAt_below_of_isZero_above _ _ hExact hAbove).1
  obtain ⟨N, _, _, hNFinite, hNFree, hProdFree⟩ :=
    Module.IsStablyFree.exist_free_prod R ((homotopyCofiber f).homology (k + 1))
  let F := ModuleCat.of R N
  let e := (wallStabilizedConeTerminalHomologyIso f k F ≪≫
    ModuleCat.biprodIsoProd ((homotopyCofiber f).homology (k + 1)) F).toLinearEquiv
  let := hNFinite
  let := hProdFree
  exact ⟨F, hNFinite, hNFree,
    fun i hi ↦ (wallStabilizedCone_exactAt_iff f k F i hi.ne).2 (hExact i hi),
    Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

end HigherToposTheory
