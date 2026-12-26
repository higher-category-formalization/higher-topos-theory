module

public import HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
public import Mathlib.Algebra.Homology.Homotopy

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Chain stabilization for Wall's finiteness obstruction

Adding a two-term identity complex replaces a projective term by a free term, at the
price of adding the same projective complement in the next degree. The Wall Euler class
detects whether the remaining term admits stabilization by a finite free module.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HigherToposTheory

variable {R : Type u} [Ring R]

private theorem stablyFree_top_of_wallEulerChar_eq_zero
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (hfree : ∀ i < n, Module.Free R (C.X i)) (hχ : wallEulerChar C (n + 1) = 0) :
    Module.IsStablyFree R (C.X n) := by
  have hlow : wallEulerChar C n = 0 :=
    wallEulerChar_eq_zero_of_free_below C n hfree
  rw [wallEulerChar_succ, hlow, zero_add] at hχ
  apply (ReducedK0.ofModule_eq_zero_iff (C.X n)).mp
  rcases neg_one_pow_eq_or ℤ n with h | h <;> simpa [h] using hχ

private noncomputable abbrev wallDisk (M : ModuleCat.{u} R) (k : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  double (𝟙 M) (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)

private noncomputable def wallDiskHomotopy (M : ModuleCat.{u} R) (k : ℕ) :
    Homotopy (𝟙 (wallDisk M k)) (0 : wallDisk M k ⟶ wallDisk M k) := by
  let r : (ComplexShape.down ℕ).Rel (k + 1) k := rfl
  let hs : k + 1 ≠ k := Nat.succ_ne_self k
  let P := wallDisk M k
  let e : P.X k ≅ P.X (k + 1) :=
    doubleXIso₁ (𝟙 M) r hs ≪≫ (doubleXIso₀ (𝟙 M) r).symm
  let s (i j : ℕ) : P.X i ⟶ P.X j :=
    if h : i = k ∧ j = k + 1 then eqToHom (by rw [h.1]) ≫ e.hom ≫
      eqToHom (by rw [h.2]) else 0
  have hs₀ : s k (k + 1) = e.hom := by simp [s]
  have hs₁ : s (k + 1) (k + 2) = 0 := by simp [s]
  have hd : P.d (k + 1) k = e.inv := by simp [P, wallDisk, e, double_d _ _ hs]
  refine
    { hom := s
      zero := ?_
      comm := ?_ }
  · intro i j hij
    refine dite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hij r
  · intro i
    by_cases h₀ : i = k
    · subst i
      rw [prevD_eq s r, hs₀, hd, Iso.hom_inv_id]
      have hz : dNext k s = 0 := by
        rw [dNext_nat]
        rw [double_d_eq_zero₀ (𝟙 M) r k (k - 1) hs.symm, zero_comp]
      simp [hz]
      rfl
    · by_cases h₁ : i = k + 1
      · subst i
        rw [dNext_eq s r, hs₀, hd, Iso.inv_hom_id]
        have r' : (ComplexShape.down ℕ).Rel (k + 2) (k + 1) := rfl
        rw [prevD_eq s r', hs₁]
        simp
        rfl
      · exact (isZero_double_X (𝟙 M) r i h₁ h₀).eq_of_src _ _

private noncomputable abbrev addWallDisk (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (k : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  C ⊞ wallDisk M k

private noncomputable def addWallDiskEquiv (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (k : ℕ) : HomotopyEquiv C (addWallDisk C M k) where
  hom := biprod.inl
  inv := biprod.fst
  homotopyHomInvId := Homotopy.ofEq (by simp)
  homotopyInvHomId := by
    let D := wallDisk M k
    have h := ((wallDiskHomotopy M k).compLeft (biprod.snd : C ⊞ D ⟶ D)).compRight
      (biprod.inr : D ⟶ C ⊞ D)
    have hAdd := (Homotopy.ofEq (rfl : biprod.fst ≫ biprod.inl = biprod.fst ≫ biprod.inl)).add h
    have hSplit : Homotopy (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)
        (biprod.fst ≫ biprod.inl : C ⊞ D ⟶ C ⊞ D) := by
      simpa only [zero_comp, comp_zero, add_zero, Category.comp_id] using hAdd
    exact hSplit.symm.trans (Homotopy.ofEq biprod.total)

private noncomputable def addWallDiskTermEquiv (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (k i : ℕ) :
    (addWallDisk C M k).X i ≃ₗ[R] (C.X i × (wallDisk M k).X i) :=
  ((biprodXIso C (wallDisk M k) i) ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

private noncomputable def addWallDiskTermEquivOutside
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (M : ModuleCat.{u} R) (k i : ℕ)
    (h0 : i ≠ k) (h1 : i ≠ k + 1) : (addWallDisk C M k).X i ≃ₗ[R] C.X i := by
  letI : Subsingleton ((wallDisk M k).X i) :=
    ModuleCat.subsingleton_of_isZero (isZero_double_X (𝟙 M) rfl i h1 h0)
  letI : Unique ((wallDisk M k).X i) := uniqueOfSubsingleton 0
  exact (addWallDiskTermEquiv C M k i).trans LinearEquiv.prodUnique

private noncomputable def addWallDiskTermEquivLower
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (M : ModuleCat.{u} R) (k : ℕ) :
    (addWallDisk C M k).X k ≃ₗ[R] (C.X k × M) :=
  (addWallDiskTermEquiv C M k k).trans
    ((LinearEquiv.refl R (C.X k)).prodCongr
      (doubleXIso₁ (𝟙 M) rfl (Nat.succ_ne_self k)).toLinearEquiv)

private theorem addWallDisk_finite_projective (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (k i : ℕ) [∀ j, Module.Finite R (C.X j)]
    [∀ j, Module.Projective R (C.X j)] [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R ((addWallDisk C M k).X i) ∧
      Module.Projective R ((addWallDisk C M k).X i) := by
  have h (e : (addWallDisk C M k).X i ≃ₗ[R] C.X i × M) :
      Module.Finite R ((addWallDisk C M k).X i) ∧
        Module.Projective R ((addWallDisk C M k).X i) :=
    ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  by_cases h0 : i = k
  · subst i
    exact h (addWallDiskTermEquivLower C M k)
  · by_cases h1 : i = k + 1
    · subst i
      exact h ((addWallDiskTermEquiv C M k (k + 1)).trans
        ((LinearEquiv.refl R (C.X (k + 1))).prodCongr (doubleXIso₀ (𝟙 M) rfl).toLinearEquiv))
    · let e := addWallDiskTermEquivOutside C M k i h0 h1
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

private theorem exists_wallModel_freeBelow (C : ChainComplex (ModuleCat.{u} R) ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (N : ℕ) (hbound : ∀ i ≥ N, Subsingleton (C.X i)) :
    ∀ k < N, ∃ D : ChainComplex (ModuleCat.{u} R) ℕ,
      Nonempty (HomotopyEquiv C D) ∧ (∀ i, Module.Finite R (D.X i)) ∧
      (∀ i, Module.Projective R (D.X i)) ∧ (∀ i < k, Module.Free R (D.X i)) ∧
      (∀ i ≥ N, Subsingleton (D.X i)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨C, ⟨HomotopyEquiv.refl C⟩, inferInstance, inferInstance,
      (fun i hi => (Nat.not_lt_zero i hi).elim), hbound⟩
  | succ k ih =>
    intro hk
    obtain ⟨D, ⟨e⟩, hfin, hproj, hfree, hD⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
    let := hfin
    let := hproj
    let Q : FgProjMod R := { carrier := D.X k }
    obtain ⟨m, P, ⟨f⟩⟩ := Q.exists_complement
    let M := ModuleCat.of R P.carrier
    let K := addWallDisk D M k
    have hfinproj i := addWallDisk_finite_projective D M k i
    refine ⟨K, ⟨e.trans (addWallDiskEquiv D M k)⟩, fun i => (hfinproj i).1,
      fun i => (hfinproj i).2, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | hi'
      · let := hfree i hlt
        exact Module.Free.of_equiv
          (addWallDiskTermEquivOutside D M k i (by omega) (by omega)).symm
      · subst i
        exact Module.Free.of_equiv ((addWallDiskTermEquivLower D M k).trans f).symm
    · intro i hi
      let := hD i hi
      exact (addWallDiskTermEquivOutside D M k i (by omega) (by omega)).toEquiv.injective.subsingleton

/-- A bounded complex of finitely generated projectives with vanishing reduced Euler class
is chain-homotopy equivalent to a bounded complex of finitely generated free modules.
One extra degree suffices. -/
theorem exists_bounded_free_homotopyEquiv_of_wallEulerChar_eq_zero
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (hbound : ∀ i ≥ n + 1, Subsingleton (C.X i)) (hχ : wallEulerChar C (n + 1) = 0) :
    ∃ D : ChainComplex (ModuleCat.{u} R) ℕ, Nonempty (HomotopyEquiv C D) ∧
      (∀ i, Module.Finite R (D.X i)) ∧ (∀ i, Module.Free R (D.X i)) ∧
      (∀ i ≥ n + 2, Subsingleton (D.X i)) := by
  obtain ⟨D, ⟨e⟩, hfin, hproj, hfree, hD⟩ :=
    exists_wallModel_freeBelow C (n + 1) hbound n (Nat.lt_succ_self n)
  let := hfin
  let := hproj
  let := e.quasiIso_hom
  have hχD : wallEulerChar D (n + 1) = 0 :=
    (wallEulerChar_eq_of_quasiIso e.hom (n + 1) hbound hD).symm.trans hχ
  let := stablyFree_top_of_wallEulerChar_eq_zero D n hfree hχD
  obtain ⟨P, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R (D.X n)
  let M := ModuleCat.of R P
  let K := addWallDisk D M n
  refine ⟨K, ⟨e.trans (addWallDiskEquiv D M n)⟩,
    fun i => (addWallDisk_finite_projective D M n i).1, ?_, ?_⟩
  · intro i
    by_cases h0 : i = n
    · subst i
      exact Module.Free.of_equiv (addWallDiskTermEquivLower D M n).symm
    · by_cases h1 : i = n + 1
      · subst i
        let := hD (n + 1) (by rfl)
        exact Module.Free.of_equiv ((addWallDiskTermEquiv D M n (n + 1)).trans
          ((LinearEquiv.refl R (D.X (n + 1))).prodCongr (doubleXIso₀ (𝟙 M) rfl).toLinearEquiv)).symm
      · have : Module.Free R (D.X i) := by
          by_cases hi : i < n
          · exact hfree i hi
          · let := hD i (by omega)
            infer_instance
        exact Module.Free.of_equiv (addWallDiskTermEquivOutside D M n i h0 h1).symm
  · intro i hi
    let := hD i (by omega)
    exact (addWallDiskTermEquivOutside D M n i (by omega) (by omega)).toEquiv.injective.subsingleton

end HigherToposTheory
