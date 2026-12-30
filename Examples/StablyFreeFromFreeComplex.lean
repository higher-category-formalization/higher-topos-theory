module

import HigherToposTheory.Chapter4.StablyFreeFromFreeComplex
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Witnesses for HTT Example 4.4.5.1 (converse)

1. A bounded chain complex of finite free `ℤ`-modules supported on `[-2, 2]` with nonzero
   differentials in both even and odd degrees, chain-homotopy equivalent to `ℤ` in degree `0`
   via a contracting homotopy that is **not** square-zero (`h_{-1,0} ∘ h_{-2,-1} ≠ 0`) and does
   **not** satisfy `p ∘ T = 0` (`pr₀ ∘ h_{-1,0} ≠ 0`). Both `chainComplexEvenOddEquiv`,
   `stableFreePresentation_of_homotopyEquiv_single`, and `isStablyFree_of_homotopyEquiv_single`
   apply directly.
2. A negative control over `R = ZMod 2 × ZMod 2`: the first-factor module `FirstFactor` is
   finitely generated projective, not stably free (by base-2 cardinality parity `2^(2a+1) ≠ 2^(2b)`),
   and hence admits no chain-homotopy-equivalent bounded complex of finite free `R`-modules.
-/

open CategoryTheory Limits HigherToposTheory

namespace HigherToposTheory.Examples.StablyFreeFromFreeComplex

section PositiveWitness

private def witnessRank (k : ℤ) : ℕ :=
  if -2 ≤ k ∧ k ≤ 2 then 1 else 0

private abbrev witnessObj (k : ℤ) : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (Fin (witnessRank k) → ℤ)

private lemma witnessRank_eq_one {k : ℤ} (h1 : -2 ≤ k) (h2 : k ≤ 2) : witnessRank k = 1 := by
  simp [witnessRank, h1, h2]

private lemma witnessRank_eq_zero {k : ℤ} (hk : ¬(-2 ≤ k ∧ k ≤ 2)) : witnessRank k = 0 := by
  simp [witnessRank, hk]

private def witnessDMap (i j : ℤ) :
    (Fin (witnessRank i) → ℤ) →ₗ[ℤ] (Fin (witnessRank j) → ℤ) :=
  if h : (i = 2 ∧ j = 1) ∨ (i = -1 ∧ j = -2) then
    { toFun := fun f _ ↦ f ⟨0, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  else 0

private def witnessComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := witnessObj
  d i j := ModuleCat.ofHom (witnessDMap i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    have hcond : ¬((i = 2 ∧ j = 1) ∨ (i = -1 ∧ j = -2)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hij (show (1 : ℤ) + 1 = 2 by omega)
      · exact hij (show (-2 : ℤ) + 1 = -1 by omega)
    simp [witnessDMap, hcond]
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    by_cases h1 : (i = 2 ∧ j = 1) ∨ (i = -1 ∧ j = -2)
    · have h2 : ¬((j = 2 ∧ k = 1) ∨ (j = -1 ∧ k = -2)) := by omega
      simp [witnessDMap, h2]
    · simp [witnessDMap, h1]

private instance (i : ℤ) : Module.Free ℤ (witnessComplex.X i) :=
  inferInstanceAs (Module.Free ℤ (Fin (witnessRank i) → ℤ))

private instance (i : ℤ) : Module.Finite ℤ (witnessComplex.X i) :=
  inferInstanceAs (Module.Finite ℤ (Fin (witnessRank i) → ℤ))

private noncomputable abbrev zSingle : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)

private def evalZero : witnessComplex.X 0 ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom
    { toFun := fun f : Fin (witnessRank 0) → ℤ ↦ f ⟨0, by decide⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def constZero : ModuleCat.of ℤ ℤ ⟶ witnessComplex.X 0 :=
  ModuleCat.ofHom
    { toFun := fun (z : ℤ) (_ : Fin (witnessRank 0)) ↦ z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def witnessHom : witnessComplex ⟶ zSingle :=
  HomologicalComplex.mkHomToSingle evalZero
    (fun i hi ↦ by
      have hi1 : i = 1 := by
        change (0 : ℤ) + 1 = i at hi
        omega
      subst hi1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      simp [witnessComplex, witnessDMap, evalZero]
      rfl)

private noncomputable def witnessInv : zSingle ⟶ witnessComplex :=
  HomologicalComplex.mkHomFromSingle constZero
    (fun k hk ↦ by
      have hk1 : k = -1 := by
        change k + 1 = (0 : ℤ) at hk
        omega
      subst hk1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp [witnessComplex, witnessDMap, constZero]
      rfl)

private lemma witnessInv_comp_witnessHom : witnessInv ≫ witnessHom = 𝟙 zSingle := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    witnessInv, witnessHom, HomologicalComplex.mkHomFromSingle_f,
    HomologicalComplex.mkHomToSingle_f, Category.assoc]
  have hmid : constZero ≫ evalZero = 𝟙 (ModuleCat.of ℤ ℤ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  rw [reassoc_of% hmid, Iso.hom_inv_id]

private def witnessHMap (i j : ℤ) :
    (Fin (witnessRank i) → ℤ) →ₗ[ℤ] (Fin (witnessRank j) → ℤ) :=
  if h : (-2 ≤ i ∧ i ≤ 1) ∧ j = i + 1 then
    { toFun := fun f _ ↦ -f ⟨0, by
        have hr : witnessRank i = 1 := witnessRank_eq_one h.1.1 (by omega)
        omega⟩
      map_add' := fun _ _ ↦ by ext; simp [add_comm]
      map_smul' := fun _ _ ↦ by ext; simp }
  else 0

private def witnessHHom (i j : ℤ) : witnessComplex.X i ⟶ witnessComplex.X j :=
  ModuleCat.ofHom (witnessHMap i j)

private noncomputable def witnessHomotopy :
    Homotopy (witnessHom ≫ witnessInv) (𝟙 witnessComplex) where
  hom := witnessHHom
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    have hcond : ¬((-2 ≤ i ∧ i ≤ 1) ∧ j = i + 1) := by
      rintro ⟨_, rfl⟩
      exact hij (show i + 1 = i + 1 from rfl)
    simp [witnessHHom, witnessHMap, hcond]
    rfl
  comm k := by
    have hdN : dNext k witnessHHom = witnessComplex.d k (k - 1) ≫ witnessHHom (k - 1) k :=
      dNext_eq witnessHHom (show (ComplexShape.down ℤ).Rel k (k - 1) by change (k - 1) + 1 = k; omega)
    have hpD : prevD k witnessHHom = witnessHHom k (k + 1) ≫ witnessComplex.d (k + 1) k :=
      prevD_eq witnessHHom (show (ComplexShape.down ℤ).Rel (k + 1) k from rfl)
    rw [hdN, hpD]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    funext idx
    by_cases hk : -2 ≤ k ∧ k ≤ 2
    · have hidx : idx = ⟨0, by
          have hr : witnessRank k = 1 := witnessRank_eq_one hk.1 hk.2
          omega⟩ := by
        apply Fin.ext
        have hlt := idx.isLt
        have hr : witnessRank k = 1 := witnessRank_eq_one hk.1 hk.2
        omega
      subst hidx
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · have hzero : IsZero (zSingle.X (-2)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) (-2)
            (by decide)
        have hf0 : witnessHom.f (-2) = 0 := hzero.eq_of_tgt _ _
        rw [HomologicalComplex.comp_f, hf0, zero_comp]
        change (0 : ℤ) = 0 + (-f ⟨0, by decide⟩) + f ⟨0, by decide⟩
        omega
      · have hzero : IsZero (zSingle.X (-1)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) (-1)
            (by decide)
        have hf0 : witnessHom.f (-1) = 0 := hzero.eq_of_tgt _ _
        rw [HomologicalComplex.comp_f, hf0, zero_comp]
        change (0 : ℤ) = (-f ⟨0, by decide⟩) + 0 + f ⟨0, by decide⟩
        omega
      · have h0 : (witnessHom ≫ witnessInv).f 0 = evalZero ≫ constZero := by
          simp only [HomologicalComplex.comp_f, witnessHom, witnessInv,
            HomologicalComplex.mkHomToSingle_f, HomologicalComplex.mkHomFromSingle_f,
            Category.assoc, Iso.inv_hom_id_assoc]
        rw [h0]
        change f ⟨0, by decide⟩ = 0 + 0 + f ⟨0, by decide⟩
        omega
      · have hzero : IsZero (zSingle.X 1) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) 1
            (by decide)
        have hf0 : witnessHom.f 1 = 0 := hzero.eq_of_tgt _ _
        rw [HomologicalComplex.comp_f, hf0, zero_comp]
        change (0 : ℤ) = 0 + (-f ⟨0, by decide⟩) + f ⟨0, by decide⟩
        omega
      · have hzero : IsZero (zSingle.X 2) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) 2
            (by decide)
        have hf0 : witnessHom.f 2 = 0 := hzero.eq_of_tgt _ _
        rw [HomologicalComplex.comp_f, hf0, zero_comp]
        change (0 : ℤ) = (-f ⟨0, by decide⟩) + 0 + f ⟨0, by decide⟩
        omega
    · have hr : witnessRank k = 0 := witnessRank_eq_zero hk
      exact absurd idx.isLt (by omega)

private noncomputable def witnessHomotopyEquiv :
    HomotopyEquiv witnessComplex zSingle where
  hom := witnessHom
  inv := witnessInv
  homotopyHomInvId := witnessHomotopy
  homotopyInvHomId := Homotopy.ofEq witnessInv_comp_witnessHom

/-- The homotopy in the witness is genuinely NOT square-zero (`h_{-1,0} ∘ h_{-2,-1} ≠ 0`). -/
theorem witnessHomotopy_not_square_zero :
    witnessHomotopy.hom (-2) (-1) ≫ witnessHomotopy.hom (-1) 0 ≠ 0 := by
  intro h0
  have heval := congrArg (fun φ : witnessComplex.X (-2) ⟶ witnessComplex.X 0 ↦
    φ.hom (fun _ ↦ (1 : ℤ)) ⟨0, by decide⟩) h0
  change (-(-(1 : ℤ))) = 0 at heval
  omega

/-- The homotopy in the witness does NOT satisfy `p ∘ T = 0` (`pr₀ ∘ h_{-1,0} ≠ 0`). -/
theorem witnessHomotopy_pr_comp_odd_ne_zero :
    witnessHomotopy.hom (-1) 0 ≫ witnessHom.f 0 ≠ 0 := by
  intro h0
  let iso0 := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ)
  have h1 : witnessHomotopy.hom (-1) 0 ≫ witnessHom.f 0 ≫ iso0.hom = 0 := by
    rw [← Category.assoc, h0, zero_comp]
  have h2 : witnessHom.f 0 ≫ iso0.hom = evalZero := by
    simp [witnessHom, iso0]
  rw [h2] at h1
  have heval := congrArg (fun φ : witnessComplex.X (-1) ⟶ ModuleCat.of ℤ ℤ ↦
    φ.hom (fun _ ↦ (1 : ℤ))) h1
  change (-1 : ℤ) = 0 at heval
  omega

/-- Applying the bundled theorem to the non-normalized witness recovers `Module.IsStablyFree ℤ ℤ`. -/
example : Module.IsStablyFree ℤ ℤ :=
  isStablyFree_of_homotopyEquiv_single witnessComplex
    ⟨Finset.Icc (-2) 2, fun i hi ↦ by
      have hnot : ¬(-2 ≤ i ∧ i ≤ 2) := by simpa [Finset.mem_Icc] using hi
      have hr : witnessRank i = 0 := witnessRank_eq_zero hnot
      change Subsingleton (Fin (witnessRank i) → ℤ)
      rw [hr]
      infer_instance⟩
    witnessHomotopyEquiv

/-- Applying the explicit presentation theorem to the witness returns an actual linear
equivalence `(ℤ × (Fin a → ℤ)) ≃ₗ[ℤ] (Fin b → ℤ)`. -/
example : ∃ a b : ℕ, Nonempty ((ℤ × (Fin a → ℤ)) ≃ₗ[ℤ] (Fin b → ℤ)) := by
  obtain ⟨a, b, eqv⟩ := stableFreePresentation_of_homotopyEquiv_single witnessComplex
    (Finset.Icc (-2) 2)
    (fun i hi ↦ by
      have hnot : ¬(-2 ≤ i ∧ i ≤ 2) := by simpa [Finset.mem_Icc] using hi
      have hr : witnessRank i = 0 := witnessRank_eq_zero hnot
      change Subsingleton (Fin (witnessRank i) → ℤ)
      rw [hr]
      infer_instance)
    witnessHomotopyEquiv
  exact ⟨a, b, ⟨eqv⟩⟩

end PositiveWitness

section NegativeControl

private abbrev SplitRing := ZMod 2 × ZMod 2

/-- The first factor `ZMod 2` viewed as a module over `ZMod 2 × ZMod 2`. -/
private def FirstFactor : Type := ZMod 2

private instance : AddCommGroup FirstFactor := inferInstanceAs (AddCommGroup (ZMod 2))
private instance : Fintype FirstFactor := inferInstanceAs (Fintype (ZMod 2))
private instance : DecidableEq FirstFactor := inferInstanceAs (DecidableEq (ZMod 2))

private def FirstFactor.toZMod (x : FirstFactor) : ZMod 2 := x
private def FirstFactor.ofZMod (x : ZMod 2) : FirstFactor := x

private lemma card_firstFactor : Fintype.card FirstFactor = 2 := by
  change Fintype.card (ZMod 2) = 2
  exact ZMod.card 2

private instance : Module SplitRing FirstFactor where
  smul r x := FirstFactor.ofZMod (r.1 * x.toZMod)
  one_smul x := one_mul x.toZMod
  mul_smul r s x := mul_assoc r.1 s.1 x.toZMod
  smul_zero r := mul_zero r.1
  smul_add r x y := mul_add r.1 x.toZMod y.toZMod
  add_smul r s x := add_mul r.1 s.1 x.toZMod
  zero_smul x := zero_mul x.toZMod

/-- `FirstFactor` is a finitely generated projective module over `ZMod 2 × ZMod 2`. -/
private instance : Module.Projective SplitRing FirstFactor :=
  Module.Projective.of_split
    ({ toFun := fun (x : FirstFactor) ↦ (x.toZMod, (0 : ZMod 2))
       map_add' := fun _ _ ↦ by
         apply Prod.ext
         · rfl
         · simp
       map_smul' := fun _ _ ↦ by
         apply Prod.ext
         · rfl
         · simp } : FirstFactor →ₗ[SplitRing] SplitRing)
    ({ toFun := fun (r : SplitRing) ↦ FirstFactor.ofZMod r.1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : SplitRing →ₗ[SplitRing] FirstFactor)
    (LinearMap.ext fun _ ↦ rfl)

private instance : Module.Finite SplitRing FirstFactor :=
  ⟨⟨Finset.univ, by simp⟩⟩

/-- Over `ZMod 2 × ZMod 2`, `FirstFactor` is not stably free: any stable isomorphism
`FirstFactor × (Fin a → R) ≃ₗ[R] (Fin b → R)` forces `2^(2a+1) = 2^(2b)`. -/
theorem not_isStablyFree_firstFactor : ¬ Module.IsStablyFree SplitRing FirstFactor := by
  intro hsf
  obtain ⟨N, hNadd, hNmod, hNfin, hNfree, hProdFree⟩ :=
    Module.IsStablyFree.exist_free_prod SplitRing FirstFactor
  let _ := hNadd
  let _ := hNmod
  let _ := hNfin
  let _ := hNfree
  let _ := hProdFree
  have : Module.Finite SplitRing (FirstFactor × N) := inferInstance
  obtain ⟨a, ea⟩ := finiteFreeEquivFin (R := SplitRing) N
  obtain ⟨b, eb⟩ := finiteFreeEquivFin (R := SplitRing) (FirstFactor × N)
  let eqv : (FirstFactor × (Fin a → SplitRing)) ≃ (Fin b → SplitRing) :=
    (((LinearEquiv.refl SplitRing FirstFactor).prodCongr ea.symm).trans eb).toEquiv
  have hcard := Fintype.card_congr eqv
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_firstFactor,
    ZMod.card] at hcard
  have hpow : 2 ^ (2 * a + 1) = 2 ^ (2 * b) := by
    calc
      2 ^ (2 * a + 1) = 2 * (2 * 2) ^ a := by
        rw [pow_succ, pow_mul, mul_comm]
        ring
      _ = (2 * 2) ^ b := hcard
      _ = 2 ^ (2 * b) := by
        rw [pow_mul]
        norm_num
  have hlin := (Nat.pow_right_inj (by decide : 1 < 2)).mp hpow
  omega

/-- Negative control for HTT Example 4.4.5.1: the finitely generated projective module
`FirstFactor` over `ZMod 2 × ZMod 2` admits no chain-homotopy-equivalent bounded chain complex
of finitely generated free modules. -/
theorem isEmpty_homotopyEquiv_firstFactor
    (C : ChainComplex (ModuleCat.{0} SplitRing) ℤ)
    [∀ i, Module.Free SplitRing (C.X i)] [∀ i, Module.Finite SplitRing (C.X i)]
    (hK : ∃ K : Finset ℤ, ∀ i, i ∉ K → Subsingleton (C.X i)) :
    IsEmpty (HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{0} SplitRing) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of SplitRing FirstFactor))) :=
  isEmpty_homotopyEquiv_single_of_not_isStablyFree not_isStablyFree_firstFactor C hK

end NegativeControl

end HigherToposTheory.Examples.StablyFreeFromFreeComplex
