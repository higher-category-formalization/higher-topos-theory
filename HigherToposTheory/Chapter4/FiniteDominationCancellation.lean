module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel

/-!
# Finite domination by degree cancellation

Part B of the algebraic input to
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)
(April 2017, printed p. 303). Over an arbitrary ring `R`, a bounded chain complex `C` of
projective `R`-modules that is homotopy dominated by a complex `D` of finite projective modules
(`a : C ⟶ D`, `b : D ⟶ C`, `Homotopy (𝟙 C) (a ≫ b)`) is homotopy equivalent to a complex `P`
supported in the same degrees whose terms are all finite projective
(`finiteDominationReplacement`). Consequently, a homotopy idempotent on `D` that admits a
splitting through some bounded termwise projective complex also splits through a bounded finite
projective complex (`finiteSplitOfSplitting`).

No Noetherian, split-differential or finite-kernel hypotheses are used. Degree `m` is made finite
by adding the contractible disk on `V = D_m ⊕ C_{m-1}` and dividing out a *strict* idempotent
`e = dk + kd` that is null-homotopic (`spotProjection`, `cancelNullIdempotent`). The kernel of
`e` has `V` in degree `m`, a projective direct summand in degree `m + 1`, and the old terms
elsewhere. At the top degree no disk is added: the homotopy equation there makes `C_M` a retract
of a finite module (`finiteTop`).

The kernel receiver, disk and domination step are adapted from
[Yonoha's uncompiled draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4096#issuecomment-8028563409),
and the bounded iteration from
[Yonoha's iteration draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4096#issuecomment-8030390156),
with corrections made during elaboration.

This extends `HigherToposTheory.SplitHomotopyIdempotents` (Book #1632), which treats complexes
with split differentials, to arbitrary bounded finite projective complexes.

## Main results

* `kerComplex`, `cancelNullIdempotent`: the kernel complex of a strict idempotent chain map
  homotopic to zero is homotopy equivalent to the original complex, by its actual inclusion and
  projection.
* `spotProjection`, `spot_isIdempotent`: the strict projector `dk + kd` on a degree-`m` split
  `r ≫ s`.
* `cancelDominationDegree`, `cancelledDominationLower`, `cancelledDominationOff`: one cancellation
  step with its degreewise identifications.
* `finiteDominationReplacement`: the bounded iteration.
* `finiteSplitOfSplitting`: transfer of a homotopy splitting to the finite replacement.

## Scope

This module does not construct the telescope splitting of an arbitrary homotopy idempotent
(Part A of Hub #4096). `finiteSplitOfSplitting` takes the splitting through a bounded termwise
projective complex as an explicit hypothesis. Simplicial enrichment and the remaining clauses
of HTT Example 4.4.5.1 are separate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.FiniteDominationCancellation

noncomputable section

universe u v w

/-! ### The kernel complex of a strict idempotent -/

section Kernel

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasKernels A]
  {ι : Type*} {c : ComplexShape ι} {C : HomologicalComplex A c}

theorem ker_d_condition (e : C ⟶ C) (i j : ι) :
    (kernel.ι (e.f i) ≫ C.d i j) ≫ e.f j = 0 := by
  rw [Category.assoc, ← e.comm i j, ← Category.assoc, kernel.condition, zero_comp]

/-- The degreewise kernel of a chain endomorphism, with the restricted differentials. -/
def kerComplex (e : C ⟶ C) : HomologicalComplex A c where
  X i := kernel (e.f i)
  d i j := kernel.lift (e.f j) (kernel.ι (e.f i) ≫ C.d i j) (ker_d_condition e i j)
  shape i j hij := by
    apply (cancel_mono (kernel.ι (e.f j))).1
    simp [C.shape i j hij]
  d_comp_d' i j k _ _ := by
    apply (cancel_mono (kernel.ι (e.f k))).1
    simp

/-- The inclusion of the kernel complex. -/
def kerIncl (e : C ⟶ C) : kerComplex e ⟶ C where
  f i := kernel.ι (e.f i)
  comm' i j _ := by simp [kerComplex]

omit [HasKernels A] in
theorem idem_f (e : C ⟶ C) (h : e ≫ e = e) (i : ι) :
    e.f i ≫ e.f i = e.f i := by
  simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom h i

omit [HasKernels A] in
theorem complement_zero (e : C ⟶ C) (h : e ≫ e = e) (i : ι) :
    (𝟙 (C.X i) - e.f i) ≫ e.f i = 0 := by
  simp [Preadditive.sub_comp, idem_f e h i]

/-- The projection `1 - e` onto the kernel complex of a strict idempotent. -/
def kerProj (e : C ⟶ C) (h : e ≫ e = e) : C ⟶ kerComplex e where
  f i := kernel.lift (e.f i) (𝟙 (C.X i) - e.f i) (complement_zero e h i)
  comm' i j _ := by
    apply (cancel_mono (kernel.ι (e.f j))).1
    simp [kerComplex, Preadditive.sub_comp, Preadditive.comp_sub, e.comm]

theorem kerProj_kerIncl (e : C ⟶ C) (h : e ≫ e = e) :
    kerProj e h ≫ kerIncl e = 𝟙 C - e := by
  ext i
  exact kernel.lift_ι _ _ _

theorem kerIncl_kerProj (e : C ⟶ C) (h : e ≫ e = e) :
    kerIncl e ≫ kerProj e h = 𝟙 (kerComplex e) := by
  ext i
  apply (cancel_mono (kernel.ι (e.f i))).1
  simp [kerProj, kerIncl, kerComplex, Preadditive.comp_sub]

/-- A strict idempotent that is homotopic to zero can be divided out: the original complex is
homotopy equivalent to the kernel complex, by the actual projection and inclusion. -/
def cancelNullIdempotent (e : C ⟶ C) (h : e ≫ e = e) (h0 : Homotopy e 0) :
    HomotopyEquiv C (kerComplex e) where
  hom := kerProj e h
  inv := kerIncl e
  homotopyHomInvId := by
    have h1 : Homotopy (𝟙 C - e) (𝟙 C) := by
      simpa using (Homotopy.refl (𝟙 C - e)).add h0.symm
    exact (Homotopy.ofEq (kerProj_kerIncl e h)).trans h1
  homotopyInvHomId := Homotopy.ofEq (kerIncl_kerProj e h)

/-- Each term of the kernel complex of a strict idempotent of projective modules is projective,
being a direct summand. No finiteness of kernels is used. -/
theorem projective_kerComplex {R : Type w} [Ring R]
    {C : HomologicalComplex (ModuleCat.{v} R) c}
    (e : C ⟶ C) (h : e ≫ e = e) (i : ι) [Module.Projective R (C.X i)] :
    Module.Projective R ((kerComplex e).X i) := by
  apply Module.Projective.of_split ((kerIncl e).f i).hom ((kerProj e h).f i).hom
  have hh := HomologicalComplex.congr_hom (kerIncl_kerProj e h) i
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    ModuleCat.hom_comp, ModuleCat.hom_id] using congrArg ModuleCat.Hom.hom hh

end Kernel

/-! ### The strict projector supported in two adjacent degrees -/

section Spot

variable {A : Type u} [Category.{v} A] [Preadditive A] {W : ChainComplex A ℤ}

/-- The graded map that is `k` from degree `m` to degree `m + 1` and zero elsewhere. -/
def spot (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) (i j : ℤ) : W.X i ⟶ W.X j :=
  if h : i = m ∧ j = m + 1 then
    eqToHom (congrArg W.X h.1) ≫ k ≫ eqToHom (congrArg W.X h.2.symm)
  else 0

theorem spot_zero (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) (i j : ℤ)
    (h : ¬ (ComplexShape.down ℤ).Rel j i) : spot m k i j = 0 := by
  have h' : ¬(i = m ∧ j = m + 1) := by
    rintro ⟨rfl, rfl⟩
    exact h (by simp)
  simp [spot, h']

/-- The null-homotopic chain map `dk + kd` for `k` concentrated in one degree. -/
def spotProjection (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) : W ⟶ W :=
  Homotopy.nullHomotopicMap (spot m k)

/-- The defining null-homotopy of `spotProjection`. -/
def spotNull (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) : Homotopy (spotProjection m k) 0 :=
  Homotopy.nullHomotopy (spot m k) (spot_zero m k)

theorem spot_f_m (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) :
    (spotProjection m k).f m = k ≫ W.d (m + 1) m := by
  have h₀ : (ComplexShape.down ℤ).Rel m (m - 1) := by simp
  have h₁ : (ComplexShape.down ℤ).Rel (m + 1) m := by simp
  rw [spotProjection, Homotopy.nullHomotopicMap_f h₁ h₀]
  simp [spot, show m - 1 ≠ m by omega]

theorem spot_f_succ (m : ℤ) (k : W.X m ⟶ W.X (m + 1)) :
    (spotProjection m k).f (m + 1) = W.d (m + 1) m ≫ k := by
  have h₀ : (ComplexShape.down ℤ).Rel (m + 1) m := by simp
  have h₁ : (ComplexShape.down ℤ).Rel (m + 1 + 1) (m + 1) := by simp
  rw [spotProjection, Homotopy.nullHomotopicMap_f h₁ h₀]
  simp [spot, show m + 1 ≠ m by omega]

theorem spot_f_off (m i : ℤ) (k : W.X m ⟶ W.X (m + 1)) (h₀ : i ≠ m) (h₁ : i ≠ m + 1) :
    (spotProjection m k).f i = 0 := by
  have r₀ : (ComplexShape.down ℤ).Rel i (i - 1) := by simp
  have r₁ : (ComplexShape.down ℤ).Rel (i + 1) i := by simp
  rw [spotProjection, Homotopy.nullHomotopicMap_f r₁ r₀]
  simp [spot, h₀, show i - 1 ≠ m by omega]

/-- If `k ≫ d ≫ k = k`, the null-homotopic map `dk + kd` is a strict idempotent. -/
theorem spot_isIdempotent (m : ℤ) (k : W.X m ⟶ W.X (m + 1))
    (h : k ≫ W.d (m + 1) m ≫ k = k) :
    spotProjection m k ≫ spotProjection m k = spotProjection m k := by
  ext i
  rw [HomologicalComplex.comp_f]
  by_cases hi : i = m
  · subst i
    rw [spot_f_m]
    calc
      (k ≫ W.d (m + 1) m) ≫ (k ≫ W.d (m + 1) m) =
          (k ≫ W.d (m + 1) m ≫ k) ≫ W.d (m + 1) m := by simp
      _ = _ := by rw [h]
  · by_cases hi' : i = m + 1
    · subst i
      rw [spot_f_succ]
      calc
        (W.d (m + 1) m ≫ k) ≫ (W.d (m + 1) m ≫ k) =
            W.d (m + 1) m ≫ (k ≫ W.d (m + 1) m ≫ k) := by simp
        _ = _ := by rw [h]
    · rw [spot_f_off m i k hi hi', zero_comp]

variable (m : ℤ) {M : A} (r : W.X m ⟶ M) (s : M ⟶ W.X (m + 1))

theorem spot_split (hs : s ≫ W.d (m + 1) m ≫ r = 𝟙 M) :
    (r ≫ s) ≫ W.d (m + 1) m ≫ (r ≫ s) = r ≫ s := by
  calc
    (r ≫ s) ≫ W.d (m + 1) m ≫ (r ≫ s) = r ≫ (s ≫ W.d (m + 1) m ≫ r) ≫ s := by simp
    _ = _ := by rw [hs, Category.id_comp]

variable [HasKernels A]

/-- Dividing out the projector of a degree-`m` split `s ≫ d ≫ r = 𝟙`. -/
def cancelSplitSpot (hs : s ≫ W.d (m + 1) m ≫ r = 𝟙 M) :
    HomotopyEquiv W (kerComplex (spotProjection m (r ≫ s))) :=
  cancelNullIdempotent _ (spot_isIdempotent m (r ≫ s) (spot_split m r s hs))
    (spotNull m (r ≫ s))

/-- In degree `m` the cancelled complex is the kernel of `r`. -/
def cancelledLowerIso (hs : s ≫ W.d (m + 1) m ≫ r = 𝟙 M) :
    kernel ((spotProjection m (r ≫ s)).f m) ≅ kernel r := by
  let t := s ≫ W.d (m + 1) m
  have ht : t ≫ r = 𝟙 M := by simpa [t] using hs
  haveI : Mono t := ⟨fun {Z} f g e => by
    have hh := congrArg (fun q => q ≫ r) e
    simpa [ht] using hh⟩
  have hex : (spotProjection m (r ≫ s)).f m = r ≫ t := by
    rw [spot_f_m]
    simp [t]
  exact kernelIsoOfEq hex ≪≫ kernelCompMono r t

theorem cancelledLowerIso_inv_ι (hs : s ≫ W.d (m + 1) m ≫ r = 𝟙 M) :
    (cancelledLowerIso m r s hs).inv ≫ kernel.ι ((spotProjection m (r ≫ s)).f m) =
      kernel.ι r := by
  rw [cancelledLowerIso, Iso.trans_inv, Category.assoc, kernelIsoOfEq_inv_comp_ι,
    kernelCompMono_inv, kernel.lift_ι]

/-- In degree `m + 1` the cancelled complex is the kernel of `d ≫ r`. -/
def cancelledUpperIso (hs : s ≫ W.d (m + 1) m ≫ r = 𝟙 M) :
    (kerComplex (spotProjection m (r ≫ s))).X (m + 1) ≅ kernel (W.d (m + 1) m ≫ r) := by
  let p := W.d (m + 1) m ≫ r
  have hp : s ≫ p = 𝟙 M := hs
  haveI : Mono s := ⟨fun {Z} f g e => by
    have hh := congrArg (fun q => q ≫ p) e
    simpa [hp] using hh⟩
  have hex : (spotProjection m (r ≫ s)).f (m + 1) = p ≫ s := by
    rw [spot_f_succ]
    simp [p]
  exact kernelIsoOfEq hex ≪≫ kernelCompMono p s

/-- Outside degrees `m` and `m + 1` the cancelled complex has the original terms. -/
def cancelledOffIso (i : ℤ) (h₀ : i ≠ m) (h₁ : i ≠ m + 1) :
    (kerComplex (spotProjection m (r ≫ s))).X i ≅ W.X i :=
  kernelIsoOfEq (spot_f_off m i (r ≫ s) h₀ h₁) ≪≫ kernelZeroIsoSource

end Spot

/-! ### Disks and direct sums -/

section AddDisk

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasBinaryBiproducts A]

open ZeroObject

/-- The terms of the disk on `V` in degrees `m + 1` and `m`. -/
def diskObj (V : A) (m i : ℤ) : A :=
  if i = m ∨ i = m + 1 then V else 0

/-- The identification of a nonzero disk term with `V`. -/
def diskAt (V : A) (m i : ℤ) (h : i = m ∨ i = m + 1) : diskObj V m i ≅ V :=
  eqToIso (ite_eq_left h)

omit [Preadditive A] [HasBinaryBiproducts A] in
theorem isZero_diskObj (V : A) (m i : ℤ) (h₀ : i ≠ m) (h₁ : i ≠ m + 1) :
    IsZero (diskObj V m i) := by
  rw [diskObj, ite_eq_right (by omega)]
  exact isZero_zero A

/-- The differentials of the disk: the identity of `V` from degree `m + 1` to degree `m`. -/
def diskD (V : A) (m i j : ℤ) : diskObj V m i ⟶ diskObj V m j :=
  if h : i = m + 1 ∧ j = m then
    (diskAt V m i (Or.inr h.1)).hom ≫ (diskAt V m j (Or.inl h.2)).inv
  else 0

/-- The contractible disk on `V` in degrees `m + 1` and `m`. -/
abbrev disk (V : A) (m : ℤ) : ChainComplex A ℤ where
  X := diskObj V m
  d := diskD V m
  shape i j h := by
    have h' : ¬(i = m + 1 ∧ j = m) := by
      rintro ⟨rfl, rfl⟩
      exact h (by simp)
    simp [diskD, h']
  d_comp_d' i j k _ _ := by
    dsimp only [diskD]
    split_ifs with h₀ h₁
    · omega
    all_goals simp

omit [HasBinaryBiproducts A] in
theorem diskD_succ (V : A) (m : ℤ) :
    diskD V m (m + 1) m =
      (diskAt V m (m + 1) (Or.inr rfl)).hom ≫ (diskAt V m m (Or.inl rfl)).inv := by
  simp [diskD]

omit [HasBinaryBiproducts A] in
theorem disk_d_succ (V : A) (m : ℤ) :
    (disk V m).d (m + 1) m =
      (diskAt V m (m + 1) (Or.inr rfl)).hom ≫ (diskAt V m m (Or.inl rfl)).inv := by
  simp [disk, diskD]

/-- The inverse of the disk differential. -/
def diskH (V : A) (m : ℤ) : (disk V m).X m ⟶ (disk V m).X (m + 1) :=
  (diskAt V m m (Or.inl rfl)).hom ≫ (diskAt V m (m + 1) (Or.inr rfl)).inv

omit [HasBinaryBiproducts A] in
theorem diskH_d (V : A) (m : ℤ) : diskH V m ≫ (disk V m).d (m + 1) m = 𝟙 _ := by
  rw [disk_d_succ, diskH, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

omit [HasBinaryBiproducts A] in
theorem disk_d_H (V : A) (m : ℤ) : (disk V m).d (m + 1) m ≫ diskH V m = 𝟙 _ := by
  rw [disk_d_succ, diskH, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

omit [HasBinaryBiproducts A] in
/-- The contraction of the disk. -/
def diskContract (V : A) (m : ℤ) : Homotopy (𝟙 (disk V m)) 0 := by
  have he : spotProjection m (diskH V m) = 𝟙 (disk V m) := by
    ext i
    rw [HomologicalComplex.id_f]
    by_cases h : i = m
    · subst i
      rw [spot_f_m, diskH_d]
    · by_cases h' : i = m + 1
      · subst i
        rw [spot_f_succ, disk_d_H]
      · rw [spot_f_off m i (diskH V m) h h']
        exact (isZero_diskObj V m i h h').eq_of_src _ _
  exact (Homotopy.ofEq he.symm).trans (spotNull m (diskH V m))

/-- The degreewise direct sum of two chain complexes. -/
abbrev sumComplex (C D : ChainComplex A ℤ) : ChainComplex A ℤ where
  X i := C.X i ⊞ D.X i
  d i j := biprod.map (C.d i j) (D.d i j)
  shape i j hij := by
    apply biprod.hom_ext <;> simp [C.shape i j hij, D.shape i j hij]
  d_comp_d' i j k _ _ := by
    apply biprod.hom_ext <;> simp

/-- The first projection of a direct sum. -/
def sumPr₁ (C D : ChainComplex A ℤ) : sumComplex C D ⟶ C where
  f _ := biprod.fst
  comm' _ _ _ := by simp [sumComplex]

/-- The second projection of a direct sum. -/
def sumPr₂ (C D : ChainComplex A ℤ) : sumComplex C D ⟶ D where
  f _ := biprod.snd
  comm' _ _ _ := by simp [sumComplex]

/-- The first inclusion into a direct sum. -/
def sumIn₁ (C D : ChainComplex A ℤ) : C ⟶ sumComplex C D where
  f _ := biprod.inl
  comm' _ _ _ := by simp [sumComplex]

/-- The second inclusion into a direct sum. -/
def sumIn₂ (C D : ChainComplex A ℤ) : D ⟶ sumComplex C D where
  f _ := biprod.inr
  comm' _ _ _ := by simp [sumComplex]

/-- Adding a contractible summand does not change the homotopy type. -/
def sumContractRight (C D : ChainComplex A ℤ) (h : Homotopy (𝟙 D) 0) :
    HomotopyEquiv C (sumComplex C D) where
  hom := sumIn₁ C D
  inv := sumPr₁ C D
  homotopyHomInvId := Homotopy.ofEq (by ext i; simp [sumIn₁, sumPr₁])
  homotopyInvHomId := by
    have hRight : Homotopy (sumPr₂ C D ≫ sumIn₂ C D) 0 := by
      simpa using (h.compLeft (sumPr₂ C D)).compRight (sumIn₂ C D)
    have hTotal : sumPr₁ C D ≫ sumIn₁ C D + sumPr₂ C D ≫ sumIn₂ C D = 𝟙 (sumComplex C D) := by
      apply HomologicalComplex.hom_ext
      intro i
      simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f]
      exact biprod.total
    simpa using ((Homotopy.refl (sumPr₁ C D ≫ sumIn₁ C D)).add hRight).symm.trans
      (Homotopy.ofEq hTotal)

variable [HasKernels A]

/-- The kernel of `[𝟙, R] : M ⊞ V ⟶ M` is `V`, via `v ↦ (-R v, v)`. -/
def kerDescIdIso {M V : A} (R : V ⟶ M) : kernel (biprod.desc (𝟙 M) R) ≅ V := by
  let r := biprod.desc (𝟙 M) R
  let q : V ⟶ M ⊞ V := biprod.lift (-R) (𝟙 V)
  have hq : q ≫ r = 0 := by simp [q, r]
  refine ⟨kernel.ι r ≫ biprod.snd, kernel.lift r q hq, ?_, ?_⟩
  · apply (cancel_mono (kernel.ι r)).1
    have hr : kernel.ι r ≫ biprod.fst + kernel.ι r ≫ biprod.snd ≫ R = 0 := by
      simpa [r, biprod.desc_eq, Preadditive.comp_add] using kernel.condition r
    have hh : kernel.ι r ≫ biprod.fst = -(kernel.ι r ≫ biprod.snd ≫ R) :=
      eq_neg_of_add_eq_zero_left hr
    apply biprod.hom_ext
    · simpa [q, Preadditive.comp_neg] using hh.symm
    · simp [q]
  · simp [q]

omit [HasZeroObject A] in
theorem kerDescIdIso_inv_ι {M V : A} (R : V ⟶ M) :
    (kerDescIdIso R).inv ≫ kernel.ι (biprod.desc (𝟙 M) R) = biprod.lift (-R) (𝟙 V) := by
  simp [kerDescIdIso]

/-! ### One cancellation step for a homotopy domination -/

section Domination

variable {C D : ChainComplex A ℤ}

/-- The finite module `V = D_m ⊕ C_{m-1}` to be added in degree `m`. -/
abbrev V (C D : ChainComplex A ℤ) (m : ℤ) : A := D.X m ⊞ C.X (m - 1)

/-- `R(v, w) = b_m v + H_{m-1} w`. -/
def domR {a : C ⟶ D} (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ) : V C D m ⟶ C.X m :=
  biprod.desc (b.f m) (H.hom (m - 1) m)

/-- `I(x) = (a_m x, d_m x)`. -/
def domI (a : C ⟶ D) (m : ℤ) : C.X m ⟶ V C D m :=
  biprod.lift (a.f m) (C.d m (m - 1))

omit [HasZeroObject A] [HasKernels A] in
/-- The homotopy equation in degree `m`: `d H + R I = 1`. -/
theorem domEquation (a : C ⟶ D) (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ) :
    H.hom m (m + 1) ≫ C.d (m + 1) m + domI a m ≫ domR b H m = 𝟙 (C.X m) := by
  have h₀ : (ComplexShape.down ℤ).Rel m (m - 1) := by simp
  have h₁ : (ComplexShape.down ℤ).Rel (m + 1) m := by simp
  have hh := H.comm m
  rw [HomologicalComplex.id_f, HomologicalComplex.comp_f, dNext_eq _ h₀, prevD_eq _ h₁] at hh
  rw [domI, domR, biprod.lift_desc, hh]
  abel

/-- The complex `C ⊕ disk_m(V)`. -/
abbrev W (C D : ChainComplex A ℤ) (m : ℤ) : ChainComplex A ℤ :=
  sumComplex C (disk (V C D m) m)

/-- `r = [1, R] : C_m ⊕ V ⟶ C_m`. -/
def domr {a : C ⟶ D} (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ) :
    (W C D m).X m ⟶ C.X m :=
  biprod.desc (𝟙 (C.X m)) ((diskAt (V C D m) m m (Or.inl rfl)).hom ≫ domR b H m)

/-- `s = (H_m, I) : C_m ⟶ C_{m+1} ⊕ V`. -/
def doms (a : C ⟶ D) {b : D ⟶ C} (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ) :
    C.X m ⟶ (W C D m).X (m + 1) :=
  biprod.lift (H.hom m (m + 1)) (domI a m ≫ (diskAt (V C D m) m (m + 1) (Or.inr rfl)).inv)

variable (a : C ⟶ D) (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ)

omit [HasKernels A] in
theorem domSpotSplit : doms a H m ≫ (W C D m).d (m + 1) m ≫ domr b H m = 𝟙 (C.X m) := by
  have hpair : doms a H m ≫ (W C D m).d (m + 1) m =
      biprod.lift (H.hom m (m + 1) ≫ C.d (m + 1) m)
        (domI a m ≫ (diskAt (V C D m) m m (Or.inl rfl)).inv) := by
    apply biprod.hom_ext <;> simp [doms, diskD_succ]
  rw [← Category.assoc, hpair, domr, biprod.lift_desc]
  simpa using domEquation a b H m

/-- The complex obtained from `C` by making degree `m` equal to `V`. -/
abbrev cancelledDominationComplex : ChainComplex A ℤ :=
  kerComplex (spotProjection m (domr b H m ≫ doms a H m))

/-- The cancellation step is a homotopy equivalence. -/
def cancelDominationDegree : HomotopyEquiv C (cancelledDominationComplex a b H m) :=
  (sumContractRight C (disk (V C D m) m) (diskContract (V C D m) m)).trans
    (cancelSplitSpot m (domr b H m) (doms a H m) (domSpotSplit a b H m))

/-- After cancellation, degree `m` is `V`. -/
def cancelledDominationLower : (cancelledDominationComplex a b H m).X m ≅ V C D m :=
  cancelledLowerIso m (domr b H m) (doms a H m) (domSpotSplit a b H m) ≪≫
    kerDescIdIso ((diskAt (V C D m) m m (Or.inl rfl)).hom ≫ domR b H m) ≪≫
    diskAt (V C D m) m m (Or.inl rfl)

/-- The cancelled degree-`m` term `V` sits in `C_m ⊕ V` as `v ↦ (-R v, v)`. -/
@[reassoc]
theorem cancelledDominationLower_inv_kerIncl :
    (cancelledDominationLower a b H m).inv ≫
        (kerIncl (spotProjection m (domr b H m ≫ doms a H m))).f m =
      biprod.lift (-domR b H m) (diskAt (V C D m) m m (Or.inl rfl)).inv := by
  have e1 : (cancelledDominationLower a b H m).inv =
      ((diskAt (V C D m) m m (Or.inl rfl)).inv ≫
        (kerDescIdIso ((diskAt (V C D m) m m (Or.inl rfl)).hom ≫ domR b H m)).inv) ≫
          (cancelledLowerIso m (domr b H m) (doms a H m) (domSpotSplit a b H m)).inv := rfl
  have e2 : (kerIncl (spotProjection m (domr b H m ≫ doms a H m))).f m =
      kernel.ι ((spotProjection m (domr b H m ≫ doms a H m)).f m) := rfl
  rw [e1, e2]
  erw [Category.assoc, cancelledLowerIso_inv_ι, Category.assoc, kerDescIdIso_inv_ι]
  apply biprod.hom_ext <;> simp

/-- A biproduct with a zero object. -/
def biprodLeftIsoOfRightZero {X Y : A} (hY : IsZero Y) : X ⊞ Y ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact hY.eq_of_tgt _ _
  inv_hom_id := by simp

/-- Outside degrees `m` and `m + 1` the cancellation does not change the terms. -/
def cancelledDominationOff (i : ℤ) (h₀ : i ≠ m) (h₁ : i ≠ m + 1) :
    (cancelledDominationComplex a b H m).X i ≅ C.X i :=
  cancelledOffIso m (domr b H m) (doms a H m) i h₀ h₁ ≪≫
    biprodLeftIsoOfRightZero (isZero_diskObj (V C D m) m i h₀ h₁)

/-- Transfer of a homotopy domination along a homotopy equivalence. -/
def transferDomination {P : ChainComplex A ℤ} (F : HomotopyEquiv C P) :
    Homotopy (𝟙 P) ((F.inv ≫ a) ≫ (b ≫ F.hom)) := by
  have h' : Homotopy (F.inv ≫ F.hom) ((F.inv ≫ a) ≫ (b ≫ F.hom)) := by
    simpa [Category.assoc] using (H.compLeft F.inv).compRight F.hom
  exact F.homotopyInvHomId.symm.trans h'

end Domination

end AddDisk

/-! ### Finiteness and projectivity of module terms -/

section Modules

variable {R : Type u} [Ring R]

theorem finite_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) [Module.Finite R M] :
    Module.Finite R N :=
  Module.Finite.equiv e.toLinearEquiv

theorem projective_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) [Module.Projective R M] :
    Module.Projective R N :=
  Module.Projective.of_equiv' e.toLinearEquiv

theorem finite_biprod (M N : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R (M ⊞ N : ModuleCat.{v} R) :=
  finite_of_iso (ModuleCat.biprodIsoProd M N).symm

theorem projective_biprod (M N : ModuleCat.{v} R) [Module.Projective R M]
    [Module.Projective R N] : Module.Projective R (M ⊞ N : ModuleCat.{v} R) :=
  projective_of_iso (ModuleCat.biprodIsoProd M N).symm

theorem finite_of_isZero {M : ModuleCat.{v} R} (h : IsZero M) : Module.Finite R M := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  exact Module.Finite.of_surjective (0 : R →ₗ[R] M) (fun x => ⟨0, Subsingleton.elim _ _⟩)

theorem projective_of_isZero {M : ModuleCat.{v} R} (h : IsZero M) : Module.Projective R M := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  infer_instance

end Modules

/-! ### The bounded iteration -/

section Iteration

variable {R : Type u} [Ring R]

/-- All terms outside the closed interval `[l, M]` are zero. -/
def Supported (P : ChainComplex (ModuleCat.{v} R) ℤ) (l M : ℤ) : Prop :=
  ∀ i : ℤ, i < l ∨ M < i → IsZero (P.X i)

/-- At the top degree no disk is needed: `C_M` is a retract of `V = D_M ⊕ C_{M-1}`. -/
theorem finiteTop {C D : ChainComplex (ModuleCat.{v} R) ℤ} (a : C ⟶ D) (b : D ⟶ C)
    (H : Homotopy (𝟙 C) (a ≫ b)) (M : ℤ)
    (hTop : IsZero (C.X (M + 1))) [Module.Finite R (V C D M : ModuleCat.{v} R)] :
    Module.Finite R (C.X M) := by
  have hd : C.d (M + 1) M = 0 := hTop.eq_of_src _ _
  have e : domI a M ≫ domR b H M = 𝟙 (C.X M) := by
    simpa [hd] using domEquation a b H M
  apply Module.Finite.of_surjective (domR b H M).hom
  intro x
  refine ⟨domI a M x, ?_⟩
  have hx := congrArg (fun f : C.X M ⟶ C.X M => f x) e
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using hx

theorem diskTermProjective (X : ModuleCat.{v} R) [Module.Projective R X] (m i : ℤ) :
    Module.Projective R ((disk X m).X i) := by
  by_cases h : i = m ∨ i = m + 1
  · exact projective_of_iso (diskAt X m i h).symm
  · exact projective_of_isZero (isZero_diskObj X m i (by omega) (by omega))

/-- Every term of the cancelled complex is projective. -/
theorem cancellationProjective {C D : ChainComplex (ModuleCat.{v} R) ℤ} (a : C ⟶ D) (b : D ⟶ C)
    (H : Homotopy (𝟙 C) (a ≫ b)) (m : ℤ)
    (hC : ∀ i, Module.Projective R (C.X i)) (hD : ∀ i, Module.Projective R (D.X i)) (i : ℤ) :
    Module.Projective R ((cancelledDominationComplex a b H m).X i) := by
  have := hD m
  have := hC (m - 1)
  have := hC i
  have : Module.Projective R (V C D m : ModuleCat.{v} R) := projective_biprod _ _
  have := diskTermProjective (V C D m : ModuleCat.{v} R) m i
  have : Module.Projective R ((W C D m).X i) := projective_biprod _ _
  exact projective_kerComplex _ (spot_isIdempotent m (domr b H m ≫ doms a H m)
    (spot_split m (domr b H m) (doms a H m) (domSpotSplit a b H m))) i

/-- A stage of the iteration: an actual homotopy equivalence to a complex with the same support,
projective terms, and finite terms below degree `l + n`. -/
structure CancellationStage (C : ChainComplex (ModuleCat.{v} R) ℤ) (l M : ℤ) (n : ℕ) where
  /-- The current complex. -/
  obj : ChainComplex (ModuleCat.{v} R) ℤ
  /-- The accumulated homotopy equivalence. -/
  equiv : HomotopyEquiv C obj
  support : Supported obj l M
  termProjective : ∀ i, Module.Projective R (obj.X i)
  finiteBefore : ∀ i : ℤ, i < l + (n : ℤ) → Module.Finite R (obj.X i)

/-- The initial stage. -/
def initialStage {C : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ} (hSupport : Supported C l M)
    (hProjective : ∀ i, Module.Projective R (C.X i)) : CancellationStage C l M 0 where
  obj := C
  equiv := HomotopyEquiv.refl C
  support := hSupport
  termProjective := hProjective
  finiteBefore i hi := finite_of_isZero (hSupport i (Or.inl (by simpa using hi)))

/-- One step: cancel degree `l + n`, using the domination transferred to the current stage. -/
def advanceStage {C D : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ} {n : ℕ}
    (a : C ⟶ D) (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b))
    (hDFinite : ∀ i, Module.Finite R (D.X i))
    (hDProjective : ∀ i, Module.Projective R (D.X i))
    (S : CancellationStage C l M n) (hn : l + (n : ℤ) < M) :
    CancellationStage C l M (n + 1) :=
  let m : ℤ := l + (n : ℤ)
  let a' := S.equiv.inv ≫ a
  let b' := b ≫ S.equiv.hom
  let H' : Homotopy (𝟙 S.obj) (a' ≫ b') := transferDomination a b H S.equiv
  { obj := cancelledDominationComplex a' b' H' m
    equiv := S.equiv.trans (cancelDominationDegree a' b' H' m)
    support := fun i hi => by
      have h₀ : i ≠ m := by rcases hi with h | h <;> omega
      have h₁ : i ≠ m + 1 := by rcases hi with h | h <;> omega
      exact (S.support i hi).of_iso (cancelledDominationOff a' b' H' m i h₀ h₁)
    termProjective := cancellationProjective a' b' H' m S.termProjective hDProjective
    finiteBefore := fun i hi => by
      by_cases h₀ : i = m
      · subst h₀
        have := hDFinite m
        have := S.finiteBefore (m - 1) (by omega)
        have : Module.Finite R (V S.obj D m : ModuleCat.{v} R) := finite_biprod _ _
        exact finite_of_iso (cancelledDominationLower a' b' H' m).symm
      · have h₁ : i ≠ m + 1 := by push_cast at hi; omega
        have := S.finiteBefore i (by push_cast at hi; omega)
        exact finite_of_iso (cancelledDominationOff a' b' H' m i h₀ h₁).symm }

/-- Run the iteration for `n` steps. -/
def runStages {C D : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ}
    (a : C ⟶ D) (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b))
    (hSupport : Supported C l M) (hCProjective : ∀ i, Module.Projective R (C.X i))
    (hDFinite : ∀ i, Module.Finite R (D.X i))
    (hDProjective : ∀ i, Module.Projective R (D.X i)) :
    ∀ n : ℕ, l + (n : ℤ) ≤ M → CancellationStage C l M n
  | 0, _ => initialStage hSupport hCProjective
  | n + 1, hn =>
      advanceStage a b H hDFinite hDProjective
        (runStages a b H hSupport hCProjective hDFinite hDProjective n (by omega))
        (by push_cast at hn; omega)

/-- A homotopy equivalent replacement supported in `[l, M]` with finite projective terms. -/
structure FiniteReplacement (C : ChainComplex (ModuleCat.{v} R) ℤ) (l M : ℤ) where
  /-- The replacement complex. -/
  obj : ChainComplex (ModuleCat.{v} R) ℤ
  /-- The homotopy equivalence from the original complex. -/
  equiv : HomotopyEquiv C obj
  support : Supported obj l M
  termProjective : ∀ i, Module.Projective R (obj.X i)
  termFinite : ∀ i, Module.Finite R (obj.X i)

/-- **Finite domination.** A complex of projective modules supported in `[l, M]` and homotopy
dominated by a complex of finite projective modules is homotopy equivalent to a complex supported
in `[l, M]` with finite projective terms. -/
def finiteDominationReplacement {C D : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ}
    (a : C ⟶ D) (b : D ⟶ C) (H : Homotopy (𝟙 C) (a ≫ b))
    (hSupport : Supported C l M) (hCProjective : ∀ i, Module.Projective R (C.X i))
    (hDFinite : ∀ i, Module.Finite R (D.X i))
    (hDProjective : ∀ i, Module.Projective R (D.X i)) :
    FiniteReplacement C l M :=
  if hlM : l ≤ M then
  let n : ℕ := (M - l).toNat
  have he : l + (n : ℤ) = M := by omega
  let S := runStages a b H hSupport hCProjective hDFinite hDProjective n he.le
  { obj := S.obj
    equiv := S.equiv
    support := S.support
    termProjective := S.termProjective
    termFinite := fun i => by
      rcases lt_trichotomy i M with hi | hi | hi
      · exact S.finiteBefore i (by omega)
      · subst hi
        have := hDFinite i
        have := S.finiteBefore (i - 1) (by omega)
        have : Module.Finite R (V S.obj D i : ModuleCat.{v} R) := finite_biprod _ _
        exact finiteTop (S.equiv.inv ≫ a) (b ≫ S.equiv.hom) (transferDomination a b H S.equiv)
          i (S.support (i + 1) (Or.inr (by omega)))
      · exact finite_of_isZero (S.support i (Or.inr hi)) }
  else
  { obj := C
    equiv := HomotopyEquiv.refl C
    support := hSupport
    termProjective := hCProjective
    termFinite := fun i => finite_of_isZero (hSupport i (by omega)) }

/-- A splitting of a homotopy idempotent `e` through a complex supported in `[l, M]` with finite
projective terms, with both chain homotopies as data. -/
structure FiniteIdempotentSplit {D : ChainComplex (ModuleCat.{v} R) ℤ} (e : D ⟶ D) (l M : ℤ) where
  /-- The complex through which `e` splits. -/
  obj : ChainComplex (ModuleCat.{v} R) ℤ
  support : Supported obj l M
  termProjective : ∀ i, Module.Projective R (obj.X i)
  termFinite : ∀ i, Module.Finite R (obj.X i)
  /-- The retraction. -/
  retractMap : D ⟶ obj
  /-- The inclusion. -/
  includeMap : obj ⟶ D
  /-- The composite through `obj` is homotopic to `e`. -/
  originalHomotopy : Homotopy (retractMap ≫ includeMap) e
  /-- The other composite is homotopic to the identity. -/
  splitHomotopy : Homotopy (includeMap ≫ retractMap) (𝟙 obj)

/-- A homotopy splitting of `e` through a bounded complex `T` of projective modules gives a
splitting through a bounded complex of finite projective modules, supported in the same
degrees. -/
def finiteSplitOfSplitting {D T : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ}
    (e : D ⟶ D) (r : D ⟶ T) (i : T ⟶ D)
    (h₁ : Homotopy (r ≫ i) e) (h₂ : Homotopy (i ≫ r) (𝟙 T))
    (hSupport : Supported T l M) (hTProjective : ∀ j, Module.Projective R (T.X j))
    (hDFinite : ∀ j, Module.Finite R (D.X j))
    (hDProjective : ∀ j, Module.Projective R (D.X j)) :
    FiniteIdempotentSplit e l M :=
  let P := finiteDominationReplacement i r h₂.symm hSupport hTProjective hDFinite
    hDProjective
  { obj := P.obj
    support := P.support
    termProjective := P.termProjective
    termFinite := P.termFinite
    retractMap := r ≫ P.equiv.hom
    includeMap := P.equiv.inv ≫ i
    originalHomotopy := by
      have h : Homotopy ((r ≫ P.equiv.hom) ≫ (P.equiv.inv ≫ i)) (r ≫ i) := by
        simpa [Category.assoc] using (P.equiv.homotopyHomInvId.compLeft r).compRight i
      exact h.trans h₁
    splitHomotopy := by
      have h : Homotopy ((P.equiv.inv ≫ i) ≫ (r ≫ P.equiv.hom))
          (P.equiv.inv ≫ P.equiv.hom) := by
        simpa [Category.assoc] using (h₂.compLeft P.equiv.inv).compRight P.equiv.hom
      exact h.trans P.equiv.homotopyInvHomId }

end Iteration

end

end HigherToposTheory.FiniteDominationCancellation
