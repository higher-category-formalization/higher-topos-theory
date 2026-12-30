module

public import HigherToposTheory.Chapter4.FiniteDominationCancellation
public import HigherToposTheory.Chapter4.FiniteFreeDiskReplacement
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Tactic.Abel

/-!
# Splitting homotopy idempotents of bounded finite projective complexes

The algebraic input to
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)
(April 2017, printed p. 303): over an arbitrary ring `R`, let `D` be a chain complex of finite
projective `R`-modules supported in `[l, M]`, `e : D ⟶ D` a chain map and `h : e ≫ e ≃ e` a
chain homotopy. Then `e` splits up to homotopy through a chain complex `P` of finite projective
modules supported in `[l, M + 1]`: there are chain maps `r : D ⟶ P`, `i : P ⟶ D` with
`r ≫ i ≃ e` and `i ≫ r ≃ 𝟙 P` (`finiteSplitOfHomotopyIdempotent`). The strict idempotent,
split differentials, a finite model of the image and finiteness of kernels are not assumed.
If every finite projective module is stably free, the splitting can be taken through a
bounded complex of finite free modules (`exists_finiteFreeSplit_of_homotopyIdempotent`).

## The telescope (Part A)

For a cochain complex `D` in a preadditive category with countable coproducts and binary
biproducts, let `B = ∐ₙ D` with inclusions `jₙ`, let `S jₙ = e jₙ₊₁` and `F = 1 - S`. The mapping
cone `T` of `F` receives `p = inr F`. With `β jₙ = e` and the homotopies `e - e² ≃ 0` assembled
into `F ≫ β ≃ 0`, the cone gives `i : T ⟶ D` with `inr ≫ i = β`; `r = j₀ ≫ p` satisfies
`r ≫ i = e` on the nose (`telescope_r_i`). In the homotopy category `F` has a left inverse
(`leftInverse`), so the cone triangle shows that `p` is an epimorphism, and `i ≫ r = 𝟙` follows
from `p ≫ i ≫ r = p`, checked on each summand (`telescope_i_r`). This avoids homology of the
coproduct and K-projectivity.

## Finite domination (Part B)

The telescope `T` is bounded and termwise projective, but its terms are infinitely generated.
It is homotopy dominated by `D`, so the degree cancellation of
`HigherToposTheory.FiniteDominationCancellation` replaces it by a bounded complex of finite
projective modules.

The telescope and its homotopy-category splitting argument are adapted from
[Yonoha's Part A draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4096#issuecomment-8029620712),
with corrections made during elaboration. Chain complexes are converted to cochain complexes
by Mathlib's `ChainComplex.cochainComplexEquivalence`.

This extends `HigherToposTheory.SplitHomotopyIdempotents` (Book #1632), which splits homotopy
idempotents on complexes with split differentials (for example over a field), to arbitrary
bounded finite projective complexes over an arbitrary ring.

## Scope

This module proves the chain-level splitting statement only. The simplicial enrichment of
chain complexes, the comparison with idempotents in the coherent nerve and the remaining
clauses of HTT Example 4.4.5.1 are separate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.HomotopyIdempotentTelescope

noncomputable section

universe u v w

/- Names: `copies D` is the direct sum `B = ∐ₙ D` with inclusions `copyInj D n = jₙ`;
`telescopeShift e = S`, `telescopeDiff e = F = 1 - S`, `telescopeFold e = β` and
`telescopeLeftInverse e = L`. -/

/-! ### Negating degrees

On objects and maps this is Mathlib's `ChainComplex.cochainComplexEquivalence`, whose unit gives
`negNegIso`; only the transport of chain homotopies is added here. The open Book PR #1899
(`ChainComplexMappingGroups`) has the same negation as `negToCochain` with its homotopy transport
`negToCochainHomotopy`. Consolidation plan: once #1899 lands, rebase both on Mathlib's
equivalence and keep one homotopy transport, with `chainToCochainHomotopy` and
`cochainToChainHomotopy` as thin wrappers. -/

section Reindex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A chain complex as a cochain complex, `n ↦ X_{-n}` (Mathlib's equivalence). -/
abbrev chainToCochain (X : ChainComplex A ℤ) : CochainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).functor.obj X

/-- A cochain complex as a chain complex, `n ↦ Y^{-n}` (Mathlib's inverse equivalence). -/
abbrev cochainToChain (Y : CochainComplex A ℤ) : ChainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).inverse.obj Y

/-- Negating degrees of a chain map. -/
abbrev chainToCochainMap {X Y : ChainComplex A ℤ} (f : X ⟶ Y) :
    chainToCochain X ⟶ chainToCochain Y :=
  (ChainComplex.cochainComplexEquivalence A).functor.map f

/-- Negating degrees of a cochain map. -/
abbrev cochainToChainMap {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    cochainToChain X ⟶ cochainToChain Y :=
  (ChainComplex.cochainComplexEquivalence A).inverse.map f

theorem chainToCochainMap_comp {X Y Z : ChainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    chainToCochainMap (f ≫ g) = chainToCochainMap f ≫ chainToCochainMap g :=
  CategoryTheory.Functor.map_comp _ _ _

theorem cochainToChainMap_comp {X Y Z : CochainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cochainToChainMap (f ≫ g) = cochainToChainMap f ≫ cochainToChainMap g :=
  CategoryTheory.Functor.map_comp _ _ _

theorem cochainToChainMap_id (X : CochainComplex A ℤ) :
    cochainToChainMap (𝟙 X) = 𝟙 (cochainToChain X) :=
  CategoryTheory.Functor.map_id _ _

/-- Negating degrees of a chain homotopy. -/
def chainToCochainHomotopy {X Y : ChainComplex A ℤ} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (chainToCochainMap f) (chainToCochainMap g) where
  hom i j := H.hom (-i) (-j)
  zero i j h := H.zero _ _ (by simp at h ⊢; omega)
  comm i := by
    have hc := H.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-i) (-(i + 1)) by
        simp only [ComplexShape.down_Rel]; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (-(i - 1)) (-i) by
        simp only [ComplexShape.down_Rel]; omega)] at hc
    let k : ∀ i j, (chainToCochain X).X i ⟶ (chainToCochain Y).X j := fun i j => H.hom (-i) (-j)
    rw [dNext_eq k (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq k (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    exact hc

/-- Negating degrees of a cochain homotopy. -/
def cochainToChainHomotopy {X Y : CochainComplex A ℤ} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (cochainToChainMap f) (cochainToChainMap g) where
  hom i j := H.hom (-i) (-j)
  zero i j h := H.zero _ _ (by simp at h ⊢; omega)
  comm i := by
    have hc := H.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-i) (-(i - 1)) by
        simp only [ComplexShape.up_Rel]; omega),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-(i + 1)) (-i) by
        simp only [ComplexShape.up_Rel]; omega)] at hc
    let k : ∀ i j, (cochainToChain X).X i ⟶ (cochainToChain Y).X j := fun i j => H.hom (-i) (-j)
    rw [dNext_eq k (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq k (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    exact hc

/-- Negating degrees twice is isomorphic to the identity: the inverse of the unit of Mathlib's
equivalence. -/
def negNegIso (X : ChainComplex A ℤ) : cochainToChain (chainToCochain X) ≅ X :=
  ((ChainComplex.cochainComplexEquivalence A).unitIso.app X).symm

theorem negNegIso_naturality {X Y : ChainComplex A ℤ} (f : X ⟶ Y) :
    (negNegIso X).inv ≫ cochainToChainMap (chainToCochainMap f) ≫ (negNegIso Y).hom = f := by
  have := (ChainComplex.cochainComplexEquivalence A).unitIso.hom.naturality f
  simp only [Functor.id_map, Functor.comp_map] at this
  simp only [negNegIso, Iso.symm_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    cochainToChainMap, chainToCochainMap, ← Category.assoc, ← this]
  simp

end Reindex

/-! ### The telescope of a homotopy idempotent -/

section Telescope

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasCoproductsOfShape ℕ A]

/-- The countable direct sum `B = ∐ₙ D`. -/
abbrev copies (D : CochainComplex A ℤ) : CochainComplex A ℤ := ∐ (fun _ : ℕ => D)

/-- The inclusion of the `n`-th summand. -/
abbrev copyInj (D : CochainComplex A ℤ) (n : ℕ) : D ⟶ copies D := Sigma.ι (fun _ : ℕ => D) n

/-- In each degree, `B` is the coproduct of the terms of `D`. -/
def evCofan (D : CochainComplex A ℤ) (p : ℤ) :
    IsColimit (Cofan.mk ((copies D).X p) (fun n => (copyInj D n).f p)) :=
  isColimitOfHasCoproductOfPreservesColimit (HomologicalComplex.eval A (ComplexShape.up ℤ) p)
    (fun _ : ℕ => D)

theorem copyInj_desc (D : CochainComplex A ℤ) (p : ℤ) {Y : A} (k : ℕ → (D.X p ⟶ Y)) (n : ℕ) :
    (copyInj D n).f p ≫ Cofan.IsColimit.desc (evCofan D p) k = k n :=
  Cofan.IsColimit.fac (evCofan D p) k n

/-- Homotopies on all summands of `B` assemble to a homotopy on `B`. -/
def assembleHomotopy (D : CochainComplex A ℤ) {Y : CochainComplex A ℤ}
    {a b : copies D ⟶ Y} (k : ∀ n, Homotopy (copyInj D n ≫ a) (copyInj D n ≫ b)) :
    Homotopy a b where
  hom p q := Cofan.IsColimit.desc (evCofan D p) (fun n => (k n).hom p q)
  zero p q hpq := by
    apply Cofan.IsColimit.hom_ext (evCofan D p)
    intro n
    simp only [cofan_mk_inj, comp_zero]
    rw [copyInj_desc]
    exact (k n).zero p q hpq
  comm p := by
    apply Cofan.IsColimit.hom_ext (evCofan D p)
    intro n
    have h₁ : (ComplexShape.up ℤ).Rel p (p + 1) := by simp
    have h₂ : (ComplexShape.up ℤ).Rel (p - 1) p := by simp
    have hn := (k n).comm p
    rw [dNext_eq _ h₁, prevD_eq _ h₂] at hn
    rw [dNext_eq _ h₁, prevD_eq _ h₂]
    simp only [cofan_mk_inj, Preadditive.comp_add]
    rw [Hom.comm_assoc, copyInj_desc, ← Category.assoc ((copyInj D n).f p), copyInj_desc]
    simpa only [comp_f] using hn

/-- The quotient functor to the homotopy category. -/
abbrev homotopyQuotient : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- The inclusions of the summands of `B` are jointly epimorphic in the homotopy category. -/
theorem jointly_epi (D : CochainComplex A ℤ) {Y : CochainComplex A ℤ} {a b : copies D ⟶ Y}
    (h : ∀ n, homotopyQuotient.map (copyInj D n ≫ a) = homotopyQuotient.map (copyInj D n ≫ b)) :
    homotopyQuotient.map a = homotopyQuotient.map b :=
  HomotopyCategory.eq_of_homotopy _ _
    (assembleHomotopy D (fun n => HomotopyCategory.homotopyOfEq _ _ (h n)))

variable {D : CochainComplex A ℤ} (e : D ⟶ D)

/-- The shift `S jₙ = e jₙ₊₁`. -/
def telescopeShift : copies D ⟶ copies D := Sigma.desc (fun n => e ≫ copyInj D (n + 1))

/-- The telescope difference `F = 1 - S`. -/
def telescopeDiff : copies D ⟶ copies D := 𝟙 _ - telescopeShift e

/-- The map `β jₙ = e`. -/
def telescopeFold : copies D ⟶ D := Sigma.desc (fun _ : ℕ => e)

/-- `L jₙ = (1 - e) jₙ - ∑_{k < n} e jₖ`, a left inverse of `F` up to homotopy. -/
def telescopeLeftInverse : copies D ⟶ copies D :=
  Sigma.desc (fun n => (𝟙 D - e) ≫ copyInj D n - ∑ k ∈ Finset.range n, e ≫ copyInj D k)

theorem copyInj_telescopeDiff (n : ℕ) :
    copyInj D n ≫ telescopeDiff e = copyInj D n - e ≫ copyInj D (n + 1) := by
  simp [telescopeDiff, telescopeShift, Preadditive.comp_sub]

theorem copyInj_telescopeFold (n : ℕ) : copyInj D n ≫ telescopeFold e = e := by
  simp [telescopeFold]

theorem copyInj_telescopeLeftInverse (n : ℕ) :
    copyInj D n ≫ telescopeLeftInverse e =
      (𝟙 D - e) ≫ copyInj D n - ∑ k ∈ Finset.range n, e ≫ copyInj D k := by
  simp [telescopeLeftInverse]

variable [HasBinaryBiproducts A] {e}

omit [HasBinaryBiproducts A] in
/-- In the homotopy category, `L` is a left inverse of `F`. -/
theorem telescopeDiff_leftInverse (h : Homotopy (e ≫ e) e) :
    homotopyQuotient.map (telescopeDiff e) ≫ homotopyQuotient.map (telescopeLeftInverse e) =
      𝟙 _ := by
  have he : homotopyQuotient.map e ≫ homotopyQuotient.map e = homotopyQuotient.map e := by
    rw [← homotopyQuotient.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ h
  rw [← homotopyQuotient.map_comp, ← homotopyQuotient.map_id]
  apply jointly_epi
  intro n
  rw [← Category.assoc, copyInj_telescopeDiff, Preadditive.sub_comp, Category.assoc,
    copyInj_telescopeLeftInverse, copyInj_telescopeLeftInverse, Category.comp_id]
  simp only [Finset.sum_range_succ, Functor.map_sub, Functor.map_add, Functor.map_comp,
    Functor.map_sum, Preadditive.comp_sub, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_sum, Category.id_comp, ← Category.assoc, he]
  abel

/-- The supplied homotopies `e - e² ≃ 0`, assembled into `F ≫ β ≃ 0`. -/
def telescopeFoldHomotopy (h : Homotopy (e ≫ e) e) :
    Homotopy (telescopeDiff e ≫ telescopeFold e) 0 :=
  assembleHomotopy D (fun n =>
    (Homotopy.ofEq (by rw [← Category.assoc, copyInj_telescopeDiff, Preadditive.sub_comp,
      Category.assoc, copyInj_telescopeFold, copyInj_telescopeFold])).trans
      ((Homotopy.equivSubZero h.symm).trans (Homotopy.ofEq (comp_zero).symm)))

/-- The telescope: the mapping cone of `F`. -/
abbrev telescope (_ : Homotopy (e ≫ e) e) : CochainComplex A ℤ :=
  CochainComplex.mappingCone (telescopeDiff e)

/-- The map `i : T ⟶ D` with `inr ≫ i = β`. -/
def telescopeInclusion (h : Homotopy (e ≫ e) e) : telescope h ⟶ D :=
  CochainComplex.mappingCone.desc (telescopeDiff e) (CochainComplex.HomComplex.Cochain.ofHomotopy
    (telescopeFoldHomotopy h)) (telescopeFold e) (by simp)

/-- The map `r = j₀ ≫ inr : D ⟶ T`. -/
def telescopeRetraction (h : Homotopy (e ≫ e) e) : D ⟶ telescope h :=
  copyInj D 0 ≫ CochainComplex.mappingCone.inr (telescopeDiff e)

/-- The composite `D ⟶ T ⟶ D` is the original `e`, on the nose. -/
theorem telescope_r_i (h : Homotopy (e ≫ e) e) :
    telescopeRetraction h ≫ telescopeInclusion h = e := by
  simp [telescopeRetraction, telescopeInclusion, copyInj_telescopeFold]

variable [HasZeroObject A]

/-- The composite `T ⟶ D ⟶ T` is the identity in the homotopy category. -/
theorem telescope_i_r (h : Homotopy (e ≫ e) e) :
    homotopyQuotient.map (telescopeInclusion h ≫ telescopeRetraction h) = 𝟙 _ := by
  let Q : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) := homotopyQuotient
  change Q.map _ = _
  have he : Q.map e ≫ Q.map e = Q.map e := by
    rw [← Q.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ h
  let p := CochainComplex.mappingCone.inr (telescopeDiff e)
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished (telescopeDiff e)
  have : Mono (Q.map (telescopeDiff e)) := by
    have : IsSplitMono (Q.map (telescopeDiff e)) :=
      IsSplitMono.mk' ⟨_, telescopeDiff_leftInverse h⟩
    infer_instance
  have : Epi (Q.map p) :=
    Pretriangulated.Triangle.epi₂ _ hT
      (Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ hT (by exact this))
  have hFp : Q.map (telescopeDiff e) ≫ Q.map p = 0 :=
    Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  -- `aₙ = jₙ ≫ p` in the homotopy category.
  have hstep (n : ℕ) :
      Q.map (copyInj D n ≫ p) = Q.map e ≫ Q.map (copyInj D (n + 1) ≫ p) := by
    have hjF : Q.map (copyInj D n) ≫ Q.map (telescopeDiff e) =
        Q.map (copyInj D n) - Q.map e ≫ Q.map (copyInj D (n + 1)) := by
      rw [← Q.map_comp, copyInj_telescopeDiff, Q.map_sub, Q.map_comp]
    have h0 :
        (Q.map (copyInj D n) - Q.map e ≫ Q.map (copyInj D (n + 1))) ≫ Q.map p = 0 := by
      rw [← hjF, Category.assoc, hFp, comp_zero]
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h0
    rw [Q.map_comp, Q.map_comp, h0]
  have hfix (n : ℕ) : Q.map e ≫ Q.map (copyInj D n ≫ p) = Q.map (copyInj D n ≫ p) := by
    rw [hstep n, ← Category.assoc, he]
  have hconst (n : ℕ) : Q.map (copyInj D n ≫ p) = Q.map (copyInj D 0 ≫ p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, hstep n, hfix]
  rw [← cancel_epi (Q.map p), Category.comp_id, ← Q.map_comp]
  apply jointly_epi
  intro n
  have hn : copyInj D n ≫ p ≫ telescopeInclusion h ≫ telescopeRetraction h =
      e ≫ copyInj D 0 ≫ p := by
    simp only [telescopeInclusion, telescopeRetraction, p,
      CochainComplex.mappingCone.inr_desc_assoc]
    rw [← Category.assoc, copyInj_telescopeFold]
  rw [hn, Q.map_comp, hfix, hconst n]

/-- The actual homotopy `i ≫ r ≃ 𝟙`. -/
def telescopeHomotopy (h : Homotopy (e ≫ e) e) :
    Homotopy (telescopeInclusion h ≫ telescopeRetraction h) (𝟙 _) :=
  HomotopyCategory.homotopyOfEq _ _ (by rw [telescope_i_r, homotopyQuotient.map_id])

end Telescope

/-! ### Terms of the telescope of modules -/

section ModuleTerms

variable {R : Type u} [Ring R]

theorem projective_coproduct {ι : Type} (Z : ι → ModuleCat.{v} R)
    [∀ i, Module.Projective R (Z i)] : Module.Projective R (∐ Z : ModuleCat.{v} R) := by
  classical
  exact FiniteDominationCancellation.projective_of_iso (ModuleCat.coprodIsoDirectSum Z).symm

theorem isZero_coproduct {ι : Type} (Z : ι → ModuleCat.{v} R) (h : ∀ i, IsZero (Z i)) :
    IsZero (∐ Z : ModuleCat.{v} R) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro i
  exact (h i).eq_of_src _ _

variable {D : CochainComplex (ModuleCat.{v} R) ℤ}

/-- The terms of `B` are coproducts of the terms of `D`. -/
def copiesXIso (D : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    (copies D).X p ≅ ∐ (fun _ : ℕ => D.X p) :=
  PreservesCoproduct.iso (HomologicalComplex.eval _ (ComplexShape.up ℤ) p) (fun _ : ℕ => D)

theorem projective_copies (hD : ∀ p, Module.Projective R (D.X p)) (p : ℤ) :
    Module.Projective R ((copies D).X p) := by
  have := hD p
  have := projective_coproduct (fun _ : ℕ => D.X p)
  exact FiniteDominationCancellation.projective_of_iso (copiesXIso D p).symm

theorem isZero_copies {p : ℤ} (hD : IsZero (D.X p)) : IsZero ((copies D).X p) :=
  (isZero_coproduct _ (fun _ => hD)).of_iso (copiesXIso D p)

variable {e : D ⟶ D}

theorem projective_telescope (h : Homotopy (e ≫ e) e) (hD : ∀ p, Module.Projective R (D.X p))
    (p : ℤ) : Module.Projective R ((telescope h).X p) := by
  have := projective_copies hD (p + 1)
  have := projective_copies hD p
  have := FiniteDominationCancellation.projective_biprod ((copies D).X (p + 1)) ((copies D).X p)
  exact FiniteDominationCancellation.projective_of_iso
    (homotopyCofiber.XIsoBiprod (telescopeDiff e) p (p + 1) rfl).symm

theorem isZero_telescope (h : Homotopy (e ≫ e) e) {p : ℤ} (h₁ : IsZero (D.X (p + 1)))
    (h₂ : IsZero (D.X p)) : IsZero ((telescope h).X p) :=
  (CochainComplex.mappingCone.isZero_X_iff (telescopeDiff e) p).2
    ⟨isZero_copies h₁, isZero_copies h₂⟩

end ModuleTerms

/-! ### The splitting theorem -/

section Main

open FiniteDominationCancellation

variable {R : Type u} [Ring R]

/-- **Splitting homotopy idempotents.** Let `D` be a chain complex of finite projective modules
over an arbitrary ring, supported in `[l, M]`, and let `e : D ⟶ D` be a chain map with a chain
homotopy `e ≫ e ≃ e`. Then `e` splits up to homotopy through a chain complex of finite
projective modules supported in `[l, M + 1]`: `r ≫ i ≃ e` and `i ≫ r ≃ 𝟙`. -/
def finiteSplitOfHomotopyIdempotent {D : ChainComplex (ModuleCat.{v} R) ℤ} {l M : ℤ}
    (hSupport : Supported D l M)
    (hDFinite : ∀ j, Module.Finite R (D.X j))
    (hDProjective : ∀ j, Module.Projective R (D.X j))
    (e : D ⟶ D) (h : Homotopy (e ≫ e) e) : FiniteIdempotentSplit e l (M + 1) :=
  let h' : Homotopy (chainToCochainMap e ≫ chainToCochainMap e) (chainToCochainMap e) :=
    (Homotopy.ofEq (chainToCochainMap_comp e e).symm).trans (chainToCochainHomotopy h)
  let T := cochainToChain (telescope h')
  let r : D ⟶ T := (negNegIso D).inv ≫ cochainToChainMap (telescopeRetraction h')
  let i : T ⟶ D := cochainToChainMap (telescopeInclusion h') ≫ (negNegIso D).hom
  have hri : r ≫ i = e := by
    simp only [r, i, Category.assoc]
    rw [← Category.assoc (cochainToChainMap _), ← cochainToChainMap_comp, telescope_r_i,
      negNegIso_naturality]
  let hir : Homotopy (i ≫ r) (𝟙 T) :=
    (Homotopy.ofEq (by
      simp only [r, i, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← cochainToChainMap_comp])).trans
      ((cochainToChainHomotopy (telescopeHomotopy h')).trans
        (Homotopy.ofEq (cochainToChainMap_id _)))
  finiteSplitOfSplitting e r i (Homotopy.ofEq hri) hir
    (fun n hn => isZero_telescope h'
      (hSupport _ (by simp only [ComplexShape.embeddingUpIntDownInt_f,
        ComplexShape.embeddingDownIntUpInt_f]; omega))
      (hSupport _ (by simp only [ComplexShape.embeddingUpIntDownInt_f,
        ComplexShape.embeddingDownIntUpInt_f]; omega)))
    (fun n => projective_telescope h' (fun p => hDProjective (-p)) (-n))
    hDFinite hDProjective

/-- **Splitting through finite free complexes.** If every finite projective `R`-module is stably
free, a homotopy idempotent on a chain complex of finite projective modules supported in
`[l, M]` splits up to homotopy through a chain complex of finite free modules supported in
`[l - 1, M + 1]`. The finite free replacement is
`FreeDiskReplacement.exists_bounded_free_replacement` applied to the splitting of
`finiteSplitOfHomotopyIdempotent`. -/
theorem exists_finiteFreeSplit_of_homotopyIdempotent {R : Type u} [CommRing R]
    (hStablyFree : ∀ (N : ModuleCat.{u} R), Module.Finite R N → Module.Projective R N →
      Module.IsStablyFree R N)
    {D : ChainComplex (ModuleCat.{u} R) ℤ} {l M : ℤ}
    (hSupport : Supported D l M)
    (hDFinite : ∀ j, Module.Finite R (D.X j))
    (hDProjective : ∀ j, Module.Projective R (D.X j))
    (e : D ⟶ D) (h : Homotopy (e ≫ e) e) :
    ∃ (L : ChainComplex (ModuleCat.{u} R) ℤ) (r : D ⟶ L) (i : L ⟶ D),
      (∀ j, Module.Finite R (L.X j) ∧ Module.Free R (L.X j)) ∧
      (∀ j, j < l - 1 ∨ M + 1 < j → IsZero (L.X j)) ∧
      Nonempty (Homotopy (r ≫ i) e) ∧ Nonempty (Homotopy (i ≫ r) (𝟙 L)) := by
  let S := finiteSplitOfHomotopyIdempotent hSupport hDFinite hDProjective e h
  have := S.termFinite
  have : ∀ j, Module.IsStablyFree R (S.obj.X j) :=
    fun j => hStablyFree _ (S.termFinite j) (S.termProjective j)
  obtain ⟨L, Φ, hL, hBdd, -⟩ := FreeDiskReplacement.exists_bounded_free_replacement S.obj l (M + 1)
    (fun j hj => ModuleCat.subsingleton_of_isZero (S.support j hj))
  refine ⟨L, S.retractMap ≫ Φ.hom, Φ.inv ≫ S.includeMap, hL,
    fun j hj => @ModuleCat.isZero_of_subsingleton _ _ _ (hBdd j hj), ⟨?_⟩, ⟨?_⟩⟩
  · have h' : Homotopy ((S.retractMap ≫ Φ.hom) ≫ (Φ.inv ≫ S.includeMap))
        (S.retractMap ≫ S.includeMap) := by
      simpa [Category.assoc] using (Φ.homotopyHomInvId.compLeft S.retractMap).compRight
        S.includeMap
    exact h'.trans S.originalHomotopy
  · have h' : Homotopy ((Φ.inv ≫ S.includeMap) ≫ (S.retractMap ≫ Φ.hom)) (Φ.inv ≫ Φ.hom) := by
      simpa [Category.assoc] using (S.splitHomotopy.compLeft Φ.inv).compRight Φ.hom
    exact h'.trans Φ.homotopyInvHomId

end Main

end

end HigherToposTheory.HomotopyIdempotentTelescope
