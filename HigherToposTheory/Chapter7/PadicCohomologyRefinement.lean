module

public import HigherToposTheory.Chapter7.PadicCochainInflation
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Coherent finite-level inflation of p-adic cohomology

The finite quotient representations at successive levels are connected by actual
cochain maps, supplied by Mathlib's continuous cohomological functoriality.
They commute with inflation to the continuous p-adic complex. Every actual
continuous integral cohomology class of a discrete continuous representation
is inflated from a finite level, and equality of inflated classes is exactly
equality after refinement to some common larger level. These inflation maps
make the underlying integral cohomology module the actual filtered colimit of
the finite-stage cohomology modules. This is a finite-stage input in the group
cohomological dimension calculation cited in HTT Warning 7.2.2.31 (April 2017,
printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology
open scoped ContRepresentation

universe u v

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "QG" "[" p "," k "]" => Multiplicative (ZMod (p ^ k))

/-- Reduction from the actual level-`n` cyclic quotient to the level-`m` quotient. -/
def finiteLevelReductionHom (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    QG[p,n] →* QG[p,m] :=
  (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom.toMultiplicative

/-- Reducing from the p-adic group and then to a smaller quotient agrees with direct reduction. -/
@[simp]
theorem finiteLevelReductionHom_apply {m n : ℕ} (h : m ≤ n) (g : PG p) :
    finiteLevelReductionHom p h (padicReductionHom p n g) = padicReductionHom p m g :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) m n h) g.toAdd

/-- The actual reduction between discrete finite quotients is continuous. -/
abbrev finiteLevelReductionContinuousHom (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    QG[p,n] →ₜ* QG[p,m] where
  toMonoidHom := finiteLevelReductionHom p h
  continuous_toFun := continuous_of_discreteTopology

variable {R : Type u} [Ring R] [TopologicalSpace R]

/-- Kernel-fixed coefficient submodules increase with the level. -/
theorem kernelFixedSubmodule_mono (A : TopRep.{v} R (PG p)) {m n : ℕ} (h : m ≤ n) :
    kernelFixedSubmodule A m ≤ kernelFixedSubmodule A n := by
  intro x hx
  apply (mem_kernelFixedSubmodule_iff A n x).mpr
  intro g hg
  have hz : PadicInt.toZModPow n g = PadicInt.toZModPow n 0 := by simpa
  exact (mem_kernelFixedSubmodule_iff A m x).mp hx g (by
    simpa using reduction_eq_of_le h hz)

/-- The actual submodule inclusion is a morphism of representations after restricting
along the finite quotient reduction. -/
def finiteRefinementInclusion (A : TopRep.{v} R (PG p)) {m n : ℕ} (h : m ≤ n) :
    TopRep.res (finiteLevelReductionHom p h) (finiteQuotientTopRep A m) ⟶ finiteQuotientTopRep A n :=
  TopRep.ofHom {
    toContinuousLinearMap := {
      toLinearMap := Submodule.inclusion (kernelFixedSubmodule_mono A h)
      cont := continuous_induced_rng.2 continuous_subtype_val }
    isIntertwining' q := by
      ext x
      obtain ⟨g, rfl⟩ := padicReductionHom_surjective n q
      change (finiteQuotientRepresentation A m
        (finiteLevelReductionHom p h (padicReductionHom p n g)) x).val =
        (finiteQuotientRepresentation A n (padicReductionHom p n g)
          (Submodule.inclusion (kernelFixedSubmodule_mono A h) x)).val
      rw [finiteLevelReductionHom_apply, finiteQuotientRepresentation_apply,
        finiteQuotientRepresentation_apply]
      rfl }

/-- The actual refinement map between the finite-stage continuous cochain complexes. -/
abbrev finiteRefinementCochains (A : TopRep.{v} R (PG p)) {m n : ℕ} (h : m ≤ n) :=
  cochainsMap (finiteLevelReductionContinuousHom p h) (finiteRefinementInclusion A h)

/-- Equality of the inducing group maps and underlying coefficient functions gives
equality of the actual Mathlib cochain maps. -/
private theorem cochainsMap_congr {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep.{v} R G} {Y : TopRep.{v} R H} (φ ψ : H →ₜ* G)
    (f : res φ X ⟶ Y) (g : res ψ X ⟶ Y) (hφ : φ = ψ)
    (hf : ∀ x : X, f.hom x = g.hom x) : cochainsMap φ f = cochainsMap ψ g := by
  subst ψ
  have he : f = g := by ext x; exact hf x
  rw [he]

/-- Composition can be checked on the inducing group homomorphisms and coefficient functions. -/
private theorem cochainsMap_comp_congr {G H J : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    {X : TopRep.{v} R G} {Y : TopRep.{v} R H} {Z : TopRep.{v} R J}
    (φ : H →ₜ* G) (ψ : J →ₜ* H) (χ : J →ₜ* G)
    (f : res φ X ⟶ Y) (g : res ψ Y ⟶ Z) (h : res χ X ⟶ Z)
    (he : φ.comp ψ = χ) (hh : ∀ x : X, g.hom (f.hom x) = h.hom x) :
    cochainsMap φ f ≫ cochainsMap ψ g = cochainsMap χ h := by
  rw [← cochainsMap_comp]
  exact cochainsMap_congr _ _ _ _ he hh

/-- Refining and then inflating to the original continuous complex agrees with direct inflation. -/
@[reassoc]
theorem finiteRefinementCochains_comp_inflation (A : TopRep.{v} R (PG p)) {m n : ℕ} (h : m ≤ n) :
    finiteRefinementCochains A h ≫ finiteInflationCochains A n = finiteInflationCochains A m := by
  refine cochainsMap_comp_congr (finiteLevelReductionContinuousHom p h)
    (padicReductionContinuousHom p n) (padicReductionContinuousHom p m)
    (finiteRefinementInclusion A h) (finiteInflationInclusion A n) (finiteInflationInclusion A m) ?_ ?_
  · ext g
    exact finiteLevelReductionHom_apply h g
  · intro x
    rfl

/-- The refinement at an unchanged level is the identity cochain map. -/
@[simp]
theorem finiteRefinementCochains_refl (A : TopRep.{v} R (PG p)) (k : ℕ) :
    finiteRefinementCochains A (le_refl k) = 𝟙 (finiteQuotientTopRep A k).homogeneousCochains := by
  rw [← cochainsMap_id]
  unfold finiteRefinementCochains
  apply cochainsMap_congr
  · ext q
    obtain ⟨g, rfl⟩ := padicReductionHom_surjective k q
    exact finiteLevelReductionHom_apply (le_refl k) g
  · intro x
    rfl

/-- Successive refinements compose to the direct refinement. -/
@[reassoc]
theorem finiteRefinementCochains_comp (A : TopRep.{v} R (PG p)) {l m n : ℕ}
    (h : l ≤ m) (j : m ≤ n) :
    finiteRefinementCochains A h ≫ finiteRefinementCochains A j =
      finiteRefinementCochains A (h.trans j) := by
  refine cochainsMap_comp_congr (finiteLevelReductionContinuousHom p h)
    (finiteLevelReductionContinuousHom p j) (finiteLevelReductionContinuousHom p (h.trans j))
    (finiteRefinementInclusion A h) (finiteRefinementInclusion A j)
    (finiteRefinementInclusion A (h.trans j)) ?_ ?_
  · ext q
    obtain ⟨g, rfl⟩ := padicReductionHom_surjective n q
    change finiteLevelReductionHom p h (finiteLevelReductionHom p j (padicReductionHom p n g)) =
      finiteLevelReductionHom p (h.trans j) (padicReductionHom p n g)
    simp only [finiteLevelReductionHom_apply]
  · intro x
    rfl

/-- The actual induced refinement map on finite-stage continuous cohomology. -/
abbrev finiteRefinementClassMap (A : TopRep.{v} R (PG p)) {m n : ℕ} (h : m ≤ n) (d : ℕ) :=
  HomologicalComplex.homologyMap (finiteRefinementCochains A h) d

/-- The actual inflation map on continuous cohomology. -/
abbrev finiteInflationClassMap (A : TopRep.{v} R (PG p)) (k d : ℕ) :=
  HomologicalComplex.homologyMap (finiteInflationCochains A k) d

@[reassoc]
theorem finiteRefinementClassMap_comp_inflation (A : TopRep.{v} R (PG p)) {m n : ℕ}
    (h : m ≤ n) (d : ℕ) :
    finiteRefinementClassMap A h d ≫ finiteInflationClassMap A n d = finiteInflationClassMap A m d := by
  rw [← HomologicalComplex.homologyMap_comp, finiteRefinementCochains_comp_inflation]

@[simp]
theorem finiteRefinementClassMap_refl (A : TopRep.{v} R (PG p)) (k d : ℕ) :
    finiteRefinementClassMap A (le_refl k) d = 𝟙 _ := by
  simp only [finiteRefinementClassMap, finiteRefinementCochains_refl, HomologicalComplex.homologyMap_id]

@[reassoc]
theorem finiteRefinementClassMap_comp (A : TopRep.{v} R (PG p)) {l m n : ℕ}
    (h : l ≤ m) (j : m ≤ n) (d : ℕ) :
    finiteRefinementClassMap A h d ≫ finiteRefinementClassMap A j d =
      finiteRefinementClassMap A (h.trans j) d := by
  rw [← HomologicalComplex.homologyMap_comp, finiteRefinementCochains_comp]

private abbrev cyclesKernelIso (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    K.cycles d ≅ TopModuleCat.ker (K.d d (d + 1)) :=
  KernelFork.mapIsoOfIsLimit (K.cyclesIsKernel d (d + 1) (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

private theorem cyclesKernelIso_inv_i (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    (cyclesKernelIso K d).inv ≫ K.iCycles d = TopModuleCat.kerι (K.d d (d + 1)) := by
  have h := KernelFork.mapOfIsLimit_ι
    (KernelFork.ofι (TopModuleCat.kerι (K.d d (d + 1))) (TopModuleCat.kerι_comp _))
    (K.cyclesIsKernel d (d + 1) (by simp)) (𝟙 (Arrow.mk (K.d d (d + 1))))
  change (cyclesKernelIso K d).inv ≫ K.iCycles d =
      TopModuleCat.kerι (K.d d (d + 1)) ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

private theorem iCycles_injective (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    Function.Injective (K.iCycles d) := by
  intro a b h
  have hι : (cyclesKernelIso K d).hom ≫ TopModuleCat.kerι (K.d d (d + 1)) = K.iCycles d := by
    rw [← cyclesKernelIso_inv_i K d, Iso.hom_inv_id_assoc]
  have ha : TopModuleCat.kerι (K.d d (d + 1)) ((cyclesKernelIso K d).hom a) =
      TopModuleCat.kerι (K.d d (d + 1)) ((cyclesKernelIso K d).hom b) :=
    (ConcreteCategory.congr_hom hι a).trans (h.trans (ConcreteCategory.congr_hom hι b).symm)
  have he : (cyclesKernelIso K d).hom a = (cyclesKernelIso K d).hom b := Subtype.ext ha
  have hx := congrArg (fun x => (cyclesKernelIso K d).inv x) he
  change ((cyclesKernelIso K d).hom ≫ (cyclesKernelIso K d).inv) a =
    ((cyclesKernelIso K d).hom ≫ (cyclesKernelIso K d).inv) b at hx
  rw [Iso.hom_inv_id] at hx
  exact hx

private abbrev homologyCokerIso (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    K.homology d ≅ TopModuleCat.coker (K.toCycles ((ComplexShape.up ℕ).prev d) d) :=
  CokernelCofork.mapIsoOfIsColimit (K.homologyIsCokernel _ d rfl)
    (TopModuleCat.isColimitCoker _) (Iso.refl _)

private theorem homologyπ_cokerIso (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    K.homologyπ d ≫ (homologyCokerIso K d).hom =
      TopModuleCat.cokerπ (K.toCycles ((ComplexShape.up ℕ).prev d) d) := by
  let i := (ComplexShape.up ℕ).prev d
  let f := K.toCycles i d
  have h := CokernelCofork.π_mapOfIsColimit (K.homologyIsCokernel i d rfl)
    (CokernelCofork.ofπ (TopModuleCat.cokerπ f) (TopModuleCat.comp_cokerπ _)) (𝟙 (Arrow.mk f))
  change K.homologyπ d ≫ (homologyCokerIso K d).hom = 𝟙 _ ≫ TopModuleCat.cokerπ f at h
  simpa only [Category.id_comp] using h

/-- The actual projection from cycles to homology of topological modules is surjective. -/
theorem topModuleHomologyπ_surjective (K : CochainComplex (TopModuleCat.{v} R) ℕ) (d : ℕ) :
    Function.Surjective (K.homologyπ d) := by
  let E := homologyCokerIso K d
  intro z
  obtain ⟨x, hx⟩ := TopModuleCat.cokerπ_surjective (K.toCycles _ d) (E.hom z)
  have hh := ConcreteCategory.congr_hom (homologyπ_cokerIso K d) x
  change E.hom (K.homologyπ d x) = (TopModuleCat.cokerπ (K.toCycles _ d)).hom x at hh
  rw [hx] at hh
  have hi := congrArg (fun t => E.inv t) hh
  change (E.hom ≫ E.inv) (K.homologyπ d x) = (E.hom ≫ E.inv) z at hi
  rw [Iso.hom_inv_id] at hi
  exact ⟨x, hi⟩

/-- Every actual cycle of the continuous integral cochain complex lifts to an actual
cycle of a finite quotient coefficient complex. -/
theorem exists_finiteInflation_cycle (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (d : ℕ) (z : cocycles A d) :
    ∃ k : ℕ, ∃ t : cocycles (finiteQuotientTopRep A k) d,
      HomologicalComplex.cyclesMap (finiteInflationCochains A k) d t = z := by
  let K := A.homogeneousCochains
  have hσ : (K.d d (d + 1)) (K.iCycles d z) = 0 := by
    have h := ConcreteCategory.congr_hom (K.iCycles_d d (d + 1)) z
    change (K.d d (d + 1)) (K.iCycles d z) = (0 : K.cycles d ⟶ K.X (d + 1)) z at h
    simpa using h
  obtain ⟨k, τ, hτ, hclosed⟩ := exists_finiteInflation_closed A hA d (K.iCycles d z) hσ
  let L := (finiteQuotientTopRep A k).homogeneousCochains
  let t : L.cycles d := (cyclesKernelIso L d).inv ⟨τ, hclosed⟩
  have ht : L.iCycles d t = τ :=
    ConcreteCategory.congr_hom (cyclesKernelIso_inv_i L d) ⟨τ, hclosed⟩
  refine ⟨k, t, ?_⟩
  apply iCycles_injective K d
  have hcomm := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (finiteInflationCochains A k) d) t
  change K.iCycles d (HomologicalComplex.cyclesMap (finiteInflationCochains A k) d t) =
    (finiteInflationCochains A k).f d (L.iCycles d t) at hcomm
  rw [ht, hτ] at hcomm
  exact hcomm

/-- Every actual continuous integral cohomology class comes from an actual finite-level class. -/
theorem exists_finiteInflation_class (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (d : ℕ) (z : continuousCohomology d A) :
    ∃ k : ℕ, ∃ h : continuousCohomology d (finiteQuotientTopRep A k),
      finiteInflationClassMap A k d h = z := by
  obtain ⟨c, hc⟩ := topModuleHomologyπ_surjective A.homogeneousCochains d z
  obtain ⟨k, t, ht⟩ := exists_finiteInflation_cycle A hA d c
  refine ⟨k, (finiteQuotientTopRep A k).homogeneousCochains.homologyπ d t, ?_⟩
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (finiteInflationCochains A k) d) t
  change finiteInflationClassMap A k d
      ((finiteQuotientTopRep A k).homogeneousCochains.homologyπ d t) =
    A.homogeneousCochains.homologyπ d
      (HomologicalComplex.cyclesMap (finiteInflationCochains A k) d t) at h
  rwa [ht, hc] at h

private theorem exists_boundary_of_homologyπ_zero (K : CochainComplex (TopModuleCat.{v} R) ℕ)
    (d : ℕ) (z : K.cycles d) (hz : K.homologyπ d z = 0) :
    ∃ y : K.X ((ComplexShape.up ℕ).prev d), K.toCycles ((ComplexShape.up ℕ).prev d) d y = z := by
  let f := K.toCycles ((ComplexShape.up ℕ).prev d) d
  let E := homologyCokerIso K d
  have h := ConcreteCategory.congr_hom (homologyπ_cokerIso K d) z
  change E.hom (K.homologyπ d z) = f.hom.range.mkQ z at h
  rw [hz] at h
  have he : f.hom.range.mkQ z = 0 := by simpa using h.symm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact he

private theorem cyclesMap_injective {K L : CochainComplex (TopModuleCat.{v} R) ℕ}
    (φ : K ⟶ L) (d : ℕ) (hf : Function.Injective (φ.f d)) :
    Function.Injective (HomologicalComplex.cyclesMap φ d) := by
  intro a b h
  apply iCycles_injective K d
  apply hf
  have ha := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ d) a
  have hb := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ d) b
  change L.iCycles d (HomologicalComplex.cyclesMap φ d a) = φ.f d (K.iCycles d a) at ha
  change L.iCycles d (HomologicalComplex.cyclesMap φ d b) = φ.f d (K.iCycles d b) at hb
  exact ha.symm.trans ((congrArg (fun t => L.iCycles d t) h).trans hb)

private theorem toCycles_naturality {K L : CochainComplex (TopModuleCat.{v} R) ℕ}
    (φ : K ⟶ L) (i j : ℕ) :
    K.toCycles i j ≫ HomologicalComplex.cyclesMap φ j = φ.f i ≫ L.toCycles i j := by
  apply (cancel_mono (L.iCycles j)).mp
  calc
    _ = K.d i j ≫ φ.f j := by
      rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
        HomologicalComplex.toCycles_i]
    _ = φ.f i ≫ L.d i j := (φ.comm i j).symm
    _ = _ := by rw [Category.assoc, HomologicalComplex.toCycles_i]

/-- A finite-stage class whose actual inflation is zero becomes zero at some higher
finite stage, by lifting a genuine boundary cochain to a common level and using
injectivity of inflation on cycles. -/
theorem exists_refinement_zero_of_inflation_zero (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (k d : ℕ) (z : continuousCohomology d (finiteQuotientTopRep A k))
    (hz : finiteInflationClassMap A k d z = 0) :
    ∃ l : ℕ, ∃ h : k ≤ l, finiteRefinementClassMap A h d z = 0 := by
  let K := A.homogeneousCochains
  let S := (finiteQuotientTopRep A k).homogeneousCochains
  let i := (ComplexShape.up ℕ).prev d
  obtain ⟨c, hc⟩ := topModuleHomologyπ_surjective S d z
  let cA := HomologicalComplex.cyclesMap (finiteInflationCochains A k) d c
  have hπ : K.homologyπ d cA = 0 := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (finiteInflationCochains A k) d) c
    change finiteInflationClassMap A k d (S.homologyπ d c) = K.homologyπ d cA at h
    rw [hc, hz] at h
    exact h.symm
  obtain ⟨y, hy⟩ := exists_boundary_of_homologyπ_zero K d cA hπ
  obtain ⟨m, t, ht⟩ := exists_finiteInflation_cochain A hA i y
  let l := max k m
  let L := (finiteQuotientTopRep A l).homogeneousCochains
  let hk : k ≤ l := le_max_left k m
  let hm : m ≤ l := le_max_right k m
  let cL := HomologicalComplex.cyclesMap (finiteRefinementCochains A hk) d c
  let tL := (finiteRefinementCochains A hm).f i t
  have hcL : L.toCycles i d tL = cL := by
    apply cyclesMap_injective (finiteInflationCochains A l) d
      (finiteInflationCochains_injective A l d)
    have h₁ := ConcreteCategory.congr_hom (toCycles_naturality (finiteInflationCochains A l) i d) tL
    change HomologicalComplex.cyclesMap (finiteInflationCochains A l) d (L.toCycles i d tL) =
      K.toCycles i d ((finiteInflationCochains A l).f i tL) at h₁
    have hcomp := congrArg (fun φ : (finiteQuotientTopRep A m).homogeneousCochains ⟶ K ↦
      φ.f i t) (finiteRefinementCochains_comp_inflation A hm)
    change (finiteInflationCochains A l).f i tL = (finiteInflationCochains A m).f i t at hcomp
    rw [hcomp, ht, hy] at h₁
    have h₂ := ConcreteCategory.congr_hom
      (congrArg (fun φ => HomologicalComplex.cyclesMap φ d)
        (finiteRefinementCochains_comp_inflation A hk)) c
    rw [HomologicalComplex.cyclesMap_comp] at h₂
    change HomologicalComplex.cyclesMap (finiteInflationCochains A l) d cL = cA at h₂
    exact h₁.trans h₂.symm
  have hzero : L.homologyπ d cL = 0 := by
    have hv := ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ i d) tL
    change L.homologyπ d (L.toCycles i d tL) = 0 at hv
    rwa [hcL] at hv
  have hh := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (finiteRefinementCochains A hk) d) c
  change finiteRefinementClassMap A hk d (S.homologyπ d c) = L.homologyπ d cL at hh
  rw [hc, hzero] at hh
  exact ⟨l, hk, hh⟩

/-- Two actual finite-stage cohomology classes inflate to the same class precisely when
they agree after refinement to some common higher finite level. -/
theorem finiteInflationClassMap_eq_iff_exists_refinement (A : TopRep.{v} ℤ (PG p))
    [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    {m n : ℕ} (d : ℕ) (x : continuousCohomology d (finiteQuotientTopRep A m))
    (y : continuousCohomology d (finiteQuotientTopRep A n)) :
    finiteInflationClassMap A m d x = finiteInflationClassMap A n d y ↔
      ∃ l : ℕ, ∃ hm : m ≤ l, ∃ hn : n ≤ l,
        finiteRefinementClassMap A hm d x = finiteRefinementClassMap A hn d y := by
  constructor
  · intro he
    let l := max m n
    let hm : m ≤ l := le_max_left m n
    let hn : n ≤ l := le_max_right m n
    let x' := finiteRefinementClassMap A hm d x
    let y' := finiteRefinementClassMap A hn d y
    have hx := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp_inflation A hm d) x
    have hy := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp_inflation A hn d) y
    change finiteInflationClassMap A l d x' = finiteInflationClassMap A m d x at hx
    change finiteInflationClassMap A l d y' = finiteInflationClassMap A n d y at hy
    have hz : finiteInflationClassMap A l d (x' - y') = 0 := by
      change (finiteInflationClassMap A l d).hom (x' - y') = 0
      rw [map_sub, hx, hy, he, sub_self]
    obtain ⟨j, hj, hj0⟩ := exists_refinement_zero_of_inflation_zero A hA l d (x' - y') hz
    have hx' := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp A hm hj d) x
    have hy' := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp A hn hj d) y
    change finiteRefinementClassMap A hj d x' = finiteRefinementClassMap A (hm.trans hj) d x at hx'
    change finiteRefinementClassMap A hj d y' = finiteRefinementClassMap A (hn.trans hj) d y at hy'
    change (finiteRefinementClassMap A hj d).hom (x' - y') = 0 at hj0
    rw [map_sub] at hj0
    exact ⟨j, hm.trans hj, hn.trans hj, hx'.symm.trans ((sub_eq_zero.mp hj0).trans hy')⟩
  · rintro ⟨l, hm, hn, h⟩
    have hx := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp_inflation A hm d) x
    have hy := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp_inflation A hn d) y
    change finiteInflationClassMap A l d (finiteRefinementClassMap A hm d x) = _ at hx
    change finiteInflationClassMap A l d (finiteRefinementClassMap A hn d y) = _ at hy
    exact hx.symm.trans ((congrArg (fun t => finiteInflationClassMap A l d t) h).trans hy)

/-- The genuine directed diagram of the finite-stage continuous cohomology modules. -/
def finiteCohomologyDiagram (A : TopRep.{v} R (PG p)) (d : ℕ) : ℕ ⥤ TopModuleCat.{v} R where
  obj k := continuousCohomology d (finiteQuotientTopRep A k)
  map f := finiteRefinementClassMap A (leOfHom f) d
  map_id k := finiteRefinementClassMap_refl A k d
  map_comp f g := (finiteRefinementClassMap_comp A (leOfHom f) (leOfHom g) d).symm

/-- The actual cocone of inflation maps into the original continuous cohomology module. -/
def finiteCohomologyCocone (A : TopRep.{v} R (PG p)) (d : ℕ) :
    Cocone (finiteCohomologyDiagram A d) where
  pt := continuousCohomology d A
  ι := { app k := finiteInflationClassMap A k d
         naturality := fun i j f ↦ by
           change finiteRefinementClassMap A (leOfHom f) d ≫ finiteInflationClassMap A j d =
             finiteInflationClassMap A i d ≫ 𝟙 _
           rw [Category.comp_id, finiteRefinementClassMap_comp_inflation] }

/-- The underlying sets of the finite-stage cohomology modules have the actual colimit
cocone of inflation maps into continuous cohomology, by class coverage and eventual equality. -/
def isColimit_finiteCohomologyUnderlying (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) (d : ℕ) :
    IsColimit ((forget (TopModuleCat.{v} ℤ)).mapCocone (finiteCohomologyCocone A d)) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    obtain ⟨k, x, hx⟩ := exists_finiteInflation_class A hA d z
    exact ⟨k, x, hx.symm⟩
  · intro i x y h
    obtain ⟨l, hm, hn, he⟩ := (finiteInflationClassMap_eq_iff_exists_refinement A hA d x y).mp h
    exact ⟨l, homOfLE hm, he⟩

/-- The underlying integral cohomology module is the filtered colimit of the genuine
finite-stage cohomology modules, with their actual linear inflation maps. -/
def isColimit_finiteCohomologyModules (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) (d : ℕ) :
    IsColimit ((forget₂ (TopModuleCat.{v} ℤ) (ModuleCat.{v} ℤ)).mapCocone (finiteCohomologyCocone A d)) := by
  let C := (forget₂ (TopModuleCat.{v} ℤ) (ModuleCat.{v} ℤ)).mapCocone (finiteCohomologyCocone A d)
  let hc : IsColimit ((forget (ModuleCat.{v} ℤ)).mapCocone C) :=
    isColimit_finiteCohomologyUnderlying A hA d
  let evalDesc (s : Cocone (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ))) :=
    hc.desc ((forget (ModuleCat.{v} ℤ)).mapCocone s)
  have fac (s : Cocone (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ)))
      (k : ℕ) (x : (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ)).obj k) :
      evalDesc s (C.ι.app k x) = s.ι.app k x :=
    ConcreteCategory.congr_hom (hc.fac ((forget (ModuleCat.{v} ℤ)).mapCocone s) k) x
  refine {
    desc := fun s ↦ ModuleCat.ofHom {
      toFun := evalDesc s
      map_add' := ?_
      map_smul' := ?_ }
    fac := fun s k ↦ ?_
    uniq := fun s f hf ↦ ?_ }
  · intro x y
    obtain ⟨k, a, ha⟩ := exists_finiteInflation_class A hA d x
    obtain ⟨m, b, hb⟩ := exists_finiteInflation_class A hA d y
    change C.ι.app k a = x at ha
    change C.ι.app m b = y at hb
    let l := max k m
    let f : k ⟶ l := homOfLE (le_max_left k m)
    let g : m ⟶ l := homOfLE (le_max_right k m)
    let a' := (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ)).map f a
    let b' := (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ)).map g b
    have ha' : C.ι.app l a' = x := (ConcreteCategory.congr_hom (C.w f) a).trans ha
    have hb' : C.ι.app l b' = y := (ConcreteCategory.congr_hom (C.w g) b).trans hb
    rw [← ha', ← hb', ← map_add (C.ι.app l).hom, fac s l, fac s l, fac s l, map_add]
  · intro r x
    obtain ⟨k, a, ha⟩ := exists_finiteInflation_class A hA d x
    let a' : (finiteCohomologyDiagram A d ⋙ forget₂ _ (ModuleCat.{v} ℤ)).obj k := a
    have ha' : C.ι.app k a' = x := ha
    change evalDesc s (C.pt.isModule.smul r x) = s.pt.isModule.smul r (evalDesc s x)
    rw [int_smul_eq_zsmul C.pt.isModule, int_smul_eq_zsmul s.pt.isModule]
    rw [← ha']
    have hs : C.ι.app k (r • a') = r • C.ι.app k a' := map_zsmul (C.ι.app k).hom r a'
    rw [← hs, fac s k, fac s k]
    exact map_zsmul (s.ι.app k).hom r a'
  · ext x
    exact fac s k x
  · apply (forget (ModuleCat.{v} ℤ)).map_injective
    exact hc.uniq ((forget (ModuleCat.{v} ℤ)).mapCocone s) ((forget (ModuleCat.{v} ℤ)).map f)
      (fun k ↦ congrArg ((forget (ModuleCat.{v} ℤ)).map) (hf k))

end HigherToposTheory.WielandProfiniteSite
