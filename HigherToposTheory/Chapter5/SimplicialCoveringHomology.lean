module

public import HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.SingleObj

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Equivariant simplicial covering homology and Wall's finiteness obstruction

This module connects the algebraic Wall Euler characteristic (`wallEulerChar` in
`ReducedProjectiveClassGroup.lean`) to the simplicial homology of covering spaces over `BG = nerve
(SingleObj G)`, in order to obstruct finite simplicial models of compact spaces
([HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017,
printed pp. 422–423).

## Main constructions and theorems

* `quasiIso_chainComplexMap_of_anodyneExtensions`: every anodyne extension of simplicial sets
  induces a quasi-isomorphism on simplicial chain complexes with coefficients in any abelian group.
* `BG` and `simplicialCover`: for a group `G` and a classifying map `α : S ⟶ BG G`, the explicit
  simplicial `G`-cover `simplicialCover α` with `n`-simplices `S _⦋n⦌ × G` and free left `G`-action.
* `simplicialCover.anodyneExtensions_map`: pulling back an anodyne extension along `simplicialCover`
  yields an anodyne extension.
* `coverChainComplex` and `coverNormalizedChainComplex`: the simplicial and normalized chain
  complexes of `simplicialCover α`, viewed in `ChainComplex (ModuleCat (MonoidAlgebra ℤ G)) ℕ`.
* `coverNormalizationHomotopyEquiv`: the normalization projection and section give a
  chain homotopy equivalence over `ℤ[G]`.
* `quasiIso_coverChainComplexMap_of_geometric`: any geometric weak equivalence `f : K ⟶ X` into a
  Kan complex `X` induces a `ℤ[G]`-linear quasi-isomorphism `coverChainComplex (f ≫ α) ⟶
  coverChainComplex α`.
* `wallEulerChar_eq_of_cospan_quasiIso`: if `C` and `D` are bounded chain complexes of finitely
  generated projective `R`-modules receiving quasi-isomorphisms into a common chain complex `E`,
  then `wallEulerChar C N = wallEulerChar D N`.
* `wallEulerChar_eq_zero_of_finite_weakEquivalence`: if `X` is a Kan complex with `α : X ⟶ BG G`
  and `D` is a bounded chain complex of finitely generated projective `ℤ[G]`-modules equipped with a
  quasi-isomorphism `D ⟶ coverChainComplex α`, then the existence of a geometric weak equivalence
  from a finite simplicial set `K ⟶ X` forces `wallEulerChar D N = 0` in `K̃₀(ℤ[G])`.
-/

public section

open CategoryTheory Limits Opposite SSet Simplicial
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Projective lifting and cospan invariance of `wallEulerChar` -/

section CospanInvariance

variable {R : Type u} [Ring R]

private lemma quasiIso_moduleCat_surj_cospan {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) (y : D.X n)
    (hy : ∀ m, m + 1 = n → D.d n m y = 0) :
    ∃ (x : C.X n) (z : D.X (n + 1)),
      (∀ m, m + 1 = n → C.d n m x = 0) ∧ f.f n x + D.d (n + 1) n z = y := by
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)
  let SC := C.sc' (n + 1) n (n - 1)
  let SD := D.sc' (n + 1) n (n - 1)
  let φ : SC ⟶ SD := F.map f
  have hqi : QuasiIsoAt f n := inferInstance
  have hqφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).1 hqi
  have : IsIso (ShortComplex.homologyMap φ) := hqφ.1
  have hy_ker : y ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      change D.d 0 0 y = 0
      rw [D.shape 0 0 (by simp)]
      rfl
    | succ k => exact hy k rfl
  let yH : SD.moduleCatLeftHomologyData.H :=
    SD.moduleCatLeftHomologyData.π ⟨y, hy_ker⟩
  let eC := SC.moduleCatHomologyIso
  let eD := SD.moduleCatHomologyIso
  let hMap : SC.moduleCatLeftHomologyData.H ⟶ SD.moduleCatLeftHomologyData.H :=
    eC.inv ≫ ShortComplex.homologyMap φ ≫ eD.hom
  have : IsIso hMap := inferInstance
  have hsurj : Function.Surjective hMap := (ModuleCat.epi_iff_surjective hMap).1 inferInstance
  obtain ⟨xH, hxH⟩ := hsurj yH
  obtain ⟨⟨x, hx_ker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ xH
  have hfx_ker : f.f n x ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    change (D.d n (n - 1)) (f.f n x) = 0
    have hnat : (D.d n (n - 1)) (f.f n x) = (f.f (n - 1)) ((C.d n (n - 1)) x) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g : C.X n ⟶ D.X (n - 1) ↦ g x) (f.comm n (n - 1))
    have hx0 : (C.d n (n - 1)) x = 0 := LinearMap.mem_ker.1 hx_ker
    rw [hnat, hx0, map_zero]
  have hcomm : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
      SD.moduleCatLeftHomologyData.π ⟨f.f n x, hfx_ker⟩ := by
    have h1 : eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
        SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩) :=
      (ShortComplex.moduleCatCyclesIso_inv_π_apply SC ⟨x, hx_ker⟩).symm
    change eD.hom (ShortComplex.homologyMap φ (eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩))) = _
    rw [h1]
    have h3 : ShortComplex.homologyMap φ (SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) =
        SD.homologyπ (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (ShortComplex.homologyπ_naturality φ)
    rw [h3]
    have h4 := ShortComplex.π_moduleCatCyclesIso_hom_apply SD
      (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
    rw [h4]
    congr 1
    apply Subtype.ext
    have ha : SD.moduleCatLeftHomologyData.i
        (SD.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))) =
        φ.τ₂ (SC.iCycles (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (by simp [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i] :
            ShortComplex.cyclesMap φ ≫ SD.moduleCatCyclesIso.hom ≫ SD.moduleCatLeftHomologyData.i =
              SC.iCycles ≫ φ.τ₂)
    exact ha.trans (congrArg (f.f n) (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply SC ⟨x, hx_ker⟩))
  change hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) = yH at hxH
  rw [hcomm] at hxH
  have hdiff : (⟨y, hy_ker⟩ : LinearMap.ker SD.g.hom) - ⟨f.f n x, hfx_ker⟩ ∈
      LinearMap.range SD.moduleCatToCycles := by
    have heq : Submodule.Quotient.mk (p := LinearMap.range SD.moduleCatToCycles)
        ⟨f.f n x, hfx_ker⟩ = Submodule.Quotient.mk ⟨y, hy_ker⟩ := hxH
    exact (Submodule.Quotient.eq _).1 heq.symm
  obtain ⟨z, hz⟩ := hdiff
  refine ⟨x, z, ?_, ?_⟩
  · intro m hm
    have hmeq : m = n - 1 := by omega
    subst hmeq
    exact LinearMap.mem_ker.1 hx_ker
  · have hz' := congrArg Subtype.val hz
    change D.d (n + 1) n z = y - f.f n x at hz'
    rw [hz', add_sub_cancel]

private lemma quasiIso_moduleCat_inj_cospan {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) (x : C.X n)
    (hx : ∀ m, m + 1 = n → C.d n m x = 0)
    (z : D.X (n + 1)) (hxz : f.f n x = D.d (n + 1) n z) :
    ∃ w : C.X (n + 1), C.d (n + 1) n w = x := by
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)
  let SC := C.sc' (n + 1) n (n - 1)
  let SD := D.sc' (n + 1) n (n - 1)
  let φ : SC ⟶ SD := F.map f
  have hqi : QuasiIsoAt f n := inferInstance
  have hqφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).1 hqi
  have : IsIso (ShortComplex.homologyMap φ) := hqφ.1
  have hx_ker : x ∈ LinearMap.ker SC.g.hom := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      change C.d 0 0 x = 0
      rw [C.shape 0 0 (by simp)]
      rfl
    | succ k => exact hx k rfl
  let eC := SC.moduleCatHomologyIso
  let eD := SD.moduleCatHomologyIso
  let hMap : SC.moduleCatLeftHomologyData.H ⟶ SD.moduleCatLeftHomologyData.H :=
    eC.inv ≫ ShortComplex.homologyMap φ ≫ eD.hom
  have : IsIso hMap := inferInstance
  have hinj : Function.Injective hMap := (ModuleCat.mono_iff_injective hMap).1 inferInstance
  have hfx_ker : f.f n x ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    change (D.d n (n - 1)) (f.f n x) = 0
    have hnat : (D.d n (n - 1)) (f.f n x) = (f.f (n - 1)) ((C.d n (n - 1)) x) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g : C.X n ⟶ D.X (n - 1) ↦ g x) (f.comm n (n - 1))
    have hx0 : (C.d n (n - 1)) x = 0 := LinearMap.mem_ker.1 hx_ker
    rw [hnat, hx0, map_zero]
  have hcomm : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
      SD.moduleCatLeftHomologyData.π ⟨f.f n x, hfx_ker⟩ := by
    have h1 : eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
        SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩) :=
      (ShortComplex.moduleCatCyclesIso_inv_π_apply SC ⟨x, hx_ker⟩).symm
    change eD.hom (ShortComplex.homologyMap φ (eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩))) = _
    rw [h1]
    have h3 : ShortComplex.homologyMap φ (SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) =
        SD.homologyπ (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (ShortComplex.homologyπ_naturality φ)
    rw [h3]
    have h4 := ShortComplex.π_moduleCatCyclesIso_hom_apply SD
      (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
    rw [h4]
    congr 1
    apply Subtype.ext
    have ha : SD.moduleCatLeftHomologyData.i
        (SD.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))) =
        φ.τ₂ (SC.iCycles (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (by simp [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i] :
            ShortComplex.cyclesMap φ ≫ SD.moduleCatCyclesIso.hom ≫ SD.moduleCatLeftHomologyData.i =
              SC.iCycles ≫ φ.τ₂)
    exact ha.trans (congrArg (f.f n) (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply SC ⟨x, hx_ker⟩))
  have hzero : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) = 0 := by
    rw [hcomm]
    change Submodule.Quotient.mk (p := LinearMap.range SD.moduleCatToCycles) ⟨f.f n x, hfx_ker⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨z, Subtype.ext hxz.symm⟩
  have hx0 : SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩ = 0 :=
    hinj (hzero.trans (map_zero hMap.hom).symm)
  change Submodule.Quotient.mk (p := LinearMap.range SC.moduleCatToCycles) ⟨x, hx_ker⟩ = 0 at hx0
  rw [Submodule.Quotient.mk_eq_zero] at hx0
  obtain ⟨w, hw⟩ := hx0
  exact ⟨w, congrArg Subtype.val hw⟩

/-- Lifting a chain map `u : C ⟶ E` from a degreewise projective chain complex `C` along a
quasi-isomorphism `v : D ⟶ E` yields a chain map `w : C ⟶ D` with a chain homotopy
`u ≃ w ≫ v`. -/
theorem exists_lift_of_quasiIso_of_projective
    {C D E : ChainComplex (ModuleCat.{u} R) ℕ}
    [∀ n, Module.Projective R (C.X n)]
    (u : C ⟶ E) (v : D ⟶ E) [QuasiIso v] :
    ∃ (w : C ⟶ D), Nonempty (Homotopy u (w ≫ v)) := by
  have base : ∃ (w0 : C.X 0 ⟶ D.X 0) (s0 : C.X 0 ⟶ E.X 1),
      w0 ≫ v.f 0 + s0 ≫ E.d 1 0 = u.f 0 := by
    let Φ : (D.X 0 × E.X 1) →ₗ[R] E.X 0 :=
      (v.f 0).hom.comp (LinearMap.fst R _ _) + (E.d 1 0).hom.comp (LinearMap.snd R _ _)
    have hΦ : Function.Surjective Φ := by
      intro z
      obtain ⟨c, d, _, hcd⟩ := quasiIso_moduleCat_surj_cospan v 0 z (fun m hm ↦ by omega)
      exact ⟨(c, d), hcd⟩
    obtain ⟨lift, hlift⟩ := Module.projective_lifting_property Φ (u.f 0).hom hΦ
    refine ⟨ModuleCat.ofHom ((LinearMap.fst R _ _).comp lift),
      ModuleCat.ofHom ((LinearMap.snd R _ _).comp lift), ?_⟩
    ext x
    have := LinearMap.congr_fun hlift x
    simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, Φ, LinearMap.fst_apply, LinearMap.snd_apply] using this
  have step : ∀ (n : ℕ) (wn : C.X n ⟶ D.X n) (sn : C.X n ⟶ E.X (n + 1)),
      (∀ m, m + 1 = n → C.d (n + 1) n ≫ wn ≫ D.d n m = 0) →
      (C.d (n + 1) n ≫ wn ≫ v.f n + C.d (n + 1) n ≫ sn ≫ E.d (n + 1) n =
        C.d (n + 1) n ≫ u.f n) →
      ∃ (w1 : C.X (n + 1) ⟶ D.X (n + 1)) (s1 : C.X (n + 1) ⟶ E.X (n + 2)),
        w1 ≫ D.d (n + 1) n = C.d (n + 1) n ≫ wn ∧
        w1 ≫ v.f (n + 1) + C.d (n + 1) n ≫ sn + s1 ≫ E.d (n + 2) (n + 1) = u.f (n + 1) := by
    intro n wn sn hcycle hhom
    let M : Submodule R (D.X n × E.X (n + 1)) :=
      { carrier := { p | (∀ m, m + 1 = n → D.d n m p.1 = 0) ∧ E.d (n + 1) n p.2 = v.f n p.1 }
        add_mem' := fun {a b} ha hb ↦
          ⟨fun m hm ↦ by simp [map_add, ha.1 m hm, hb.1 m hm], by
            simp [map_add, ha.2, hb.2]⟩
        zero_mem' := ⟨fun _ _ ↦ map_zero _, by simp⟩
        smul_mem' := fun r {a} ha ↦
          ⟨fun m hm ↦ by simp [map_smul, ha.1 m hm], by
            simp [map_smul, ha.2]⟩ }
    let Φ : (D.X (n + 1) × E.X (n + 2)) →ₗ[R] M :=
      LinearMap.codRestrict M
        (((D.d (n + 1) n).hom.comp (LinearMap.fst R _ _)).prod
          ((v.f (n + 1)).hom.comp (LinearMap.fst R _ _) +
            (E.d (n + 2) (n + 1)).hom.comp (LinearMap.snd R _ _)))
        (fun p ↦ ⟨fun m hm ↦ by
          cases hm
          change D.d (m + 1) m (D.d (m + 2) (m + 1) p.1) = 0
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using
            congrArg (fun g : D.X (m + 2) ⟶ D.X m ↦ g p.1) (D.d_comp_d (m + 2) (m + 1) m),
          by
            change E.d (n + 1) n (v.f (n + 1) p.1 + E.d (n + 2) (n + 1) p.2) =
              v.f n (D.d (n + 1) n p.1)
            rw [map_add]
            have h1 : E.d (n + 1) n (v.f (n + 1) p.1) = v.f n (D.d (n + 1) n p.1) := by
              simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
                congrArg (fun g : D.X (n + 1) ⟶ E.X n ↦ g p.1) (v.comm (n + 1) n)
            have h2 : E.d (n + 1) n (E.d (n + 2) (n + 1) p.2) = 0 := by
              simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
                LinearMap.zero_apply] using
                congrArg (fun g : E.X (n + 2) ⟶ E.X n ↦ g p.2)
                  (E.d_comp_d (n + 2) (n + 1) n)
            rw [h1, h2, add_zero]⟩)
    have hΦ : Function.Surjective Φ := by
      rintro ⟨⟨d, e⟩, hd_cyc, he_bdry⟩
      obtain ⟨d₁, hd₁⟩ := quasiIso_moduleCat_inj_cospan v n d hd_cyc e he_bdry.symm
      have he_cyc : ∀ m, m + 1 = n + 1 → E.d (n + 1) m (e - v.f (n + 1) d₁) = 0 := by
        intro m hm
        cases Nat.add_right_cancel hm
        rw [map_sub]
        have hcomm : E.d (n + 1) n (v.f (n + 1) d₁) = v.f n (D.d (n + 1) n d₁) := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
            congrArg (fun g : D.X (n + 1) ⟶ E.X n ↦ g d₁) (v.comm (n + 1) n)
        rw [hcomm, hd₁, he_bdry, sub_self]
      obtain ⟨d₂, e', hd₂_cyc, hde⟩ :=
        quasiIso_moduleCat_surj_cospan v (n + 1) (e - v.f (n + 1) d₁) he_cyc
      refine ⟨(d₁ + d₂, e'), Subtype.ext (Prod.ext ?_ ?_)⟩
      · change D.d (n + 1) n (d₁ + d₂) = d
        rw [map_add, hd₁, hd₂_cyc n rfl, add_zero]
      · change v.f (n + 1) (d₁ + d₂) + E.d (n + 2) (n + 1) e' = e
        rw [map_add, add_assoc, hde, add_sub_cancel]
    let target : C.X (n + 1) →ₗ[R] M :=
      LinearMap.codRestrict M
        (((C.d (n + 1) n ≫ wn).hom).prod ((u.f (n + 1) - C.d (n + 1) n ≫ sn).hom))
        (fun x ↦ ⟨fun m hm ↦ by
          change D.d n m (wn (C.d (n + 1) n x)) = 0
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using
            congrArg (fun g : C.X (n + 1) ⟶ D.X m ↦ g x) (hcycle m hm), by
          change E.d (n + 1) n (u.f (n + 1) x - sn (C.d (n + 1) n x)) =
            v.f n (wn (C.d (n + 1) n x))
          rw [map_sub]
          have hu : E.d (n + 1) n (u.f (n + 1) x) = u.f n (C.d (n + 1) n x) := by
            simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
              congrArg (fun g : C.X (n + 1) ⟶ E.X n ↦ g x) (u.comm (n + 1) n)
          have h := congrArg (fun g : C.X (n + 1) ⟶ E.X n ↦ g x) hhom
          simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
            LinearMap.comp_apply] at h
          rw [hu, ← h, add_sub_cancel_right]⟩)
    obtain ⟨lift, hlift⟩ := Module.projective_lifting_property Φ target hΦ
    refine ⟨ModuleCat.ofHom ((LinearMap.fst R _ _).comp lift),
      ModuleCat.ofHom ((LinearMap.snd R _ _).comp lift), ?_, ?_⟩
    · ext x
      have := congrArg (fun p : M ↦ p.1.1) (LinearMap.congr_fun hlift x)
      simpa [Φ, target] using this
    · ext x
      have := congrArg (fun p : M ↦ p.1.2) (LinearMap.congr_fun hlift x)
      have h' : v.f (n + 1) ((lift x).1) + E.d (n + 2) (n + 1) ((lift x).2) =
          u.f (n + 1) x - sn (C.d (n + 1) n x) := by
        simpa [Φ, target] using this
      change v.f (n + 1) ((lift x).1) + sn (C.d (n + 1) n x) +
          E.d (n + 2) (n + 1) ((lift x).2) = u.f (n + 1) x
      rw [add_right_comm, h', sub_add_cancel]
  let Inv (n : ℕ) (wn : C.X n ⟶ D.X n) (sn : C.X n ⟶ E.X (n + 1)) : Prop :=
    (∀ m, m + 1 = n → C.d (n + 1) n ≫ wn ≫ D.d n m = 0) ∧
    (C.d (n + 1) n ≫ wn ≫ v.f n + C.d (n + 1) n ≫ sn ≫ E.d (n + 1) n =
      C.d (n + 1) n ≫ u.f n)
  let Data (n : ℕ) := { p : (C.X n ⟶ D.X n) × (C.X n ⟶ E.X (n + 1)) // Inv n p.1 p.2 }
  let build0 : Data 0 :=
    ⟨(base.choose, base.choose_spec.choose), fun _ hm ↦ by omega, by
      dsimp only
      rw [← Preadditive.comp_add, base.choose_spec.choose_spec]⟩
  let buildStep (n : ℕ) (prev : Data n) : Data (n + 1) :=
    let hnext := step n prev.1.1 prev.1.2 prev.2.1 prev.2.2
    let w1 := hnext.choose
    let s1 := hnext.choose_spec.choose
    let hcomm := hnext.choose_spec.choose_spec.1
    let hhom := hnext.choose_spec.choose_spec.2
    ⟨(w1, s1), by
      intro m hm
      cases Nat.add_right_cancel hm
      dsimp only
      rw [hcomm, ← Category.assoc, C.d_comp_d, zero_comp], by
      dsimp only
      have h1 : C.d (n + 2) (n + 1) ≫ (w1 ≫ v.f (n + 1) +
          C.d (n + 1) n ≫ prev.1.2 + s1 ≫ E.d (n + 2) (n + 1)) =
          C.d (n + 2) (n + 1) ≫ u.f (n + 1) := congrArg (C.d (n + 2) (n + 1) ≫ ·) hhom
      simp only [Preadditive.comp_add] at h1
      rw [C.d_comp_d_assoc, zero_comp, add_zero] at h1
      exact h1⟩
  let build : (n : ℕ) → Data n := Nat.rec build0 buildStep
  have build_zero_eq : (build 0).1.1 ≫ v.f 0 + (build 0).1.2 ≫ E.d 1 0 = u.f 0 :=
    base.choose_spec.choose_spec
  have build_succ_comm (n : ℕ) :
      (build (n + 1)).1.1 ≫ D.d (n + 1) n = C.d (n + 1) n ≫ (build n).1.1 :=
    (step n (build n).1.1 (build n).1.2 (build n).2.1 (build n).2.2).choose_spec.choose_spec.1
  have build_succ_hom (n : ℕ) :
      (build (n + 1)).1.1 ≫ v.f (n + 1) + C.d (n + 1) n ≫ (build n).1.2 +
        (build (n + 1)).1.2 ≫ E.d (n + 2) (n + 1) = u.f (n + 1) :=
    (step n (build n).1.1 (build n).1.2 (build n).2.1 (build n).2.2).choose_spec.choose_spec.2
  let w : C ⟶ D :=
    { f := fun n ↦ (build n).1.1
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        subst hij
        exact build_succ_comm j }
  let H : Homotopy u (w ≫ v) :=
    { hom := fun i j ↦
        if h : i + 1 = j then (build i).1.2 ≫ eqToHom (congrArg E.X h) else 0
      zero := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        exact dite_eq_right_iff.2 fun h ↦ absurd h hij
      comm := fun n ↦ by
        cases n with
        | zero =>
          rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (j' := 1) (by simp)]
          have h1 : (if h : 0 + 1 = 1 then (build 0).1.2 ≫ eqToHom (congrArg E.X h) else 0) =
              (build 0).1.2 := by simp
          rw [h1, zero_add]
          change u.f 0 = (build 0).1.2 ≫ E.d 1 0 + (build 0).1.1 ≫ v.f 0
          rw [add_comm]
          exact build_zero_eq.symm
        | succ n =>
          rw [dNext_eq _ (i' := n) (by simp), prevD_eq _ (j' := n + 2) (by simp)]
          have h1 : (if h : n + 1 = n + 1 then
              (build n).1.2 ≫ eqToHom (congrArg E.X h) else 0) = (build n).1.2 := by simp
          have h2 : (if h : n + 1 + 1 = n + 2 then
              (build (n + 1)).1.2 ≫ eqToHom (congrArg E.X h) else 0) = (build (n + 1)).1.2 := by simp
          rw [h1, h2]
          change u.f (n + 1) = (C.d (n + 1) n ≫ (build n).1.2 +
            (build (n + 1)).1.2 ≫ E.d (n + 2) (n + 1)) + (build (n + 1)).1.1 ≫ v.f (n + 1)
          rw [add_comm _ ((build (n + 1)).1.1 ≫ v.f (n + 1)), ← add_assoc]
          exact (build_succ_hom n).symm }
  exact ⟨w, ⟨H⟩⟩

/-- **Cospan invariance of `wallEulerChar`**: if `C` and `D` are bounded chain complexes of
finitely generated projective `R`-modules receiving quasi-isomorphisms `u : C ⟶ E` and
`v : D ⟶ E` into a common chain complex `E`, then `wallEulerChar C N = wallEulerChar D N`. -/
theorem wallEulerChar_eq_of_cospan_quasiIso
    {C D E : ChainComplex (ModuleCat.{u} R) ℕ} (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]
    (hC : ∀ n ≥ N, Subsingleton (C.X n)) (hD : ∀ n ≥ N, Subsingleton (D.X n))
    (u : C ⟶ E) [QuasiIso u] (v : D ⟶ E) [QuasiIso v] :
    wallEulerChar C N = wallEulerChar D N := by
  obtain ⟨w, ⟨H⟩⟩ := exists_lift_of_quasiIso_of_projective u v
  have hw : QuasiIso w := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hcomp : HomologicalComplex.homologyMap w n ≫ HomologicalComplex.homologyMap v n =
        HomologicalComplex.homologyMap u n := by
      rw [← HomologicalComplex.homologyMap_comp]
      exact (H.homologyMap_eq n).symm
    have hv : IsIso (HomologicalComplex.homologyMap v n) :=
      (quasiIsoAt_iff_isIso_homologyMap v n).1 inferInstance
    have hu : IsIso (HomologicalComplex.homologyMap u n) :=
      (quasiIsoAt_iff_isIso_homologyMap u n).1 inferInstance
    rw [← hcomp] at hu
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap w n)
      (HomologicalComplex.homologyMap v n)
  exact wallEulerChar_eq_of_quasiIso w N hC hD

end CospanInvariance

/-! ### Part 2: Anodyne extensions induce quasi-isomorphisms on simplicial chains -/

section AnodyneHomology

/-- Contraction of a horn `Λ[n, i]` and `Δ[n]` to vertex `i` in two simplicial homotopy steps:
`r₁(v) = max v i`, `r₂(v) = min v i`, satisfying `r₂ ∘ r₁ = const i`. -/
private def maxVertMap {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun v ↦ max v i, fun _ _ h ↦ max_le_max_right i h⟩)

private def minVertMap {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun v ↦ min v i, fun _ _ h ↦ min_le_min_right i h⟩)

private def constVertMap {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩)

private lemma maxVertMap_comp_minVertMap {n : ℕ} (i : Fin (n + 1)) :
    maxVertMap.{u} i ≫ minVertMap i = constVertMap i := by
  dsimp [maxVertMap, minVertMap, constVertMap]
  rw [← stdSimplex.map_comp]
  congr 1
  ext v
  exact min_eq_right (le_max_right v i)

private def maxVertHomotopy {n : ℕ} (i : Fin (n + 1)) :
    SSet.Homotopy (𝟙 (Δ[n] : SSet.{u})) (maxVertMap i) where
  h :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun k ↦ if stdSimplex.asOrderHom p.2 k = 0 then stdSimplex.asOrderHom p.1 k
                 else max (stdSimplex.asOrderHom p.1 k) i, by
          intro a b hab
          have h1 : stdSimplex.asOrderHom p.1 a ≤ stdSimplex.asOrderHom p.1 b :=
            (stdSimplex.asOrderHom p.1).monotone hab
          have h2 : stdSimplex.asOrderHom p.2 a ≤ stdSimplex.asOrderHom p.2 b :=
            (stdSimplex.asOrderHom p.2).monotone hab
          dsimp only
          split_ifs with ha hb hb
          · exact h1
          · exact h1.trans (le_max_left _ _)
          · exfalso
            have : stdSimplex.asOrderHom p.2 a = 0 :=
              le_antisymm (h2.trans (le_of_eq hb)) (Fin.zero_le _)
            exact ha this
          · exact max_le_max_right i h1⟩)
      naturality := fun m m' f ↦ by
        ext p
        apply stdSimplex.objEquiv.injective
        ext k
        rfl }
  h₀ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext k
    change (if (0 : Fin 2) = 0 then (stdSimplex.asOrderHom x k).val
            else (max (stdSimplex.asOrderHom x k) i).val) = (stdSimplex.asOrderHom x k).val
    simp
  h₁ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext k
    change (if (1 : Fin 2) = 0 then (stdSimplex.asOrderHom x k).val
            else (max (stdSimplex.asOrderHom x k) i).val) = (max (stdSimplex.asOrderHom x k) i).val
    simp
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact False.elim hx

private def minVertHomotopy {n : ℕ} (i : Fin (n + 1)) :
    SSet.Homotopy (minVertMap.{u} i) (𝟙 (Δ[n] : SSet.{u})) where
  h :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun k ↦ if stdSimplex.asOrderHom p.2 k = 0 then min (stdSimplex.asOrderHom p.1 k) i
                 else stdSimplex.asOrderHom p.1 k, by
          intro a b hab
          have h1 : stdSimplex.asOrderHom p.1 a ≤ stdSimplex.asOrderHom p.1 b :=
            (stdSimplex.asOrderHom p.1).monotone hab
          have h2 : stdSimplex.asOrderHom p.2 a ≤ stdSimplex.asOrderHom p.2 b :=
            (stdSimplex.asOrderHom p.2).monotone hab
          dsimp only
          split_ifs with ha hb hb
          · exact min_le_min_right i h1
          · exact (min_le_left _ _).trans h1
          · exfalso
            have : stdSimplex.asOrderHom p.2 a = 0 :=
              le_antisymm (h2.trans (le_of_eq hb)) (Fin.zero_le _)
            exact ha this
          · exact h1⟩)
      naturality := fun m m' f ↦ by
        ext p
        apply stdSimplex.objEquiv.injective
        ext k
        rfl }
  h₀ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext k
    change (if (0 : Fin 2) = 0 then (min (stdSimplex.asOrderHom x k) i).val
            else (stdSimplex.asOrderHom x k).val) = (min (stdSimplex.asOrderHom x k) i).val
    simp
  h₁ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext k
    change (if (1 : Fin 2) = 0 then (min (stdSimplex.asOrderHom x k) i).val
            else (stdSimplex.asOrderHom x k).val) = (stdSimplex.asOrderHom x k).val
    simp
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact False.elim hx

private lemma mem_horn_maxVert {n : ℕ} [NeZero n] (i : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (x : Δ[n].obj m) (hx : x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj m) :
    (maxVertMap.{u} i).app m x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff] at hx ⊢
  intro huniv
  apply hx
  rw [Set.eq_univ_iff_forall] at huniv ⊢
  intro j
  rcases huniv j with ⟨k, hk⟩ | rfl
  · change max (stdSimplex.asOrderHom x k) i = j at hk
    rcases max_choice (stdSimplex.asOrderHom x k) i with hmax | hmax
    · left; exact ⟨k, hmax.symm.trans hk⟩
    · right; exact (hmax.symm.trans hk).symm
  · right; rfl

private lemma mem_horn_minVert {n : ℕ} [NeZero n] (i : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (x : Δ[n].obj m) (hx : x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj m) :
    (minVertMap.{u} i).app m x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff] at hx ⊢
  intro huniv
  apply hx
  rw [Set.eq_univ_iff_forall] at huniv ⊢
  intro j
  rcases huniv j with ⟨k, hk⟩ | rfl
  · change min (stdSimplex.asOrderHom x k) i = j at hk
    rcases min_choice (stdSimplex.asOrderHom x k) i with hmin | hmin
    · left; exact ⟨k, hmin.symm.trans hk⟩
    · right; exact (hmin.symm.trans hk).symm
  · right; rfl

private lemma mem_horn_constVert {n : ℕ} [NeZero n] (i : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (x : Δ[n].obj m) :
    (constVertMap.{u} i).app m x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff]
  intro huniv
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨j, hji⟩ : ∃ j : Fin (n + 1), j ≠ i := by
    by_cases h0 : (0 : Fin (n + 1)) = i
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans h0.symm)
        simp at this⟩
    · exact ⟨0, h0⟩
  have hj := (Set.eq_univ_iff_forall.1 huniv) j
  rcases hj with ⟨k, hk⟩ | rfl
  · exact hji hk.symm
  · exact hji rfl

/-- Every horn inclusion `Λ[n, i].ι` induces a quasi-isomorphism on simplicial chain complexes
with coefficients in any object `R` of an abelian category with coproducts. -/
theorem quasiIso_chainComplexMap_horn_ι {C : Type*} [Category* C] [Abelian C]
    [HasCoproducts.{u} C] (R : C) {n : ℕ} [NeZero n] (i : Fin (n + 1)) :
    QuasiIso (SSet.chainComplexMap (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι R) := by
  let Hn : (Δ[n] : SSet.{u}).Subcomplex := Λ[n, i]
  let r : (Δ[n] : SSet.{u}) ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift (constVertMap i) (by
      rintro m _ ⟨x, rfl⟩
      exact mem_horn_constVert i x)
  let r₁ : (Hn : SSet.{u}) ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift (Hn.ι ≫ maxVertMap i) (by
      rintro m _ ⟨x, rfl⟩
      exact mem_horn_maxVert i x.1 x.2)
  let r₂ : (Hn : SSet.{u}) ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift (Hn.ι ≫ minVertMap i) (by
      rintro m _ ⟨x, rfl⟩
      exact mem_horn_minVert i x.1 x.2)
  have hr₁₂ : r₁ ≫ r₂ = Hn.ι ≫ r := by
    rw [← cancel_mono Hn.ι]
    ext m x
    exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app m x.1)
      (maxVertMap_comp_minVertMap.{u} i)
  let H₁ : SSet.Homotopy (𝟙 (Hn : SSet.{u})) r₁ :=
    { h := Subcomplex.lift ((Hn.ι ▷ Δ[1]) ≫ (maxVertHomotopy i).h) (by
        rintro m _ ⟨p, rfl⟩
        rw [mem_horn_iff]
        intro huniv
        apply (mem_horn_iff i p.1.1).1 p.1.2
        rw [Set.eq_univ_iff_forall] at huniv ⊢
        intro j
        rcases huniv j with ⟨k, hk⟩ | rfl
        · change (if stdSimplex.asOrderHom p.2 k = 0 then stdSimplex.asOrderHom p.1.1 k
                  else max (stdSimplex.asOrderHom p.1.1 k) i) = j at hk
          split_ifs at hk with h0
          · left; exact ⟨k, hk⟩
          · rcases max_choice (stdSimplex.asOrderHom p.1.1 k) i with hmax | hmax
            · left; exact ⟨k, hmax.symm.trans hk⟩
            · right; exact (hmax.symm.trans hk).symm
        · right; rfl)
      h₀ := by
        rw [← cancel_mono Hn.ι]
        ext m x
        exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app m x.1) (maxVertHomotopy i).h₀
      h₁ := by
        rw [← cancel_mono Hn.ι]
        ext m x
        exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app m x.1) (maxVertHomotopy i).h₁
      rel := by
        ext m ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }
  let H₂ : SSet.Homotopy r₂ (𝟙 (Hn : SSet.{u})) :=
    { h := Subcomplex.lift ((Hn.ι ▷ Δ[1]) ≫ (minVertHomotopy i).h) (by
        rintro m _ ⟨p, rfl⟩
        rw [mem_horn_iff]
        intro huniv
        apply (mem_horn_iff i p.1.1).1 p.1.2
        rw [Set.eq_univ_iff_forall] at huniv ⊢
        intro j
        rcases huniv j with ⟨k, hk⟩ | rfl
        · change (if stdSimplex.asOrderHom p.2 k = 0 then min (stdSimplex.asOrderHom p.1.1 k) i
                  else stdSimplex.asOrderHom p.1.1 k) = j at hk
          split_ifs at hk with h0
          · rcases min_choice (stdSimplex.asOrderHom p.1.1 k) i with hmin | hmin
            · left; exact ⟨k, hmin.symm.trans hk⟩
            · right; exact (hmin.symm.trans hk).symm
          · left; exact ⟨k, hk⟩
        · right; rfl)
      h₀ := by
        rw [← cancel_mono Hn.ι]
        ext m x
        exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app m x.1) (minVertHomotopy i).h₀
      h₁ := by
        rw [← cancel_mono Hn.ι]
        ext m x
        exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app m x.1) (minVertHomotopy i).h₁
      rel := by
        ext m ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }
  rw [quasiIso_iff]
  intro d
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨SSet.homologyMap r R d, ?_, ?_⟩⟩
  · rw [← SSet.homologyMap_comp, ← hr₁₂, SSet.homologyMap_comp,
      ← H₁.congr_homologyMap R d, SSet.homologyMap_id, Category.id_comp,
      H₂.congr_homologyMap R d, SSet.homologyMap_id]
  · change SSet.homologyMap r R d ≫ SSet.homologyMap Hn.ι R d = _
    rw [← SSet.homologyMap_comp]
    have hcomp : r ≫ Hn.ι = constVertMap i := rfl
    rw [hcomp, ← maxVertMap_comp_minVertMap i, SSet.homologyMap_comp,
      ← (maxVertHomotopy i).congr_homologyMap R d, SSet.homologyMap_id, Category.id_comp,
      (minVertHomotopy i).congr_homologyMap R d, SSet.homologyMap_id]

/-- The alternating face map complex functor preserves all colimits of any shape `J` that exist
in `C`, because colimits in `ChainComplex C ℕ` are detected degreewise. -/
private instance preservesColimitsOfShape_alternatingFaceMapComplex
    {C : Type*} [Category* C] [Preadditive C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (AlgebraicTopology.alternatingFaceMapComplex C) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (HomologicalComplex.isColimitOfEval _ _ fun n ↦ by
        exact isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (colimit.isColimit F))

/-- `SSet.chainComplexFunctor` at a fixed object `R` preserves all colimits of shape `J` that
exist in `C`. -/
private instance preservesColimitsOfShape_chainComplexFunctorObj
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{u} C).obj R) := by
  have : PreservesColimitsOfShape J
      ((SimplicialObject.whiskering (Type u) C).obj (sigmaConst.obj R)) :=
    { preservesColimit := fun {K} ↦
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
          (evaluationJointlyReflectsColimits _ fun n ↦ by
            have : PreservesColimit K ((evaluation _ _).obj n) := inferInstance
            have : PreservesColimit (K ⋙ (evaluation _ _).obj n) (sigmaConst.obj R) :=
              PreservesColimitsOfSize.preservesColimitsOfShape.preservesColimit
            exact isColimitOfPreserves ((evaluation _ _).obj n ⋙ sigmaConst.obj R)
              (colimit.isColimit K)) }
  change PreservesColimitsOfShape J
    (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)) ⋙
      AlgebraicTopology.alternatingFaceMapComplex C)
  infer_instance

/-- `SSet.homologyFunctor R d` preserves colimits of shape `J` whenever `C` has exact colimits of
shape `J`. -/
private instance preservesColimitsOfShape_homologyFunctor
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (d : ℕ)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)]
    [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (SSet.homologyFunctor.{u} R d) := by
  have iso : SSet.homologyFunctor.{u} R d ≅
      (SSet.chainComplexFunctor.{u} C).obj R ⋙
        HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) d ⋙
        ShortComplex.homologyFunctor C :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      simp [SSet.homologyFunctor, SSet.homologyMap, HomologicalComplex.homologyMap])
  exact preservesColimitsOfShape_of_natIso iso.symm

/-- Vanishing relative homology in degrees `d` and `d + 1` makes the inclusion of a simplicial
pair an isomorphism on absolute homology in degree `d`. -/
theorem isIso_homologyMap_of_isZero_pairHomology
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C]
    (P : SSetPair.{u}) (R : C) (d : ℕ)
    (h : IsZero (P.homology R d)) (hNext : IsZero (P.homology R (d + 1))) :
    IsIso (SSet.homologyMap P.hom R d) := by
  have : Mono (SSet.homologyMap P.hom R d) :=
    (P.homology_exact₁ R (d + 1) d rfl).mono_g (hNext.eq_of_src _ _)
  have : Epi (SSet.homologyMap P.hom R d) :=
    (P.homology_exact₂ R d).epi_f (h.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- A pushout of a monomorphism inducing a quasi-isomorphism on `SSet.chainComplex` also induces a
quasi-isomorphism. -/
private theorem quasiIso_chainComplexMap_of_isPushout
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A A' B B' : SSet.{u}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') [Mono f] [QuasiIso (SSet.chainComplexMap f R)] :
    QuasiIso (SSet.chainComplexMap f' R) := by
  have : Mono f' := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{u}) sq inferInstance
  let P : SSetPair.{u} := SSetPair.of f
  let P' : SSetPair.{u} := SSetPair.of f'
  let φP : P ⟶ P' := SSetPair.homMk g g' sq.w
  have hPush : IsPushout (SSet.chainComplexMap φP.left R) (SSet.chainComplexMap P.hom R)
      (SSet.chainComplexMap P'.hom R) (SSet.chainComplexMap φP.right R) :=
    sq.map ((SSet.chainComplexFunctor.{u} C).obj R)
  have hIsoRel : IsIso (SSetPair.chainComplexMap φP R) := by
    let desc0 : P'.right.chainComplex R ⟶ P.chainComplex R :=
      hPush.desc 0 (P.chainComplexπ R) (by
        rw [comp_zero]
        exact (P.chainComplex_condition R).symm)
    let desc : P'.chainComplex R ⟶ P.chainComplex R :=
      (P'.isColimitCokernelCoforkChainComplex R).desc
        (CokernelCofork.ofπ desc0 (hPush.inl_desc 0 (P.chainComplexπ R) _))
    have hdesc : P'.chainComplexπ R ≫ desc = desc0 :=
      (P'.isColimitCokernelCoforkChainComplex R).fac _ WalkingParallelPair.one
    have hnat : P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R =
        SSet.chainComplexMap φP.right R ≫ P'.chainComplexπ R :=
      (((SSetPair.chainComplexFunctorπ C).app R).naturality φP).symm
    have h1 : SSetPair.chainComplexMap φP R ≫ desc = 𝟙 (P.chainComplex R) := by
      apply (P.isColimitCokernelCoforkChainComplex R).hom_ext
      intro j
      cases j with
      | zero =>
        change (SSet.chainComplexMap P.hom R ≫ P.chainComplexπ R) ≫
            SSetPair.chainComplexMap φP R ≫ desc =
          (SSet.chainComplexMap P.hom R ≫ P.chainComplexπ R) ≫ 𝟙 _
        simp
      | one =>
        change P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R ≫ desc = P.chainComplexπ R ≫ 𝟙 _
        rw [← Category.assoc, hnat, Category.assoc, hdesc]
        exact (hPush.inr_desc 0 (P.chainComplexπ R) _).trans (Category.comp_id _).symm
    have h2 : desc ≫ SSetPair.chainComplexMap φP R = 𝟙 (P'.chainComplex R) := by
      apply (P'.isColimitCokernelCoforkChainComplex R).hom_ext
      intro j
      cases j with
      | zero =>
        change (SSet.chainComplexMap P'.hom R ≫ P'.chainComplexπ R) ≫
            desc ≫ SSetPair.chainComplexMap φP R =
          (SSet.chainComplexMap P'.hom R ≫ P'.chainComplexπ R) ≫ 𝟙 _
        simp
      | one =>
        change P'.chainComplexπ R ≫ desc ≫ SSetPair.chainComplexMap φP R = P'.chainComplexπ R ≫ 𝟙 _
        rw [← Category.assoc, hdesc, Category.comp_id]
        apply hPush.hom_ext
        · rw [← Category.assoc, hPush.inl_desc, zero_comp]
          exact (P'.chainComplex_condition R).symm
        · rw [← Category.assoc, hPush.inr_desc]
          exact hnat
    exact ⟨⟨desc, h1, h2⟩⟩
  have hPzero (d : ℕ) : IsZero (P.homology R d) := by
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ d).1
      ((P.shortExact_chainComplexShortComplex R).acyclic_X₃
        (show QuasiIso (SSet.chainComplexMap f R) from inferInstance) d)
  have hP'zero (d : ℕ) : IsZero (P'.homology R d) :=
    (hPzero d).of_iso (asIso (SSetPair.homologyMap φP R d)).symm
  rw [quasiIso_iff]
  intro d
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_of_isZero_pairHomology P' R d (hP'zero d) (hP'zero (d + 1))

/-- Every anodyne extension `f : X ⟶ Y` induces a quasi-isomorphism on simplicial chain complexes
with coefficients in any abelian group `R : AddCommGrpCat.{u}`. -/
theorem quasiIso_chainComplexMap_of_anodyneExtensions (R : AddCommGrpCat.{u})
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) :
    QuasiIso (SSet.chainComplexMap f R) := by
  let P : MorphismProperty SSet.{u} :=
    MorphismProperty.monomorphisms SSet.{u} ⊓
      fun _ _ g ↦ QuasiIso (SSet.chainComplexMap g R)
  suffices hle : SSet.anodyneExtensions.{u} ≤ P from (hle f hf).2
  have hP_retr : P.IsStableUnderRetracts := by
    constructor
    intro A B C D g h r hh
    refine ⟨MorphismProperty.of_retract (P := MorphismProperty.monomorphisms SSet.{u}) r hh.1, ?_⟩
    have := hh.2
    exact quasiIso_of_retractArrow
      (r.map ((SSet.chainComplexFunctor.{u} AddCommGrpCat.{u}).obj R))
  have hP_iso : P.RespectsIso := by
    have : P.IsStableUnderRetracts := hP_retr
    infer_instance
  have hP_coprod : P.IsStableUnderCoproducts.{u} := by
    refine ⟨fun J ↦ ⟨fun {X₁ X₂ c₁ c₂} hc₁ hc₂ g hg φ hφ ↦ ?_⟩⟩
    refine ⟨MorphismProperty.colimitsOfShape_le (W := MorphismProperty.monomorphisms SSet.{u})
        (J := Discrete J) _
        (MorphismProperty.colimitsOfShape.mk' X₁ X₂ c₁ c₂ hc₁ hc₂ g (fun j ↦ (hg j).1) φ hφ), ?_⟩
    change QuasiIso (SSet.chainComplexMap φ R)
    rw [quasiIso_iff]
    intro d
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : HasExactColimitsOfShape (Discrete J) AddCommGrpCat.{u} := AB4OfSize.ofShape J
    let F := SSet.homologyFunctor.{u} R d
    have hIso : ∀ j, IsIso (F.map (g.app j)) := fun j ↦ by
      have := (hg j).2
      exact (quasiIsoAt_iff_isIso_homologyMap _ d).1 inferInstance
    exact MorphismProperty.colimitsOfShape_le
      (W := MorphismProperty.isomorphisms AddCommGrpCat.{u}) (J := Discrete J) _
      (MorphismProperty.colimitsOfShape.mk' (X₁ ⋙ F) (X₂ ⋙ F) (F.mapCocone c₁) (F.mapCocone c₂)
        (isColimitOfPreserves F hc₁) (isColimitOfPreserves F hc₂)
        (Functor.whiskerRight g F) hIso (F.map φ)
        (fun j ↦ by
          dsimp [Functor.mapCocone, Functor.whiskerRight]
          rw [← Functor.map_comp, ← Functor.map_comp, hφ j]))
  have hP_push : P.IsStableUnderCobaseChange := by
    constructor
    intro A A' B B' g₁ g₂ f' g' sq hi
    have : Mono g₁ := hi.1
    have : QuasiIso (SSet.chainComplexMap g₁ R) := hi.2
    exact ⟨MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (P := MorphismProperty.monomorphisms SSet.{u}) sq hi.1,
      quasiIso_chainComplexMap_of_isPushout R sq⟩
  have hP_trans : P.IsStableUnderTransfiniteCompositionOfShape ℕ := by
    have : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderTransfiniteComposition.{0} :=
      MorphismProperty.IsStableUnderTransfiniteComposition.shrink₀ _
    constructor
    intro A B g ⟨h⟩
    refine ⟨(MorphismProperty.monomorphisms SSet.{u}).transfiniteCompositionsOfShape_le ℕ g
        ⟨h.ofLE (fun _ _ _ hp ↦ hp.1)⟩, ?_⟩
    change QuasiIso (SSet.chainComplexMap g R)
    rw [quasiIso_iff]
    intro d
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let F := SSet.homologyFunctor.{u} R d
    have hF : ((MorphismProperty.isomorphisms AddCommGrpCat.{u}).inverseImage F).TransfiniteCompositionOfShape ℕ g :=
      h.ofLE fun _ _ _ hp ↦ by
        have := hp.2
        exact (quasiIsoAt_iff_isIso_homologyMap _ d).1 inferInstance
    have : PreservesWellOrderContinuousOfShape ℕ F :=
      { preservesColimitsOfShape := fun m hm ↦ by
          cases m with
          | zero => exact (Order.not_isSuccLimit_bot hm).elim
          | succ k => exact (Order.not_isSuccLimit_succ k hm).elim }
    exact (hF.map (F := F)).isIso
  have hJ : SSet.modelCategoryQuillen.J.{u} ≤ P := by
    intro A B g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff,
      MorphismProperty.ofHoms_iff] at hg
    obtain ⟨n, i, hEq⟩ := hg
    exact (P.arrow_mk_iso_iff (eqToIso hEq)).2 ⟨inferInstance, quasiIso_chainComplexMap_horn_ι R i⟩
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  have h1 : MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u} ≤ P :=
    (MorphismProperty.coproducts_monotone hJ).trans P.coproducts_le
  have h2 : (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤ P :=
    (MorphismProperty.pushouts_monotone h1).trans P.pushouts_le
  have h3 : MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ℕ ≤ P :=
    (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ h2).trans
      (P.transfiniteCompositionsOfShape_le ℕ)
  exact (MorphismProperty.retracts_monotone h3).trans P.retracts_le

end AnodyneHomology

/-! ### Part 3: Explicit simplicial `G`-covers over `BG` -/

section SimplicialCover

variable (G : Type u) [Group G]

/-- The classifying simplicial set `BG = nerve (SingleObj G)` of a group `G`. -/
abbrev BG : SSet.{u} := nerve (SingleObj G)

/-- `BG G` is a Kan complex. -/
instance BG.kanComplex : (BG G).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  exact (isIso_homMk_nerve_iff e).2 inferInstance

variable {G}

/-- For `α : S ⟶ BG G`, an `n`-simplex `σ : S _⦋n⦌`, and a vertex index `i : Fin (n + 1)`,
the group element assigned by `α(σ)` to the morphism `0 ⟶ i` in `SingleObj G`. -/
@[expose] def simplexOriginEdge {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ} (σ : S _⦋n⦌)
    (i : Fin (n + 1)) : G :=
  (α.app (op ⦋n⦌) σ).map' 0 i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)

private lemma simplexOriginEdge_zero {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ} (σ : S _⦋n⦌) :
    simplexOriginEdge α σ 0 = 1 := by
  unfold simplexOriginEdge
  exact (α.app (op ⦋n⦌) σ).map'_self 0

private lemma simplexOriginEdge_map {S : SSet.{u}} (α : S ⟶ BG G) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : S _⦋n⦌) (i : Fin (m + 1)) :
    simplexOriginEdge α (S.map θ.op σ) i * simplexOriginEdge α σ (θ.toOrderHom 0) =
      simplexOriginEdge α σ (θ.toOrderHom i) := by
  let c : ComposableArrows (SingleObj G) n := α.app (op ⦋n⦌) σ
  have hnat : α.app (op ⦋m⦌) (S.map θ.op σ) = (BG G).map θ.op c :=
    congrArg (fun f : S _⦋n⦌ ⟶ (BG G) _⦋m⦌ ↦ f σ) (α.naturality θ.op)
  have h0n : (θ.toOrderHom 0).val ≤ n := Nat.le_of_lt_succ (θ.toOrderHom 0).isLt
  have hin : (θ.toOrderHom i).val ≤ n := Nat.le_of_lt_succ (θ.toOrderHom i).isLt
  have h0i : (θ.toOrderHom 0).val ≤ (θ.toOrderHom i).val := θ.toOrderHom.monotone (Fin.zero_le i)
  have hstep : simplexOriginEdge α (S.map θ.op σ) i =
      c.map' (θ.toOrderHom 0).val (θ.toOrderHom i).val h0i hin := by
    unfold simplexOriginEdge
    rw [hnat]
    rfl
  rw [hstep]
  change (c.map' 0 (θ.toOrderHom 0).val (Nat.zero_le _) h0n) ≫
      (c.map' (θ.toOrderHom 0).val (θ.toOrderHom i).val h0i hin) =
      c.map' 0 (θ.toOrderHom i).val (Nat.zero_le _) hin
  exact (c.map'_comp 0 (θ.toOrderHom 0).val (θ.toOrderHom i).val (Nat.zero_le _) h0i hin).symm

private lemma simplexOriginEdge_comp {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G) {n : ℕ}
    (σ : S _⦋n⦌) (i : Fin (n + 1)) :
    simplexOriginEdge (f ≫ α) σ i = simplexOriginEdge α (f.app (op ⦋n⦌) σ) i := rfl

/-- The explicit simplicial `G`-cover `simplicialCover α` of a simplicial set `S` classified by
`α : S ⟶ BG G`. Its `n`-simplices are pairs `(σ, x) : S _⦋n⦌ × G`, and the simplicial structure
transports the base-vertex label `x` along the edge `0 → θ(0)` of `α(σ)`. -/
@[expose] def simplicialCover {S : SSet.{u}} (α : S ⟶ BG G) : SSet.{u} where
  obj n := S.obj n × G
  map {n m} θ := TypeCat.ofHom fun p ↦
    (S.map θ p.1, p.2 * (simplexOriginEdge α p.1 (θ.unop.toOrderHom 0))⁻¹)
  map_id n := by
    ext ⟨σ, x⟩
    · change S.map (𝟙 n) σ = σ
      exact congrArg (fun f : S.obj n ⟶ S.obj n ↦ f σ) (S.map_id n)
    · change x * (simplexOriginEdge α σ 0)⁻¹ = x
      rw [simplexOriginEdge_zero, inv_one, mul_one]
  map_comp {n m k} θ₁ θ₂ := by
    ext ⟨σ, x⟩
    · change S.map (θ₁ ≫ θ₂) σ = S.map θ₂ (S.map θ₁ σ)
      exact congrArg (fun f : S.obj n ⟶ S.obj k ↦ f σ) (S.map_comp θ₁ θ₂)
    · change x * (simplexOriginEdge α σ (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom 0)))⁻¹ =
        x * (simplexOriginEdge α σ (θ₁.unop.toOrderHom 0))⁻¹ *
          (simplexOriginEdge α (S.map θ₁ σ) (θ₂.unop.toOrderHom 0))⁻¹
      rw [← simplexOriginEdge_map α θ₁.unop σ (θ₂.unop.toOrderHom 0), mul_inv_rev, mul_assoc]
      rfl

namespace simplicialCover

/-- The free left `G`-action on `simplicialCover α`. -/
@[expose] def mulLeft {S : SSet.{u}} (α : S ⟶ BG G) (g : G) :
    simplicialCover α ⟶ simplicialCover α where
  app _ := TypeCat.ofHom fun p ↦ (p.1, g * p.2)
  naturality _ _ _ := by
    ext ⟨σ, x⟩
    exact Prod.ext rfl (mul_assoc g x _).symm

@[simp]
lemma mulLeft_one {S : SSet.{u}} (α : S ⟶ BG G) :
    mulLeft α (1 : G) = 𝟙 (simplicialCover α) := by
  ext _ ⟨σ, x⟩
  exact Prod.ext rfl (one_mul x)

@[simp]
lemma mulLeft_mul {S : SSet.{u}} (α : S ⟶ BG G) (g h : G) :
    mulLeft α (g * h) = mulLeft α h ≫ mulLeft α g := by
  ext _ ⟨σ, x⟩
  exact Prod.ext rfl (mul_assoc g h x)

/-- The `G`-equivariant map on simplicial covers induced by `f : S ⟶ T` over `BG G`. -/
@[expose] def map {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G) :
    simplicialCover (f ≫ α) ⟶ simplicialCover α where
  app n := TypeCat.ofHom fun p ↦ (f.app n p.1, p.2)
  naturality n m θ := by
    ext ⟨σ, x⟩
    exact Prod.ext (congrArg (fun φ : S.obj n ⟶ T.obj m ↦ φ σ) (f.naturality θ)) rfl

@[simp]
lemma map_id {S : SSet.{u}} (α : S ⟶ BG G) :
    map (𝟙 S) α = 𝟙 (simplicialCover α) := by
  ext _ ⟨σ, x⟩
  rfl

@[simp]
lemma map_comp {R S T : SSet.{u}} (f : R ⟶ S) (g : S ⟶ T) (α : T ⟶ BG G) :
    map (f ≫ g) α = map f (g ≫ α) ≫ map g α := by
  ext _ ⟨σ, x⟩
  rfl

lemma mulLeft_map {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G) (g : G) :
    mulLeft (f ≫ α) g ≫ map f α = map f α ≫ mulLeft α g := by
  ext _ ⟨σ, x⟩
  rfl

/-- `(σ, x)` is degenerate in `simplicialCover α` if and only if `σ` is degenerate in `S`. -/
lemma mem_degenerate_iff {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ} (p : (simplicialCover α) _⦋n⦌) :
    p ∈ (simplicialCover α).degenerate n ↔ p.1 ∈ S.degenerate n := by
  cases n with
  | zero =>
    simp [SSet.degenerate_zero]
  | succ n =>
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, ⟨τ, y⟩, h⟩
      exact ⟨i, τ, congrArg Prod.fst h⟩
    · rintro ⟨i, τ, h⟩
      refine ⟨i, (τ, p.2), ?_⟩
      apply Prod.ext
      · exact h
      · change p.2 * (simplexOriginEdge α τ ((SimplexCategory.σ i).toOrderHom 0))⁻¹ = p.2
        have h0 : (SimplexCategory.σ i).toOrderHom 0 = 0 := by
          simp [SimplexCategory.σ, Fin.predAbove]
        rw [h0, simplexOriginEdge_zero, inv_one, mul_one]

/-- `(σ, x)` is nondegenerate in `simplicialCover α` if and only if `σ` is nondegenerate in `S`. -/
lemma mem_nonDegenerate_iff {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ}
    (p : (simplicialCover α) _⦋n⦌) :
    p ∈ (simplicialCover α).nonDegenerate n ↔ p.1 ∈ S.nonDegenerate n := by
  simp only [SSet.mem_nonDegenerate_iff_notMem_degenerate, mem_degenerate_iff]

/-- Equivalence between nondegenerate `n`-simplices of `simplicialCover α` and
`S.nonDegenerate n × G`. -/
def nonDegenerateEquiv {S : SSet.{u}} (α : S ⟶ BG G) (n : ℕ) :
    (simplicialCover α).nonDegenerate n ≃ S.nonDegenerate n × G where
  toFun p := (⟨p.1.1, (mem_nonDegenerate_iff α p.1).1 p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), (mem_nonDegenerate_iff α (q.1.1, q.2)).2 q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma hasDimensionLT {S : SSet.{u}} (α : S ⟶ BG G) (d : ℕ) [S.HasDimensionLT d] :
    (simplicialCover α).HasDimensionLT d := by
  rw [SSet.hasDimensionLT_iff]
  intro n hn
  ext p
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  exact (mem_degenerate_iff α p).2 (by rw [(SSet.hasDimensionLT_iff S d).1 inferInstance n hn]; trivial)

/-- Functor `Over (BG G) ⥤ SSet` sending `(S, α)` to `simplicialCover α`. -/
def overFunctor (G : Type u) [Group G] : Over (BG G) ⥤ SSet.{u} where
  obj X := simplicialCover X.hom
  map {X Y} f :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦ (f.left.app n p.1, p.2)
      naturality := fun n m θ ↦ by
        ext ⟨σ, x⟩
        apply Prod.ext
        · exact congrArg (fun φ : X.left.obj n ⟶ Y.left.obj m ↦ φ σ) (f.left.naturality θ)
        · change x * (simplexOriginEdge X.hom σ (θ.unop.toOrderHom 0))⁻¹ =
            x * (simplexOriginEdge Y.hom (f.left.app n σ) (θ.unop.toOrderHom 0))⁻¹
          rw [← simplexOriginEdge_comp f.left Y.hom σ, f.w] }
  map_id _ := by ext _ ⟨_, _⟩; rfl
  map_comp _ _ := by ext _ ⟨_, _⟩; rfl

/-- `overFunctor G` preserves all colimits of any small shape `J`, since evaluation at each
`⦋n⦌` factors as `Over.forget ⋙ evaluation ⋙ (- × G)`. -/
instance preservesColimitsOfShape_overFunctor {J : Type*} [Category* J]
    [HasColimitsOfShape J SSet.{u}] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (overFunctor G) := by
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨evaluationJointlyReflectsColimits _ fun n ↦ ?_⟩
  let prodG : Type u ⥤ Type u :=
    { obj := fun T ↦ T × G
      map := fun f ↦ TypeCat.ofHom fun p ↦ (f p.1, p.2) }
  let expG : Type u ⥤ Type u :=
    { obj := fun T ↦ G → T
      map := fun f ↦ TypeCat.ofHom fun h g ↦ f (h g) }
  have hadj : prodG ⊣ expG :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y ↦
          { toFun := fun f ↦ TypeCat.ofHom fun x g ↦ f (x, g)
            invFun := fun f ↦ TypeCat.ofHom fun p ↦ f p.1 p.2
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        homEquiv_naturality_left_symm := fun _ _ ↦ rfl
        homEquiv_naturality_right := fun _ _ ↦ rfl }
  have : PreservesColimitsOfShape J prodG :=
    hadj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimit K (Over.forget (BG G)) :=
    preservesColimit_of_createsColimit_and_hasColimit K (Over.forget (BG G))
  have hc1 : IsColimit ((Over.forget (BG G) ⋙ (evaluation _ _).obj n ⋙ prodG).mapCocone c) :=
    isColimitOfPreserves (Over.forget (BG G) ⋙ (evaluation _ _).obj n ⋙ prodG) hc
  exact hc1

/-- Over `Δ[n]`, any `simplicialCover α` trivializes as a `G`-indexed coproduct of copies of
`Δ[n]`. -/
def trivializeStdSimplex {n : ℕ} (α : (Δ[n] : SSet.{u}) ⟶ BG G) :
    simplicialCover α ≅ ∐ fun (_ : G) ↦ (Δ[n] : SSet.{u}) := by
  let idn : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  have hσ_eq : ∀ {m : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj m),
      (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv σ).op idn = σ := by
    intro m σ
    apply stdSimplex.objEquiv.injective
    ext k
    rfl
  let fromCoprodFun (g : G) : (Δ[n] : SSet.{u}) ⟶ simplicialCover α :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦
        (σ, g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))⁻¹)
      naturality := fun m k θ ↦ by
        ext σ
        refine Prod.ext rfl ?_
        have hcomp : simplexOriginEdge α σ (θ.unop.toOrderHom 0) *
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0) =
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0)) := by
          have h := simplexOriginEdge_map α (stdSimplex.objEquiv σ) idn (θ.unop.toOrderHom 0)
          rwa [hσ_eq σ] at h
        change g * (simplexOriginEdge α idn (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0))⁻¹ =
          g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))⁻¹ *
            (simplexOriginEdge α σ (θ.unop.toOrderHom 0))⁻¹
        have hidx : stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0 =
            stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0) := rfl
        rw [hidx, ← hcomp, mul_inv_rev, mul_assoc] }
  let toCoprod : simplicialCover α ⟶ ∐ fun (_ : G) ↦ (Δ[n] : SSet.{u}) :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦
        (Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u}))
          (p.2 * simplexOriginEdge α idn (stdSimplex.asOrderHom p.1 0))).app m p.1
      naturality := fun m k θ ↦ by
        ext ⟨σ, x⟩
        have hcomp : simplexOriginEdge α σ (θ.unop.toOrderHom 0) *
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0) =
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0)) := by
          have h := simplexOriginEdge_map α (stdSimplex.objEquiv σ) idn (θ.unop.toOrderHom 0)
          rwa [hσ_eq σ] at h
        have hkey : x * (simplexOriginEdge α σ (θ.unop.toOrderHom 0))⁻¹ *
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0)) =
            x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0) := by
          rw [← hcomp, mul_assoc, inv_mul_cancel_left]
        have hnat := congrArg (fun f : (Δ[n] : SSet.{u}).obj m ⟶ _ ↦ f σ)
          ((Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u}))
            (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))).naturality θ)
        change (Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u}))
          (x * (simplexOriginEdge α σ (θ.unop.toOrderHom 0))⁻¹ *
            simplexOriginEdge α idn (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0))).app k
            ((Δ[n] : SSet.{u}).map θ σ) =
          (∐ fun (_ : G) ↦ (Δ[n] : SSet.{u})).map θ
            ((Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u}))
              (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))).app m σ)
        have hidx : stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0 =
            stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0) := rfl
        rw [hidx, hkey]
        exact hnat }
  let fromCoprod : (∐ fun (_ : G) ↦ (Δ[n] : SSet.{u})) ⟶ simplicialCover α :=
    Limits.Sigma.desc fromCoprodFun
  refine { hom := toCoprod, inv := fromCoprod, hom_inv_id := ?_, inv_hom_id := ?_ }
  · ext m ⟨σ, x⟩
    have hfac := congrArg (fun f : (Δ[n] : SSet.{u}).obj m ⟶ (simplicialCover α).obj m ↦ f σ)
      (NatTrans.congr_app (Limits.Sigma.ι_comp_desc fromCoprodFun
        (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))) m)
    change fromCoprod.app m (toCoprod.app m (σ, x)) = (σ, x)
    dsimp only [toCoprod, fromCoprod]
    change (Limits.Sigma.ι (fun _ : G ↦ (Δ[n] : SSet.{u}))
        (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0)) ≫
      Limits.Sigma.desc fromCoprodFun).app m σ = (σ, x)
    rw [hfac]
    exact Prod.ext rfl (mul_inv_cancel_right x _)
  · apply Limits.Sigma.hom_ext
    intro g
    rw [Category.comp_id]
    ext m σ
    have hfac := congrArg (fun f : (Δ[n] : SSet.{u}).obj m ⟶ (simplicialCover α).obj m ↦ f σ)
      (NatTrans.congr_app (Limits.Sigma.ι_comp_desc fromCoprodFun g) m)
    change toCoprod.app m ((Limits.Sigma.ι (fun _ : G ↦ (Δ[n] : SSet.{u})) g ≫
        Limits.Sigma.desc fromCoprodFun).app m σ) =
      (Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u})) g).app m σ
    rw [hfac]
    change (Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u}))
        (g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))⁻¹ *
          simplexOriginEdge α idn (stdSimplex.asOrderHom σ 0))).app m σ =
      (Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u})) g).app m σ
    rw [inv_mul_cancel_right]

/-- Pulling back a horn inclusion along `simplicialCover` yields an anodyne extension. -/
private lemma anodyneExtensions_map_horn_ι {n : ℕ} [NeZero n] (i : Fin (n + 1))
    (α : (Δ[n] : SSet.{u}) ⟶ BG G) :
    SSet.anodyneExtensions (map (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι α) := by
  let idn : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let Hn : (Δ[n] : SSet.{u}).Subcomplex := Λ[n, i]
  have hσ_eq : ∀ {m : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj m),
      (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv σ).op idn = σ := by
    intro m σ
    apply stdSimplex.objEquiv.injective
    ext k
    rfl
  let fromCFun (g : G) : (Hn : SSet.{u}) ⟶ simplicialCover (Hn.ι ≫ α) :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦
        (σ, g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))⁻¹)
      naturality := fun m k θ ↦ by
        ext σ
        refine Prod.ext rfl ?_
        have hcomp : simplexOriginEdge α σ.1 (θ.unop.toOrderHom 0) *
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0) =
            simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 (θ.unop.toOrderHom 0)) := by
          have h := simplexOriginEdge_map α (stdSimplex.objEquiv σ.1) idn (θ.unop.toOrderHom 0)
          rwa [hσ_eq σ.1] at h
        have hidx : stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ.1) 0 =
            stdSimplex.asOrderHom σ.1 (θ.unop.toOrderHom 0) := rfl
        change g * (simplexOriginEdge α idn (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ.1) 0))⁻¹ =
          g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))⁻¹ *
            (simplexOriginEdge α σ.1 (θ.unop.toOrderHom 0))⁻¹
        rw [hidx, ← hcomp, mul_inv_rev, mul_assoc] }
  let eTop : simplicialCover (Hn.ι ≫ α) ≅ ∐ fun (_ : G) ↦ (Hn : SSet.{u}) := by
    let toC : simplicialCover (Hn.ι ≫ α) ⟶ ∐ fun (_ : G) ↦ (Hn : SSet.{u}) :=
      { app := fun m ↦ TypeCat.ofHom fun p ↦
          (Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u}))
            (p.2 * simplexOriginEdge α idn (stdSimplex.asOrderHom p.1.1 0))).app m p.1
        naturality := fun m k θ ↦ by
          ext ⟨σ, x⟩
          have hcomp : simplexOriginEdge α σ.1 (θ.unop.toOrderHom 0) *
              simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0) =
              simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 (θ.unop.toOrderHom 0)) := by
            have h := simplexOriginEdge_map α (stdSimplex.objEquiv σ.1) idn (θ.unop.toOrderHom 0)
            rwa [hσ_eq σ.1] at h
          have hkey : x * (simplexOriginEdge α σ.1 (θ.unop.toOrderHom 0))⁻¹ *
              simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 (θ.unop.toOrderHom 0)) =
              x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0) := by
            rw [← hcomp, mul_assoc, inv_mul_cancel_left]
          have hnat := congrArg (fun f : (Hn : SSet.{u}).obj m ⟶ _ ↦ f σ)
            ((Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u}))
              (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))).naturality θ)
          change (Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u}))
            (x * (simplexOriginEdge α σ.1 (θ.unop.toOrderHom 0))⁻¹ *
              simplexOriginEdge α idn (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ.1) 0))).app k
              ((Hn : SSet.{u}).map θ σ) =
            (∐ fun (_ : G) ↦ (Hn : SSet.{u})).map θ
              ((Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u}))
                (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))).app m σ)
          have hidx : stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ.1) 0 =
              stdSimplex.asOrderHom σ.1 (θ.unop.toOrderHom 0) := rfl
          rw [hidx, hkey]
          exact hnat }
    let fromC : (∐ fun (_ : G) ↦ (Hn : SSet.{u})) ⟶ simplicialCover (Hn.ι ≫ α) :=
      Limits.Sigma.desc fromCFun
    exact
      { hom := toC
        inv := fromC
        hom_inv_id := by
          ext m ⟨σ, x⟩
          have hfac := congrArg (fun f : (Hn : SSet.{u}).obj m ⟶ (simplicialCover (Hn.ι ≫ α)).obj m ↦ f σ)
            (NatTrans.congr_app (Limits.Sigma.ι_comp_desc fromCFun
              (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))) m)
          change (Limits.Sigma.ι (fun _ : G ↦ (Hn : SSet.{u}))
              (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0)) ≫
            Limits.Sigma.desc fromCFun).app m σ = (σ, x)
          rw [hfac]
          exact Prod.ext rfl (mul_inv_cancel_right x _)
        inv_hom_id := by
          apply Limits.Sigma.hom_ext
          intro g
          rw [Category.comp_id]
          ext m σ
          have hfac := congrArg (fun f : (Hn : SSet.{u}).obj m ⟶ (simplicialCover (Hn.ι ≫ α)).obj m ↦ f σ)
            (NatTrans.congr_app (Limits.Sigma.ι_comp_desc fromCFun g) m)
          change toC.app m ((Limits.Sigma.ι (fun _ : G ↦ (Hn : SSet.{u})) g ≫
              Limits.Sigma.desc fromCFun).app m σ) =
            (Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u})) g).app m σ
          rw [hfac]
          change (Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u}))
              (g * (simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))⁻¹ *
                simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))).app m σ =
            (Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u})) g).app m σ
          rw [inv_mul_cancel_right] }
  let eBot := trivializeStdSimplex α
  let mapCoprod : (∐ fun (_ : G) ↦ (Hn : SSet.{u})) ⟶ (∐ fun (_ : G) ↦ (Δ[n] : SSet.{u})) :=
    Limits.Sigma.desc fun g : G ↦ Hn.ι ≫ Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u})) g
  have hmap_ι : ∀ g : G, Limits.Sigma.ι (fun (_ : G) ↦ (Hn : SSet.{u})) g ≫ mapCoprod =
      Hn.ι ≫ Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u})) g := fun g ↦
    Limits.Sigma.ι_comp_desc (fun g : G ↦ Hn.ι ≫ Limits.Sigma.ι (fun (_ : G) ↦ (Δ[n] : SSet.{u})) g) g
  have hsq : map Hn.ι α ≫ eBot.hom = eTop.hom ≫ mapCoprod := by
    ext m ⟨σ, x⟩
    have hnat := congrArg (fun f : (Hn : SSet.{u}).obj m ⟶ _ ↦ f σ)
      (NatTrans.congr_app
        (hmap_ι (x * simplexOriginEdge α idn (stdSimplex.asOrderHom σ.1 0))) m)
    exact hnat.symm
  have hcop : SSet.anodyneExtensions mapCoprod := by
    let F₁ : Discrete G ⥤ SSet.{u} := Discrete.functor fun _ ↦ (Hn : SSet.{u})
    let F₂ : Discrete G ⥤ SSet.{u} := Discrete.functor fun _ ↦ (Δ[n] : SSet.{u})
    exact MorphismProperty.colimitsOfShape_le (W := SSet.anodyneExtensions.{u}) (J := Discrete G) _
      (MorphismProperty.colimitsOfShape.mk' F₁ F₂
        (Cofan.mk (∐ fun _ : G ↦ (Hn : SSet.{u})) (Limits.Sigma.ι _))
        (Cofan.mk (∐ fun _ : G ↦ (Δ[n] : SSet.{u})) (Limits.Sigma.ι _))
        (coproductIsCoproduct _) (coproductIsCoproduct _)
        (Discrete.natTrans fun _ ↦ Hn.ι) (fun _ ↦ SSet.anodyneExtensions.horn_ι i)
        mapCoprod (fun ⟨g⟩ ↦ hmap_ι g))
  have hArrow : Arrow.mk (map Hn.ι α) ≅ Arrow.mk mapCoprod :=
    Arrow.isoMk eTop eBot hsq.symm
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff hArrow).2 hcop

/-- **Pullback along `simplicialCover` preserves anodyne extensions.** -/
theorem anodyneExtensions_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SSet.anodyneExtensions f) (α : B ⟶ BG G) :
    SSet.anodyneExtensions (map f α) := by
  let P : MorphismProperty SSet.{u} :=
    fun _ _ g ↦ ∀ (β : _ ⟶ BG G), SSet.anodyneExtensions (map g β)
  suffices hle : SSet.anodyneExtensions.{u} ≤ P from hle f hf α
  have hP_retr : P.IsStableUnderRetracts := by
    constructor
    intro A₁ B₁ A₂ B₂ g h r hh β
    have h1 : SSet.anodyneExtensions (map h (r.r.right ≫ β)) := hh (r.r.right ≫ β)
    have hr_right : r.i.right ≫ r.r.right = 𝟙 B₁ := congrArg CommaMorphism.right r.retract
    have hr_left : r.i.left ≫ r.r.left = 𝟙 A₁ := congrArg CommaMorphism.left r.retract
    have hcomm_i : r.i.left ≫ h = g ≫ r.i.right := r.i.w
    have hcomm_r : r.r.left ≫ g = h ≫ r.r.right := r.r.w
    let rOver : RetractArrow (Over.homMk g rfl : Over.mk (g ≫ β) ⟶ Over.mk β)
        (Over.homMk h rfl : Over.mk (h ≫ r.r.right ≫ β) ⟶ Over.mk (r.r.right ≫ β)) :=
      { i := Arrow.homMk
          (Over.homMk r.i.left (by
            change r.i.left ≫ h ≫ r.r.right ≫ β = g ≫ β
            calc r.i.left ≫ h ≫ r.r.right ≫ β
                = (r.i.left ≫ h) ≫ r.r.right ≫ β := (Category.assoc _ _ _).symm
              _ = (g ≫ r.i.right) ≫ r.r.right ≫ β := by rw [hcomm_i]
              _ = g ≫ (r.i.right ≫ r.r.right) ≫ β := by simp only [Category.assoc]
              _ = g ≫ β := by rw [hr_right, Category.id_comp]))
          (Over.homMk r.i.right (by
            change r.i.right ≫ r.r.right ≫ β = β
            calc r.i.right ≫ r.r.right ≫ β
                = (r.i.right ≫ r.r.right) ≫ β := (Category.assoc _ _ _).symm
              _ = 𝟙 B₁ ≫ β := by rw [hr_right]
              _ = β := Category.id_comp β))
          (by apply Over.OverMorphism.ext; exact hcomm_i)
        r := Arrow.homMk
          (Over.homMk r.r.left (by
            change r.r.left ≫ g ≫ β = h ≫ r.r.right ≫ β
            rw [← Category.assoc, hcomm_r, Category.assoc]))
          (Over.homMk r.r.right rfl)
          (by apply Over.OverMorphism.ext; exact hcomm_r)
        retract := by
          apply CommaMorphism.ext
          · apply Over.OverMorphism.ext; exact hr_left
          · apply Over.OverMorphism.ext; exact hr_right }
    exact MorphismProperty.of_retract (rOver.map (overFunctor G)) h1
  have hP_iso : P.RespectsIso := by
    have : P.IsStableUnderRetracts := hP_retr
    infer_instance
  have hP_coprod : P.IsStableUnderCoproducts.{u} := by
    refine ⟨fun J ↦ ⟨fun {X₁ X₂ c₁ c₂} hc₁ hc₂ g hg φ hφ β ↦ ?_⟩⟩
    let F₁ : Discrete J ⥤ Over (BG G) :=
      Discrete.functor fun j ↦ Over.mk (g.app ⟨j⟩ ≫ c₂.ι.app ⟨j⟩ ≫ β)
    let F₂ : Discrete J ⥤ Over (BG G) :=
      Discrete.functor fun j ↦ Over.mk (c₂.ι.app ⟨j⟩ ≫ β)
    let gOver : F₁ ⟶ F₂ :=
      Discrete.natTrans fun ⟨j⟩ ↦ Over.homMk (g.app ⟨j⟩) rfl
    let c₁Over : Cocone F₁ :=
      { pt := Over.mk (φ ≫ β)
        ι := Discrete.natTrans fun ⟨j⟩ ↦ Over.homMk (c₁.ι.app ⟨j⟩) (by
          change c₁.ι.app ⟨j⟩ ≫ φ ≫ β = g.app ⟨j⟩ ≫ c₂.ι.app ⟨j⟩ ≫ β
          rw [← Category.assoc, hφ ⟨j⟩, Category.assoc]) }
    let c₂Over : Cocone F₂ :=
      { pt := Over.mk β
        ι := Discrete.natTrans fun ⟨j⟩ ↦ Over.homMk (c₂.ι.app ⟨j⟩) rfl }
    let hF₁Iso : F₁ ⋙ Over.forget (BG G) ≅ X₁ :=
      Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _
    let hF₂Iso : F₂ ⋙ Over.forget (BG G) ≅ X₂ :=
      Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _
    have hc₁Over : IsColimit c₁Over :=
      isColimitOfReflects (Over.forget (BG G))
        ((IsColimit.precomposeHomEquiv hF₁Iso c₁).2 hc₁ |>.ofIsoColimit
          (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by simp [c₁Over, hF₁Iso]))
    have hc₂Over : IsColimit c₂Over :=
      isColimitOfReflects (Over.forget (BG G))
        ((IsColimit.precomposeHomEquiv hF₂Iso c₂).2 hc₂ |>.ofIsoColimit
          (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by simp [c₂Over, hF₂Iso]))
    let φOver : Over.mk (φ ≫ β) ⟶ Over.mk β := Over.homMk φ rfl
    have hOver : ∀ j, SSet.anodyneExtensions ((overFunctor G).map (gOver.app j)) := fun ⟨j⟩ ↦
      hg ⟨j⟩ (c₂.ι.app ⟨j⟩ ≫ β)
    exact MorphismProperty.colimitsOfShape_le
      (W := SSet.anodyneExtensions.{u}) (J := Discrete J) _
      (MorphismProperty.colimitsOfShape.mk' (F₁ ⋙ overFunctor G) (F₂ ⋙ overFunctor G)
        ((overFunctor G).mapCocone c₁Over) ((overFunctor G).mapCocone c₂Over)
        (isColimitOfPreserves (overFunctor G) hc₁Over)
        (isColimitOfPreserves (overFunctor G) hc₂Over)
        (Functor.whiskerRight gOver (overFunctor G)) hOver ((overFunctor G).map φOver)
        (fun ⟨j⟩ ↦ by
          dsimp [c₁Over, c₂Over, gOver, φOver]
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          apply Over.OverMorphism.ext
          exact hφ ⟨j⟩))
  have hP_push : P.IsStableUnderCobaseChange := by
    constructor
    intro A₁ A₁' B₁ B₁' g₁ g₂ f' g' sq hi β
    let g₂O : Over.mk (g₁ ≫ g' ≫ β) ⟶ Over.mk (f' ≫ β) :=
      Over.homMk g₂ (by dsimp; rw [← Category.assoc, sq.w, Category.assoc])
    let g₁O : Over.mk (g₁ ≫ g' ≫ β) ⟶ Over.mk (g' ≫ β) := Over.homMk g₁ rfl
    let f'O : Over.mk (f' ≫ β) ⟶ Over.mk β := Over.homMk f' rfl
    let g'O : Over.mk (g' ≫ β) ⟶ Over.mk β := Over.homMk g' rfl
    have hsqW : g₂O ≫ f'O = g₁O ≫ g'O := by apply Over.OverMorphism.ext; exact sq.w
    let cOver : PushoutCocone g₂O g₁O := PushoutCocone.mk f'O g'O hsqW
    have hcOver : IsColimit cOver :=
      PushoutCocone.IsColimit.mk hsqW
        (fun s ↦ Over.homMk
          (sq.desc s.inl.left s.inr.left
            (by simpa [g₂O, g₁O] using congrArg Over.Hom.left s.condition))
          (by
            apply sq.hom_ext
            · rw [← Category.assoc, sq.inl_desc]; exact s.inl.w
            · rw [← Category.assoc, sq.inr_desc]; exact s.inr.w))
        (fun s ↦ by apply Over.OverMorphism.ext; exact sq.inl_desc _ _ _)
        (fun s ↦ by apply Over.OverMorphism.ext; exact sq.inr_desc _ _ _)
        (fun s m hm₁ hm₂ ↦ by
          apply Over.OverMorphism.ext
          exact sq.hom_ext
            ((congrArg Over.Hom.left hm₁).trans (sq.inl_desc _ _ _).symm)
            ((congrArg Over.Hom.left hm₂).trans (sq.inr_desc _ _ _).symm))
    let sqOver : IsPushout g₂O g₁O f'O g'O :=
      IsPushout.of_isColimit hcOver
    exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (sqOver.map (overFunctor G)) (hi (g' ≫ β))
  have hP_trans : P.IsStableUnderTransfiniteCompositionOfShape ℕ := by
    constructor
    intro A₁ B₁ g ⟨h⟩ β
    let FOver : ℕ ⥤ Over (BG G) :=
      { obj := fun n ↦ Over.mk (h.incl.app n ≫ β)
        map := fun {m n} φ ↦ Over.homMk (h.F.map φ) (by
          dsimp
          have hw := h.incl.naturality φ
          dsimp at hw
          rw [Category.comp_id] at hw
          rw [← Category.assoc, hw])
        map_id := fun n ↦ by apply Over.OverMorphism.ext; exact h.F.map_id n
        map_comp := fun φ ψ ↦ by apply Over.OverMorphism.ext; exact h.F.map_comp φ ψ }
    have hFOver_cont : FOver.IsWellOrderContinuous :=
      ⟨fun m hm ↦ by
        cases m with
        | zero => exact (Order.not_isSuccLimit_bot hm).elim
        | succ k => exact (Order.not_isSuccLimit_succ k hm).elim⟩
    let inclOver : FOver ⟶ (Functor.const ℕ).obj (Over.mk β) :=
      { app := fun n ↦ Over.homMk (h.incl.app n) rfl
        naturality := fun m n φ ↦ by
          apply Over.OverMorphism.ext
          change h.F.map φ ≫ h.incl.app n = h.incl.app m ≫ 𝟙 B₁
          have hw := h.incl.naturality φ
          exact hw }
    have hfac_eq : h.isoBot.hom ≫ g ≫ β = h.incl.app 0 ≫ β := by
      have h1 : h.isoBot.inv ≫ h.incl.app 0 = g := h.fac
      calc h.isoBot.hom ≫ g ≫ β
          = h.isoBot.hom ≫ (h.isoBot.inv ≫ h.incl.app 0) ≫ β := by rw [h1]
        _ = (h.isoBot.hom ≫ h.isoBot.inv) ≫ h.incl.app 0 ≫ β := by simp only [Category.assoc]
        _ = h.incl.app 0 ≫ β := by rw [Iso.hom_inv_id, Category.id_comp]
    let tcOver : ((SSet.anodyneExtensions.{u}).inverseImage (overFunctor G)).TransfiniteCompositionOfShape ℕ
        (Over.homMk g rfl : Over.mk (g ≫ β) ⟶ Over.mk β) :=
      { F := FOver
        isoBot := Over.isoMk h.isoBot hfac_eq
        isWellOrderContinuous := hFOver_cont
        incl := inclOver
        isColimit := isColimitOfReflects (Over.forget (BG G)) h.isColimit
        fac := by apply Over.OverMorphism.ext; exact h.fac
        map_mem := fun j hj ↦ by
          have hmem : SSet.anodyneExtensions (map (h.F.map (homOfLE (Order.le_succ j)))
              (h.incl.app (Order.succ j) ≫ β)) :=
            h.map_mem j hj (h.incl.app (Order.succ j) ≫ β)
          have hw : h.F.map (homOfLE (Order.le_succ j)) ≫ h.incl.app (Order.succ j) ≫ β =
              h.incl.app j ≫ β := by
            have hnat : h.F.map (homOfLE (Order.le_succ j)) ≫ h.incl.app (Order.succ j) =
                h.incl.app j := by
              have h' := h.incl.naturality (homOfLE (Order.le_succ j))
              dsimp at h'
              rwa [Category.comp_id] at h'
            rw [← Category.assoc, hnat]
          let eDom : simplicialCover (h.incl.app j ≫ β) ≅
              simplicialCover (h.F.map (homOfLE (Order.le_succ j)) ≫ h.incl.app (Order.succ j) ≫ β) :=
            { hom := { app := fun _ ↦ TypeCat.ofHom id
                       naturality := fun _ _ θ ↦ by
                         ext ⟨σ, x⟩
                         refine Prod.ext rfl ?_
                         change x * (simplexOriginEdge (h.incl.app j ≫ β) σ (θ.unop.toOrderHom 0))⁻¹ =
                           x * (simplexOriginEdge (h.F.map (homOfLE (Order.le_succ j)) ≫ h.incl.app (Order.succ j) ≫ β)
                             σ (θ.unop.toOrderHom 0))⁻¹
                         rw [hw] }
              inv := { app := fun _ ↦ TypeCat.ofHom id
                       naturality := fun _ _ θ ↦ by
                         ext ⟨σ, x⟩
                         refine Prod.ext rfl ?_
                         change x * (simplexOriginEdge (h.F.map (homOfLE (Order.le_succ j)) ≫ h.incl.app (Order.succ j) ≫ β)
                             σ (θ.unop.toOrderHom 0))⁻¹ =
                           x * (simplexOriginEdge (h.incl.app j ≫ β) σ (θ.unop.toOrderHom 0))⁻¹
                         rw [hw] }
              hom_inv_id := by ext _ ⟨_, _⟩; rfl
              inv_hom_id := by ext _ ⟨_, _⟩; rfl }
          have hArr : Arrow.mk ((overFunctor G).map (FOver.map (homOfLE (Order.le_succ j)))) ≅
              Arrow.mk (map (h.F.map (homOfLE (Order.le_succ j))) (h.incl.app (Order.succ j) ≫ β)) :=
            Arrow.isoMk eDom (Iso.refl _) (by ext _ ⟨_, _⟩; rfl)
          exact (SSet.anodyneExtensions.arrow_mk_iso_iff hArr).2 hmem }
    have : PreservesWellOrderContinuousOfShape ℕ (overFunctor G) :=
      { preservesColimitsOfShape := fun m hm ↦ by
          cases m with
          | zero => exact (Order.not_isSuccLimit_bot hm).elim
          | succ k => exact (Order.not_isSuccLimit_succ k hm).elim }
    exact SSet.anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _
      ⟨tcOver.map (F := overFunctor G)⟩
  have hJ : SSet.modelCategoryQuillen.J.{u} ≤ P := by
    intro A₁ B₁ g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff,
      MorphismProperty.ofHoms_iff] at hg
    obtain ⟨n, i, hEq⟩ := hg
    exact (P.arrow_mk_iso_iff (eqToIso hEq)).2 (fun β ↦ anodyneExtensions_map_horn_ι i β)
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  have h1 : MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u} ≤ P :=
    (MorphismProperty.coproducts_monotone hJ).trans P.coproducts_le
  have h2 : (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤ P :=
    (MorphismProperty.pushouts_monotone h1).trans P.pushouts_le
  have h3 : MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ℕ ≤ P :=
    (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ h2).trans
      (P.transfiniteCompositionsOfShape_le ℕ)
  exact (MorphismProperty.retracts_monotone h3).trans P.retracts_le

/-! ### Homotopy invariance for `simplicialCover` -/

/-- Postcomposing a simplicial homotopy with a morphism. -/
def homotopyPostcomp {A B C : SSet.{u}} {f₀ f₁ : A ⟶ B} (H : SSet.Homotopy f₀ f₁) (α : B ⟶ C) :
    SSet.Homotopy (f₀ ≫ α) (f₁ ≫ α) where
  h := H.h ≫ α
  h₀ := by change SSet.ι₀ ≫ H.h ≫ α = f₀ ≫ α; rw [← Category.assoc, H.h₀]
  h₁ := by change SSet.ι₁ ≫ H.h ≫ α = f₁ ≫ α; rw [← Category.assoc, H.h₁]
  rel := by ext m ⟨⟨_, hx⟩, _⟩; exact False.elim hx

/-- For a homotopy `H : SSet.Homotopy α₀ α₁` into `BG G` and a vertex `v : S _⦋0⦌`, the group
element assigned by `H.h` to the edge `(s₀ v, id_{Δ[1]})`. -/
private def homotopyVertexLabel {S : SSet.{u}} {α₀ α₁ : S ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (v : S _⦋0⦌) : G :=
  simplexOriginEdge H.h (S.σ 0 v, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 1

/-- The square commutation relation in `G` for a homotopy `H : SSet.Homotopy α₀ α₁` along any
edge `e : S _⦋1⦌`: `γ(d₀ e) * α₀(e) = α₁(e) * γ(d₁ e)`. -/
private lemma homotopyVertexLabel_square {S : SSet.{u}} {α₀ α₁ : S ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (e : S _⦋1⦌) :
    homotopyVertexLabel H (S.δ 0 e) * simplexOriginEdge α₀ e 1 =
      simplexOriginEdge α₁ e 1 * homotopyVertexLabel H (S.δ 1 e) := by
  let t1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let σL : (S ⊗ Δ[1]) _⦋2⦌ :=
    (S.σ 1 e, stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
  let σU : (S ⊗ Δ[1]) _⦋2⦌ :=
    (S.σ 0 e, stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)))
  have hdiagL : (S ⊗ Δ[1]).δ 1 σL = (e, t1) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e) (S.δ_comp_σ_self (i := (1 : Fin 2)))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have hdiagU : (S ⊗ Δ[1]).δ 1 σU = (e, t1) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e) (S.δ_comp_σ_succ (i := (0 : Fin 2)))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have hL2 : (S ⊗ Δ[1]).δ 2 σL = (e, ((SSet.ι₀ (X := S)).app (op ⦋1⦌) e).2) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e) (S.δ_comp_σ_succ (i := (1 : Fin 2)))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have hL0 : (S ⊗ Δ[1]).δ 0 σL = (S.σ 0 (S.δ 0 e), t1) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e)
        (S.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have hU2 : (S ⊗ Δ[1]).δ 2 σU = (S.σ 0 (S.δ 1 e), t1) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e)
        (S.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have hU0 : (S ⊗ Δ[1]).δ 0 σU = (e, ((SSet.ι₁ (X := S)).app (op ⦋1⦌) e).2) := by
    apply Prod.ext
    · exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋1⦌ ↦ f e) (S.δ_comp_σ_self (i := (0 : Fin 2)))
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
  have htri (σ : (S ⊗ Δ[1]) _⦋2⦌) :
      simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 0 σ) 1 * simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 2 σ) 1 =
        simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 1 σ) 1 := by
    let c : ComposableArrows (SingleObj G) 2 := H.h.app (op ⦋2⦌) σ
    have hd0 : simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 0 σ) 1 = c.map' 1 2 := by
      unfold simplexOriginEdge
      rw [SSet.δ_naturality_apply]
      rfl
    have hd2 : simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 2 σ) 1 = c.map' 0 1 := by
      unfold simplexOriginEdge
      rw [SSet.δ_naturality_apply]
      rfl
    have hd1 : simplexOriginEdge H.h ((S ⊗ Δ[1]).δ 1 σ) 1 = c.map' 0 2 := by
      unfold simplexOriginEdge
      rw [SSet.δ_naturality_apply]
      rfl
    rw [hd0, hd2, hd1]
    exact (c.map'_comp 0 1 2).symm
  have h1 := htri σL
  rw [hL0, hL2, hdiagL] at h1
  have h2 := htri σU
  rw [hU0, hU2, hdiagU] at h2
  have hα0 : simplexOriginEdge H.h (e, ((SSet.ι₀ (X := S)).app (op ⦋1⦌) e).2) 1 =
      simplexOriginEdge α₀ e 1 := by
    have : (e, ((SSet.ι₀ (X := S)).app (op ⦋1⦌) e).2) = (SSet.ι₀ (X := S)).app (op ⦋1⦌) e := rfl
    rw [this, ← simplexOriginEdge_comp, H.h₀]
  have hα1 : simplexOriginEdge H.h (e, ((SSet.ι₁ (X := S)).app (op ⦋1⦌) e).2) 1 =
      simplexOriginEdge α₁ e 1 := by
    have : (e, ((SSet.ι₁ (X := S)).app (op ⦋1⦌) e).2) = (SSet.ι₁ (X := S)).app (op ⦋1⦌) e := rfl
    rw [this, ← simplexOriginEdge_comp, H.h₁]
  rw [hα0] at h1
  rw [hα1] at h2
  exact h1.trans h2.symm

/-- Vertex `i` of an `n`-simplex `σ : S _⦋n⦌`. -/
private def simplexVertex {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) (i : Fin (n + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

/-- The edge `0 → i` of an `n`-simplex `σ : S _⦋n⦌`. -/
private def simplexEdge0 {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) (i : Fin (n + 1)) : S _⦋1⦌ :=
  S.map (Quiver.Hom.op (show ⦋1⦌ ⟶ ⦋n⦌ from SimplexCategory.Hom.mk
    ⟨fun k : Fin 2 ↦ if k = 0 then 0 else i, by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd hab (by decide)
      · exact le_rfl⟩)) σ

private lemma simplexEdge0_δ1 {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) (i : Fin (n + 1)) :
    S.δ 1 (simplexEdge0 σ i) = simplexVertex σ 0 := by
  change S.map (SimplexCategory.δ (1 : Fin 2)).op (simplexEdge0 σ i) = simplexVertex σ 0
  unfold simplexEdge0 simplexVertex
  rw [← types_comp_apply (S.map _) (S.map _), ← Functor.map_comp, ← op_comp]
  refine congrArg (fun f : S _⦋n⦌ ⟶ S _⦋0⦌ ↦ f σ)
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ ↦ S.map φ.op) ?_)
  apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl

private lemma simplexEdge0_δ0 {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) (i : Fin (n + 1)) :
    S.δ 0 (simplexEdge0 σ i) = simplexVertex σ i := by
  change S.map (SimplexCategory.δ (0 : Fin 2)).op (simplexEdge0 σ i) = simplexVertex σ i
  unfold simplexEdge0 simplexVertex
  rw [← types_comp_apply (S.map _) (S.map _), ← Functor.map_comp, ← op_comp]
  refine congrArg (fun f : S _⦋n⦌ ⟶ S _⦋0⦌ ↦ f σ)
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ ↦ S.map φ.op) ?_)
  apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl

private lemma simplexOriginEdge_simplexEdge0 {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ}
    (σ : S _⦋n⦌) (i : Fin (n + 1)) :
    simplexOriginEdge α (simplexEdge0 σ i) 1 = simplexOriginEdge α σ i := by
  let θ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
    ⟨fun k : Fin 2 ↦ if k = 0 then 0 else i, by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd hab (by decide)
      · exact le_rfl⟩
  have h := simplexOriginEdge_map α θ σ 1
  change simplexOriginEdge α (simplexEdge0 σ i) 1 * simplexOriginEdge α σ 0 =
    simplexOriginEdge α σ i at h
  rwa [simplexOriginEdge_zero, mul_one] at h

/-- Any simplicial homotopy `H : SSet.Homotopy α₀ α₁` between maps into `BG G` induces a
`G`-equivariant isomorphism `simplicialCover α₀ ≅ simplicialCover α₁`. -/
def homotopyIso {S : SSet.{u}} {α₀ α₁ : S ⟶ BG G} (H : SSet.Homotopy α₀ α₁) :
    simplicialCover α₀ ≅ simplicialCover α₁ := by
  let homMap : simplicialCover α₀ ⟶ simplicialCover α₁ :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦
        (p.1, p.2 * (homotopyVertexLabel H (simplexVertex p.1 0))⁻¹)
      naturality := fun n m θ ↦ by
        ext ⟨σ, x⟩
        refine Prod.ext rfl ?_
        have hsq := homotopyVertexLabel_square H (simplexEdge0 σ (θ.unop.toOrderHom 0))
        rw [simplexEdge0_δ0, simplexEdge0_δ1, simplexOriginEdge_simplexEdge0,
          simplexOriginEdge_simplexEdge0] at hsq
        have hinv : (simplexOriginEdge α₀ σ (θ.unop.toOrderHom 0))⁻¹ *
            (homotopyVertexLabel H (simplexVertex σ (θ.unop.toOrderHom 0)))⁻¹ =
            (homotopyVertexLabel H (simplexVertex σ 0))⁻¹ *
              (simplexOriginEdge α₁ σ (θ.unop.toOrderHom 0))⁻¹ := by
          rw [← mul_inv_rev, ← mul_inv_rev, hsq]
        have hv : simplexVertex (S.map θ σ) 0 = simplexVertex σ (θ.unop.toOrderHom 0) := by
          unfold simplexVertex
          rw [← types_comp_apply (S.map θ) (S.map _), ← Functor.map_comp,
            ← Quiver.Hom.op_unop θ, ← op_comp]
          refine congrArg (fun f : S.obj n ⟶ S _⦋0⦌ ↦ f σ)
            (congrArg (fun φ : ⦋0⦌ ⟶ n.unop ↦ S.map φ.op) ?_)
          apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
        change x * (simplexOriginEdge α₀ σ (θ.unop.toOrderHom 0))⁻¹ *
            (homotopyVertexLabel H (simplexVertex (S.map θ σ) 0))⁻¹ =
          x * (homotopyVertexLabel H (simplexVertex σ 0))⁻¹ *
            (simplexOriginEdge α₁ σ (θ.unop.toOrderHom 0))⁻¹
        rw [hv, mul_assoc, hinv, ← mul_assoc] }
  let invMap : simplicialCover α₁ ⟶ simplicialCover α₀ :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦
        (p.1, p.2 * homotopyVertexLabel H (simplexVertex p.1 0))
      naturality := fun n m θ ↦ by
        ext ⟨σ, x⟩
        refine Prod.ext rfl ?_
        have hsq := homotopyVertexLabel_square H (simplexEdge0 σ (θ.unop.toOrderHom 0))
        rw [simplexEdge0_δ0, simplexEdge0_δ1, simplexOriginEdge_simplexEdge0,
          simplexOriginEdge_simplexEdge0] at hsq
        have hinv : (simplexOriginEdge α₁ σ (θ.unop.toOrderHom 0))⁻¹ *
            homotopyVertexLabel H (simplexVertex σ (θ.unop.toOrderHom 0)) =
            homotopyVertexLabel H (simplexVertex σ 0) *
              (simplexOriginEdge α₀ σ (θ.unop.toOrderHom 0))⁻¹ := by
          apply mul_left_cancel (a := simplexOriginEdge α₁ σ (θ.unop.toOrderHom 0))
          rw [← mul_assoc, mul_inv_cancel, one_mul]
          apply mul_right_cancel (b := simplexOriginEdge α₀ σ (θ.unop.toOrderHom 0))
          rw [mul_assoc, inv_mul_cancel_right]
          exact hsq
        have hv : simplexVertex (S.map θ σ) 0 = simplexVertex σ (θ.unop.toOrderHom 0) := by
          unfold simplexVertex
          rw [← types_comp_apply (S.map θ) (S.map _), ← Functor.map_comp,
            ← Quiver.Hom.op_unop θ, ← op_comp]
          refine congrArg (fun f : S.obj n ⟶ S _⦋0⦌ ↦ f σ)
            (congrArg (fun φ : ⦋0⦌ ⟶ n.unop ↦ S.map φ.op) ?_)
          apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
        change x * (simplexOriginEdge α₁ σ (θ.unop.toOrderHom 0))⁻¹ *
            homotopyVertexLabel H (simplexVertex (S.map θ σ) 0) =
          x * homotopyVertexLabel H (simplexVertex σ 0) *
            (simplexOriginEdge α₀ σ (θ.unop.toOrderHom 0))⁻¹
        rw [hv, mul_assoc, hinv, ← mul_assoc] }
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · ext _ ⟨σ, x⟩
    exact Prod.ext rfl (inv_mul_cancel_right x _)
  · ext _ ⟨σ, x⟩
    exact Prod.ext rfl (mul_inv_cancel_right x _)

/-- Lifting a simplicial homotopy `H : SSet.Homotopy f₀ f₁` into a base `B` over `BG G` to a
simplicial homotopy between `map f₀ α` and `(homotopyIso (homotopyPostcomp H α)).hom ≫ map f₁ α`. -/
def liftHomotopy {A B : SSet.{u}} {f₀ f₁ : A ⟶ B} (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) :
    SSet.Homotopy (map f₀ α) ((homotopyIso (homotopyPostcomp H α)).hom ≫ map f₁ α) := by
  let Hα := homotopyPostcomp H α
  refine
    { h :=
        { app := fun n ↦ TypeCat.ofHom fun p ↦
            (H.h.app n (p.1.1, p.2),
              if stdSimplex.asOrderHom p.2 0 = 0 then p.1.2
              else p.1.2 * (homotopyVertexLabel Hα (simplexVertex p.1.1 0))⁻¹)
          naturality := fun n m θ ↦ by
            ext ⟨⟨σ, x⟩, τ⟩
            apply Prod.ext
            · exact congrArg (fun φ : (A ⊗ Δ[1]).obj n ⟶ B.obj m ↦ φ (σ, τ)) (H.h.naturality θ)
            · set i := θ.unop.toOrderHom 0
              have hv : simplexVertex (A.map θ σ) 0 = simplexVertex σ i := by
                unfold simplexVertex
                rw [← types_comp_apply (A.map θ) (A.map _), ← Functor.map_comp,
                  ← Quiver.Hom.op_unop θ, ← op_comp]
                refine congrArg (fun f : A.obj n ⟶ A _⦋0⦌ ↦ f σ)
                  (congrArg (fun φ : ⦋0⦌ ⟶ n.unop ↦ A.map φ.op) ?_)
                apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
              have hτi : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ τ) 0 =
                  stdSimplex.asOrderHom τ i := rfl
              change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ τ) 0 = 0 then
                  x * (simplexOriginEdge (f₀ ≫ α) σ i)⁻¹
                else x * (simplexOriginEdge (f₀ ≫ α) σ i)⁻¹ *
                  (homotopyVertexLabel Hα (simplexVertex (A.map θ σ) 0))⁻¹) =
                (if stdSimplex.asOrderHom τ 0 = 0 then x
                 else x * (homotopyVertexLabel Hα (simplexVertex σ 0))⁻¹) *
                  (simplexOriginEdge α (H.h.app n (σ, τ)) i)⁻¹
              rw [hτi, hv]
              have hEdge : simplexOriginEdge α (H.h.app n (σ, τ)) i =
                  simplexOriginEdge Hα.h (simplexEdge0 σ i, simplexEdge0 τ i) 1 := by
                let θ0 : ⦋1⦌ ⟶ n.unop := SimplexCategory.Hom.mk
                  ⟨fun k : Fin 2 ↦ if k = 0 then 0 else i, by
                    intro a b hab
                    fin_cases a <;> fin_cases b
                    · exact le_rfl
                    · exact Fin.zero_le _
                    · exact absurd hab (by decide)
                    · exact le_rfl⟩
                have h1 : simplexOriginEdge α (H.h.app n (σ, τ)) i =
                    simplexOriginEdge (H.h ≫ α) (σ, τ) i := rfl
                rw [h1]
                have h2 := simplexOriginEdge_map (S := A ⊗ Δ[1]) (H.h ≫ α) θ0 (σ, τ) 1
                have h0 : simplexOriginEdge (H.h ≫ α) (σ, τ) 0 = 1 :=
                  simplexOriginEdge_zero (H.h ≫ α) (σ, τ)
                have hθ0 : θ0.toOrderHom 0 = 0 := rfl
                have hθ1 : θ0.toOrderHom 1 = i := rfl
                rw [hθ0, hθ1, h0, mul_one] at h2
                exact h2.symm
              rw [hEdge]
              by_cases h0 : stdSimplex.asOrderHom τ 0 = 0
              · by_cases hi : stdSimplex.asOrderHom τ i = 0
                · simp only [h0, hi, ↓reduceIte]
                  have hτ0 : simplexEdge0 τ i = ((SSet.ι₀ (X := A)).app (op ⦋1⦌) (simplexEdge0 σ i)).2 := by
                    apply stdSimplex.objEquiv.injective
                    ext k
                    fin_cases k
                    · exact congrArg Fin.val h0
                    · exact congrArg Fin.val hi
                  have hα0 : simplexOriginEdge Hα.h (simplexEdge0 σ i, simplexEdge0 τ i) 1 =
                      simplexOriginEdge (f₀ ≫ α) σ i := by
                    rw [hτ0]
                    have hH0 : SSet.ι₀ ≫ Hα.h = f₀ ≫ α := Hα.h₀
                    change simplexOriginEdge (SSet.ι₀ ≫ Hα.h) (simplexEdge0 σ i) 1 = _
                    rw [hH0, simplexOriginEdge_simplexEdge0]
                  rw [hα0]
                · simp only [h0, hi, ↓reduceIte]
                  have hτ1 : stdSimplex.asOrderHom τ i = 1 := by
                    have hne : (stdSimplex.asOrderHom τ i).val ≠ 0 := fun h ↦ hi (Fin.ext h)
                    have hlt : (stdSimplex.asOrderHom τ i).val < 2 := (stdSimplex.asOrderHom τ i).isLt
                    exact Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero hne) hlt)
                  have hτid : simplexEdge0 τ i = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
                    apply stdSimplex.objEquiv.injective
                    ext k
                    fin_cases k
                    · exact congrArg Fin.val h0
                    · exact congrArg Fin.val hτ1
                  let e := simplexEdge0 σ i
                  let σL : (A ⊗ Δ[1]) _⦋2⦌ :=
                    (A.σ 1 e, stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
                  have hdiagL : (A ⊗ Δ[1]).δ 1 σL = (e, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
                    apply Prod.ext
                    · exact congrArg (fun f : A _⦋1⦌ ⟶ A _⦋1⦌ ↦ f e) (A.δ_comp_σ_self (i := (1 : Fin 2)))
                    · apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl
                  have hL2 : (A ⊗ Δ[1]).δ 2 σL = (e, ((SSet.ι₀ (X := A)).app (op ⦋1⦌) e).2) := by
                    apply Prod.ext
                    · exact congrArg (fun f : A _⦋1⦌ ⟶ A _⦋1⦌ ↦ f e) (A.δ_comp_σ_succ (i := (1 : Fin 2)))
                    · apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl
                  have hL0 : (A ⊗ Δ[1]).δ 0 σL =
                      (A.σ 0 (A.δ 0 e), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
                    apply Prod.ext
                    · exact congrArg (fun f : A _⦋1⦌ ⟶ A _⦋1⦌ ↦ f e)
                        (A.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp))
                    · apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl
                  have htri : simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 0 σL) 1 *
                      simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 2 σL) 1 =
                      simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 1 σL) 1 := by
                    let c : ComposableArrows (SingleObj G) 2 := Hα.h.app (op ⦋2⦌) σL
                    have hd0 : simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 0 σL) 1 = c.map' 1 2 := by
                      unfold simplexOriginEdge; rw [SSet.δ_naturality_apply]; rfl
                    have hd2 : simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 2 σL) 1 = c.map' 0 1 := by
                      unfold simplexOriginEdge; rw [SSet.δ_naturality_apply]; rfl
                    have hd1 : simplexOriginEdge Hα.h ((A ⊗ Δ[1]).δ 1 σL) 1 = c.map' 0 2 := by
                      unfold simplexOriginEdge; rw [SSet.δ_naturality_apply]; rfl
                    rw [hd0, hd2, hd1]; exact (c.map'_comp 0 1 2).symm
                  rw [hL0, hL2, hdiagL] at htri
                  have hα0 : simplexOriginEdge Hα.h (e, ((SSet.ι₀ (X := A)).app (op ⦋1⦌) e).2) 1 =
                      simplexOriginEdge (f₀ ≫ α) σ i := by
                    have hH0 : SSet.ι₀ ≫ Hα.h = f₀ ≫ α := Hα.h₀
                    change simplexOriginEdge (SSet.ι₀ ≫ Hα.h) e 1 = _
                    rw [hH0, simplexOriginEdge_simplexEdge0]
                  rw [hτid, ← htri, hα0, simplexEdge0_δ0, mul_inv_rev, mul_assoc]
                  rfl
              · have h01 : stdSimplex.asOrderHom τ 0 = 1 := by
                  have hne : (stdSimplex.asOrderHom τ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
                  have hlt : (stdSimplex.asOrderHom τ 0).val < 2 := (stdSimplex.asOrderHom τ 0).isLt
                  exact Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero hne) hlt)
                have hi1 : stdSimplex.asOrderHom τ i = 1 := by
                  have hle : stdSimplex.asOrderHom τ 0 ≤ stdSimplex.asOrderHom τ i :=
                    (stdSimplex.asOrderHom τ).monotone (Fin.zero_le i)
                  rw [h01] at hle
                  exact le_antisymm (Fin.le_last _) hle
                have hi : ¬ stdSimplex.asOrderHom τ i = 0 := by rw [hi1]; decide
                simp only [h0, hi, ↓reduceIte]
                have hτ1 : simplexEdge0 τ i = ((SSet.ι₁ (X := A)).app (op ⦋1⦌) (simplexEdge0 σ i)).2 := by
                  apply stdSimplex.objEquiv.injective
                  ext k
                  fin_cases k
                  · exact congrArg Fin.val h01
                  · exact congrArg Fin.val hi1
                have hα1 : simplexOriginEdge Hα.h (simplexEdge0 σ i, simplexEdge0 τ i) 1 =
                    simplexOriginEdge (f₁ ≫ α) σ i := by
                  rw [hτ1]
                  change simplexOriginEdge (SSet.ι₁ ≫ Hα.h) (simplexEdge0 σ i) 1 = _
                  rw [Hα.h₁, simplexOriginEdge_simplexEdge0]
                rw [hα1]
                have hsq := homotopyVertexLabel_square Hα (simplexEdge0 σ i)
                rw [simplexEdge0_δ0, simplexEdge0_δ1, simplexOriginEdge_simplexEdge0,
                  simplexOriginEdge_simplexEdge0] at hsq
                have hinv : (simplexOriginEdge (f₀ ≫ α) σ i)⁻¹ *
                    (homotopyVertexLabel Hα (simplexVertex σ i))⁻¹ =
                    (homotopyVertexLabel Hα (simplexVertex σ 0))⁻¹ *
                      (simplexOriginEdge (f₁ ≫ α) σ i)⁻¹ := by
                  rw [← mul_inv_rev, ← mul_inv_rev, hsq]
                rw [mul_assoc, hinv, ← mul_assoc] }
      h₀ := by
        ext n ⟨σ, x⟩
        apply Prod.ext
        · exact congrArg (fun φ : A.obj n ⟶ B.obj n ↦ φ σ) (NatTrans.congr_app H.h₀ n)
        · change (if (0 : Fin 2) = 0 then x
                  else x * (homotopyVertexLabel Hα (simplexVertex σ 0))⁻¹) = x
          simp
      h₁ := by
        ext n ⟨σ, x⟩
        apply Prod.ext
        · exact congrArg (fun φ : A.obj n ⟶ B.obj n ↦ φ σ) (NatTrans.congr_app H.h₁ n)
        · change (if (1 : Fin 2) = 0 then x
                  else x * (homotopyVertexLabel Hα (simplexVertex σ 0))⁻¹) =
            x * (homotopyVertexLabel Hα (simplexVertex σ 0))⁻¹
          simp
      rel := by
        ext m ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }

/-- If `f : A ⟶ B` has a simplicial homotopy inverse, then `simplicialCover.map f α` induces a
quasi-isomorphism on simplicial chain complexes with coefficients in any abelian group `R`. -/
theorem quasiIso_chainComplexMap_of_homotopyEquiv (R : AddCommGrpCat.{u})
    {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A}
    (Hfg : SSet.Homotopy (f ≫ g) (𝟙 A)) (Hgf : SSet.Homotopy (g ≫ f) (𝟙 B))
    (α : B ⟶ BG G) :
    QuasiIso (SSet.chainComplexMap (map f α) R) := by
  rw [quasiIso_iff]
  intro d
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hvu : SSet.homologyMap (map g (f ≫ α)) R d ≫ SSet.homologyMap (map f α) R d =
      SSet.homologyMap (homotopyIso (homotopyPostcomp Hgf α)).hom R d := by
    rw [← SSet.homologyMap_comp, ← map_comp]
    have hH := (liftHomotopy α Hgf).congr_homologyMap R d
    simp only [map_id] at hH
    exact hH
  have hwv : SSet.homologyMap (map f (g ≫ f ≫ α)) R d ≫ SSet.homologyMap (map g (f ≫ α)) R d =
      SSet.homologyMap (homotopyIso (homotopyPostcomp Hfg (f ≫ α))).hom R d := by
    rw [← SSet.homologyMap_comp, ← map_comp]
    have hH := (liftHomotopy (f ≫ α) Hfg).congr_homologyMap R d
    simp only [map_id] at hH
    exact hH
  have hi2 : IsIso (SSet.homologyMap (homotopyIso (homotopyPostcomp Hgf α)).hom R d) :=
    (SSet.homologyFunctor R d).map_isIso (homotopyIso (homotopyPostcomp Hgf α)).hom
  have hi1 : IsIso (SSet.homologyMap (homotopyIso (homotopyPostcomp Hfg (f ≫ α))).hom R d) :=
    (SSet.homologyFunctor R d).map_isIso (homotopyIso (homotopyPostcomp Hfg (f ≫ α))).hom
  -- From `w ≫ v = e1` (iso) and `v ≫ u = e2` (iso), `v` is both split mono and split epi, hence iso,
  -- and therefore `u` is iso!
  have hAux : ∀ {P Q S T : AddCommGrpCat.{u}} (w : S ⟶ P) (v : P ⟶ Q) (u : Q ⟶ T)
      (e1 : S ⟶ Q) (e2 : P ⟶ T), w ≫ v = e1 → v ≫ u = e2 → IsIso e1 → IsIso e2 → IsIso u := by
    intro P Q S T w v u e1 e2 hwv' hvu' _ _
    have hv_iso : IsIso v := by
      let r : Q ⟶ P := inv e1 ≫ w
      let l : Q ⟶ P := u ≫ inv e2
      have hr : r ≫ v = 𝟙 Q := by dsimp [r]; rw [Category.assoc, hwv', IsIso.inv_hom_id]
      have hl : v ≫ l = 𝟙 P := by dsimp [l]; rw [← Category.assoc, hvu', IsIso.hom_inv_id]
      have heq : r = l := by
        calc r = r ≫ (v ≫ l) := by rw [hl, Category.comp_id]
          _ = (r ≫ v) ≫ l := (Category.assoc _ _ _).symm
          _ = l := by rw [hr, Category.id_comp]
      exact ⟨⟨l, hl, heq ▸ hr⟩⟩
    rw [← hvu'] at *
    exact IsIso.of_isIso_comp_left v u
  exact hAux _ _ _ _ _ hwv hvu hi1 hi2

/-- Every geometric weak equivalence `f : K ⟶ X` into a Kan complex `X` lifts along
`simplicialCover` to a quasi-isomorphism on simplicial chain complexes. -/
theorem quasiIso_chainComplexMap_of_geometric (R : AddCommGrpCat.{u})
    {K X : SSet.{u}} [X.KanComplex] {f : K ⟶ X}
    (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG G) :
    QuasiIso (SSet.chainComplexMap (map f α) R) := by
  let RK := kanReplacement.obj K
  let η : K ⟶ RK := kanReplacementUnit.app K
  have hη : SSet.anodyneExtensions η := anodyneExtensions_kanReplacementUnit K
  have hRK : RK.KanComplex := kanComplex_kanReplacement K
  have sq : CommSq f η (terminal.from X) (terminal.from RK) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hlift := (hη (terminal.from X) (HomotopicalAlgebra.mem_fibrations _)).sq_hasLift sq
  let f' : RK ⟶ X := hlift.exists_lift.some.l
  have hf' : η ≫ f' = f := hlift.exists_lift.some.fac_left
  have hf'_geo : simplicialGeometricWeakEquivalences f' := by
    have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact simplicialGeometricWeakEquivalences.of_precomp η f'
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions hη) (hf'.symm ▸ hf)
  have hf'_iso : IsIso (toKanHomotopyCategory.map f') :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f').1 hf'_geo
  have hInv : HasSimplicialHomotopyInverse (A := RK) (B := X) f' := by
    rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := ⟨RK, hRK⟩) (Y := ⟨X, inferInstance⟩) f']
    let eRK : (⟨RK, hRK⟩ : KanHomotopyCategory.{u}) ≅ toKanHomotopyCategory.obj RK :=
      @asIso _ _ _ _ (classOf (X := ⟨RK, hRK⟩) (Y := replacementClassObj RK)
        (kanReplacementUnit.app RK))
        ((isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
          (hasSimplicialHomotopyInverse_kanReplacementUnit RK))
    let eX : (⟨X, inferInstance⟩ : KanHomotopyCategory.{u}) ≅ toKanHomotopyCategory.obj X :=
      @asIso _ _ _ _ (classOf (X := ⟨X, inferInstance⟩) (Y := replacementClassObj X)
        (kanReplacementUnit.app X))
        ((isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
          (hasSimplicialHomotopyInverse_kanReplacementUnit X))
    have hnat : classOf (X := ⟨RK, hRK⟩) (Y := ⟨X, inferInstance⟩) f' ≫ eX.hom =
        eRK.hom ≫ toKanHomotopyCategory.map f' := by
      exact congrArg (classOf (X := ⟨RK, hRK⟩) (Y := replacementClassObj X))
        (kanReplacementUnit.naturality f')
    have hEq : classOf (X := ⟨RK, hRK⟩) (Y := ⟨X, inferInstance⟩) f' =
        eRK.hom ≫ toKanHomotopyCategory.map f' ≫ eX.inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, eX.hom_inv_id, Category.comp_id]
    rw [hEq]
    infer_instance
  obtain ⟨g', ⟨Hfg⟩, ⟨Hgf⟩⟩ := hInv
  have q1 : QuasiIso (SSet.chainComplexMap (map η (f' ≫ α)) R) :=
    quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_map hη (f' ≫ α))
  have q2 : QuasiIso (SSet.chainComplexMap (map f' α) R) :=
    quasiIso_chainComplexMap_of_homotopyEquiv R Hfg Hgf α
  have heq_α : f ≫ α = η ≫ f' ≫ α := by rw [← hf', Category.assoc]
  let eDom : simplicialCover (f ≫ α) ≅ simplicialCover (η ≫ f' ≫ α) :=
    { hom := { app := fun _ ↦ TypeCat.ofHom id
               naturality := fun _ _ θ ↦ by
                 ext ⟨σ, x⟩
                 refine Prod.ext rfl ?_
                 change x * (simplexOriginEdge (f ≫ α) σ (θ.unop.toOrderHom 0))⁻¹ =
                   x * (simplexOriginEdge (η ≫ f' ≫ α) σ (θ.unop.toOrderHom 0))⁻¹
                 rw [heq_α] }
      inv := { app := fun _ ↦ TypeCat.ofHom id
               naturality := fun _ _ θ ↦ by
                 ext ⟨σ, x⟩
                 refine Prod.ext rfl ?_
                 change x * (simplexOriginEdge (η ≫ f' ≫ α) σ (θ.unop.toOrderHom 0))⁻¹ =
                   x * (simplexOriginEdge (f ≫ α) σ (θ.unop.toOrderHom 0))⁻¹
                 rw [heq_α] }
      hom_inv_id := by ext _ ⟨_, _⟩; rfl
      inv_hom_id := by ext _ ⟨_, _⟩; rfl }
  have hcomp : map f α = eDom.hom ≫ map η (f' ≫ α) ≫ map f' α := by
    ext n ⟨σ, x⟩
    refine Prod.ext ?_ rfl
    exact congrArg (fun φ : K.obj n ⟶ X.obj n ↦ φ σ) (NatTrans.congr_app hf'.symm n)
  rw [hcomp]
  change QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map
    (eDom.hom ≫ map η (f' ≫ α) ≫ map f' α))
  rw [Functor.map_comp, Functor.map_comp]
  have : IsIso eDom.hom := Iso.isIso_hom eDom
  have : IsIso (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map eDom.hom) :=
    Functor.map_isIso _ eDom.hom
  have : QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map eDom.hom) :=
    inferInstance
  have : QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map (map η (f' ≫ α))) := q1
  have : QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map (map f' α)) := q2
  infer_instance

end simplicialCover

end SimplicialCover

/-! ### Part 4: Equivariant `ℤ[G]`-module chain complexes and Wall's obstruction theorem -/

section CoverModuleComplex

variable {G : Type u} [Group G]

/-- The lifted coefficient group `ULift.{u} ℤ` in `AddCommGrpCat.{u}`. -/
private abbrev coeffInt : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- Upgrade an abelian group `M` equipped with a left `G`-action by group homomorphisms to a
`MonoidAlgebra ℤ G`-module with the same underlying `AddCommGroup`. -/
@[instance_reducible]
private def moduleOfGroupAction (M : AddCommGrpCat.{u})
    (act : G → (M ⟶ M)) (h1 : act 1 = 𝟙 M) (hmul : ∀ g h, act (g * h) = act h ≫ act g) :
    Module (MonoidAlgebra ℤ G) M :=
  let φ : G →* Module.End ℤ M :=
    { toFun := fun g ↦ (act g).hom.toIntLinearMap
      map_one' := by ext x; exact congrArg (fun f : M ⟶ M ↦ f x) h1
      map_mul' := fun g h ↦ by ext x; exact congrArg (fun f : M ⟶ M ↦ f x) (hmul g h) }
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) G φ).toRingHom

private lemma moduleOfGroupAction_of_smul (M : AddCommGrpCat.{u})
    (act : G → (M ⟶ M)) (h1 : act 1 = 𝟙 M) (hmul : ∀ g h, act (g * h) = act h ≫ act g)
    (g : G) (x : M) :
    @HSMul.hSMul (MonoidAlgebra ℤ G) M M
      (@instHSMul _ _ (moduleOfGroupAction M act h1 hmul).toSMul)
      (MonoidAlgebra.of ℤ G g) x = (act g) x := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ M) G _ (MonoidAlgebra.of ℤ G g)) x = (act g) x
  rw [MonoidAlgebra.lift_of]
  rfl

private lemma moduleOfGroupAction_smul_int (M : AddCommGrpCat.{u})
    (act : G → (M ⟶ M)) (h1 : act 1 = 𝟙 M) (hmul : ∀ g h, act (g * h) = act h ≫ act g)
    (a : ℤ) (r : MonoidAlgebra ℤ G) (x : M) :
    @HSMul.hSMul (MonoidAlgebra ℤ G) M M
      (@instHSMul _ _ (moduleOfGroupAction M act h1 hmul).toSMul)
      (a • r) x =
    a • @HSMul.hSMul (MonoidAlgebra ℤ G) M M
      (@instHSMul _ _ (moduleOfGroupAction M act h1 hmul).toSMul) r x := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ M) G _ (a • r)) x =
    a • (MonoidAlgebra.lift ℤ (Module.End ℤ M) G _ r) x
  rw [map_smul]
  rfl

/-- Upgrade a `G`-equivariant chain complex of abelian groups to a chain complex of
`MonoidAlgebra ℤ G`-modules whose underlying abelian group complex is definitionally `C`. -/
private def liftChainComplex (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (act : G → (C ⟶ C)) (h1 : act 1 = 𝟙 C) (hmul : ∀ g h, act (g * h) = act h ≫ act g) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ where
  X n :=
    @ModuleCat.of (MonoidAlgebra ℤ G) _ (C.X n) (inferInstance)
      (moduleOfGroupAction (C.X n) (fun g ↦ (act g).f n)
        (by rw [h1]; rfl) (fun g h ↦ by rw [hmul]; rfl))
  d i j := by
    letI : Module (MonoidAlgebra ℤ G) (C.X i) :=
      moduleOfGroupAction (C.X i) (fun g ↦ (act g).f i)
        (by rw [h1]; rfl) (fun g h ↦ by rw [hmul]; rfl)
    letI : Module (MonoidAlgebra ℤ G) (C.X j) :=
      moduleOfGroupAction (C.X j) (fun g ↦ (act g).f j)
        (by rw [h1]; rfl) (fun g h ↦ by rw [hmul]; rfl)
    exact ModuleCat.ofHom
      { toFun := (C.d i j).hom
        map_add' := map_add (C.d i j).hom
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply]
          induction r using MonoidAlgebra.induction_on with
          | of g =>
            rw [moduleOfGroupAction_of_smul, moduleOfGroupAction_of_smul]
            exact congrArg (fun f : C.X i ⟶ C.X j ↦ f x) ((act g).comm i j)
          | add r₁ r₂ ih₁ ih₂ =>
            rw [add_smul, map_add, ih₁, ih₂, add_smul]
          | smul a r ih =>
            rw [moduleOfGroupAction_smul_int, moduleOfGroupAction_smul_int, map_zsmul, ih] }
  shape i j hij := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : C.X i ⟶ C.X j ↦ f x) (C.shape i j hij)
  d_comp_d' i j k _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : C.X i ⟶ C.X k ↦ f x) (C.d_comp_d i j k)

/-- Upgrade a `G`-equivariant chain map to a morphism of `MonoidAlgebra ℤ G`-module chain
complexes. -/
private def liftChainMap {C D : ChainComplex AddCommGrpCat.{u} ℕ}
    {actC : G → (C ⟶ C)} {hC1 : actC 1 = 𝟙 C} {hCmul : ∀ g h, actC (g * h) = actC h ≫ actC g}
    {actD : G → (D ⟶ D)} {hD1 : actD 1 = 𝟙 D} {hDmul : ∀ g h, actD (g * h) = actD h ≫ actD g}
    (φ : C ⟶ D) (hφ : ∀ g, actC g ≫ φ = φ ≫ actD g) :
    liftChainComplex C actC hC1 hCmul ⟶ liftChainComplex D actD hD1 hDmul where
  f n := by
    letI : Module (MonoidAlgebra ℤ G) (C.X n) :=
      moduleOfGroupAction (C.X n) (fun g ↦ (actC g).f n)
        (by rw [hC1]; rfl) (fun g h ↦ by rw [hCmul]; rfl)
    letI : Module (MonoidAlgebra ℤ G) (D.X n) :=
      moduleOfGroupAction (D.X n) (fun g ↦ (actD g).f n)
        (by rw [hD1]; rfl) (fun g h ↦ by rw [hDmul]; rfl)
    exact ModuleCat.ofHom
      { toFun := (φ.f n).hom
        map_add' := map_add (φ.f n).hom
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply]
          induction r using MonoidAlgebra.induction_on with
          | of g =>
            rw [moduleOfGroupAction_of_smul, moduleOfGroupAction_of_smul]
            exact congrArg (fun f : C.X n ⟶ D.X n ↦ f x)
              (congrArg (fun ψ : C ⟶ D ↦ ψ.f n) (hφ g))
          | add r₁ r₂ ih₁ ih₂ =>
            rw [add_smul, map_add, ih₁, ih₂, add_smul]
          | smul a r ih =>
            rw [moduleOfGroupAction_smul_int, moduleOfGroupAction_smul_int, map_zsmul, ih] }
  comm' i j hij := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : C.X i ⟶ D.X j ↦ f x) (φ.comm i j)

/-- A lifted chain map is a quasi-isomorphism in `ModuleCat (MonoidAlgebra ℤ G)` if and only if
the underlying chain map in `AddCommGrpCat` is a quasi-isomorphism. -/
private lemma quasiIso_liftChainMap_iff {C D : ChainComplex AddCommGrpCat.{u} ℕ}
    (actC : G → (C ⟶ C)) (hC1 : actC 1 = 𝟙 C) (hCmul : ∀ g h, actC (g * h) = actC h ≫ actC g)
    (actD : G → (D ⟶ D)) (hD1 : actD 1 = 𝟙 D) (hDmul : ∀ g h, actD (g * h) = actD h ≫ actD g)
    (φ : C ⟶ D) (hφ : ∀ g, actC g ≫ φ = φ ≫ actD g) :
    QuasiIso (liftChainMap (hC1 := hC1) (hCmul := hCmul) (hD1 := hD1) (hDmul := hDmul) φ hφ) ↔
      QuasiIso φ := by
  let U := forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (liftChainMap (hC1 := hC1) (hCmul := hCmul) (hD1 := hD1) (hDmul := hDmul) φ hφ) U]
  let eC : (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj (liftChainComplex C actC hC1 hCmul) ≅ C :=
    HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl _) (fun i j _ ↦ by
      ext x; rfl)
  let eD : (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj (liftChainComplex D actD hD1 hDmul) ≅ D :=
    HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl _) (fun i j _ ↦ by
      ext x; rfl)
  have hsq : (U.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (liftChainMap (hC1 := hC1) (hCmul := hCmul) (hD1 := hD1) (hDmul := hDmul) φ hφ) =
      eC.hom ≫ φ ≫ eD.inv := by
    ext n x
    rfl
  rw [hsq]
  exact ⟨fun h ↦ by
    have : QuasiIso (eC.inv ≫ (eC.hom ≫ φ ≫ eD.inv) ≫ eD.hom) := inferInstance
    simpa [Category.assoc] using this, fun _ ↦ inferInstance⟩

/-- The `ℤ[G]`-module simplicial chain complex of `simplicialCover α`. -/
def coverChainComplex {S : SSet.{u}} (α : S ⟶ BG G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  liftChainComplex ((simplicialCover α).chainComplex coeffInt.{u})
    (fun g ↦ SSet.chainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u})
    (by simp [simplicialCover.mulLeft_one])
    (fun g h ↦ by simp [simplicialCover.mulLeft_mul])

/-- The `ℤ[G]`-module normalized chain complex of `simplicialCover α`. -/
def coverNormalizedChainComplex {S : SSet.{u}} (α : S ⟶ BG G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  liftChainComplex ((simplicialCover α).normalizedChainComplex coeffInt.{u})
    (fun g ↦ SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u})
    (by simp [simplicialCover.mulLeft_one, SSet.normalizedChainComplexMap])
    (fun g h ↦ by
      rw [simplicialCover.mulLeft_mul]
      exact ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp _ _))

/-- The `ℤ[G]`-linear chain map `coverChainComplex (f ≫ α) ⟶ coverChainComplex α`. -/
def coverChainComplexMap {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G) :
    coverChainComplex (f ≫ α) ⟶ coverChainComplex α :=
  liftChainMap (SSet.chainComplexMap (simplicialCover.map f α) coeffInt.{u}) (fun g ↦ by
    rw [← Functor.map_comp, ← Functor.map_comp, simplicialCover.mulLeft_map])

/-- The `ℤ[G]`-linear chain map `coverNormalizedChainComplex (f ≫ α) ⟶
coverNormalizedChainComplex α`. -/
def coverNormalizedChainComplexMap {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G) :
    coverNormalizedChainComplex (f ≫ α) ⟶ coverNormalizedChainComplex α :=
  liftChainMap (SSet.normalizedChainComplexMap (simplicialCover.map f α) coeffInt.{u}) (fun g ↦ by
    change ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) ≫
      ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) =
      ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) ≫
      ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _)
    rw [← Functor.map_comp, simplicialCover.mulLeft_map, Functor.map_comp])

/-- The `ℤ[G]`-linear projection `coverChainComplex α ⟶ coverNormalizedChainComplex α`. -/
def coverToNormalized {S : SSet.{u}} (α : S ⟶ BG G) :
    coverChainComplex α ⟶ coverNormalizedChainComplex α :=
  liftChainMap ((simplicialCover α).toNormalizedChainComplex coeffInt.{u}) (fun g ↦ by
    exact ((SSet.toNormalizedChainComplexNatTrans coeffInt.{u}).naturality
      (simplicialCover.mulLeft α g)))

/-- The `ℤ[G]`-linear section `coverNormalizedChainComplex α ⟶ coverChainComplex α`. -/
def coverFromNormalized {S : SSet.{u}} (α : S ⟶ BG G) :
    coverNormalizedChainComplex α ⟶ coverChainComplex α :=
  liftChainMap ((simplicialCover α).fromNormalizedChainComplex coeffInt.{u}) (fun g ↦ by
    change SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u} ≫
      (simplicialCover α).fromNormalizedChainComplex coeffInt.{u} =
      (simplicialCover α).fromNormalizedChainComplex coeffInt.{u} ≫
      SSet.chainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}
    simp only [SSet.normalizedChainComplexMap, Category.assoc,
      SSet.toNormalizedChainComplex_fromNormalizedChainComplex]
    have hP : (simplicialCover α).fromNormalizedChainComplex coeffInt.{u} ≫
        AlgebraicTopology.DoldKan.PInfty =
        (simplicialCover α).fromNormalizedChainComplex coeffInt.{u} := by
      rw [← SSet.toNormalizedChainComplex_fromNormalizedChainComplex, ← Category.assoc,
        SSet.fromNormalizedChainComplex_toNormalizedChainComplex, Category.id_comp]
    rw [SSet.chainComplexMap_PInfty, ← Category.assoc, hP])

/-- Lift a deck-equivariant component of a chain homotopy to a group-ring-linear morphism. -/
private def liftChainHomotopyComponent {C D : ChainComplex AddCommGrpCat.{u} ℕ}
    {actC : G → (C ⟶ C)} {hC1 : actC 1 = 𝟙 C} {hCmul : ∀ g h, actC (g * h) = actC h ≫ actC g}
    {actD : G → (D ⟶ D)} {hD1 : actD 1 = 𝟙 D} {hDmul : ∀ g h, actD (g * h) = actD h ≫ actD g}
    {i j : ℕ} (k : C.X i ⟶ D.X j)
    (hk : ∀ g, (actC g).f i ≫ k = k ≫ (actD g).f j) :
    (liftChainComplex C actC hC1 hCmul).X i ⟶ (liftChainComplex D actD hD1 hDmul).X j := by
  letI : Module (MonoidAlgebra ℤ G) (C.X i) :=
    moduleOfGroupAction (C.X i) (fun g ↦ (actC g).f i)
      (by rw [hC1]; rfl) (fun g h ↦ by rw [hCmul]; rfl)
  letI : Module (MonoidAlgebra ℤ G) (D.X j) :=
    moduleOfGroupAction (D.X j) (fun g ↦ (actD g).f j)
      (by rw [hD1]; rfl) (fun g h ↦ by rw [hDmul]; rfl)
  exact ModuleCat.ofHom
    { toFun := k.hom
      map_add' := map_add k.hom
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [moduleOfGroupAction_of_smul, moduleOfGroupAction_of_smul]
          exact congrArg (fun f : C.X i ⟶ D.X j ↦ f x) (hk g)
        | add r₁ r₂ ih₁ ih₂ =>
          rw [add_smul, map_add, ih₁, ih₂, add_smul]
        | smul a r ih =>
          rw [moduleOfGroupAction_smul_int, moduleOfGroupAction_smul_int, map_zsmul, ih] }

open AlgebraicTopology AlgebraicTopology.DoldKan CategoryTheory.Preadditive in
/-- The finite-step Dold–Kan homotopy commutes degree by degree with simplicial maps. -/
private lemma normalizationHomotopyStage_naturality
    {A : Type*} [Category* A] [Preadditive A] {X Y : SimplicialObject A}
    (f : X ⟶ Y) (q i j : ℕ) :
    (AlternatingFaceMapComplex.map f).f i ≫ (homotopyPToId Y q).hom i j =
      (homotopyPToId X q).hom i j ≫ (AlternatingFaceMapComplex.map f).f j := by
  induction q with
  | zero => simp [homotopyPToId, Homotopy.refl]
  | succ q ih =>
    simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
      Homotopy.add_hom, Homotopy.compLeft_hom, zero_add, add_zero, comp_add, add_comp]
    rw [ih]
    have hP : (AlternatingFaceMapComplex.map f).f i ≫ (P q).f i =
        (P q).f i ≫ (AlternatingFaceMapComplex.map f).f i :=
      P_f_naturality q i f
    have hstep : (AlternatingFaceMapComplex.map f).f i ≫ (homotopyHσToZero q).hom i j =
        (homotopyHσToZero q).hom i j ≫ (AlternatingFaceMapComplex.map f).f j := by
      by_cases hij : (ComplexShape.down ℕ).Rel j i
      · simpa only [homotopyHσToZero, Homotopy.nullHomotopy'_hom, dite_eq_left hij,
          AlternatingFaceMapComplex.map_f] using hσ'_naturality q i j hij f
      · simp only [(homotopyHσToZero (X := X) q).zero i j hij,
          (homotopyHσToZero (X := Y) q).zero i j hij, Limits.comp_zero, Limits.zero_comp]
    rw [← Category.assoc, hP, Category.assoc, hstep, ← Category.assoc]

open AlgebraicTopology AlgebraicTopology.DoldKan in
/-- Normalization of the simplicial cover is a chain homotopy equivalence over `ℤ[G]`.
The forward map and inverse are the established projection and section. -/
def coverNormalizationHomotopyEquiv {S : SSet.{u}} (α : S ⟶ BG G) :
    HomotopyEquiv (coverChainComplex α) (coverNormalizedChainComplex α) where
  hom := coverToNormalized α
  inv := coverFromNormalized α
  homotopyHomInvId := by
    let E := simplicialCover α
    let L := (SimplicialObject.whiskering _ _).obj (sigmaConst.obj coeffInt.{u})
    let C := E.chainComplex coeffInt.{u}
    let H := homotopyPInftyToId (L.obj E)
    let act (g : G) := SSet.chainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}
    have h1 : act 1 = 𝟙 C := by simp [act, E, C, simplicialCover.mulLeft_one]
    have hmul : ∀ g h, act (g * h) = act h ≫ act g := by
      intro g h
      simp [act, simplicialCover.mulLeft_mul]
    have hH (g : G) (i j : ℕ) : (act g).f i ≫ H.hom i j = H.hom i j ≫ (act g).f j :=
      normalizationHomotopyStage_naturality (L.map (simplicialCover.mulLeft α g)) (j + 1) i j
    let hom (i j : ℕ) : (coverChainComplex α).X i ⟶ (coverChainComplex α).X j :=
      liftChainHomotopyComponent (hC1 := h1) (hCmul := hmul) (hD1 := h1) (hDmul := hmul)
        (H.hom i j) (fun g ↦ hH g i j)
    refine { hom := hom, zero := ?_, comm := ?_ }
    · intro i j hij
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun f : C.X i ⟶ C.X j ↦ f x) (H.zero i j hij)
    · intro i
      have hprojection := congrArg (fun f : C ⟶ C ↦ f.f i)
        (SSet.toNormalizedChainComplex_fromNormalizedChainComplex E coeffInt.{u})
      have hcomm := hprojection.trans (H.comm i)
      apply ConcreteCategory.hom_ext
      intro x
      cases i with
      | zero =>
        simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hcomm ⊢
        exact congrArg (fun f : C.X 0 ⟶ C.X 0 ↦ f x) hcomm
      | succ i =>
        simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm ⊢
        exact congrArg (fun f : C.X (i + 1) ⟶ C.X (i + 1) ↦ f x) hcomm
  homotopyInvHomId := .ofEq (by
    ext n x
    exact congrArg (fun f ↦ f.f n x)
      (SSet.fromNormalizedChainComplex_toNormalizedChainComplex (simplicialCover α) coeffInt.{u}))

@[simp]
theorem coverNormalizationHomotopyEquiv_hom {S : SSet.{u}} (α : S ⟶ BG G) :
    (coverNormalizationHomotopyEquiv α).hom = coverToNormalized α := by
  rw [coverNormalizationHomotopyEquiv]

@[simp]
theorem coverNormalizationHomotopyEquiv_inv {S : SSet.{u}} (α : S ⟶ BG G) :
    (coverNormalizationHomotopyEquiv α).inv = coverFromNormalized α := by
  rw [coverNormalizationHomotopyEquiv]

instance quasiIso_coverToNormalized {S : SSet.{u}} (α : S ⟶ BG G) :
    QuasiIso (coverToNormalized α) :=
  (quasiIso_liftChainMap_iff _ _ _ _ _ _ _ _).2 inferInstance

instance quasiIso_coverFromNormalized {S : SSet.{u}} (α : S ⟶ BG G) :
    QuasiIso (coverFromNormalized α) :=
  (quasiIso_liftChainMap_iff _ _ _ _ _ _ _ _).2 inferInstance

/-- Every geometric weak equivalence `f : K ⟶ X` into a Kan complex `X` induces a `ℤ[G]`-linear
quasi-isomorphism `coverChainComplex (f ≫ α) ⟶ coverChainComplex α`. -/
theorem quasiIso_coverChainComplexMap_of_geometric {K X : SSet.{u}} [X.KanComplex]
    {f : K ⟶ X} (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG G) :
    QuasiIso (coverChainComplexMap f α) :=
  (quasiIso_liftChainMap_iff _ _ _ _ _ _ _ _).2
    (simplicialCover.quasiIso_chainComplexMap_of_geometric coeffInt.{u} hf α)

private def coverNormalizedChainComplex_degreeEquivData {S : SSet.{u}}
    (α : S ⟶ BG G) (n : ℕ) :
    { e : (coverNormalizedChainComplex α).X n ≃ₗ[MonoidAlgebra ℤ G]
        (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) //
      ∀ (p : (simplicialCover α).nonDegenerate n) (z : coeffInt.{u}),
        e ((simplicialCover α).ιNormalizedChainComplex (R := coeffInt.{u}) p.val z) =
          Finsupp.single ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩
            (MonoidAlgebra.single p.1.2 z.down) } := by
  classical
  let E := simplicialCover α
  let M : AddCommGrpCat.{u} := (E.normalizedChainComplex coeffInt.{u}).X n
  let F : AddCommGrpCat.{u} := AddCommGrpCat.of (S.nonDegenerate n →₀ MonoidAlgebra ℤ G)
  have hcolim : IsColimit (E.cofanNormalizedChainComplex coeffInt.{u} n) :=
    E.isColimitCofanNormalizedChainComplex coeffInt.{u} n
  let toF : M ⟶ F :=
    hcolim.desc (Cofan.mk F fun p ↦
      AddCommGrpCat.ofHom
        { toFun := fun z ↦ Finsupp.single
            ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩
            (MonoidAlgebra.single p.1.2 z.down)
          map_zero' := by simp
          map_add' := fun a b ↦ by
            simp [← MonoidAlgebra.single_add, ← Finsupp.single_add] })
  let fromF : (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) →+ M :=
    Finsupp.liftAddHom fun s ↦
      { toFun := fun r ↦ r.coeff.sum fun g a ↦
          (E.ιNormalizedChainComplex (R := coeffInt.{u}) (s.1, g)) (ULift.up a)
        map_zero' := by rw [MonoidAlgebra.coeff_zero]; exact Finsupp.sum_zero_index
        map_add' := fun r₁ r₂ ↦ by
          rw [MonoidAlgebra.coeff_add]
          exact Finsupp.sum_add_index (fun _ _ ↦ map_zero _) (fun _ _ _ _ ↦ map_add _ _ _) }
  have htoF_ι : ∀ (p : E.nonDegenerate n) (z : coeffInt.{u}),
      toF ((E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) z) =
        Finsupp.single ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩
          (MonoidAlgebra.single p.1.2 z.down) := fun p z ↦ by
    have hfac := hcolim.fac (Cofan.mk F fun p ↦
      AddCommGrpCat.ofHom
        { toFun := fun z ↦ Finsupp.single
            ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩
            (MonoidAlgebra.single p.1.2 z.down)
          map_zero' := by simp
          map_add' := fun a b ↦ by
            simp [← MonoidAlgebra.single_add, ← Finsupp.single_add] }) ⟨p⟩
    exact congrArg (fun f : coeffInt.{u} ⟶ F ↦ f z) hfac
  have hleft : ∀ x : M, fromF (toF x) = x := by
    have hcomp : toF ≫ AddCommGrpCat.ofHom fromF = 𝟙 M := by
      apply hcolim.hom_ext
      intro ⟨p⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨a⟩
      change fromF (toF ((E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up a))) =
        (E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up a)
      rw [htoF_ι]
      simp only [fromF, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        MonoidAlgebra.coeff_single]
      exact Finsupp.sum_single_index (map_zero _)
    exact fun x ↦ congrArg (fun f : M ⟶ M ↦ f x) hcomp
  have hright : ∀ y : S.nonDegenerate n →₀ MonoidAlgebra ℤ G, toF (fromF y) = y := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp [map_zero]
    | add y₁ y₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single s r =>
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        have hp : (s.1, g) ∈ E.nonDegenerate n :=
          (simplicialCover.mem_nonDegenerate_iff α (s.1, g)).2 s.2
        let p : E.nonDegenerate n := ⟨(s.1, g), hp⟩
        simp only [fromF, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
        have hsum : (Finsupp.single g (1 : ℤ)).sum
            (fun g' a ↦ (E.ιNormalizedChainComplex (R := coeffInt.{u})
              (show E _⦋n⦌ from (s.1, g'))) (ULift.up a)) =
            (E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up 1) :=
          Finsupp.sum_single_index (map_zero _)
        change toF ((Finsupp.single g (1 : ℤ)).sum
            (fun g' a ↦ (E.ιNormalizedChainComplex (R := coeffInt.{u})
              (show E _⦋n⦌ from (s.1, g'))) (ULift.up a))) = _
        rw [hsum]
        exact htoF_ι p (ULift.up 1)
      | add r₁ r₂ ih₁ ih₂ =>
        rw [Finsupp.single_add, map_add, map_add, ih₁, ih₂]
      | smul a r ih =>
        change toF (fromF (Finsupp.single s (a • r))) = Finsupp.single s (a • r)
        have hfs : Finsupp.single s (a • r) = a • Finsupp.single s r :=
          (Finsupp.smul_single a s r).symm
        rw [hfs, map_zsmul, map_zsmul toF.hom, ih]
  let toF' : (coverNormalizedChainComplex α).X n →+ (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) :=
    toF.hom
  have hsmul : ∀ (r : MonoidAlgebra ℤ G) (x : (coverNormalizedChainComplex α).X n),
      toF' (r • x) = r • toF' x := by
    intro r x
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      let smulHom : (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) →+
          (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) :=
        { toFun := fun y ↦ MonoidAlgebra.of ℤ G g • y
          map_zero' := smul_zero _
          map_add' := smul_add _ }
      have hgen : (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n ≫
          toF = toF ≫ AddCommGrpCat.ofHom smulHom := by
        apply hcolim.hom_ext
        intro ⟨p⟩
        apply ConcreteCategory.hom_ext
        rintro ⟨a⟩
        change toF (((SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n)
          ((E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up a))) =
          MonoidAlgebra.of ℤ G g • toF ((E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up a))
        have hnat := congrArg (fun f : coeffInt.{u} ⟶ M ↦ f (ULift.up a))
          (SSet.ι_normalizedChainComplexMap_f (simplicialCover.mulLeft α g) coeffInt.{u} p.1)
        change ((SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n)
          ((E.ιNormalizedChainComplex (R := coeffInt.{u}) p.1) (ULift.up a)) =
          (E.ιNormalizedChainComplex (R := coeffInt.{u}) (p.1.1, g * p.1.2)) (ULift.up a) at hnat
        rw [hnat]
        have hp' : (p.1.1, g * p.1.2) ∈ E.nonDegenerate n :=
          (simplicialCover.mem_nonDegenerate_iff α _).2
            ((simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2)
        rw [htoF_ι ⟨(p.1.1, g * p.1.2), hp'⟩ (ULift.up a), htoF_ι p (ULift.up a),
          MonoidAlgebra.of_apply, Finsupp.smul_single, smul_eq_mul,
          MonoidAlgebra.single_mul_single, one_mul]
      have hact : (MonoidAlgebra.of ℤ G g) • x =
          ((SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n) x :=
        moduleOfGroupAction_of_smul M
          (fun g ↦ (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n)
          (by
            rw [simplicialCover.mulLeft_one]
            exact congrArg (fun φ : (simplicialCover α).normalizedChainComplex coeffInt.{u} ⟶ _ ↦ φ.f n)
              ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_id _))
          (fun g h ↦ by
            rw [simplicialCover.mulLeft_mul]
            exact congrArg (fun φ : (simplicialCover α).normalizedChainComplex coeffInt.{u} ⟶ _ ↦ φ.f n)
              ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp _ _))
          g x
      rw [hact]
      exact congrArg (fun f : M ⟶ F ↦ f x) hgen
    | add r₁ r₂ ih₁ ih₂ =>
      rw [add_smul, map_add toF', ih₁, ih₂, add_smul]
    | smul a r ih =>
      have hsm : (a • r) • x = a • (r • x) :=
        moduleOfGroupAction_smul_int M
          (fun g ↦ (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n)
          (by
            rw [simplicialCover.mulLeft_one]
            exact congrArg (fun φ : (simplicialCover α).normalizedChainComplex coeffInt.{u} ⟶ _ ↦ φ.f n)
              ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_id _))
          (fun g h ↦ by
            rw [simplicialCover.mulLeft_mul]
            exact congrArg (fun φ : (simplicialCover α).normalizedChainComplex coeffInt.{u} ⟶ _ ↦ φ.f n)
              ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp _ _))
          a r x
      rw [hsm, map_zsmul toF', ih, smul_assoc]
  exact ⟨
    { toFun := toF'
      invFun := fromF
      left_inv := hleft
      right_inv := hright
      map_add' := map_add toF'
      map_smul' := hsmul },
    htoF_ι⟩

/-- In each degree the normalized cover is free over the group ring on the
nondegenerate simplices of the base. -/
def coverNormalizedChainComplex_degreeEquiv {S : SSet.{u}} (α : S ⟶ BG G) (n : ℕ) :
    (coverNormalizedChainComplex α).X n ≃ₗ[MonoidAlgebra ℤ G]
      (S.nonDegenerate n →₀ MonoidAlgebra ℤ G) :=
  (coverNormalizedChainComplex_degreeEquivData α n).val

/-- The normalized chain of an actual cover simplex with the given integer coefficient. -/
def coverNormalizedSimplex {S : SSet.{u}} (α : S ⟶ BG G) {n : ℕ}
    (x : (simplicialCover α) _⦋n⦌) (a : ℤ) : (coverNormalizedChainComplex α).X n :=
  (simplicialCover α).ιNormalizedChainComplex (R := coeffInt.{u}) x (ULift.up a)

/-- A lifted normalized simplex contributes its value at the original base
simplex with its deck label as the group-ring coefficient. -/
theorem coverNormalizedChainComplex_degreeEquiv_ι {S : SSet.{u}} (α : S ⟶ BG G) (n : ℕ)
    (x : S.nonDegenerate n) (g : G) (a : ℤ) :
    coverNormalizedChainComplex_degreeEquiv α n (coverNormalizedSimplex α (x.val, g) a) =
      Finsupp.single x (MonoidAlgebra.single g a) :=
  (coverNormalizedChainComplex_degreeEquivData α n).property
    ⟨(x.val, g), (simplicialCover.mem_nonDegenerate_iff α _).2 x.property⟩ (ULift.up a)

@[simp]
theorem coverNormalizedChainComplexMap_simplex {S T : SSet.{u}} (f : S ⟶ T) (α : T ⟶ BG G)
    {n : ℕ} (x : S _⦋n⦌) (g : G) (a : ℤ) :
    (coverNormalizedChainComplexMap f α).f n (coverNormalizedSimplex (f ≫ α) (x, g) a) =
      coverNormalizedSimplex α (f.app _ x, g) a := by
  have h := SSet.ι_normalizedChainComplexMap_f (simplicialCover.map f α) coeffInt.{u} (x, g)
  exact congrArg
    (fun φ : coeffInt.{u} ⟶ ((simplicialCover α).normalizedChainComplex coeffInt.{u}).X n ↦
      φ (ULift.up a)) h

instance coverNormalizedChainComplex_moduleFinite {S : SSet.{u}} [S.Finite]
    (α : S ⟶ BG G) (n : ℕ) :
    Module.Finite (MonoidAlgebra ℤ G) ((coverNormalizedChainComplex α).X n) := by
  have : Finite (S.nonDegenerate n) := inferInstance
  let _ := Fintype.ofFinite (S.nonDegenerate n)
  let e := (coverNormalizedChainComplex_degreeEquiv α n).trans
    (Finsupp.linearEquivFunOnFinite (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G) (S.nonDegenerate n))
  exact Module.Finite.equiv e.symm

instance coverNormalizedChainComplex_moduleFree {S : SSet.{u}}
    (α : S ⟶ BG G) (n : ℕ) :
    Module.Free (MonoidAlgebra ℤ G) ((coverNormalizedChainComplex α).X n) :=
  Module.Free.of_equiv (coverNormalizedChainComplex_degreeEquiv α n).symm

instance coverNormalizedChainComplex_moduleProjective {S : SSet.{u}}
    (α : S ⟶ BG G) (n : ℕ) :
    Module.Projective (MonoidAlgebra ℤ G) ((coverNormalizedChainComplex α).X n) :=
  inferInstance

lemma coverNormalizedChainComplex_subsingleton_of_hasDimensionLT {S : SSet.{u}}
    (α : S ⟶ BG G) (d : ℕ) [S.HasDimensionLT d] (n : ℕ) (hn : d ≤ n) :
    Subsingleton ((coverNormalizedChainComplex α).X n) := by
  have : (simplicialCover α).HasDimensionLT d := simplicialCover.hasDimensionLT α d
  have hZ : IsZero (((simplicialCover α).normalizedChainComplex coeffInt.{u}).X n) :=
    (simplicialCover α).isZero_normalizedChainComplex_X_of_hasDimensionLT coeffInt.{u} n d hn
  refine ⟨fun a b ↦ ?_⟩
  have h1 : a = 0 := by
    have : 𝟙 (((simplicialCover α).normalizedChainComplex coeffInt.{u}).X n) = 0 :=
      (IsZero.iff_id_eq_zero _).1 hZ
    exact congrArg (fun f ↦ f a) this
  have h2 : b = 0 := by
    have : 𝟙 (((simplicialCover α).normalizedChainComplex coeffInt.{u}).X n) = 0 :=
      (IsZero.iff_id_eq_zero _).1 hZ
    exact congrArg (fun f ↦ f b) this
  exact h1.trans h2.symm

/-- **Wall's finiteness obstruction theorem (simplicial version).**
Suppose `X` is a Kan complex equipped with a classifying map `α : X ⟶ BG G`, and `D` is a bounded
chain complex of finitely generated projective `ℤ[G]`-modules equipped with a quasi-isomorphism
`ψ : D ⟶ coverChainComplex α`. If `X` receives a geometric weak equivalence from a finite
simplicial set `K`, then `wallEulerChar D N = 0` in `K̃₀(ℤ[G])`. -/
theorem wallEulerChar_eq_zero_of_finite_weakEquivalence
    {X : SSet.{u}} [X.KanComplex] (α : X ⟶ BG G)
    (D : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ)
    [∀ n, Module.Finite (MonoidAlgebra ℤ G) (D.X n)]
    [∀ n, Module.Projective (MonoidAlgebra ℤ G) (D.X n)]
    (hD : ∀ n ≥ N, Subsingleton (D.X n))
    (ψ : D ⟶ coverChainComplex α) [QuasiIso ψ]
    (hfin : ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X, simplicialGeometricWeakEquivalences f) :
    wallEulerChar D N = 0 := by
  obtain ⟨K, hK, f, hf⟩ := hfin
  have : K.Finite := hK
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
  have : K.HasDimensionLT d := hd
  let M := max N d
  have hKbound : ∀ n ≥ M, Subsingleton ((coverNormalizedChainComplex (f ≫ α)).X n) := fun n hn ↦
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (f ≫ α) d n (le_trans (le_max_right N d) hn)
  have hDbound : ∀ n ≥ M, Subsingleton (D.X n) := fun n hn ↦
    hD n (le_trans (le_max_left N d) hn)
  have : QuasiIso (coverChainComplexMap f α) :=
    quasiIso_coverChainComplexMap_of_geometric hf α
  let u : coverNormalizedChainComplex (f ≫ α) ⟶ coverChainComplex α :=
    coverFromNormalized (f ≫ α) ≫ coverChainComplexMap f α
  have : QuasiIso u := inferInstance
  have hEq : wallEulerChar (coverNormalizedChainComplex (f ≫ α)) M = wallEulerChar D M :=
    wallEulerChar_eq_of_cospan_quasiIso M hKbound hDbound u ψ
  have hFree : wallEulerChar (coverNormalizedChainComplex (f ≫ α)) M = 0 :=
    wallEulerChar_eq_zero_of_free (coverNormalizedChainComplex (f ≫ α)) M
  rw [wallEulerChar_eq_of_ge D (le_max_left N d) hD, ← hEq, hFree]

end CoverModuleComplex

end

end HigherToposTheory
