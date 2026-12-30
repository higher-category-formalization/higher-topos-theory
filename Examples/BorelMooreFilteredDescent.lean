module

import HigherToposTheory.Chapter6.BorelMooreFilteredDescent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Examples for `HigherToposTheory.Chapter6.BorelMooreFilteredDescent` (Toward HTT 6.5.4.8)

Concrete narrow-import witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter6.BorelMooreFilteredDescent` (Unit B toward HTT Counterexample 6.5.4.8),
implementing the directed control on `ℕ ∪ {∞}` and the directed dual-algebra control from
`@Yonoha`'s Hub `#3644` route comments:

* `@Yonoha`, ordinary covering-descent route:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206>
* `@Yonoha`, native directed/binary dual-algebra controls:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986>

1. **Positive directed witness on compact Hausdorff `OnePoint ℕ = ℕ ∪ {∞}`**:
   the strictly increasing open exhaustion `U_n = {0, ..., n}` (`n : ℕ`) with union `V = ℕ`
   (`natPrefixOpen_strictMono`, `natPrefixDiagram_iSup_eq`), exercising:
   * `preservesColimitsOfShape_moduleGlobalSections`
   * `isColimit_openExtensionCocone`
   * `isSoft_forgotten_filteredGodementComplex` and `quasiIso_filteredGodementComparison`
   * `quasiIso_borelMooreCochainCocone_desc` and `borelMooreCochainHomologyColimitIso`
   * `isColimitDiagram_borelMooreCochain_filtered` and `isLimitDiagram_borelMoore_filtered`
   across characteristic `0` (`ℚ`), characteristic `2` (`ZMod 2`), and arbitrary fields `k`.
2. **Directed dual-algebra control (`@Yonoha` `#issuecomment-8030555986`)**:
   compatible prefix functionals on `U_n = {0, ..., n}` glue uniquely to a functional on
   `ℕ →₀ k` (`existsUnique_dual_prefix_lift`), while the all-ones functional `allOnesEval`
   has infinite support (`allOnes_not_finite_support`, valid in every characteristic including
   char `2`), distinguishing `lim_n Dual(U_n) ≃ (ℕ → k)` from `colim_n Dual(U_n) ≃ (ℕ →₀ k)`.
3. **Non-compact negative contrast on discrete `ℕ`**:
   with the same directed exhaustion `U_n = {0, ..., n}` of `⊤ = ℕ`, `¬ CompactSpace ℕ` and
   `colim_n Γ(ℕ, K_{U_n}) ⟶ Γ(ℕ, K_⊤)` fails to be surjective (`not_surjective_discreteNat_globalSections`),
   showing that the compactness hypothesis in `preservesColimitsOfShape_moduleGlobalSections`
   cannot be dropped.
-/

namespace BorelMooreFilteredDescentExamples

open CategoryTheory Limits Opposite TopCat TopologicalSpace
open HigherToposTheory HigherToposTheory.BorelMooreFilteredDescent
open HigherToposTheory.BorelMooreHypercoverCounterexample
open scoped Simplicial

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Positive Directed Exhaustion on Compact Hausdorff `OnePoint ℕ = ℕ ∪ {∞}` -/

/-- The one-point compactification `ℕ ∪ {∞}` as a compact Hausdorff `TopCat.{0}` object. -/
abbrev onePointNat : TopCat.{0} := TopCat.of (OnePoint ℕ)

/-- Open prefix `U_n = {0, ..., n} ⊂ OnePoint ℕ`. -/
def natPrefixOpen (n : ℕ) : Opens onePointNat where
  carrier := ((↑) : ℕ → OnePoint ℕ) '' Set.Iic n
  is_open' := OnePoint.isOpen_image_coe.2 (isOpen_discrete _)

/-- Open subspace `V = ℕ ⊂ OnePoint ℕ` (complement of `∞`). -/
def natAllOpen : Opens onePointNat where
  carrier := Set.range ((↑) : ℕ → OnePoint ℕ)
  is_open' := OnePoint.isOpen_range_coe

theorem natPrefixOpen_mono : Monotone natPrefixOpen := by
  intro a b hab x hx
  rcases hx with ⟨m, hm, rfl⟩
  exact ⟨m, le_trans hm hab, rfl⟩

/-- The exhaustion `U_0 ⊂ U_1 ⊂ ⋯` is strictly increasing (genuinely moving / non-constant). -/
theorem natPrefixOpen_strictMono : StrictMono natPrefixOpen := by
  intro a b hab
  refine lt_of_le_of_ne (natPrefixOpen_mono hab.le) ?_
  intro heq
  have hmem : (b : OnePoint ℕ) ∈ natPrefixOpen b := ⟨b, le_refl b, rfl⟩
  rw [← heq] at hmem
  rcases hmem with ⟨m, hm, hmEq⟩
  have hmb : m = b := OnePoint.coe_eq_coe.mp hmEq
  have hle : b ≤ a := hmb ▸ hm
  exact Nat.not_lt_of_ge hle hab

/-- Directed `ℕ`-diagram `n ↦ U_n` in `Opens (OnePoint ℕ)`. -/
def natPrefixDiagram : ℕ ⥤ Opens onePointNat :=
  natPrefixOpen_mono.functor

theorem natPrefixDiagram_iSup_eq : (⨆ n : ℕ, natPrefixDiagram.obj n) = natAllOpen := by
  apply Opens.ext
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion, natPrefixDiagram, Monotone.functor_obj,
    natPrefixOpen, natAllOpen, Opens.coe_mk, Set.mem_image, Set.mem_Iic, Set.mem_range]
  constructor
  · rintro ⟨_, m, _, rfl⟩; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, m, le_refl m, rfl⟩

/-- Global sections of `k`-module sheaves on `OnePoint ℕ` preserve `ℕ`-directed colimits. -/
theorem onePointNat_globalSections_preserves_nat_colimits (k : Type) [Field k] :
    PreservesColimitsOfShape ℕ (moduleGlobalSections onePointNat k) :=
  preservesColimitsOfShape_moduleGlobalSections (X := onePointNat) k ℕ

/-- Sheaf exhaustion `colim_n K_{U_n} ≅ K_ℕ` on `OnePoint ℕ` for every field `k`. -/
def onePointNat_openExtension_isColimit (k : Type) [Field k] :
    IsColimit (openExtensionCocone (X := onePointNat) (k := k)
      natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq) :=
  isColimit_openExtensionCocone (X := onePointNat) (k := k)
    natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq

/-- Filtered Godement complex `J^• = colim_n I^•(K_{U_n})` on `OnePoint ℕ` is degreewise
compact-soft and quasi-isomorphic to `I^•(K_ℕ)`. -/
theorem onePointNat_filteredGodement_soft (k : Type) [Field k] (m : ℕ) :
    IsSoft ((HigherToposTheory.FlasqueCohomology.forgetScalars onePointNat k).obj
      ((filteredGodementComplex (X := onePointNat) (k := k) natPrefixDiagram).X m)) :=
  isSoft_forgotten_filteredGodementComplex (X := onePointNat) (k := k) natPrefixDiagram m

theorem onePointNat_filteredGodement_quasiIso (k : Type) [Field k] :
    QuasiIso (filteredGodementComparison (X := onePointNat) (k := k)
      natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq) :=
  quasiIso_filteredGodementComparison (X := onePointNat) (k := k)
    natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq

/-- Cochain-level quasi-isomorphism `colim_n C(U_n) ⟶ C(ℕ)` and homology isomorphism on
`OnePoint ℕ`, verified over `ℚ`, `ZMod 2`, and arbitrary fields `k`. -/
theorem onePointNat_borelMooreCochain_quasiIso (k : Type) [Field k] :
    QuasiIso (colimit.desc (natPrefixDiagram ⋙ borelMooreCochainFunctor onePointNat k)
      (borelMooreCochainCocone (k := k) natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq)) :=
  quasiIso_borelMooreCochainCocone_desc (X := onePointNat) (k := k)
    natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq

def onePointNat_borelMooreCochain_homologyIso (k : Type) [Field k] (m : ℕ) :
    colimit (natPrefixDiagram ⋙ borelMooreCochainFunctor onePointNat k ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (.up ℕ) m) ≅
      ((borelMooreCochainFunctor onePointNat k).obj natAllOpen).homology m :=
  borelMooreCochainHomologyColimitIso (X := onePointNat) (k := k)
    natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq m

/-- Derived `∞`-categorical filtered colimit `colim_n^{Mod(k)} C(U_n) ≃ C(ℕ)` in `ModCat k`. -/
theorem onePointNat_borelMooreCochain_isColimitDiagram (k : Type) [Field k] :
    IsColimitDiagram (modCatCoconeNerve
      ((cochainToChainFunctor k).mapCocone
        (borelMooreCochainCocone (k := k) natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq))) :=
  isColimitDiagram_borelMooreCochain_filtered k natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq

/-- Derived `∞`-categorical Borel–Moore filtered-union descent `H_BM(ℕ) ≃ lim_n^{Mod(k)} H_BM(U_n)`
in `ModCat ℚ`, `ModCat (ZMod 2)`, and `ModCat k` for any field `k`. -/
theorem onePointNat_borelMoore_isLimitDiagram (k : Type) [Field k] :
    IsLimitDiagram (modCatConeNerve
      (borelMooreCone (k := k) natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq)) :=
  isLimitDiagram_borelMoore_filtered k natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq

theorem onePointNat_borelMoore_isLimitDiagram_rat :
    IsLimitDiagram (modCatConeNerve
      (borelMooreCone (k := ℚ) natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq)) :=
  onePointNat_borelMoore_isLimitDiagram ℚ

theorem onePointNat_borelMoore_isLimitDiagram_zmod2 :
    IsLimitDiagram (modCatConeNerve
      (borelMooreCone (k := ZMod 2) natPrefixDiagram natAllOpen natPrefixDiagram_iSup_eq)) :=
  onePointNat_borelMoore_isLimitDiagram (ZMod 2)

/-! ### 2. Directed Dual-Algebra Control (`@Yonoha` `#issuecomment-8030555986`) -/

/-- Dual coordinate evaluation `(ℕ →₀ k)* ≃ₗ[k] (ℕ → k)`. -/
def dualCoordinates (k : Type) [Field k] (φ : Module.Dual k (ℕ →₀ k)) : ℕ → k :=
  fun n ↦ φ (Finsupp.single n 1)

/-- Restriction of a linear functional on `ℕ →₀ k` to the prefix basis `{0, ..., n}`. -/
def prefixDualRestrict (k : Type) [Field k] (n : ℕ) (φ : Module.Dual k (ℕ →₀ k)) :
    Fin (n + 1) → k :=
  fun i ↦ φ (Finsupp.single i.1 1)

/-- Compatible families of dual functionals on prefixes `{0, ..., n}` glue uniquely to a dual
functional on `ℕ →₀ k` (linear-algebraic control for `Dual(colim_n V_n) ≅ lim_n Dual(V_n)`). -/
theorem existsUnique_dual_prefix_lift (k : Type) [Field k]
    (ψ : ∀ n : ℕ, Fin (n + 1) → k)
    (hcompat : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin (m + 1)),
      ψ n ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hmn)⟩ = ψ m i) :
    ∃! φ : Module.Dual k (ℕ →₀ k), ∀ n : ℕ, prefixDualRestrict k n φ = ψ n := by
  let φ₀ : Module.Dual k (ℕ →₀ k) :=
    Finsupp.lsum k (fun m : ℕ ↦ LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (ψ m ⟨m, Nat.lt_succ_self m⟩))
  refine ⟨φ₀, fun n ↦ funext fun i ↦ ?_, fun φ hφ ↦ ?_⟩
  · change φ₀ (Finsupp.single i.1 1) = ψ n i
    simp only [φ₀, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    exact (hcompat (Nat.lt_succ_iff.mp i.2) ⟨i.1, Nat.lt_succ_self i.1⟩).symm
  · apply Finsupp.lhom_ext'; intro m; apply LinearMap.ext; intro c
    have hm := congrFun (hφ m) ⟨m, Nat.lt_succ_self m⟩
    have hm0 := congrFun (show prefixDualRestrict k m φ₀ = ψ m by
      funext i; change φ₀ (Finsupp.single i.1 1) = ψ m i
      simp only [φ₀, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
      exact (hcompat (Nat.lt_succ_iff.mp i.2) ⟨i.1, Nat.lt_succ_self i.1⟩).symm) ⟨m, Nat.lt_succ_self m⟩
    have h1 : φ (Finsupp.single m 1) = φ₀ (Finsupp.single m 1) := hm.trans hm0.symm
    change φ (Finsupp.single m c) = φ₀ (Finsupp.single m c)
    rw [show Finsupp.single m c = c • Finsupp.single m (1 : k) by simp, map_smul, map_smul, h1]

/-- Negative contrast (`@Yonoha` `#issuecomment-8030555986`, char-2-safe): the all-ones functional
`(∑ c_n e_n) ↦ ∑ c_n` lies in `Dual(ℕ →₀ k) ≃ lim_n Dual(U_n)` yet has infinite support, so
`colim_n Dual(U_n) ≃ ℕ →₀ k` is strictly smaller than `lim_n Dual(U_n) ≃ ℕ → k`. -/
def allOnesFunctional (k : Type) [Field k] : Module.Dual k (ℕ →₀ k) :=
  Finsupp.lsum k (fun _ : ℕ ↦ (LinearMap.id : k →ₗ[k] k))

theorem allOnes_not_finite_support (k : Type) [Field k] :
    ¬ ∃ N : ℕ, ∀ m ≥ N, dualCoordinates k (allOnesFunctional k) m = 0 := by
  rintro ⟨N, hN⟩
  have h1 : dualCoordinates k (allOnesFunctional k) N = 1 := by
    simp [dualCoordinates, allOnesFunctional]
  exact one_ne_zero (h1.symm.trans (hN N (le_refl N)))

theorem allOnes_not_finite_support_zmod2 :
    ¬ ∃ N : ℕ, ∀ m ≥ N, dualCoordinates (ZMod 2) (allOnesFunctional (ZMod 2)) m = 0 :=
  allOnes_not_finite_support (ZMod 2)

/-! ### 3. Non-Compact Negative Contrast on Discrete `ℕ` -/

/-- Discrete `ℕ` is NOT compact. -/
theorem not_compactSpace_discreteNat : ¬ CompactSpace ℕ := by
  intro h
  have hfin : (Set.univ : Set ℕ).Finite :=
    (isCompact_univ (X := ℕ)).finite_of_discrete
  exact Set.infinite_univ hfin

/-- Exhaustion `U_n = {0, ..., n}` of `⊤` on non-compact discrete `ℕ`. -/
def discreteNatPrefixOpen (n : ℕ) : Opens (TopCat.of ℕ) where
  carrier := Set.Iic n
  is_open' := isOpen_discrete _

theorem discreteNatPrefixOpen_mono : Monotone discreteNatPrefixOpen :=
  fun _ _ hab _ hm ↦ le_trans hm hab

def discreteNatPrefixDiagram : ℕ ⥤ Opens (TopCat.of ℕ) :=
  discreteNatPrefixOpen_mono.functor

theorem discreteNatPrefixDiagram_iSup_eq :
    (⨆ n : ℕ, discreteNatPrefixDiagram.obj n) = (⊤ : Opens (TopCat.of ℕ)) := by
  apply Opens.ext; ext m
  simp only [Opens.coe_iSup, Set.mem_iUnion, discreteNatPrefixDiagram, Monotone.functor_obj,
    discreteNatPrefixOpen, Opens.coe_mk, Set.mem_Iic, Opens.coe_top, Set.mem_univ, iff_true]
  exact ⟨m, le_refl m⟩

/-- **Negative control (`CompactSpace` cannot be dropped)**: on non-compact discrete `ℕ`, the
constant-`1` global section of `K_⊤` is NOT in the image of `Γ(ℕ, K_{U_n}) ⟶ Γ(ℕ, K_⊤)` for any
`n : ℕ`, so the canonical comparison `colim_n Γ(ℕ, K_{U_n}) ⟶ Γ(ℕ, K_⊤)` fails to be surjective
(hence fails to be an isomorphism). -/
theorem not_surjective_discreteNat_globalSections (k : Type) [Field k] :
    let F : ℕ ⥤ (TopCat.of ℕ).Sheaf (ModuleCat.{0} k) :=
      discreteNatPrefixDiagram ⋙ openExtensionByZeroFunctor (TopCat.of ℕ) k
    let c : Cocone F :=
      { pt := OpenExtensionByZero.sheaf (X := TopCat.of ℕ) k ⊤
        ι :=
          { app := fun _ ↦ OpenExtensionByZero.supportInclusion (X := TopCat.of ℕ) k le_top
            naturality := fun _ _ _ ↦ rfl } }
    ¬ Function.Surjective
      (colimit.desc (F ⋙ moduleGlobalSections (TopCat.of ℕ) k)
        ((moduleGlobalSections (TopCat.of ℕ) k).mapCocone c)).hom := by
  intro F c hsurj
  -- Constant-`1` global section of `K_⊤` on discrete `ℕ`.
  let s1 : ((moduleGlobalSections (TopCat.of ℕ) k).mapCocone c).pt :=
    OpenExtensionByZero.unitSection (X := TopCat.of ℕ) k (⊤ : Opens (TopCat.of ℕ))
  obtain ⟨y, hy⟩ := hsurj s1
  -- Lift `y ∈ colim_n Γ(ℕ, K_{U_n})` to some finite stage `n : ℕ`.
  let G : ℕ ⥤ ModuleCat.{0} k := F ⋙ moduleGlobalSections (TopCat.of ℕ) k
  have hjoint : ∀ z : (colimit G : ModuleCat.{0} k),
      ∃ (n : ℕ) (s : (G.obj n : ModuleCat.{0} k)),
        (colimit.ι G n).hom s = z := by
    intro z
    let S : Submodule k (colimit G : ModuleCat.{0} k) :=
      ⨆ n : ℕ, LinearMap.range (colimit.ι G n).hom
    have hS : S = ⊤ := by
      let q : colimit G ⟶ ModuleCat.of k ((colimit G : ModuleCat.{0} k) ⧸ S) :=
        ModuleCat.ofHom S.mkQ
      have hq0 : q = 0 := by
        apply colimit.hom_ext; intro n
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        change S.mkQ ((colimit.ι G n).hom s) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_iSup_of_mem n ⟨s, rfl⟩
      rw [eq_top_iff]
      intro w _
      have hw := ConcreteCategory.congr_hom hq0 w
      change S.mkQ w = 0 at hw
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
    -- Every element of a directed supremum of submodules lies in one stage.
    have hdir : Directed (· ≤ ·)
        (fun n : ℕ ↦ LinearMap.range (colimit.ι G n).hom) := by
      intro a b
      refine ⟨max a b, ?_, ?_⟩
      · rintro _ ⟨s, rfl⟩
        refine ⟨(G.map (homOfLE (le_max_left a b))).hom s, ?_⟩
        exact ConcreteCategory.congr_hom (colimit.w G (homOfLE (le_max_left a b))) s
      · rintro _ ⟨s, rfl⟩
        refine ⟨(G.map (homOfLE (le_max_right a b))).hom s, ?_⟩
        exact ConcreteCategory.congr_hom (colimit.w G (homOfLE (le_max_right a b))) s
    have hmem : z ∈ S := hS ▸ trivial
    rw [Submodule.mem_iSup_of_directed _ hdir] at hmem
    exact hmem
  obtain ⟨n, sn, rfl⟩ := hjoint y
  have hfac := ConcreteCategory.congr_hom
    (colimit.ι_desc ((moduleGlobalSections (TopCat.of ℕ) k).mapCocone c) n) sn
  change (colimit.desc G ((moduleGlobalSections (TopCat.of ℕ) k).mapCocone c)).hom
      ((colimit.ι G n).hom sn) =
    ((c.ι.app n).1.app (op ⊤)).hom sn at hfac
  have hs1 : ((c.ι.app n).1.app (op ⊤)).hom sn = s1 := hfac.symm.trans hy
  -- Evaluate both sides at `n + 1 ∉ U_n`: LHS is `0` while RHS is `1`.
  have hnot : (n + 1 : ℕ) ∉ (discreteNatPrefixOpen n : Set ℕ) := by
    simp [discreteNatPrefixOpen]
  have hzero : sn.1 ⟨n + 1, trivial⟩ = 0 := sn.2.2 ⟨n + 1, trivial⟩ hnot
  have heval := congrArg (fun t : ((moduleGlobalSections (TopCat.of ℕ) k).mapCocone c).pt ↦
    t.1 ⟨n + 1, trivial⟩) hs1
  have hvalL : (((c.ι.app n).1.app (op ⊤)).hom sn).1 ⟨n + 1, trivial⟩ = sn.1 ⟨n + 1, trivial⟩ := rfl
  have hvalR : s1.1 ⟨n + 1, trivial⟩ = (1 : k) := rfl
  rw [hvalL, hvalR, hzero] at heval
  exact zero_ne_one heval

end

end BorelMooreFilteredDescentExamples
