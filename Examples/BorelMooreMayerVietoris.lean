module

import HigherToposTheory.Chapter6.BorelMooreMayerVietoris
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.UnitInterval

/-!
# Examples for `HigherToposTheory.Chapter6.BorelMooreMayerVietoris` (Toward HTT 6.5.4.8)

Concrete narrow-import witnesses exercising the exported binary Mayer–Vietoris definitions and
theorems of `HigherToposTheory.Chapter6.BorelMooreMayerVietoris` on the unit interval
`X = [0, 1]` covered by `U = [0, 2/3)` and `V = (1/3, 1]` (following `@Yonoha`'s control in
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206`
§5 and
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986`
§2):

1. **Positive binary cover witnesses across all characteristics (`ℤ`, `ℚ`, `ZMod 2`, arbitrary field `k`)**:
   - Literal sheaf short exact sequence `mayerVietorisSheafShortComplex_shortExact` on
     `[0, 1] = [0, 2/3) ∪ (1/3, 1]` (including characteristic `2`, where `-1 = 1` in `ZMod 2`).
   - Exactness of the Godement global-section cochain sequence
     `mayerVietorisCochainShortComplex_shortExact` and Borel–Moore homology sequence
     `mayerVietorisBorelMooreShortComplex_shortExact`.
   - Canonical mapping-cone quasi-isomorphism `quasiIso_mayerVietorisMappingConeDesc`.
   - Homotopy pushout and pullback squares in `ModCat k`:
     `isPushoutSquare_borelMooreCochainSquare`, `isPullbackSquare_borelMooreCochainSquare`,
     `isPullbackSquare_borelMooreSquare`, `isPushoutSquare_borelMooreSquare`,
     `isPushoutSquare_borelMooreSquare_op`, initial/final empty-open objects, and exact
     `ordinaryToModCat` factorizations.
2. **Negative / discriminating contrast (why derived pushout is genuinely required)**:
   On `[0, 1] = [0, 2/3) ∪ (1/3, 1]`, the global-section modules `Γ([0, 1], K_U)`,
   `Γ([0, 1], K_V)`, and `Γ([0, 1], K_{U ⊓ V})` all vanish (`Subsingleton`), whereas
   `Γ([0, 1], K_{U ⊔ V}) = Γ([0, 1], K_⊤)` contains the nonzero constant section `1`.
   Hence `mayerVietorisSheafG k U V` is **not** surjective on global sections `Γ([0, 1], -)`,
   confirming that naive `H⁰`-only gluing fails and the derived Godement / `ModCat k` homotopy
   pushout is non-vacuous.
-/

namespace BorelMooreMayerVietorisExamples

open CategoryTheory Limits Opposite TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.BorelMooreHypercoverCounterexample
open HigherToposTheory.BorelMooreMayerVietoris
open scoped Simplicial unitInterval

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The unit interval `X = [0, 1]` as an object of `TopCat.{0}`. -/
def unitIntervalTop : TopCat.{0} := TopCat.of unitInterval

/-- The left open `U = [0, 2/3) ⊆ [0, 1]`. -/
def leftOpen : Opens unitIntervalTop :=
  ⟨Subtype.val ⁻¹' Set.Iio (2 / 3 : ℝ), isOpen_Iio.preimage continuous_subtype_val⟩

/-- The right open `V = (1/3, 1] ⊆ [0, 1]`. -/
def rightOpen : Opens unitIntervalTop :=
  ⟨Subtype.val ⁻¹' Set.Ioi (1 / 3 : ℝ), isOpen_Ioi.preimage continuous_subtype_val⟩

/-- The left endpoint `0 ∈ [0, 1]`. -/
def leftEndpt : unitIntervalTop := (0 : unitInterval)

/-- The right endpoint `1 ∈ [0, 1]`. -/
def rightEndpt : unitIntervalTop := (1 : unitInterval)

/-- The midpoint `1/2 ∈ [0, 1]`. -/
def midpoint : unitIntervalTop := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `1/2` lies in the overlap `U ⊓ V = (1/3, 2/3)`. -/
theorem midpoint_mem_inf : midpoint ∈ leftOpen ⊓ rightOpen := by
  exact ⟨by show (1 / 2 : ℝ) < 2 / 3; norm_num, by show (1 / 3 : ℝ) < 1 / 2; norm_num⟩

/-- `0` lies in `U` but not in `V`. -/
theorem zero_mem_left_not_right : leftEndpt ∈ leftOpen ∧ leftEndpt ∉ rightOpen := by
  refine ⟨?_, ?_⟩
  · show (0 : ℝ) < 2 / 3; norm_num
  · show ¬ ((1 / 3 : ℝ) < 0); norm_num

/-- `1` lies in `V` but not in `U`. -/
theorem one_mem_right_not_left : rightEndpt ∈ rightOpen ∧ rightEndpt ∉ leftOpen := by
  refine ⟨?_, ?_⟩
  · show (1 / 3 : ℝ) < 1; norm_num
  · show ¬ ((1 : ℝ) < 2 / 3); norm_num

/-- The binary open cover `[0, 2/3) ∪ (1/3, 1] = [0, 1]`. -/
theorem leftOpen_sup_rightOpen : leftOpen ⊔ rightOpen = ⊤ := by
  ext t
  refine iff_true_intro ?_
  change (t.val : ℝ) < 2 / 3 ∨ 1 / 3 < (t.val : ℝ)
  by_cases h : (t.val : ℝ) < 2 / 3
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-! ### 1. Positive binary Mayer–Vietoris witnesses (char 0, char 2, arbitrary ring/field) -/

/-- Literal sheaf Mayer–Vietoris short exact sequence on `[0, 1] = [0, 2/3) ∪ (1/3, 1]` over `ℤ`. -/
theorem unitInterval_sheaf_shortExact_int :
    (mayerVietorisSheafShortComplex (X := unitIntervalTop) ℤ leftOpen rightOpen).ShortExact :=
  mayerVietorisSheafShortComplex_shortExact ℤ leftOpen rightOpen

/-- Literal sheaf Mayer–Vietoris short exact sequence on `[0, 1]` over `ℚ` (characteristic `0`). -/
theorem unitInterval_sheaf_shortExact_rat :
    (mayerVietorisSheafShortComplex (X := unitIntervalTop) ℚ leftOpen rightOpen).ShortExact :=
  mayerVietorisSheafShortComplex_shortExact ℚ leftOpen rightOpen

/-- Literal sheaf Mayer–Vietoris short exact sequence on `[0, 1]` over `ZMod 2` (characteristic `2`). -/
theorem unitInterval_sheaf_shortExact_zmod2 :
    (mayerVietorisSheafShortComplex (X := unitIntervalTop) (ZMod 2) leftOpen rightOpen).ShortExact :=
  mayerVietorisSheafShortComplex_shortExact (ZMod 2) leftOpen rightOpen

/-- Godement cochain and Borel–Moore short exact sequences on `[0, 1]` over `ℚ` and `ZMod 2`. -/
theorem unitInterval_cochain_shortExact_rat :
    (mayerVietorisCochainShortComplex unitIntervalTop ℚ leftOpen rightOpen).ShortExact :=
  mayerVietorisCochainShortComplex_shortExact unitIntervalTop ℚ leftOpen rightOpen

theorem unitInterval_cochain_shortExact_zmod2 :
    (mayerVietorisCochainShortComplex unitIntervalTop (ZMod 2) leftOpen rightOpen).ShortExact :=
  mayerVietorisCochainShortComplex_shortExact unitIntervalTop (ZMod 2) leftOpen rightOpen

theorem unitInterval_borelMoore_shortExact_rat :
    (mayerVietorisBorelMooreShortComplex unitIntervalTop ℚ leftOpen rightOpen).ShortExact :=
  mayerVietorisBorelMooreShortComplex_shortExact unitIntervalTop ℚ leftOpen rightOpen

theorem unitInterval_borelMoore_shortExact_zmod2 :
    (mayerVietorisBorelMooreShortComplex unitIntervalTop (ZMod 2) leftOpen rightOpen).ShortExact :=
  mayerVietorisBorelMooreShortComplex_shortExact unitIntervalTop (ZMod 2) leftOpen rightOpen

/-- Canonical mapping-cone quasi-isomorphism for `C(-)` on `[0, 1]` over `ℚ` and `ZMod 2`. -/
theorem unitInterval_mappingCone_quasiIso_rat :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (C := ModuleCat.{0} ℚ)
      (mayerVietorisIntCochainShortComplex unitIntervalTop ℚ leftOpen rightOpen)) :=
  quasiIso_mayerVietorisMappingConeDesc unitIntervalTop ℚ leftOpen rightOpen

theorem unitInterval_mappingCone_quasiIso_zmod2 :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (C := ModuleCat.{0} (ZMod 2))
      (mayerVietorisIntCochainShortComplex unitIntervalTop (ZMod 2) leftOpen rightOpen)) :=
  quasiIso_mayerVietorisMappingConeDesc unitIntervalTop (ZMod 2) leftOpen rightOpen

/-- Homotopy pushout and pullback squares in `ModCat ℚ` and `ModCat (ZMod 2)` on `[0, 1]`. -/
theorem unitInterval_cochain_isPushoutSquare_rat :
    IsPushoutSquare (borelMooreCochainSquare unitIntervalTop ℚ leftOpen rightOpen) :=
  isPushoutSquare_borelMooreCochainSquare unitIntervalTop ℚ leftOpen rightOpen

theorem unitInterval_cochain_isPushoutSquare_zmod2 :
    IsPushoutSquare (borelMooreCochainSquare unitIntervalTop (ZMod 2) leftOpen rightOpen) :=
  isPushoutSquare_borelMooreCochainSquare unitIntervalTop (ZMod 2) leftOpen rightOpen

theorem unitInterval_borelMoore_isPullbackSquare_rat :
    IsPullbackSquare (borelMooreSquare unitIntervalTop ℚ leftOpen rightOpen) :=
  isPullbackSquare_borelMooreSquare unitIntervalTop ℚ leftOpen rightOpen

theorem unitInterval_borelMoore_isPullbackSquare_zmod2 :
    IsPullbackSquare (borelMooreSquare unitIntervalTop (ZMod 2) leftOpen rightOpen) :=
  isPullbackSquare_borelMooreSquare unitIntervalTop (ZMod 2) leftOpen rightOpen

theorem unitInterval_borelMoore_isPushoutSquare_op_rat :
    IsPushoutSquare (squareOpIso.inv ≫
      SSet.opFunctor.map (borelMooreSquare unitIntervalTop ℚ leftOpen rightOpen)) :=
  isPushoutSquare_borelMooreSquare_op unitIntervalTop ℚ leftOpen rightOpen

/-- Empty-open initial and final object controls on `[0, 1]`. -/
theorem unitInterval_empty_controls (k : Type) [Field k] :
    IsInitial (ModCat k) (modCatVertex ((borelMooreCochainChainFunctor unitIntervalTop k).obj ⊥)) ∧
    IsFinal (ModCat k) (modCatVertex (borelMooreComplex unitIntervalTop k ⊥)) :=
  ⟨isInitial_borelMooreCochainChain_bot unitIntervalTop k,
   isFinal_borelMooreComplex_bot unitIntervalTop k⟩

/-- Exact `ordinaryToModCat` square factorization on `[0, 1]`. -/
theorem unitInterval_borelMooreSquare_factorization (k : Type) [Field k] :
    borelMooreSquare unitIntervalTop k leftOpen rightOpen =
      squareIsoNerve.hom ≫ nerveMap (opensOpSquareFunctor unitIntervalTop leftOpen rightOpen) ≫
        ordinaryToModCat (AsSmall.down ⋙ borelMooreFunctor unitIntervalTop k) :=
  borelMooreSquare_eq_nerveMap_comp_ordinaryToModCat unitIntervalTop k leftOpen rightOpen

/-! ### 2. Negative contrast: `H⁰(U) = H⁰(V) = H⁰(U ∩ V) = 0` while `H⁰([0, 1]) ≠ 0` -/

/-- Any locally constant function on `↥(⊤ : Opens unitIntervalTop)` that vanishes at some point
vanishes identically (since `[0, 1]` is connected). -/
private theorem supported_top_eq_zero_of_not_mem (R : Type) [CommRing R]
    (W : Opens unitIntervalTop) {x₀ : unitIntervalTop} (hx₀ : x₀ ∉ W)
    (f : OpenExtensionByZero.supported R W ⊤) : f = 0 := by
  have hlc : IsLocallyConstant (f.val : ↥(⊤ : Opens unitIntervalTop) → R) :=
    (OpenExtensionByZero.locallyConstantOn_iff R f.val).1 f.property.1
  have hconn : PreconnectedSpace ↥(⊤ : Opens unitIntervalTop) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ (α := unitInterval))
  ext y
  have hconst : f.val y = f.val ⟨x₀, trivial⟩ := hlc.apply_eq_of_isPreconnected
    (isPreconnected_univ (α := ↥(⊤ : Opens unitIntervalTop))) trivial trivial
  rw [hconst, OpenExtensionByZero.supported_zero_off R f ⟨x₀, trivial⟩ hx₀]
  rfl

/-- Global sections of `K_U`, `K_V`, and `K_{U ⊓ V}` all vanish on `[0, 1]`. -/
theorem unitInterval_globalSections_left_subsingleton (R : Type) [CommRing R] :
    Subsingleton ((OpenExtensionByZero.sheaf R leftOpen).obj.obj (op ⊤)) :=
  ⟨fun f g ↦ (supported_top_eq_zero_of_not_mem R leftOpen one_mem_right_not_left.2 f).trans
    (supported_top_eq_zero_of_not_mem R leftOpen one_mem_right_not_left.2 g).symm⟩

theorem unitInterval_globalSections_right_subsingleton (R : Type) [CommRing R] :
    Subsingleton ((OpenExtensionByZero.sheaf R rightOpen).obj.obj (op ⊤)) :=
  ⟨fun f g ↦ (supported_top_eq_zero_of_not_mem R rightOpen zero_mem_left_not_right.2 f).trans
    (supported_top_eq_zero_of_not_mem R rightOpen zero_mem_left_not_right.2 g).symm⟩

theorem unitInterval_globalSections_inf_subsingleton (R : Type) [CommRing R] :
    Subsingleton ((OpenExtensionByZero.sheaf R (leftOpen ⊓ rightOpen)).obj.obj (op ⊤)) :=
  ⟨fun f g ↦
    (supported_top_eq_zero_of_not_mem R (leftOpen ⊓ rightOpen) (fun h ↦ one_mem_right_not_left.2 h.1) f).trans
    (supported_top_eq_zero_of_not_mem R (leftOpen ⊓ rightOpen) (fun h ↦ one_mem_right_not_left.2 h.1) g).symm⟩

/-- On `[0, 1]`, `K_{U ⊔ V} = K_⊤` has a nonzero global section (the constant function `1`) over any
nontrivial ring `R` (in particular `ℚ` and `ZMod 2`). -/
theorem unitInterval_globalSections_sup_nontrivial (R : Type) [CommRing R] [Nontrivial R] :
    Nontrivial ((OpenExtensionByZero.sheaf R (leftOpen ⊔ rightOpen)).obj.obj (op ⊤)) := by
  let oneSec : OpenExtensionByZero.supported R (leftOpen ⊔ rightOpen) ⊤ :=
    ⟨fun _ ↦ (1 : R),
      ⟨fun _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ ↦ rfl⟩,
       fun x hx ↦ by rw [leftOpen_sup_rightOpen] at hx; exact (hx trivial).elim⟩⟩
  refine ⟨⟨oneSec, 0, ?_⟩⟩
  intro h
  have hval := congrArg (fun s : OpenExtensionByZero.supported R (leftOpen ⊔ rightOpen) ⊤ ↦
    s.val ⟨midpoint, trivial⟩) h
  exact one_ne_zero hval

/-- **Negative contrast (failure of naive `H⁰`-only surjectivity)**:
even though `mayerVietorisSheafG R U V : K_U ⊞ K_V ⟶ K_{U ⊔ V}` is a sheaf epimorphism on
`[0, 1] = [0, 2/3) ∪ (1/3, 1]` (`mayerVietorisSheafShortComplex_shortExact`), its global-section
map `Γ([0, 1], K_U ⊞ K_V) ⟶ Γ([0, 1], K_{U ⊔ V})` is **not** surjective over any nontrivial
commutative ring `R` (such as `ℚ` or `ZMod 2`). The Godement resolution and derived homotopy pushout
in `ModCat k` are therefore genuinely necessary. -/
theorem not_surjective_globalSections_mayerVietorisSheafG (R : Type) [CommRing R] [Nontrivial R] :
    ¬ Function.Surjective
      (((mayerVietorisSheafG (X := unitIntervalTop) R leftOpen rightOpen).hom.app (op ⊤)).hom) := by
  intro hsurj
  have hU := unitInterval_globalSections_left_subsingleton R
  have hV := unitInterval_globalSections_right_subsingleton R
  have hdom : Subsingleton ((OpenExtensionByZero.sheaf R leftOpen ⊞
      OpenExtensionByZero.sheaf R rightOpen).obj.obj (op ⊤)) := by
    refine ⟨fun a b ↦ ?_⟩
    have h1 : (((biprod.fst (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) a =
      (((biprod.fst (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) b :=
      hU.elim _ _
    have h2 : (((biprod.snd (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) a =
      (((biprod.snd (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) b :=
      hV.elim _ _
    have htot := congrArg (fun φ ↦ (φ.hom.app (op ⊤)).hom)
      (biprod.total (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen))
    have ha := LinearMap.congr_fun htot a
    have hb := LinearMap.congr_fun htot b
    change (((biprod.inl (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom)
        ((((biprod.fst (X := OpenExtensionByZero.sheaf R leftOpen)
          (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) a) +
      (((biprod.inr (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom)
        ((((biprod.snd (X := OpenExtensionByZero.sheaf R leftOpen)
          (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) a) = a at ha
    change (((biprod.inl (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom)
        ((((biprod.fst (X := OpenExtensionByZero.sheaf R leftOpen)
          (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) b) +
      (((biprod.inr (X := OpenExtensionByZero.sheaf R leftOpen)
        (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom)
        ((((biprod.snd (X := OpenExtensionByZero.sheaf R leftOpen)
          (Y := OpenExtensionByZero.sheaf R rightOpen)).hom.app (op ⊤)).hom) b) = b at hb
    rw [← ha, ← hb, h1, h2]
  obtain ⟨x, y, hxy⟩ := unitInterval_globalSections_sup_nontrivial R
  obtain ⟨a, ha⟩ := hsurj x
  obtain ⟨b, hb⟩ := hsurj y
  exact hxy (ha.symm.trans ((congrArg _ (hdom.elim a b)).trans hb))

end

end BorelMooreMayerVietorisExamples
