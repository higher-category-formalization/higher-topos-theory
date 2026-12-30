module

public import HigherToposTheory.Chapter6.BorelMooreHypercoverCounterexample
public import HigherToposTheory.Chapter4.PushoutPasting
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import HigherToposTheory.Chapter4.DoldKanMappingFibers
import HigherToposTheory.Chapter4.DiscreteHomReplacement
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import HigherToposTheory.Chapter2.CartesianInitialObjects
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.PushoutPasting

/-!
# Binary Mayer–Vietoris for the Borel–Moore cochain and chain complexes (Toward HTT 6.5.4.8)

This module supplies **Unit A (`6548-A`)** toward
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704)
(April 9, 2017 PDF, printed pp. 685–686): the literal binary Mayer–Vietoris short exact
sequence of extension-by-zero sheaves, exactness of the functorial Godement global-section
resolution `Γ(X, I^•(-))`, the canonical mapping-cone quasi-isomorphism, and the resulting
homotopy pushout and pullback squares in `ModCat k`.

## Attribution

The mathematical route follows `@Yonoha`'s ordinary covering-descent handoff on Hub `#3644`:
- Binary Mayer–Vietoris and functorial Godement resolution exactness (§§1–2, §5):
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206`
- Binary diagonal/difference exactness control (§2):
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986`

## Main results

1. **Stalks and sheaf Mayer–Vietoris (`mayerVietorisSheafShortComplex_shortExact`)**:
   For any topological space `X`, any commutative ring `R` (all characteristics, including
   characteristic `2`), and any opens `U, V : Opens X`, the literal short complex
   `0 → K_{U ⊓ V} --(m₁, -m₂)--> K_U ⊞ K_V --(m₃, m₄)--> K_{U ⊔ V} → 0`
   in `X.Sheaf (ModuleCat.{u} R)` is short exact, verified directly on stalks.
2. **Exactness of the Godement global-section complex (`godementGlobalComplexFunctor_shortExact`)**:
   Over any field `k`, `godementFunctor X k`, every iterated cokernel `godementCokernelFunctor X k n`,
   and the global-section cochain functor `Γ(X, I^•(-))` are additive and exact. Consequently,
   for all opens `U, V : Opens X`, both
   `0 → C(U ⊓ V) → C(U) ⊞ C(V) → C(U ⊔ V) → 0` (`mayerVietorisCochainShortComplex_shortExact`)
   and its field-dual Borel–Moore sequence
   `0 → H_BM(U ⊔ V) → H_BM(U) ⊞ H_BM(V) → H_BM(U ⊓ V) → 0`
   (`mayerVietorisBorelMooreShortComplex_shortExact`) are short exact, and `C(⊥)`, `H_BM(⊥)` are
   zero.
3. **Canonical mapping-cone quasi-isomorphism (`quasiIso_mayerVietorisMappingConeDesc`)**:
   After extending `C(-)` to `ℤ`-indexed cochain complexes via `ComplexShape.embeddingUpNat`,
   the canonical comparison `CochainComplex.mappingCone.descShortComplex` from the mapping cone of
   `(C(m₁), -C(m₂))` to `C(U ⊔ V)` is a quasi-isomorphism.
4. **Homotopy pushout and pullback squares in `ModCat k` (`isPushoutSquare_modCatSquare_of_shortExact`,
   `isPullbackSquare_modCatSquare_of_shortExact`, `isPushoutSquare_borelMooreCochainSquare`,
   `isPullbackSquare_borelMooreSquare`, `isPushoutSquare_borelMooreSquare_op`)**:
   Any commutative square of chain complexes over a field `k` whose Mayer–Vietoris totalization
   `0 → A → B₁ ⊞ B₂ → C → 0` is short exact induces both a pushout square and a pullback square in
   the `∞`-category `ModCat k` (proved via degreewise vector-space splittings, Dold–Kan mapping
   fibers, explicit 3-object cospan injective fibrancy, and the HTT 4.2.4.1 / 4.2.4.8 recognition
   theorem). Specializing yields the binary Mayer–Vietoris pushout/pullback squares and initial/final
   empty-open values for both `borelMooreCochainChainFunctor` and `borelMooreFunctor`, together with
   their exact factorizations through `ordinaryToModCat` for finite-subfamily induction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite
open HigherToposTheory.OpenExtensionByZero
open HigherToposTheory.BorelMooreHypercoverCounterexample
open scoped ZeroObject Classical

namespace HigherToposTheory.BorelMooreMayerVietoris

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Stalks of `OpenExtensionByZero.sheaf` and Binary Sheaf Mayer–Vietoris -/

section StalkExactness

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

/-- Short exactness of a short complex in `X.Sheaf (ModuleCat.{u} R)` is detected on stalks. -/
theorem sheaf_shortExact_iff_stalks (S : ShortComplex (X.Sheaf (ModuleCat.{u} R))) :
    S.ShortExact ↔
      ∀ x : X, (S.map (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x)).ShortExact := by
  constructor
  · intro hS x
    let F := TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x
    have hex : (S.map F).Exact :=
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS.exact x
    have hmono : Mono (S.map F).f := by
      have h0 : (ShortComplex.mk (0 : (0 : X.Sheaf (ModuleCat.{u} R)) ⟶ S.X₁) S.f (by simp)).Exact := by
        rw [ShortComplex.exact_iff_mono _ (by simp)]
        exact hS.mono_f
      have h0x := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1 h0 x
      exact (ShortComplex.exact_iff_mono _ (by simp [ShortComplex.map])).1 h0x
    have hepi : Epi (S.map F).g := by
      have h0 : (ShortComplex.mk S.g (0 : S.X₃ ⟶ (0 : X.Sheaf (ModuleCat.{u} R))) (by simp)).Exact := by
        rw [ShortComplex.exact_iff_epi _ (by simp)]
        exact hS.epi_g
      have h0x := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1 h0 x
      exact (ShortComplex.exact_iff_epi _ (by simp [ShortComplex.map])).1 h0x
    exact ShortComplex.ShortExact.mk' hex hmono hepi
  · intro hx
    have hex : S.Exact :=
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).2 fun x ↦ (hx x).exact
    have hmono : Mono S.f := by
      have h0 : (ShortComplex.mk (0 : (0 : X.Sheaf (ModuleCat.{u} R)) ⟶ S.X₁) S.f (by simp)).Exact := by
        rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
        intro x
        rw [ShortComplex.exact_iff_mono _ (by simp [ShortComplex.map])]
        exact (hx x).mono_f
      exact (ShortComplex.exact_iff_mono _ (by simp)).1 h0
    have hepi : Epi S.g := by
      have h0 : (ShortComplex.mk S.g (0 : S.X₃ ⟶ (0 : X.Sheaf (ModuleCat.{u} R))) (by simp)).Exact := by
        rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
        intro x
        rw [ShortComplex.exact_iff_epi _ (by simp [ShortComplex.map])]
        exact (hx x).epi_g
      exact (ShortComplex.exact_iff_epi _ (by simp)).1 h0
    exact ShortComplex.ShortExact.mk' hex hmono hepi

/-- The extension-by-zero sheaf on the empty open `⊥` is zero. -/
theorem isZero_sheaf_bot : IsZero (OpenExtensionByZero.sheaf (X := X) R ⊥) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply moduleSheaf_hom_ext R
  intro U s
  apply Subtype.ext
  funext x
  exact s.property.2 x (by simp)

/-- Evaluation of a supported section on an open neighborhood `U ∋ x` at the point `x`. -/
def evalAtPointLinear (W : Opens X) (x : X) (U : (OpenNhds x)ᵒᵖ) :
    supported R W U.unop.1 →ₗ[R] R where
  toFun s := s.val ⟨x, U.unop.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of a germ of `OpenExtensionByZero.sheaf R W` at `x : X`. -/
def stalkEval (W : Opens X) (x : X) :
    (OpenExtensionByZero.sheaf R W).presheaf.stalk x ⟶ ModuleCat.of R R :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ (OpenExtensionByZero.sheaf R W).presheaf)
    { pt := ModuleCat.of R R
      ι :=
        { app := fun U ↦ ModuleCat.ofHom (evalAtPointLinear R W x U)
          naturality := fun _ _ _ ↦ by
            apply ModuleCat.hom_ext
            ext s
            rfl } }

@[simp] theorem germ_comp_stalkEval (W : Opens X) (x : X) (U : OpenNhds x) :
    (OpenExtensionByZero.sheaf R W).presheaf.germ U.1 x U.2 ≫ stalkEval R W x =
      ModuleCat.ofHom (evalAtPointLinear R W x (op U)) :=
  colimit.ι_desc _ (op U)

/-- Every germ of `OpenExtensionByZero.sheaf R W` at a point `x` is determined by its value at `x`:
if a section vanishes at `x`, it vanishes on an open neighborhood of `x` by local constancy. -/
theorem germ_eq_zero_of_eval_eq_zero (W : Opens X) {x : X} (U : OpenNhds x)
    (s : supported R W U.1) (hs : s.val ⟨x, U.2⟩ = 0) :
    (OpenExtensionByZero.sheaf R W).presheaf.germ U.1 x U.2 s = 0 := by
  obtain ⟨O, hO, hxO, he⟩ := s.property.1 ⟨x, U.2⟩
  let V : OpenNhds x := ⟨⟨(U.1 : Set X) ∩ O, U.1.isOpen.inter hO⟩, ⟨U.2, hxO⟩⟩
  have hVU : V.1 ≤ U.1 := Set.inter_subset_left
  have hres : restrict R W hVU s = 0 := by
    apply Subtype.ext
    funext y
    exact (he ⟨y.val, y.property.1⟩ y.property.2).trans hs
  have hg := (OpenExtensionByZero.sheaf R W).presheaf.germ_res (homOfLE hVU) x V.2
  have h1 := ConcreteCategory.congr_hom hg s
  change (OpenExtensionByZero.sheaf R W).presheaf.germ V.1 x V.2 (restrict R W hVU s) =
    (OpenExtensionByZero.sheaf R W).presheaf.germ U.1 x U.2 s at h1
  rw [← h1, hres, map_zero]

/-- Outside the support open `W`, the stalk of `OpenExtensionByZero.sheaf R W` is zero. -/
theorem stalkZero_of_not_mem (W : Opens X) {x : X} (hx : x ∉ W) :
    IsZero ((OpenExtensionByZero.sheaf R W).presheaf.stalk x) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext s
  change (OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s = 0
  exact germ_eq_zero_of_eval_eq_zero R W U.unop s (s.property.2 ⟨x, U.unop.2⟩ hx)

/-- Scalar multiple of the unit germ on `W` at a point `x ∈ W`. -/
def stalkUnitMap (W : Opens X) {x : X} (hx : x ∈ W) :
    ModuleCat.of R R ⟶ (OpenExtensionByZero.sheaf R W).presheaf.stalk x :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _
    ((OpenExtensionByZero.sheaf R W).presheaf.germ W x hx (unitSection R W)))

/-- At a point `x ∈ W`, the stalk of `OpenExtensionByZero.sheaf R W` is canonically isomorphic
to `R` via evaluation at `x`. -/
def stalkIso_of_mem (W : Opens X) {x : X} (hx : x ∈ W) :
    (OpenExtensionByZero.sheaf R W).presheaf.stalk x ≅ ModuleCat.of R R where
  hom := stalkEval R W x
  inv := stalkUnitMap R W hx
  hom_inv_id := by
    apply colimit.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext s
    let V : OpenNhds x := ⟨U.unop.1 ⊓ W, ⟨U.unop.2, hx⟩⟩
    let r : R := s.val ⟨x, U.unop.2⟩
    have hVU : V.1 ≤ U.unop.1 := inf_le_left
    have hVW : V.1 ≤ W := inf_le_right
    have hdiff : (restrict R W hVU s - r • restrict R W hVW (unitSection R W)).val
        ⟨x, V.2⟩ = 0 := by
      change s.val ⟨x, U.unop.2⟩ - r * 1 = 0
      rw [mul_one, sub_self]
    have hgerm0 := germ_eq_zero_of_eval_eq_zero R W V _ hdiff
    rw [map_sub, map_smul] at hgerm0
    have h1 := ConcreteCategory.congr_hom
      ((OpenExtensionByZero.sheaf R W).presheaf.germ_res (homOfLE hVU) x V.2) s
    have h2 := ConcreteCategory.congr_hom
      ((OpenExtensionByZero.sheaf R W).presheaf.germ_res (homOfLE hVW) x V.2) (unitSection R W)
    change (OpenExtensionByZero.sheaf R W).presheaf.germ V.1 x V.2 (restrict R W hVU s) =
      (OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s at h1
    change (OpenExtensionByZero.sheaf R W).presheaf.germ V.1 x V.2 (restrict R W hVW (unitSection R W)) =
      (OpenExtensionByZero.sheaf R W).presheaf.germ W x hx (unitSection R W) at h2
    rw [h1, h2] at hgerm0
    have heq : (OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s =
        r • (OpenExtensionByZero.sheaf R W).presheaf.germ W x hx (unitSection R W) :=
      sub_eq_zero.mp hgerm0
    change (stalkUnitMap R W hx).hom ((stalkEval R W x).hom
      ((OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s)) =
      (OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s
    have heval : (stalkEval R W x).hom
        ((OpenExtensionByZero.sheaf R W).presheaf.germ U.unop.1 x U.unop.2 s) = r :=
      ConcreteCategory.congr_hom (germ_comp_stalkEval R W x U.unop) s
    rw [heval]
    exact heq.symm
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (stalkEval R W x).hom (r • (OpenExtensionByZero.sheaf R W).presheaf.germ W x hx (unitSection R W)) = r
    rw [map_smul]
    have h1 : (stalkEval R W x).hom
        ((OpenExtensionByZero.sheaf R W).presheaf.germ W x hx (unitSection R W)) = 1 :=
      ConcreteCategory.congr_hom (germ_comp_stalkEval R W x ⟨W, hx⟩) (unitSection R W)
    rw [h1, smul_eq_mul, mul_one]

/-- Support inclusion commutes with `stalkEval` at every point `x : X`. -/
theorem stalkMap_supportInclusion_comp_stalkEval {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (supportInclusion R h).hom ≫
      stalkEval R W₂ x = stalkEval R W₁ x := by
  apply colimit.hom_ext
  intro U
  change ((OpenExtensionByZero.sheaf R W₁).presheaf.germ U.unop.1 x U.unop.2 ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (supportInclusion R h).hom) ≫
      stalkEval R W₂ x =
    (OpenExtensionByZero.sheaf R W₁).presheaf.germ U.unop.1 x U.unop.2 ≫ stalkEval R W₁ x
  have h1 : (OpenExtensionByZero.sheaf R W₁).presheaf.germ U.unop.1 x U.unop.2 ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (supportInclusion R h).hom =
      (supportInclusion R h).hom.app (op U.unop.1) ≫
        (OpenExtensionByZero.sheaf R W₂).presheaf.germ U.unop.1 x U.unop.2 :=
    TopCat.Presheaf.stalkFunctor_map_germ _ _ _ (supportInclusion R h).hom
  rw [h1, Category.assoc, germ_comp_stalkEval, germ_comp_stalkEval]
  apply ModuleCat.hom_ext
  ext s
  rfl

/-- Under `stalkIso_of_mem`, the support inclusion `K_{W₁} ⟶ K_{W₂}` is the identity on `R`
at every point `x ∈ W₁`. -/
theorem stalkMap_supportInclusion_of_mem {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {x : X} (hx : x ∈ W₁) :
    (stalkIso_of_mem R W₁ hx).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (supportInclusion R h).hom ≫
      (stalkIso_of_mem R W₂ (h hx)).hom = 𝟙 (ModuleCat.of R R) := by
  change (stalkIso_of_mem R W₁ hx).inv ≫
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (supportInclusion R h).hom ≫
        stalkEval R W₂ x) = 𝟙 (ModuleCat.of R R)
  rw [stalkMap_supportInclusion_comp_stalkEval]
  exact (stalkIso_of_mem R W₁ hx).inv_hom_id

/-! #### Literal binary Mayer–Vietoris short exact sequence of sheaves -/

/-- The first arrow `(m₁, -m₂) : K_{U ⊓ V} ⟶ K_U ⊞ K_V` in the binary Mayer–Vietoris sequence. -/
def mayerVietorisSheafF (U V : Opens X) :
    OpenExtensionByZero.sheaf R (U ⊓ V) ⟶
      OpenExtensionByZero.sheaf R U ⊞ OpenExtensionByZero.sheaf R V :=
  biprod.lift (supportInclusion R inf_le_left) (-supportInclusion R inf_le_right)

/-- The second arrow `(m₃, m₄) : K_U ⊞ K_V ⟶ K_{U ⊔ V}` in the binary Mayer–Vietoris sequence. -/
def mayerVietorisSheafG (U V : Opens X) :
    OpenExtensionByZero.sheaf R U ⊞ OpenExtensionByZero.sheaf R V ⟶
      OpenExtensionByZero.sheaf R (U ⊔ V) :=
  biprod.desc (supportInclusion R le_sup_left) (supportInclusion R le_sup_right)

theorem mayerVietorisSheaf_zero (U V : Opens X) :
    mayerVietorisSheafF R U V ≫ mayerVietorisSheafG R U V = 0 := by
  dsimp only [mayerVietorisSheafF, mayerVietorisSheafG]
  rw [biprod.lift_desc, Preadditive.neg_comp]
  have heq : supportInclusion R (inf_le_left : U ⊓ V ≤ U) ≫
      supportInclusion R (le_sup_left : U ≤ U ⊔ V) =
      supportInclusion R (inf_le_right : U ⊓ V ≤ V) ≫
      supportInclusion R (le_sup_right : V ≤ U ⊔ V) := by
    apply moduleSheaf_hom_ext R
    intro W s
    rfl
  rw [heq, add_neg_cancel]

/-- The literal binary Mayer–Vietoris short complex of sheaves
`K_{U ⊓ V} --(m₁, -m₂)--> K_U ⊞ K_V --(m₃, m₄)--> K_{U ⊔ V}`. -/
def mayerVietorisSheafShortComplex (U V : Opens X) :
    ShortComplex (X.Sheaf (ModuleCat.{u} R)) :=
  ShortComplex.mk (mayerVietorisSheafF R U V) (mayerVietorisSheafG R U V)
    (mayerVietorisSheaf_zero R U V)

private theorem moduleCat_shortExact_of_linear
    (S : ShortComplex (ModuleCat.{u} R))
    (hinj : Function.Injective S.f.hom)
    (hsurj : Function.Surjective S.g.hom)
    (hex : ∀ b : S.X₂, S.g.hom b = 0 → ∃ a : S.X₁, S.f.hom a = b) :
    S.ShortExact := by
  have hmono : Mono S.f := (ModuleCat.mono_iff_injective S.f).2 hinj
  have hepi : Epi S.g := (ModuleCat.epi_iff_surjective S.g).2 hsurj
  have hEx : S.Exact := (S.moduleCat_exact_iff).2 hex
  exact ShortComplex.ShortExact.mk' hEx hmono hepi

/-- Canonical isomorphism `F(A ⊞ B) ≅ F(A) ⊞ F(B)` for any additive functor `F`. -/
private def additiveMapBiprod {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] (A B : C) : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, ← F.map_comp,
        biprod.inl_fst, F.map_id, Category.comp_id, biprod.inl_fst]
    · rw [Category.assoc, Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, ← F.map_comp,
        biprod.inl_snd, F.map_zero, Category.comp_id, biprod.inl_snd]
    · rw [Category.assoc, Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, ← F.map_comp,
        biprod.inr_fst, F.map_zero, Category.comp_id, biprod.inr_fst]
    · rw [Category.assoc, Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, ← F.map_comp,
        biprod.inr_snd, F.map_id, Category.comp_id, biprod.inr_snd]

/-- Right unitor isomorphism `A ⊞ B ≅ A` when `B` is zero. -/
private def biprodIsoLeftOfIsZero {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {A B : C} (hB : IsZero B) : A ⊞ B ≅ A where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.id_comp]
    · exact hB.eq_of_tgt _ _
  inv_hom_id := biprod.inl_fst

/-- Left unitor isomorphism `A ⊞ B ≅ B` when `A` is zero. -/
private def biprodIsoRightOfIsZero {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {A B : C} (hA : IsZero A) : A ⊞ B ≅ B where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext
    · exact hA.eq_of_tgt _ _
    · rw [Category.assoc, biprod.inr_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := biprod.inr_snd

/-- A biproduct of two zero objects is zero. -/
private theorem isZero_biprod_of_isZero {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {A B : C} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⊞ B) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact hA.eq_of_tgt _ _
  · exact hB.eq_of_tgt _ _

/-- **Binary Mayer–Vietoris short exact sequence of sheaves**: for any topological space `X`,
any commutative ring `R` (all characteristics, including characteristic `2`), and any opens
`U, V : Opens X`, the literal short complex
`0 → K_{U ⊓ V} --(m₁, -m₂)--> K_U ⊞ K_V --(m₃, m₄)--> K_{U ⊔ V} → 0`
is short exact in `X.Sheaf (ModuleCat.{u} R)`. -/
theorem mayerVietorisSheafShortComplex_shortExact (U V : Opens X) :
    (mayerVietorisSheafShortComplex R U V).ShortExact := by
  rw [sheaf_shortExact_iff_stalks]
  intro x
  let F := TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x
  have : F.Additive := inferInstance
  let Sx := (mayerVietorisSheafShortComplex R U V).map F
  let m1 := supportInclusion R (inf_le_left : U ⊓ V ≤ U)
  let m2 := supportInclusion R (inf_le_right : U ⊓ V ≤ V)
  let m3 := supportInclusion R (le_sup_left : U ≤ U ⊔ V)
  let m4 := supportInclusion R (le_sup_right : V ≤ U ⊔ V)
  have hmcomp : m1 ≫ m3 = m2 ≫ m4 := by
    apply moduleSheaf_hom_ext R; intro _ _; rfl
  have hS'zero : biprod.lift (F.map m1) (-F.map m2) ≫ biprod.desc (F.map m3) (F.map m4) = 0 := by
    rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp, hmcomp, add_neg_cancel]
  let S' : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (biprod.lift (F.map m1) (-F.map m2)) (biprod.desc (F.map m3) (F.map m4)) hS'zero
  let eBiprod : Sx.X₂ ≅ S'.X₂ :=
    additiveMapBiprod F (OpenExtensionByZero.sheaf R U) (OpenExtensionByZero.sheaf R V)
  have hIsoS : Sx ≅ S' :=
    ShortComplex.isoMk (Iso.refl _) eBiprod (Iso.refl _)
      (by
        change 𝟙 _ ≫ S'.f = Sx.f ≫ eBiprod.hom
        rw [Category.id_comp]
        apply biprod.hom_ext
        · change S'.f ≫ biprod.fst = F.map (mayerVietorisSheafF R U V) ≫ eBiprod.hom ≫ biprod.fst
          dsimp only [S', eBiprod, additiveMapBiprod, mayerVietorisSheafF]
          rw [biprod.lift_fst, biprod.lift_fst, ← F.map_comp, biprod.lift_fst]
        · change S'.f ≫ biprod.snd = F.map (mayerVietorisSheafF R U V) ≫ eBiprod.hom ≫ biprod.snd
          dsimp only [S', eBiprod, additiveMapBiprod, mayerVietorisSheafF]
          rw [biprod.lift_snd, biprod.lift_snd, ← F.map_comp, biprod.lift_snd, F.map_neg])
      (by
        change eBiprod.hom ≫ S'.g = Sx.g ≫ 𝟙 _
        rw [Category.comp_id]
        apply (cancel_epi eBiprod.inv).1
        rw [Iso.inv_hom_id_assoc]
        apply biprod.hom_ext'
        · change biprod.inl ≫ S'.g = (biprod.inl ≫ eBiprod.inv) ≫ F.map (mayerVietorisSheafG R U V)
          dsimp only [eBiprod, additiveMapBiprod, mayerVietorisSheafG, S']
          rw [biprod.inl_desc, biprod.inl_desc, ← F.map_comp, biprod.inl_desc]
        · change biprod.inr ≫ S'.g = (biprod.inr ≫ eBiprod.inv) ≫ F.map (mayerVietorisSheafG R U V)
          dsimp only [eBiprod, additiveMapBiprod, mayerVietorisSheafG, S']
          rw [biprod.inr_desc, biprod.inr_desc, ← F.map_comp, biprod.inr_desc])
  suffices hS' : S'.ShortExact from ShortComplex.shortExact_of_iso hIsoS.symm hS'
  by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V
  · -- Case 1: x ∈ U and x ∈ V → R --(1,-1)--> R ⊞ R --(1,1)--> R
    let e1 : S'.X₁ ≅ ModuleCat.of R R := stalkIso_of_mem R (U ⊓ V) ⟨hxU, hxV⟩
    let eU : F.obj (OpenExtensionByZero.sheaf R U) ≅ ModuleCat.of R R := stalkIso_of_mem R U hxU
    let eV : F.obj (OpenExtensionByZero.sheaf R V) ≅ ModuleCat.of R R := stalkIso_of_mem R V hxV
    let e3 : S'.X₃ ≅ ModuleCat.of R R := stalkIso_of_mem R (U ⊔ V) (Or.inl hxU)
    let M : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk
        (biprod.lift (𝟙 (ModuleCat.of R R)) (-𝟙 (ModuleCat.of R R)))
        (biprod.desc (𝟙 (ModuleCat.of R R)) (𝟙 (ModuleCat.of R R)))
        (by rw [biprod.lift_desc, Preadditive.neg_comp, Category.id_comp, add_neg_cancel])
    have hIsoM : S' ≅ M :=
      ShortComplex.isoMk e1 (biprod.mapIso eU eV) e3
        (by
          apply biprod.hom_ext
          · simp only [S', M, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
              biprod.lift_fst_assoc, biprod.lift_fst, Category.comp_id]
            exact (stalkMap_supportInclusion_comp_stalkEval R inf_le_left x).symm
          · simp only [S', M, Category.assoc, biprod.mapIso_hom, biprod.map_snd,
              biprod.lift_snd_assoc, biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg,
              Category.comp_id]
            exact congrArg Neg.neg (stalkMap_supportInclusion_comp_stalkEval R inf_le_right x).symm)
        (by
          apply biprod.hom_ext'
          · simp only [S', M, biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc_assoc,
              biprod.inl_desc, Category.comp_id]
            exact (stalkMap_supportInclusion_comp_stalkEval R le_sup_left x).symm
          · simp only [S', M, biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc_assoc,
              biprod.inr_desc, Category.comp_id]
            exact (stalkMap_supportInclusion_comp_stalkEval R le_sup_right x).symm)
    refine ShortComplex.shortExact_of_iso hIsoM.symm ?_
    let RR : ModuleCat.{u} R := ModuleCat.of R R
    let eProd : (RR ⊞ RR) ≅ ModuleCat.of R (R × R) :=
      { hom := ModuleCat.ofHom
          ((biprod.fst (X := RR) (Y := RR)).hom.prod (biprod.snd (X := RR) (Y := RR)).hom)
        inv := ModuleCat.ofHom
          ((biprod.inl (X := RR) (Y := RR)).hom.comp (LinearMap.fst R R R) +
            (biprod.inr (X := RR) (Y := RR)).hom.comp (LinearMap.snd R R R))
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
          change (biprod.inl (X := RR) (Y := RR)).hom ((biprod.fst (X := RR) (Y := RR)).hom v) +
            (biprod.inr (X := RR) (Y := RR)).hom ((biprod.snd (X := RR) (Y := RR)).hom v) = v
          exact ConcreteCategory.congr_hom (biprod.total (X := RR) (Y := RR)) v
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩
          change ((biprod.fst (X := RR) (Y := RR)).hom
              ((biprod.inl (X := RR) (Y := RR)).hom a + (biprod.inr (X := RR) (Y := RR)).hom b),
            (biprod.snd (X := RR) (Y := RR)).hom
              ((biprod.inl (X := RR) (Y := RR)).hom a + (biprod.inr (X := RR) (Y := RR)).hom b)) = (a, b)
          rw [map_add, map_add,
            ← ConcreteCategory.comp_apply, biprod.inl_fst,
            ← ConcreteCategory.comp_apply, biprod.inr_fst,
            ← ConcreteCategory.comp_apply, biprod.inl_snd,
            ← ConcreteCategory.comp_apply, biprod.inr_snd]
          exact Prod.ext (add_zero a) (zero_add b) }
    let M' : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk
        (ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).prod (-LinearMap.id)))
        (ModuleCat.ofHom (LinearMap.fst R R R + LinearMap.snd R R R))
        (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; change a + (-a) = 0; exact add_neg_cancel a)
    have hIsoM' : M ≅ M' :=
      ShortComplex.isoMk (Iso.refl RR) eProd (Iso.refl RR)
        (by
          change 𝟙 RR ≫ M'.f = M.f ≫ eProd.hom
          rw [Category.id_comp]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
          have h1 : (biprod.fst (X := RR) (Y := RR)).hom (M.f.hom a) = a := by
            rw [← ConcreteCategory.comp_apply]
            exact ConcreteCategory.congr_hom (biprod.lift_fst (𝟙 RR) (-𝟙 RR)) a
          have h2 : (biprod.snd (X := RR) (Y := RR)).hom (M.f.hom a) = -a := by
            rw [← ConcreteCategory.comp_apply]
            exact ConcreteCategory.congr_hom (biprod.lift_snd (𝟙 RR) (-𝟙 RR)) a
          exact Prod.ext h1.symm h2.symm)
        (by
          change eProd.hom ≫ M'.g = M.g ≫ 𝟙 RR
          rw [Category.comp_id, ← Iso.eq_inv_comp]
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩
          change a + b = M.g.hom ((biprod.inl (X := RR) (Y := RR)).hom a +
            (biprod.inr (X := RR) (Y := RR)).hom b)
          rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
          have hg1 := ConcreteCategory.congr_hom (biprod.inl_desc (𝟙 RR) (𝟙 RR)) a
          have hg2 := ConcreteCategory.congr_hom (biprod.inr_desc (𝟙 RR) (𝟙 RR)) b
          exact (congrArg₂ (· + ·) hg1 hg2).symm)
    refine ShortComplex.shortExact_of_iso hIsoM'.symm ?_
    refine moduleCat_shortExact_of_linear R M' ?_ ?_ ?_
    · intro a b hab
      exact congrArg Prod.fst hab
    · intro c
      exact ⟨(c, 0), by change c + 0 = c; exact add_zero c⟩
    · rintro ⟨a, b⟩ hab
      change a + b = 0 at hab
      refine ⟨a, Prod.ext rfl ?_⟩
      change -a = b
      exact (eq_neg_of_add_eq_zero_right hab).symm
  · -- Case 2: x ∈ U, x ∉ V → 0 → R ⊞ 0 → R
    have hz1 : IsZero S'.X₁ := stalkZero_of_not_mem R (U ⊓ V) (fun h ↦ hxV h.2)
    have hzV : IsZero (F.obj (OpenExtensionByZero.sheaf R V)) := stalkZero_of_not_mem R V hxV
    let eU : F.obj (OpenExtensionByZero.sheaf R U) ≅ ModuleCat.of R R := stalkIso_of_mem R U hxU
    let e3 : S'.X₃ ≅ ModuleCat.of R R := stalkIso_of_mem R (U ⊔ V) (Or.inl hxU)
    let eMid : S'.X₂ ≅ ModuleCat.of R R :=
      biprodIsoLeftOfIsZero hzV ≪≫ eU
    let M : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (0 : (0 : ModuleCat.{u} R) ⟶ ModuleCat.of R R) (𝟙 _) (by simp)
    have hIsoM : S' ≅ M :=
      ShortComplex.isoMk hz1.isoZero eMid e3
        (hz1.eq_of_src _ _)
        (by
          apply biprod.hom_ext'
          · simp only [S', M, eMid, biprodIsoLeftOfIsZero, Iso.trans_hom, biprod.inl_fst_assoc,
              biprod.inl_desc_assoc, Category.comp_id]
            exact (stalkMap_supportInclusion_comp_stalkEval R le_sup_left x).symm
          · exact hzV.eq_of_src _ _)
    refine ShortComplex.shortExact_of_iso hIsoM.symm ?_
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_mono M rfl).2 inferInstance)
      inferInstance inferInstance
  · -- Case 3: x ∉ U, x ∈ V → 0 → 0 ⊞ R → R
    have hz1 : IsZero S'.X₁ := stalkZero_of_not_mem R (U ⊓ V) (fun h ↦ hxU h.1)
    have hzU : IsZero (F.obj (OpenExtensionByZero.sheaf R U)) := stalkZero_of_not_mem R U hxU
    let eV : F.obj (OpenExtensionByZero.sheaf R V) ≅ ModuleCat.of R R := stalkIso_of_mem R V hxV
    let e3 : S'.X₃ ≅ ModuleCat.of R R := stalkIso_of_mem R (U ⊔ V) (Or.inr hxV)
    let eMid : S'.X₂ ≅ ModuleCat.of R R :=
      biprodIsoRightOfIsZero hzU ≪≫ eV
    let M : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (0 : (0 : ModuleCat.{u} R) ⟶ ModuleCat.of R R) (𝟙 _) (by simp)
    have hIsoM : S' ≅ M :=
      ShortComplex.isoMk hz1.isoZero eMid e3
        (hz1.eq_of_src _ _)
        (by
          apply biprod.hom_ext'
          · exact hzU.eq_of_src _ _
          · simp only [S', M, eMid, biprodIsoRightOfIsZero, Iso.trans_hom, biprod.inr_snd_assoc,
              biprod.inr_desc_assoc, Category.comp_id]
            exact (stalkMap_supportInclusion_comp_stalkEval R le_sup_right x).symm)
    refine ShortComplex.shortExact_of_iso hIsoM.symm ?_
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_mono M rfl).2 inferInstance)
      inferInstance inferInstance
  · -- Case 4: x ∉ U, x ∉ V → 0 → 0 ⊞ 0 → 0
    have hz1 : IsZero S'.X₁ := stalkZero_of_not_mem R (U ⊓ V) (fun h ↦ hxU h.1)
    have hzU : IsZero (F.obj (OpenExtensionByZero.sheaf R U)) := stalkZero_of_not_mem R U hxU
    have hzV : IsZero (F.obj (OpenExtensionByZero.sheaf R V)) := stalkZero_of_not_mem R V hxV
    have hz2 : IsZero S'.X₂ := isZero_biprod_of_isZero hzU hzV
    have hz3 : IsZero S'.X₃ := stalkZero_of_not_mem R (U ⊔ V) (fun h ↦ h.elim hxU hxV)
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_isZero_homology S').2 (S'.isZero_homology_of_isZero_X₂ hz2))
      (hz1.mono _) (hz3.epi _)

end StalkExactness

/-! ### Section 2: Additivity and Exactness of the Godement Resolution & Global Sections -/

section GodementExactness

variable (X : TopCat.{u}) (k : Type u) [Field k]

/-- Arbitrary products of short exact sequences in `ModuleCat.{u} k` are short exact (AB4*). -/
theorem shortExact_pi_moduleCat {ι : Type u} (S : ι → ShortComplex (ModuleCat.{u} k))
    (hS : ∀ i, (S i).ShortExact) :
    (ShortComplex.mk
      (Limits.Pi.map fun i ↦ (S i).f)
      (Limits.Pi.map fun i ↦ (S i).g)
      (by
        apply Limits.Pi.hom_ext
        intro i
        rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, (S i).zero,
          Limits.comp_zero, Limits.zero_comp])).ShortExact := by
  let P1 := ModuleCat.piIsoPi (fun i ↦ (S i).X₁)
  let P2 := ModuleCat.piIsoPi (fun i ↦ (S i).X₂)
  let P3 := ModuleCat.piIsoPi (fun i ↦ (S i).X₃)
  let M1 := ModuleCat.of k (∀ i : ι, (S i).X₁)
  let M2 := ModuleCat.of k (∀ i : ι, (S i).X₂)
  let M3 := ModuleCat.of k (∀ i : ι, (S i).X₃)
  let fProd : M1 ⟶ M2 := ModuleCat.ofHom
    { toFun := fun (v : ∀ i, (S i).X₁) i ↦ (S i).f.hom (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun i ↦ map_smul _ _ _ }
  let gProd : M2 ⟶ M3 := ModuleCat.ofHom
    { toFun := fun (v : ∀ i, (S i).X₂) i ↦ (S i).g.hom (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun i ↦ map_smul _ _ _ }
  let Sprod : ShortComplex (ModuleCat.{u} k) :=
    ShortComplex.mk fProd gProd (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      funext i
      exact ConcreteCategory.congr_hom (S i).zero (v i))
  let SPi : ShortComplex (ModuleCat.{u} k) :=
    ShortComplex.mk
      (Limits.Pi.map fun i ↦ (S i).f)
      (Limits.Pi.map fun i ↦ (S i).g)
      (by
        apply Limits.Pi.hom_ext
        intro i
        rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, (S i).zero,
          Limits.comp_zero, Limits.zero_comp])
  have hIso : SPi ≅ Sprod :=
    ShortComplex.isoMk P1 P2 P3
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext i
        exact (ConcreteCategory.congr_hom (Limits.Pi.map_π (fun j ↦ (S j).f) i) v).symm)
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext i
        exact (ConcreteCategory.congr_hom (Limits.Pi.map_π (fun j ↦ (S j).g) i) v).symm)
  refine ShortComplex.shortExact_of_iso hIso.symm ?_
  refine moduleCat_shortExact_of_linear k Sprod ?_ ?_ ?_
  · intro u v huv
    funext i
    exact (ModuleCat.mono_iff_injective (S i).f).1 (hS i).mono_f (congrFun huv i)
  · intro w
    choose v hv using fun i ↦ (ModuleCat.epi_iff_surjective (S i).g).1 (hS i).epi_g (w i)
    exact ⟨v, funext hv⟩
  · intro v hv
    choose u hu using fun i ↦ ((S i).moduleCat_exact_iff.1 (hS i).exact) (v i) (congrFun hv i)
    exact ⟨u, funext hu⟩

/-- The terminal object of `ModuleCat.{u} k` is a zero object. -/
private theorem isZero_terminal_moduleCat : IsZero (⊤_ (ModuleCat.{u} k)) :=
  (isZero_zero (ModuleCat.{u} k)).of_iso
    (terminalIsTerminal.uniqueUpToIso (isZero_zero (ModuleCat.{u} k)).isTerminal)

/-- The skyscraper sheaf functor at `x : X` is additive. -/
instance skyscraperSheafFunctor_additive (x : X) [∀ W : Opens X, Decidable (x ∈ W)] :
    (skyscraperSheafFunctor (C := ModuleCat.{u} k) x).Additive where
  map_add {M N} f g := by
    apply ObjectProperty.hom_ext
    apply TopCat.Presheaf.ext
    intro W
    by_cases hx : x ∈ W
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      simp [skyscraperSheafFunctor, skyscraperPresheafFunctor, hx]
    · have hz : IsZero (((skyscraperSheafFunctor (C := ModuleCat.{u} k) x).obj N).1.obj (op W)) := by
        change IsZero (if x ∈ W then N else ⊤_ (ModuleCat.{u} k))
        rw [ite_eq_right_iff.2 (fun h ↦ (hx h).elim)]
        exact isZero_terminal_moduleCat k
      exact hz.eq_of_tgt _ _

/-- The Godement functor `G(F) = ∏_{x : X} x_*(F_x)` is additive. -/
instance godementFunctor_additive : (godementFunctor X k).Additive where
  map_add {F G} f g := by
    apply Limits.Pi.hom_ext
    intro x
    change (Limits.Pi.map fun y : X ↦ (godementComponent X k y).map (f + g)) ≫
        Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj G) x =
      ((Limits.Pi.map fun y : X ↦ (godementComponent X k y).map f) +
        (Limits.Pi.map fun y : X ↦ (godementComponent X k y).map g)) ≫
        Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj G) x
    rw [Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π, Limits.Pi.map_π,
      Functor.map_add, Preadditive.comp_add]

/-- Evaluation of a sheaf of `k`-modules on a fixed open `W : Opens X`. -/
def sheafEvalFunctor (W : Opens X) : X.Sheaf (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op W)

instance sheafEvalFunctor_additive (W : Opens X) : (sheafEvalFunctor X k W).Additive where
  map_add := rfl

instance sheafEvalFunctor_preservesLimits (W : Opens X) :
    PreservesLimits (sheafEvalFunctor X k W) := by
  dsimp only [sheafEvalFunctor]
  have : PreservesLimits (TopCat.Sheaf.forget (ModuleCat.{u} k) X) := inferInstance
  have : PreservesLimits ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op W)) := inferInstance
  exact Limits.comp_preservesLimits _ _

/-- Applying `godementFunctor X k` and evaluating on ANY open `W : Opens X` sends every short exact
sequence of sheaves to a short exact sequence in `ModuleCat.{u} k`. -/
theorem godementFunctor_eval_shortExact (W : Opens X)
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) :
    (S.map (godementFunctor X k ⋙ sheafEvalFunctor X k W)).ShortExact := by
  let ev := sheafEvalFunctor X k W
  let compS (x : X) : ShortComplex (ModuleCat.{u} k) :=
    S.map (godementComponent X k x ⋙ ev)
  have hComp (x : X) : (compS x).ShortExact := by
    let Fst := TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x
    have hStalk : (S.map Fst).ShortExact := (sheaf_shortExact_iff_stalks k S).1 hS x
    by_cases hx : x ∈ W
    · have hObj (M : ModuleCat.{u} k) :
          (if x ∈ W then M else ⊤_ (ModuleCat.{u} k)) = M :=
        ite_eq_left_iff.2 fun h ↦ (h hx).elim
      have hMap {M N : ModuleCat.{u} k} (f : M ⟶ N) :
          (eqToIso (hObj M)).hom ≫ f =
            ((skyscraperSheafFunctor (C := ModuleCat.{u} k) x).map f).hom.app (op W) ≫
              (eqToIso (hObj N)).hom := by
        change eqToHom (hObj M) ≫ f =
          (SkyscraperPresheafFunctor.map' x f).app (op W) ≫ eqToHom (hObj N)
        simp only [SkyscraperPresheafFunctor.map', dite_eq_left hx, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      have hIso : compS x ≅ S.map Fst :=
        ShortComplex.isoMk (eqToIso (hObj (Fst.obj S.X₁)))
          (eqToIso (hObj (Fst.obj S.X₂))) (eqToIso (hObj (Fst.obj S.X₃)))
          (hMap (Fst.map S.f)) (hMap (Fst.map S.g))
      exact ShortComplex.shortExact_of_iso hIso.symm hStalk
    · have hz (F : X.Sheaf (ModuleCat.{u} k)) :
          IsZero ((godementComponent X k x ⋙ ev).obj F) := by
        change IsZero (if x ∈ W then Fst.obj F else ⊤_ (ModuleCat.{u} k))
        rw [ite_eq_right_iff.2 fun h ↦ (hx h).elim]
        exact isZero_terminal_moduleCat k
      exact ShortComplex.ShortExact.mk'
        ((ShortComplex.exact_iff_isZero_homology _).2
          ((compS x).isZero_homology_of_isZero_X₂ (hz S.X₂)))
        ((hz S.X₁).mono _) ((hz S.X₃).epi _)
  let SPi : ShortComplex (ModuleCat.{u} k) :=
    ShortComplex.mk
      (Limits.Pi.map fun x ↦ (compS x).f)
      (Limits.Pi.map fun x ↦ (compS x).g)
      (by
        apply Limits.Pi.hom_ext
        intro x
        rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, (compS x).zero,
          Limits.comp_zero, Limits.zero_comp])
  have hPi : SPi.ShortExact := shortExact_pi_moduleCat k compS hComp
  let ePi (F : X.Sheaf (ModuleCat.{u} k)) :
      ev.obj ((godementFunctor X k).obj F) ≅
        ∏ᶜ fun x : X ↦ ev.obj ((godementComponent X k x).obj F) :=
    asIso (piComparison ev (fun x : X ↦ (godementComponent X k x).obj F))
  have hIso : S.map (godementFunctor X k ⋙ ev) ≅ SPi :=
    ShortComplex.isoMk (ePi S.X₁) (ePi S.X₂) (ePi S.X₃)
      (by
        apply Limits.Pi.hom_ext
        intro x
        have h1 : piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₁) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₁)) x =
            ev.map (Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj S.X₁) x) :=
          piComparison_comp_π ev _ x
        have h2 : piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₂) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₂)) x =
            ev.map (Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj S.X₂) x) :=
          piComparison_comp_π ev _ x
        change piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₁) ≫
            Limits.Pi.map (fun y : X ↦ ev.map ((godementComponent X k y).map S.f)) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₂)) x =
          (ev.map (Limits.Pi.map fun y : X ↦ (godementComponent X k y).map S.f) ≫
            piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₂)) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₂)) x
        rw [Limits.Pi.map_π, ← Category.assoc, h1, Category.assoc, h2, ← ev.map_comp,
          ← ev.map_comp, Limits.Pi.map_π])
      (by
        apply Limits.Pi.hom_ext
        intro x
        have h1 : piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₂) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₂)) x =
            ev.map (Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj S.X₂) x) :=
          piComparison_comp_π ev _ x
        have h2 : piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₃) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₃)) x =
            ev.map (Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj S.X₃) x) :=
          piComparison_comp_π ev _ x
        change piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₂) ≫
            Limits.Pi.map (fun y : X ↦ ev.map ((godementComponent X k y).map S.g)) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₃)) x =
          (ev.map (Limits.Pi.map fun y : X ↦ (godementComponent X k y).map S.g) ≫
            piComparison ev (fun y : X ↦ (godementComponent X k y).obj S.X₃)) ≫
            Limits.Pi.π (fun y : X ↦ ev.obj ((godementComponent X k y).obj S.X₃)) x
        rw [Limits.Pi.map_π, ← Category.assoc, h1, Category.assoc, h2, ← ev.map_comp,
          ← ev.map_comp, Limits.Pi.map_π])
  exact ShortComplex.shortExact_of_iso hIso.symm hPi

/-- Global sections of `godementFunctor X k` preserve short exact sequences of sheaves. -/
theorem godementGlobalSections_mapShortComplex_shortExact
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) :
    (S.map (godementFunctor X k ⋙ moduleGlobalSections X k)).ShortExact :=
  godementFunctor_eval_shortExact X k ⊤ hS

/-- `godementFunctor X k` preserves short exact sequences of sheaves of `k`-vector spaces. -/
theorem godementFunctor_mapShortComplex_shortExact
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) :
    (S.map (godementFunctor X k)).ShortExact := by
  rw [sheaf_shortExact_iff_stalks]
  intro y
  let G := godementFunctor X k
  let F₁ := (G.obj S.X₁).presheaf
  let F₂ := (G.obj S.X₂).presheaf
  let F₃ := (G.obj S.X₃).presheaf
  let φ : F₁ ⟶ F₂ := (G.map S.f).hom
  let ψ : F₂ ⟶ F₃ := (G.map S.g).hom
  have hEv (W : Opens X) : (S.map (G ⋙ sheafEvalFunctor X k W)).ShortExact :=
    godementFunctor_eval_shortExact X k W hS
  refine moduleCat_shortExact_of_linear k _ ?_ ?_ ?_
  · -- Injectivity on stalk at `y`
    exact TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (f := φ)
      (fun W ↦ (ModuleCat.mono_iff_injective (φ.app (op W))).1 (hEv W).mono_f) y
  · -- Surjectivity on stalk at `y`
    intro t
    obtain ⟨W, hyW, s₃, rfl⟩ := F₃.exists_germ_eq t
    obtain ⟨s₂, hs₂⟩ := (ModuleCat.epi_iff_surjective (ψ.app (op W))).1 (hEv W).epi_g s₃
    refine ⟨F₂.germ W y hyW s₂, ?_⟩
    change ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map ψ).hom (F₂.germ W y hyW s₂) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs₂]
  · -- Exactness at `F₂` on stalk at `y`
    intro b hb
    obtain ⟨W, hyW, s₂, rfl⟩ := F₂.exists_germ_eq b
    change ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map ψ).hom (F₂.germ W y hyW s₂) = 0 at hb
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hb
    have hb' : F₃.germ W y hyW (ψ.app (op W) s₂) = F₃.germ W y hyW 0 := by
      simpa [map_zero] using hb
    obtain ⟨V, hyV, iVW, _, heq⟩ := F₃.germ_eq y hyW hyW _ _ hb'
    rw [map_zero] at heq
    have hnat : ψ.app (op V) (F₂.map iVW.op s₂) = 0 := by
      have h := ConcreteCategory.congr_hom (ψ.naturality iVW.op) s₂
      exact h.trans heq
    obtain ⟨s₁, hs₁⟩ := ((S.map (G ⋙ sheafEvalFunctor X k V)).moduleCat_exact_iff.1 (hEv V).exact)
      (F₂.map iVW.op s₂) hnat
    have hs₁' : φ.app (op V) s₁ = F₂.map iVW.op s₂ := hs₁
    refine ⟨F₁.germ V y hyV s₁, ?_⟩
    change ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ).hom (F₁.germ V y hyV s₁) =
      F₂.germ W y hyW s₂
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs₁']
    exact F₂.germ_res_apply iVW y hyV s₂

/-- Every iterated Godement cokernel functor `Q^n` is additive. -/
instance godementCokernelFunctor_additive (n : ℕ) :
    (godementCokernelFunctor X k n).Additive := by
  induction n with
  | zero =>
    dsimp [godementCokernelFunctor]
    infer_instance
  | succ m ih =>
    constructor
    intro F G f g
    let ηF := (godementUnit X k).app ((godementCokernelFunctor X k m).obj F)
    let ηG := (godementUnit X k).app ((godementCokernelFunctor X k m).obj G)
    change cokernel.map ηF ηG ((godementCokernelFunctor X k m).map (f + g))
        ((godementFunctor X k).map ((godementCokernelFunctor X k m).map (f + g)))
        ((godementUnit X k).naturality ((godementCokernelFunctor X k m).map (f + g))).symm =
      cokernel.map ηF ηG ((godementCokernelFunctor X k m).map f)
        ((godementFunctor X k).map ((godementCokernelFunctor X k m).map f))
        ((godementUnit X k).naturality ((godementCokernelFunctor X k m).map f)).symm +
      cokernel.map ηF ηG ((godementCokernelFunctor X k m).map g)
        ((godementFunctor X k).map ((godementCokernelFunctor X k m).map g))
        ((godementUnit X k).naturality ((godementCokernelFunctor X k m).map g)).symm
    apply (cancel_epi (cokernel.π ηF)).1
    rw [Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc, cokernel.π_desc,
      Functor.map_add, Functor.map_add, Preadditive.add_comp]

/-- Every iterated Godement cokernel functor `Q^n` preserves short exact sequences of sheaves
(proved by induction on `n` via the snake lemma applied to the natural monomorphism `η : Id ⟶ G`). -/
theorem godementCokernelFunctor_mapShortComplex_shortExact (n : ℕ)
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) :
    (S.map (godementCokernelFunctor X k n)).ShortExact := by
  induction n with
  | zero =>
    exact hS
  | succ m ih =>
    let T := S.map (godementCokernelFunctor X k m)
    have hT : T.ShortExact := ih
    let GT := T.map (godementFunctor X k)
    have hGT : GT.ShortExact := godementFunctor_mapShortComplex_shortExact X k hT
    let QT := S.map (godementCokernelFunctor X k (m + 1))
    let v12 : T ⟶ GT :=
      { τ₁ := (godementUnit X k).app T.X₁
        τ₂ := (godementUnit X k).app T.X₂
        τ₃ := (godementUnit X k).app T.X₃
        comm₁₂ := ((godementUnit X k).naturality T.f).symm
        comm₂₃ := ((godementUnit X k).naturality T.g).symm }
    let v23 : GT ⟶ QT :=
      { τ₁ := (godementCokernelPi X k m).app S.X₁
        τ₂ := (godementCokernelPi X k m).app S.X₂
        τ₃ := (godementCokernelPi X k m).app S.X₃
        comm₁₂ := ((godementCokernelPi X k m).naturality S.f).symm
        comm₂₃ := ((godementCokernelPi X k m).naturality S.g).symm }
    have hv12_mono1 : Mono v12.τ₁ := mono_godementUnit k T.X₁
    have hv12_mono2 : Mono v12.τ₂ := mono_godementUnit k T.X₂
    have hv12_mono3 : Mono v12.τ₃ := mono_godementUnit k T.X₃
    have hw13 : v12 ≫ v23 = 0 := by
      apply ShortComplex.Hom.ext
      · exact cokernel.condition v12.τ₁
      · exact cokernel.condition v12.τ₂
      · exact cokernel.condition v12.τ₃
    let L0 : ShortComplex (X.Sheaf (ModuleCat.{u} k)) :=
      ShortComplex.mk (0 : (0 : X.Sheaf (ModuleCat.{u} k)) ⟶ 0)
        (0 : (0 : X.Sheaf (ModuleCat.{u} k)) ⟶ 0) (by simp)
    have hMonoZero : Mono (0 : L0 ⟶ T) := by
      constructor
      intro A a b _
      apply ShortComplex.Hom.ext
      · exact (isZero_zero _).eq_of_tgt _ _
      · exact (isZero_zero _).eq_of_tgt _ _
      · exact (isZero_zero _).eq_of_tgt _ _
    have hEpiV23 : Epi v23 := by
      constructor
      intro A a b hab
      have h1 : v23.τ₁ ≫ a.τ₁ = v23.τ₁ ≫ b.τ₁ := congrArg ShortComplex.Hom.τ₁ hab
      have h2 : v23.τ₂ ≫ a.τ₂ = v23.τ₂ ≫ b.τ₂ := congrArg ShortComplex.Hom.τ₂ hab
      have h3 : v23.τ₃ ≫ a.τ₃ = v23.τ₃ ≫ b.τ₃ := congrArg ShortComplex.Hom.τ₃ hab
      have he1 : Epi v23.τ₁ := by change Epi (cokernel.π v12.τ₁); infer_instance
      have he2 : Epi v23.τ₂ := by change Epi (cokernel.π v12.τ₂); infer_instance
      have he3 : Epi v23.τ₃ := by change Epi (cokernel.π v12.τ₃); infer_instance
      apply ShortComplex.Hom.ext
      · exact (cancel_epi v23.τ₁).1 h1
      · exact (cancel_epi v23.τ₂).1 h2
      · exact (cancel_epi v23.τ₃).1 h3
    let snake : ShortComplex.SnakeInput (X.Sheaf (ModuleCat.{u} k)) :=
      { L₀ := L0
        L₁ := T
        L₂ := GT
        L₃ := QT
        v₀₁ := 0
        v₁₂ := v12
        v₂₃ := v23
        w₀₂ := by simp
        w₁₃ := hw13
        h₀ := KernelFork.IsLimit.ofι' _ _ fun {A} f hf ↦ by
          refine ⟨0, ?_⟩
          have hf1 : f.τ₁ ≫ v12.τ₁ = 0 := congrArg ShortComplex.Hom.τ₁ hf
          have hf2 : f.τ₂ ≫ v12.τ₂ = 0 := congrArg ShortComplex.Hom.τ₂ hf
          have hf3 : f.τ₃ ≫ v12.τ₃ = 0 := congrArg ShortComplex.Hom.τ₃ hf
          apply ShortComplex.Hom.ext
          · exact (cancel_mono v12.τ₁).1 (Limits.zero_comp.trans hf1.symm)
          · exact (cancel_mono v12.τ₂).1 (Limits.zero_comp.trans hf2.symm)
          · exact (cancel_mono v12.τ₃).1 (Limits.zero_comp.trans hf3.symm)
        h₃ := CokernelCofork.IsColimit.ofπ' _ _ fun {A} f hf ↦ by
          have hf1 : v12.τ₁ ≫ f.τ₁ = 0 := congrArg ShortComplex.Hom.τ₁ hf
          have hf2 : v12.τ₂ ≫ f.τ₂ = 0 := congrArg ShortComplex.Hom.τ₂ hf
          have hf3 : v12.τ₃ ≫ f.τ₃ = 0 := congrArg ShortComplex.Hom.τ₃ hf
          have hc12 : cokernel.π v12.τ₁ ≫ QT.f = GT.f ≫ cokernel.π v12.τ₂ := v23.comm₁₂
          have hc23 : cokernel.π v12.τ₂ ≫ QT.g = GT.g ≫ cokernel.π v12.τ₃ := v23.comm₂₃
          refine ⟨{
            τ₁ := cokernel.desc v12.τ₁ f.τ₁ hf1
            τ₂ := cokernel.desc v12.τ₂ f.τ₂ hf2
            τ₃ := cokernel.desc v12.τ₃ f.τ₃ hf3
            comm₁₂ := by
              apply (cancel_epi (cokernel.π v12.τ₁)).1
              rw [cokernel.π_desc_assoc, ← Category.assoc, hc12, Category.assoc, cokernel.π_desc, f.comm₁₂]
            comm₂₃ := by
              apply (cancel_epi (cokernel.π v12.τ₂)).1
              rw [cokernel.π_desc_assoc, ← Category.assoc, hc23, Category.assoc, cokernel.π_desc, f.comm₂₃] },
            by
              apply ShortComplex.Hom.ext
              · exact cokernel.π_desc v12.τ₁ f.τ₁ hf1
              · exact cokernel.π_desc v12.τ₂ f.τ₂ hf2
              · exact cokernel.π_desc v12.τ₃ f.τ₃ hf3⟩
        L₁_exact := hT.exact
        epi_L₁_g := hT.epi_g
        L₂_exact := hGT.exact
        mono_L₂_f := hGT.mono_f }
    have hEx : QT.Exact := snake.L₃_exact
    have hMono : Mono QT.f := by
      have h2' := snake.L₂'_exact
      have hf0 : snake.L₂'.f = 0 := (isZero_zero _).eq_of_src _ _
      exact (ShortComplex.exact_iff_mono snake.L₂' hf0).1 h2'
    have hEpi : Epi QT.g := by
      have hcomp : GT.g ≫ v23.τ₃ = v23.τ₂ ≫ QT.g := v23.comm₂₃.symm
      have : Epi (GT.g ≫ v23.τ₃) := by
        have : Epi GT.g := hGT.epi_g
        have : Epi v23.τ₃ := by change Epi (cokernel.π v12.τ₃); infer_instance
        infer_instance
      rw [hcomp] at this
      exact epi_of_epi v23.τ₂ QT.g
    exact ShortComplex.ShortExact.mk' hEx hMono hEpi

/-- The Godement global-section cochain complex functor `F ↦ Γ(X, I^•(F))`. -/
abbrev godementGlobalComplexFunctor :
    X.Sheaf (ModuleCat.{u} k) ⥤ CochainComplex (ModuleCat.{u} k) ℕ :=
  godementComplexFunctor X k ⋙
    (moduleGlobalSections X k).mapHomologicalComplex (ComplexShape.up ℕ)

instance godementComplexFunctor_additive : (godementComplexFunctor X k).Additive where
  map_add {F G} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change (godementFunctor X k).map ((godementCokernelFunctor X k n).map (f + g)) =
      (godementFunctor X k).map ((godementCokernelFunctor X k n).map f) +
      (godementFunctor X k).map ((godementCokernelFunctor X k n).map g)
    rw [Functor.map_add, Functor.map_add]

instance godementGlobalComplexFunctor_additive : (godementGlobalComplexFunctor X k).Additive where
  map_add {F G} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change (moduleGlobalSections X k).map (((godementComplexFunctor X k).map (f + g)).f n) =
      (moduleGlobalSections X k).map (((godementComplexFunctor X k).map f).f n) +
      (moduleGlobalSections X k).map (((godementComplexFunctor X k).map g).f n)
    rw [Functor.map_add]
    exact (moduleGlobalSections X k).map_add

/-- In every degree `n : ℕ`, `F ↦ Γ(X, I^n(F))` preserves short exact sequences of sheaves. -/
theorem godementGlobalComplexFunctor_shortExact_degree
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) (n : ℕ) :
    ((S.map (godementGlobalComplexFunctor X k)).map
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).ShortExact := by
  have h1 := godementGlobalSections_mapShortComplex_shortExact X k
    (godementCokernelFunctor_mapShortComplex_shortExact X k n hS)
  have hIso : ((S.map (godementCokernelFunctor X k n)).map
        (godementFunctor X k ⋙ moduleGlobalSections X k)) ≅
      ((S.map (godementGlobalComplexFunctor X k)).map
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ ((S.map (godementGlobalComplexFunctor X k)).map
            (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).f =
          ((S.map (godementCokernelFunctor X k n)).map
            (godementFunctor X k ⋙ moduleGlobalSections X k)).f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]; rfl)
      (by
        change 𝟙 _ ≫ ((S.map (godementGlobalComplexFunctor X k)).map
            (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).g =
          ((S.map (godementCokernelFunctor X k n)).map
            (godementFunctor X k ⋙ moduleGlobalSections X k)).g ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]; rfl)
  exact ShortComplex.shortExact_of_iso hIso h1

/-- `Γ(X, I^•(-))` sends every short exact sequence of sheaves to a short exact sequence in
`CochainComplex (ModuleCat.{u} k) ℕ`. -/
theorem godementGlobalComplexFunctor_shortExact
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))} (hS : S.ShortExact) :
    (S.map (godementGlobalComplexFunctor X k)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
    (godementGlobalComplexFunctor_shortExact_degree X k hS)

/-- `borelMooreCochainFunctor X k` sends `⊥` to a zero cochain complex. -/
theorem borelMooreCochain_bot_isZero :
    IsZero ((borelMooreCochainFunctor X k).obj ⊥) :=
  (godementGlobalComplexFunctor X k).map_isZero (isZero_sheaf_bot k)

/-- `borelMooreComplex X k ⊥` is a zero chain complex. -/
theorem borelMooreComplex_bot_isZero :
    IsZero (borelMooreComplex X k ⊥) := by
  have h0 : IsZero ((borelMooreCochainFunctor X k).obj ⊥) := borelMooreCochain_bot_isZero X k
  rw [Limits.IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | ofNat n =>
    change 𝟙 (ModuleCat.of k (Module.Dual k (((borelMooreCochainFunctor X k).obj ⊥).X n))) = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    have hx : x = 0 := by
      have hxn : IsZero (((borelMooreCochainFunctor X k).obj ⊥).X n) :=
        (HomologicalComplex.eval _ _ n).map_isZero h0
      simpa using ConcreteCategory.congr_hom (hxn.eq_of_src (𝟙 _) 0) x
    change φ x = 0
    rw [hx, map_zero]
  | negSucc _ =>
    apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl

/-- `borelMooreComplex X k ⊥` is final in `ModCat k`. -/
theorem isFinal_borelMooreComplex_bot :
    LeanFormalizations.Quasicategories.IsFinal (ModCat k) (modCatVertex (borelMooreComplex X k ⊥)) := by
  apply isFinal_of_acyclic
  intro m
  have h0 := borelMooreComplex_bot_isZero X k
  have hm : IsZero ((borelMooreComplex X k ⊥).homology m) :=
    (HomologicalComplex.homologyFunctor _ _ m).map_isZero h0
  refine ⟨fun a b ↦ ?_⟩
  have heq : (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ a)) =
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ b)) := hm.eq_of_tgt _ _
  simpa using ConcreteCategory.congr_hom heq (1 : k)

/-! #### Literal Mayer–Vietoris short exact sequences on `C(U)` and `H_BM(U)` -/

/-- The literal binary Mayer–Vietoris short complex of Godement cochain complexes
`C(U ⊓ V) --(C(m₁), -C(m₂))--> C(U) ⊞ C(V) --(C(m₃), C(m₄))--> C(U ⊔ V)`. -/
def mayerVietorisCochainShortComplex (U V : Opens X) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk
    (biprod.lift
      ((borelMooreCochainFunctor X k).map (homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (-((borelMooreCochainFunctor X k).map (homOfLE (inf_le_right : U ⊓ V ≤ V)))))
    (biprod.desc
      ((borelMooreCochainFunctor X k).map (homOfLE (le_sup_left : U ≤ U ⊔ V)))
      ((borelMooreCochainFunctor X k).map (homOfLE (le_sup_right : V ≤ U ⊔ V))))
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp,
        ← (borelMooreCochainFunctor X k).map_comp, ← (borelMooreCochainFunctor X k).map_comp]
      have heq : (homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ homOfLE (le_sup_left : U ≤ U ⊔ V)) =
          (homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ homOfLE (le_sup_right : V ≤ U ⊔ V)) :=
        Subsingleton.elim _ _
      rw [heq, add_neg_cancel])

/-- **Binary Mayer–Vietoris short exact sequence of cochain complexes `C(U)`**:
`0 → C(U ⊓ V) --(C(m₁), -C(m₂))--> C(U) ⊞ C(V) --(C(m₃), C(m₄))--> C(U ⊔ V) → 0`
is short exact in `CochainComplex (ModuleCat.{u} k) ℕ`. -/
theorem mayerVietorisCochainShortComplex_shortExact (U V : Opens X) :
    (mayerVietorisCochainShortComplex X k U V).ShortExact := by
  let G := godementGlobalComplexFunctor X k
  have hG : ((mayerVietorisSheafShortComplex k U V).map G).ShortExact :=
    godementGlobalComplexFunctor_shortExact X k (mayerVietorisSheafShortComplex_shortExact k U V)
  let eMid : ((mayerVietorisSheafShortComplex k U V).map G).X₂ ≅
      (mayerVietorisCochainShortComplex X k U V).X₂ :=
    additiveMapBiprod G (OpenExtensionByZero.sheaf k U) (OpenExtensionByZero.sheaf k V)
  have hIso : (mayerVietorisSheafShortComplex k U V).map G ≅
      mayerVietorisCochainShortComplex X k U V :=
    ShortComplex.isoMk
      (Iso.refl ((borelMooreCochainFunctor X k).obj (U ⊓ V)))
      eMid
      (Iso.refl ((borelMooreCochainFunctor X k).obj (U ⊔ V)))
      (by
        change 𝟙 _ ≫ (mayerVietorisCochainShortComplex X k U V).f =
          G.map (mayerVietorisSheafF k U V) ≫ eMid.hom
        rw [Category.id_comp]
        apply biprod.hom_ext
        · have hlhs : (mayerVietorisCochainShortComplex X k U V).f ≫ biprod.fst =
              G.map (supportInclusion k (inf_le_left : U ⊓ V ≤ U)) :=
            biprod.lift_fst _ _
          have hrhs : (G.map (mayerVietorisSheafF k U V) ≫ eMid.hom) ≫ biprod.fst =
              G.map (supportInclusion k (inf_le_left : U ⊓ V ≤ U)) := by
            rw [Category.assoc]
            have hfst : eMid.hom ≫ biprod.fst =
                G.map (biprod.fst (X := OpenExtensionByZero.sheaf k U)
                  (Y := OpenExtensionByZero.sheaf k V)) :=
              biprod.lift_fst _ _
            rw [hfst, ← G.map_comp]
            exact congrArg G.map (biprod.lift_fst _ _)
          exact hlhs.trans hrhs.symm
        · have hlhs : (mayerVietorisCochainShortComplex X k U V).f ≫ biprod.snd =
              -G.map (supportInclusion k (inf_le_right : U ⊓ V ≤ V)) :=
            biprod.lift_snd _ _
          have hrhs : (G.map (mayerVietorisSheafF k U V) ≫ eMid.hom) ≫ biprod.snd =
              -G.map (supportInclusion k (inf_le_right : U ⊓ V ≤ V)) := by
            rw [Category.assoc]
            have hsnd : eMid.hom ≫ biprod.snd =
                G.map (biprod.snd (X := OpenExtensionByZero.sheaf k U)
                  (Y := OpenExtensionByZero.sheaf k V)) :=
              biprod.lift_snd _ _
            rw [hsnd, ← G.map_comp]
            exact (congrArg G.map (biprod.lift_snd _ _)).trans G.map_neg
          exact hlhs.trans hrhs.symm)
      (by
        change eMid.hom ≫ (mayerVietorisCochainShortComplex X k U V).g =
          G.map (mayerVietorisSheafG k U V) ≫ 𝟙 _
        rw [Category.comp_id]
        apply (cancel_epi eMid.inv).1
        rw [Iso.inv_hom_id_assoc]
        apply biprod.hom_ext'
        · dsimp only [eMid, additiveMapBiprod, mayerVietorisSheafG, mayerVietorisCochainShortComplex]
          rw [biprod.inl_desc_assoc, ← G.map_comp, biprod.inl_desc, biprod.inl_desc]
          rfl
        · dsimp only [eMid, additiveMapBiprod, mayerVietorisSheafG, mayerVietorisCochainShortComplex]
          rw [biprod.inr_desc_assoc, ← G.map_comp, biprod.inr_desc, biprod.inr_desc]
          rfl)
  exact ShortComplex.shortExact_of_iso hIso hG

/-- Over a field `k`, taking linear duals reverses a short exact sequence in `ModuleCat.{u} k`
to a short exact sequence in `ModuleCat.{u} k`. -/
theorem dualMap_shortExact {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact) :
    (ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.dualMap S.g.hom))
      (ModuleCat.ofHom (LinearMap.dualMap S.f.hom))
      (by
        apply ModuleCat.hom_ext; ext φ a
        change φ (S.g.hom (S.f.hom a)) = 0
        have h0 := ConcreteCategory.congr_hom S.zero a
        change S.g.hom (S.f.hom a) = 0 at h0
        rw [h0, map_zero])).ShortExact := by
  refine moduleCat_shortExact_of_linear k _ ?_ ?_ ?_
  · intro φ₁ φ₂ hφ
    apply LinearMap.ext
    intro c
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g c
    exact LinearMap.congr_fun hφ b
  · intro α
    have hfinj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range S.f.hom)
    let e : S.X₁ ≃ₗ[k] LinearMap.range S.f.hom := LinearEquiv.ofInjective S.f.hom hfinj
    let φ : Module.Dual k S.X₂ := (α.comp e.symm.toLinearMap).comp (Submodule.projectionOnto _ _ hC)
    refine ⟨φ, LinearMap.ext fun a ↦ ?_⟩
    change α (e.symm (Submodule.projectionOnto _ _ hC (S.f.hom a))) = α a
    have hmem : S.f.hom a ∈ LinearMap.range S.f.hom := ⟨a, rfl⟩
    rw [Submodule.projectionOnto_apply_left hC ⟨S.f.hom a, hmem⟩]
    have he : e.symm ⟨S.f.hom a, hmem⟩ = a := by
      apply e.injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [he]
  · intro φ hφ
    have hker : ∀ b, S.g.hom b = 0 → φ b = 0 := by
      intro b hb
      obtain ⟨a, rfl⟩ := (S.moduleCat_exact_iff.1 hS.exact) b hb
      exact LinearMap.congr_fun hφ a
    let gbar : (S.X₂ ⧸ LinearMap.ker S.g.hom) ≃ₗ[k] S.X₃ :=
      S.g.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g)
    let φbar : (S.X₂ ⧸ LinearMap.ker S.g.hom) →ₗ[k] k :=
      Submodule.liftQ (LinearMap.ker S.g.hom) φ hker
    refine ⟨φbar.comp gbar.symm.toLinearMap, LinearMap.ext fun b ↦ ?_⟩
    change φbar (gbar.symm (S.g.hom b)) = φ b
    have hgb : gbar.symm (S.g.hom b) = Submodule.Quotient.mk b := by
      apply gbar.injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hgb]
    rfl

/-- The literal binary Mayer–Vietoris short complex of Borel–Moore chain complexes
`H_BM(U ⊔ V) --(r₃, r₄)--> H_BM(U) ⊞ H_BM(V) --(r₁, -r₂)--> H_BM(U ⊓ V)`. -/
def mayerVietorisBorelMooreShortComplex (U V : Opens X) :
    ShortComplex (ChainComplex (ModuleCat.{u} k) ℤ) :=
  ShortComplex.mk
    (biprod.lift
      ((borelMooreFunctor X k).map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
      ((borelMooreFunctor X k).map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op))
    (biprod.desc
      ((borelMooreFunctor X k).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (-((borelMooreFunctor X k).map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg,
        ← (borelMooreFunctor X k).map_comp, ← (borelMooreFunctor X k).map_comp]
      have heq : ((homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) =
          ((homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) :=
        Subsingleton.elim _ _
      rw [heq, add_neg_cancel])

/-- **Binary Mayer–Vietoris short exact sequence of Borel–Moore chain complexes `H_BM(U)`**:
`0 → H_BM(U ⊔ V) --(r₃, r₄)--> H_BM(U) ⊞ H_BM(V) --(r₁, -r₂)--> H_BM(U ⊓ V) → 0`
is short exact in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
theorem mayerVietorisBorelMooreShortComplex_shortExact (U V : Opens X) :
    (mayerVietorisBorelMooreShortComplex X k U V).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  cases i with
  | negSucc m =>
    have hz1 : IsZero ((borelMooreComplex X k (U ⊔ V)).X (Int.negSucc m)) := by
      change IsZero (ModuleCat.of k PUnit.{u + 1})
      exact ModuleCat.isZero_of_subsingleton _
    have hzU : IsZero ((borelMooreComplex X k U).X (Int.negSucc m)) := by
      change IsZero (ModuleCat.of k PUnit.{u + 1})
      exact ModuleCat.isZero_of_subsingleton _
    have hzV : IsZero ((borelMooreComplex X k V).X (Int.negSucc m)) := by
      change IsZero (ModuleCat.of k PUnit.{u + 1})
      exact ModuleCat.isZero_of_subsingleton _
    have hz2 : IsZero (((borelMooreComplex X k U ⊞ borelMooreComplex X k V).X (Int.negSucc m))) := by
      let e := additiveMapBiprod
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) (Int.negSucc m))
        (borelMooreComplex X k U) (borelMooreComplex X k V)
      exact (isZero_biprod_of_isZero hzU hzV).of_iso e
    have hz3 : IsZero ((borelMooreComplex X k (U ⊓ V)).X (Int.negSucc m)) := by
      change IsZero (ModuleCat.of k PUnit.{u + 1})
      exact ModuleCat.isZero_of_subsingleton _
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_isZero_homology _).2 (ShortComplex.isZero_homology_of_isZero_X₂ _ hz2))
      (hz1.mono _) (hz3.epi _)
  | ofNat n =>
    have hCn : ((mayerVietorisCochainShortComplex X k U V).map
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).ShortExact :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
        (mayerVietorisCochainShortComplex_shortExact X k U V) n
    have hDual := dualMap_shortExact k hCn
    let evUp := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n
    let evDn := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) (Int.ofNat n)
    let CU : ModuleCat.{u} k := ((borelMooreCochainFunctor X k).obj U).X n
    let CV : ModuleCat.{u} k := ((borelMooreCochainFunctor X k).obj V).X n
    let eUp : ((borelMooreCochainFunctor X k).obj U ⊞ (borelMooreCochainFunctor X k).obj V).X n ≅
        CU ⊞ CV :=
      additiveMapBiprod evUp ((borelMooreCochainFunctor X k).obj U) ((borelMooreCochainFunctor X k).obj V)
    let eDn : (borelMooreComplex X k U ⊞ borelMooreComplex X k V).X (Int.ofNat n) ≅
        ModuleCat.of k (Module.Dual k CU) ⊞ ModuleCat.of k (Module.Dual k CV) :=
      additiveMapBiprod evDn (borelMooreComplex X k U) (borelMooreComplex X k V)
    let eDualBiprod : ModuleCat.of k (Module.Dual k (CU ⊞ CV : ModuleCat.{u} k)) ≅
        ModuleCat.of k (Module.Dual k CU) ⊞ ModuleCat.of k (Module.Dual k CV) :=
      { hom := biprod.lift
          (ModuleCat.ofHom (LinearMap.dualMap (biprod.inl (X := CU) (Y := CV) : CU ⟶ CU ⊞ CV).hom))
          (ModuleCat.ofHom (LinearMap.dualMap (biprod.inr (X := CU) (Y := CV) : CV ⟶ CU ⊞ CV).hom))
        inv := biprod.desc
          (ModuleCat.ofHom (LinearMap.dualMap (biprod.fst (X := CU) (Y := CV) : CU ⊞ CV ⟶ CU).hom))
          (ModuleCat.ofHom (LinearMap.dualMap (biprod.snd (X := CU) (Y := CV) : CU ⊞ CV ⟶ CV).hom))
        hom_inv_id := by
          rw [biprod.lift_desc]
          apply ModuleCat.hom_ext
          apply LinearMap.ext; intro φ
          apply LinearMap.ext; intro v
          change φ ((biprod.inl (X := CU) (Y := CV)).hom ((biprod.fst (X := CU) (Y := CV)).hom v)) +
            φ ((biprod.inr (X := CU) (Y := CV)).hom ((biprod.snd (X := CU) (Y := CV)).hom v)) = φ v
          rw [← map_add]
          have hv : (biprod.inl (X := CU) (Y := CV)).hom ((biprod.fst (X := CU) (Y := CV)).hom v) +
              (biprod.inr (X := CU) (Y := CV)).hom ((biprod.snd (X := CU) (Y := CV)).hom v) = v :=
            ConcreteCategory.congr_hom (biprod.total (X := CU) (Y := CV)) v
          rw [hv]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext
          · rw [Category.assoc, Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
              Category.comp_id, biprod.inl_fst]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
            change φ ((biprod.fst (X := CU) (Y := CV)).hom ((biprod.inl (X := CU) (Y := CV)).hom x)) = φ x
            rw [← ConcreteCategory.comp_apply, biprod.inl_fst]
            rfl
          · rw [Category.assoc, Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
              Category.comp_id, biprod.inl_snd]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
            change φ ((biprod.fst (X := CU) (Y := CV)).hom ((biprod.inr (X := CU) (Y := CV)).hom x)) = 0
            rw [← ConcreteCategory.comp_apply, biprod.inr_fst]
            exact map_zero φ
          · rw [Category.assoc, Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
              Category.comp_id, biprod.inr_fst]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
            change φ ((biprod.snd (X := CU) (Y := CV)).hom ((biprod.inl (X := CU) (Y := CV)).hom x)) = 0
            rw [← ConcreteCategory.comp_apply, biprod.inl_snd]
            exact map_zero φ
          · rw [Category.assoc, Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
              Category.comp_id, biprod.inr_snd]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
            change φ ((biprod.snd (X := CU) (Y := CV)).hom ((biprod.inr (X := CU) (Y := CV)).hom x)) = φ x
            rw [← ConcreteCategory.comp_apply, biprod.inr_snd]
            rfl }
    let eMid : ModuleCat.of k (Module.Dual k (((borelMooreCochainFunctor X k).obj U ⊞
          (borelMooreCochainFunctor X k).obj V).X n)) ≅
        (borelMooreComplex X k U ⊞ borelMooreComplex X k V).X (Int.ofNat n) :=
      { hom := ModuleCat.ofHom (LinearMap.dualMap eUp.inv.hom) ≫ eDualBiprod.hom ≫ eDn.inv
        inv := eDn.hom ≫ eDualBiprod.inv ≫ ModuleCat.ofHom (LinearMap.dualMap eUp.hom.hom)
        hom_inv_id := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
          change φ (eUp.inv.hom (eUp.hom.hom x)) = φ x
          rw [← ConcreteCategory.comp_apply, eUp.hom_inv_id]; rfl
        inv_hom_id := by
          rw [Category.assoc, Category.assoc]
          have hcomp : ModuleCat.ofHom (LinearMap.dualMap eUp.hom.hom) ≫
              ModuleCat.ofHom (LinearMap.dualMap eUp.inv.hom) = 𝟙 _ := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
            change φ (eUp.hom.hom (eUp.inv.hom x)) = φ x
            rw [← ConcreteCategory.comp_apply, eUp.inv_hom_id]; rfl
          rw [reassoc_of% hcomp, Iso.inv_hom_id_assoc, Iso.hom_inv_id] }
    let SDual : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk
        (ModuleCat.ofHom (LinearMap.dualMap ((mayerVietorisCochainShortComplex X k U V).map evUp).g.hom))
        (ModuleCat.ofHom (LinearMap.dualMap ((mayerVietorisCochainShortComplex X k U V).map evUp).f.hom))
        (by
          apply ModuleCat.hom_ext; ext φ a
          change φ (((mayerVietorisCochainShortComplex X k U V).map evUp).g.hom
            (((mayerVietorisCochainShortComplex X k U V).map evUp).f.hom a)) = 0
          have h0 := ConcreteCategory.congr_hom ((mayerVietorisCochainShortComplex X k U V).map evUp).zero a
          change ((mayerVietorisCochainShortComplex X k U V).map evUp).g.hom
            (((mayerVietorisCochainShortComplex X k U V).map evUp).f.hom a) = 0 at h0
          rw [h0, map_zero])
    have hIso : SDual ≅ (mayerVietorisBorelMooreShortComplex X k U V).map evDn :=
      ShortComplex.isoMk (Iso.refl SDual.X₁) eMid (Iso.refl SDual.X₃)
        (by
          change 𝟙 SDual.X₁ ≫ evDn.map (mayerVietorisBorelMooreShortComplex X k U V).f =
            SDual.f ≫ eMid.hom
          rw [Category.id_comp]
          apply (cancel_mono eDn.hom).1
          rw [Category.assoc]
          have heMid : eMid.hom ≫ eDn.hom =
              ModuleCat.ofHom (LinearMap.dualMap eUp.inv.hom) ≫ eDualBiprod.hom := by
            dsimp only [eMid]
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [heMid]
          apply biprod.hom_ext
          · have hlhs : (evDn.map (mayerVietorisBorelMooreShortComplex X k U V).f ≫ eDn.hom) ≫ biprod.fst =
                evDn.map ((borelMooreFunctor X k).map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op) := by
              rw [Category.assoc]
              have hfst : eDn.hom ≫ biprod.fst =
                  evDn.map (biprod.fst (X := borelMooreComplex X k U) (Y := borelMooreComplex X k V)) :=
                biprod.lift_fst _ _
              rw [hfst, ← evDn.map_comp]
              exact congrArg evDn.map (biprod.lift_fst _ _)
            rw [hlhs, Category.assoc, Category.assoc]
            have hrhs_fst : eDualBiprod.hom ≫ biprod.fst =
                ModuleCat.ofHom (LinearMap.dualMap (biprod.inl (X := CU) (Y := CV) : CU ⟶ CU ⊞ CV).hom) :=
              biprod.lift_fst _ _
            rw [hrhs_fst]
            apply ModuleCat.hom_ext
            apply LinearMap.ext; intro (φ : Module.Dual k (((borelMooreCochainFunctor X k).obj (U ⊔ V)).X n))
            apply LinearMap.ext; intro (x : CU)
            change φ ((((borelMooreCochainFunctor X k).map (homOfLE (le_sup_left : U ≤ U ⊔ V))).f n).hom x) =
              φ ((evUp.map (mayerVietorisCochainShortComplex X k U V).g).hom
                (eUp.inv.hom ((biprod.inl (X := CU) (Y := CV)).hom x)))
            have hinl : eUp.inv.hom ((biprod.inl (X := CU) (Y := CV)).hom x) =
                (evUp.map (biprod.inl (X := (borelMooreCochainFunctor X k).obj U)
                  (Y := (borelMooreCochainFunctor X k).obj V))).hom x := by
              have h : biprod.inl (X := CU) (Y := CV) ≫ eUp.inv =
                  evUp.map (biprod.inl (X := (borelMooreCochainFunctor X k).obj U)
                    (Y := (borelMooreCochainFunctor X k).obj V)) :=
                biprod.inl_desc _ _
              exact ConcreteCategory.congr_hom h x
            have hcomp : evUp.map (biprod.inl (X := (borelMooreCochainFunctor X k).obj U)
                  (Y := (borelMooreCochainFunctor X k).obj V)) ≫
                evUp.map (mayerVietorisCochainShortComplex X k U V).g =
                evUp.map ((borelMooreCochainFunctor X k).map (homOfLE (le_sup_left : U ≤ U ⊔ V))) := by
              rw [← evUp.map_comp]
              exact congrArg evUp.map (biprod.inl_desc _ _)
            rw [hinl]
            exact congrArg φ (ConcreteCategory.congr_hom hcomp x).symm
          · have hlhs : (evDn.map (mayerVietorisBorelMooreShortComplex X k U V).f ≫ eDn.hom) ≫ biprod.snd =
                evDn.map ((borelMooreFunctor X k).map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op) := by
              rw [Category.assoc]
              have hsnd : eDn.hom ≫ biprod.snd =
                  evDn.map (biprod.snd (X := borelMooreComplex X k U) (Y := borelMooreComplex X k V)) :=
                biprod.lift_snd _ _
              rw [hsnd, ← evDn.map_comp]
              exact congrArg evDn.map (biprod.lift_snd _ _)
            rw [hlhs, Category.assoc, Category.assoc]
            have hrhs_snd : eDualBiprod.hom ≫ biprod.snd =
                ModuleCat.ofHom (LinearMap.dualMap (biprod.inr (X := CU) (Y := CV) : CV ⟶ CU ⊞ CV).hom) :=
              biprod.lift_snd _ _
            rw [hrhs_snd]
            apply ModuleCat.hom_ext
            apply LinearMap.ext; intro (φ : Module.Dual k (((borelMooreCochainFunctor X k).obj (U ⊔ V)).X n))
            apply LinearMap.ext; intro (x : CV)
            change φ ((((borelMooreCochainFunctor X k).map (homOfLE (le_sup_right : V ≤ U ⊔ V))).f n).hom x) =
              φ ((evUp.map (mayerVietorisCochainShortComplex X k U V).g).hom
                (eUp.inv.hom ((biprod.inr (X := CU) (Y := CV)).hom x)))
            have hinr : eUp.inv.hom ((biprod.inr (X := CU) (Y := CV)).hom x) =
                (evUp.map (biprod.inr (X := (borelMooreCochainFunctor X k).obj U)
                  (Y := (borelMooreCochainFunctor X k).obj V))).hom x := by
              have h : biprod.inr (X := CU) (Y := CV) ≫ eUp.inv =
                  evUp.map (biprod.inr (X := (borelMooreCochainFunctor X k).obj U)
                    (Y := (borelMooreCochainFunctor X k).obj V)) :=
                biprod.inr_desc _ _
              exact ConcreteCategory.congr_hom h x
            have hcomp : evUp.map (biprod.inr (X := (borelMooreCochainFunctor X k).obj U)
                  (Y := (borelMooreCochainFunctor X k).obj V)) ≫
                evUp.map (mayerVietorisCochainShortComplex X k U V).g =
                evUp.map ((borelMooreCochainFunctor X k).map (homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
              rw [← evUp.map_comp]
              exact congrArg evUp.map (biprod.inr_desc _ _)
            rw [hinr]
            exact congrArg φ (ConcreteCategory.congr_hom hcomp x).symm)
        (by
          change eMid.hom ≫ evDn.map (mayerVietorisBorelMooreShortComplex X k U V).g =
            SDual.g ≫ 𝟙 SDual.X₃
          rw [Category.comp_id, ← Iso.eq_inv_comp]
          apply (cancel_epi eDn.inv).1
          rw [← Category.assoc]
          have heMidInv : eDn.inv ≫ eMid.inv =
              eDualBiprod.inv ≫ ModuleCat.ofHom (LinearMap.dualMap eUp.hom.hom) := by
            dsimp only [eMid]
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rw [heMidInv, Category.assoc]
          apply biprod.hom_ext'
          · have hinlDn : biprod.inl ≫ eDn.inv =
                evDn.map (biprod.inl (X := borelMooreComplex X k U) (Y := borelMooreComplex X k V)) :=
              biprod.inl_desc _ _
            rw [← Category.assoc, hinlDn, ← evDn.map_comp]
            have hg : biprod.inl ≫ (mayerVietorisBorelMooreShortComplex X k U V).g =
                (borelMooreFunctor X k).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op :=
              biprod.inl_desc _ _
            rw [hg]
            have hinlDual : biprod.inl ≫ eDualBiprod.inv =
                ModuleCat.ofHom (LinearMap.dualMap (biprod.fst (X := CU) (Y := CV) : CU ⊞ CV ⟶ CU).hom) :=
              biprod.inl_desc _ _
            rw [← Category.assoc, ← Category.assoc, hinlDual]
            apply ModuleCat.hom_ext
            apply LinearMap.ext; intro (φ : Module.Dual k CU)
            apply LinearMap.ext; intro x
            change φ ((((borelMooreCochainFunctor X k).map (homOfLE (inf_le_left : U ⊓ V ≤ U))).f n).hom x) =
              φ ((biprod.fst (X := CU) (Y := CV)).hom
                (eUp.hom.hom ((evUp.map (mayerVietorisCochainShortComplex X k U V).f).hom x)))
            have hfst : (biprod.fst (X := CU) (Y := CV)).hom
                (eUp.hom.hom ((evUp.map (mayerVietorisCochainShortComplex X k U V).f).hom x)) =
                (evUp.map ((mayerVietorisCochainShortComplex X k U V).f ≫ biprod.fst)).hom x := by
              have he : eUp.hom ≫ biprod.fst (X := CU) (Y := CV) =
                  evUp.map (biprod.fst (X := (borelMooreCochainFunctor X k).obj U)
                    (Y := (borelMooreCochainFunctor X k).obj V)) :=
                biprod.lift_fst _ _
              have h : evUp.map (mayerVietorisCochainShortComplex X k U V).f ≫ eUp.hom ≫
                  biprod.fst (X := CU) (Y := CV) =
                  evUp.map ((mayerVietorisCochainShortComplex X k U V).f ≫ biprod.fst) := by
                rw [he, ← evUp.map_comp]
              exact ConcreteCategory.congr_hom h x
            rw [hfst, show (mayerVietorisCochainShortComplex X k U V).f ≫ biprod.fst =
              (borelMooreCochainFunctor X k).map (homOfLE inf_le_left) from biprod.lift_fst _ _]
            rfl
          · have hinrDn : biprod.inr ≫ eDn.inv =
                evDn.map (biprod.inr (X := borelMooreComplex X k U) (Y := borelMooreComplex X k V)) :=
              biprod.inr_desc _ _
            rw [← Category.assoc, hinrDn, ← evDn.map_comp]
            have hg : biprod.inr ≫ (mayerVietorisBorelMooreShortComplex X k U V).g =
                -((borelMooreFunctor X k).map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) :=
              biprod.inr_desc _ _
            rw [hg]
            have hinrDual : biprod.inr ≫ eDualBiprod.inv =
                ModuleCat.ofHom (LinearMap.dualMap (biprod.snd (X := CU) (Y := CV) : CU ⊞ CV ⟶ CV).hom) :=
              biprod.inr_desc _ _
            rw [← Category.assoc, ← Category.assoc, hinrDual]
            apply ModuleCat.hom_ext
            apply LinearMap.ext; intro (φ : Module.Dual k CV)
            apply LinearMap.ext; intro x
            change -φ ((((borelMooreCochainFunctor X k).map (homOfLE (inf_le_right : U ⊓ V ≤ V))).f n).hom x) =
              φ ((biprod.snd (X := CU) (Y := CV)).hom
                (eUp.hom.hom ((evUp.map (mayerVietorisCochainShortComplex X k U V).f).hom x)))
            have hsnd : (biprod.snd (X := CU) (Y := CV)).hom
                (eUp.hom.hom ((evUp.map (mayerVietorisCochainShortComplex X k U V).f).hom x)) =
                (evUp.map ((mayerVietorisCochainShortComplex X k U V).f ≫ biprod.snd)).hom x := by
              have he : eUp.hom ≫ biprod.snd (X := CU) (Y := CV) =
                  evUp.map (biprod.snd (X := (borelMooreCochainFunctor X k).obj U)
                    (Y := (borelMooreCochainFunctor X k).obj V)) :=
                biprod.lift_snd _ _
              have h : evUp.map (mayerVietorisCochainShortComplex X k U V).f ≫ eUp.hom ≫
                  biprod.snd (X := CU) (Y := CV) =
                  evUp.map ((mayerVietorisCochainShortComplex X k U V).f ≫ biprod.snd) := by
                rw [he, ← evUp.map_comp]
              exact ConcreteCategory.congr_hom h x
            rw [hsnd, show (mayerVietorisCochainShortComplex X k U V).f ≫ biprod.snd =
              -((borelMooreCochainFunctor X k).map (homOfLE inf_le_right)) from biprod.lift_snd _ _]
            change -φ _ = φ (-((((borelMooreCochainFunctor X k).map (homOfLE inf_le_right)).f n).hom x))
            exact (map_neg φ _).symm)
    exact ShortComplex.shortExact_of_iso hIso hDual

end GodementExactness

/-! ### Section 3: Canonical Mapping-Cone Quasi-Isomorphism for `C(U)` -/

section MappingConeQuasiIso

variable (X : TopCat.{u}) (k : Type u) [Field k]

/-- Extend the `ℕ`-indexed Borel–Moore cochain short complex to `ℤ`-indexed cochain complexes via
`ComplexShape.embeddingUpNat.extendFunctor`. -/
def mayerVietorisIntCochainShortComplex (U V : Opens X) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  (mayerVietorisCochainShortComplex X k U V).map
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k))

/-- The `ℤ`-extended binary Mayer–Vietoris cochain complex is short exact. -/
theorem mayerVietorisIntCochainShortComplex_shortExact (U V : Opens X) :
    (mayerVietorisIntCochainShortComplex X k U V).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  cases i with
  | ofNat n =>
    have hCn : ((mayerVietorisCochainShortComplex X k U V).map
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).ShortExact :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
        (mayerVietorisCochainShortComplex_shortExact X k U V) n
    let e := ComplexShape.embeddingUpNat
    let S := mayerVietorisCochainShortComplex X k U V
    let e1 : S.X₁.X n ≅ (S.X₁.extend e).X (Int.ofNat n) :=
      (HomologicalComplex.extendXIso S.X₁ e (i := n) (i' := Int.ofNat n) rfl).symm
    let e2 : S.X₂.X n ≅ (S.X₂.extend e).X (Int.ofNat n) :=
      (HomologicalComplex.extendXIso S.X₂ e (i := n) (i' := Int.ofNat n) rfl).symm
    let e3 : S.X₃.X n ≅ (S.X₃.extend e).X (Int.ofNat n) :=
      (HomologicalComplex.extendXIso S.X₃ e (i := n) (i' := Int.ofNat n) rfl).symm
    have hIso : S.map (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) ≅
        (mayerVietorisIntCochainShortComplex X k U V).map
          (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) (Int.ofNat n)) :=
      ShortComplex.isoMk e1 e2 e3
        (by
          have h := HomologicalComplex.extendMap_f S.f e (i := n) (i' := Int.ofNat n) rfl
          change e1.hom ≫ (HomologicalComplex.extendMap S.f e).f (Int.ofNat n) = S.f.f n ≫ e2.hom
          dsimp only [e1, e2, Iso.symm_hom]
          rw [h, Iso.inv_hom_id_assoc])
        (by
          have h := HomologicalComplex.extendMap_f S.g e (i := n) (i' := Int.ofNat n) rfl
          change e2.hom ≫ (HomologicalComplex.extendMap S.g e).f (Int.ofNat n) = S.g.f n ≫ e3.hom
          dsimp only [e2, e3, Iso.symm_hom]
          rw [h, Iso.inv_hom_id_assoc])
    exact ShortComplex.shortExact_of_iso hIso hCn
  | negSucc m =>
    let S := mayerVietorisCochainShortComplex X k U V
    have hnone : ∀ n : ℕ, ComplexShape.embeddingUpNat.f n ≠ Int.negSucc m := by
      intro n h; change (n : ℤ) = Int.negSucc m at h; omega
    have hz1 := HomologicalComplex.isZero_extend_X S.X₁ ComplexShape.embeddingUpNat (Int.negSucc m) hnone
    have hz2 := HomologicalComplex.isZero_extend_X S.X₂ ComplexShape.embeddingUpNat (Int.negSucc m) hnone
    have hz3 := HomologicalComplex.isZero_extend_X S.X₃ ComplexShape.embeddingUpNat (Int.negSucc m) hnone
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_isZero_homology _).2 (ShortComplex.isZero_homology_of_isZero_X₂ _ hz2))
      (hz1.mono _) (hz3.epi _)

/-- **Canonical mapping-cone quasi-isomorphism for binary Mayer–Vietoris**:
the canonical morphism from `CochainComplex.mappingCone (C(m₁), -C(m₂))` to `C(U ⊔ V)` induced by
`(C(m₃), C(m₄))` and the zero homotopy is a quasi-isomorphism in `CochainComplex (ModuleCat.{u} k) ℤ`. -/
theorem quasiIso_mayerVietorisMappingConeDesc (U V : Opens X) :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (C := ModuleCat.{u} k)
      (mayerVietorisIntCochainShortComplex X k U V)) := by
  have hS := mayerVietorisIntCochainShortComplex_shortExact X k U V
  exact CochainComplex.mappingCone.quasiIso_descShortComplex (C := ModuleCat.{u} k) hS

end MappingConeQuasiIso

/-! ### Section 4: Homotopy Pushout and Pullback Squares in `ModCat k` -/

section ModCatSquares

open HomotopicalAlgebra EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory
open HigherToposTheory.DoldKanMappingFibers HigherToposTheory.ChainComplexMappingGroups
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

/-! #### 4a. Dold–Kan homotopy pullbacks of degreewise-split short exact cochain squares -/

section SplitPullbackDoldKan

local instance : ModelCategory SSet.{u + 1} := kanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem XIsoOfEq_hom_d_apply' (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₂ p₃ : ℤ}
    (h : p₂ = p₃) (p₁ : ℤ) (x : K.X p₁) :
    (K.XIsoOfEq h).hom (K.d p₁ p₂ x) = K.d p₁ p₃ x := by
  subst h; rfl

private theorem d_XIsoOfEq_hom_apply' (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₁ p₂ : ℤ}
    (h : p₁ = p₂) (p₃ : ℤ) (x : K.X p₁) :
    K.d p₂ p₃ ((K.XIsoOfEq h).hom x) = K.d p₁ p₃ x := by
  subst h; rfl

private theorem XIsoOfEq_hom_hom_apply' (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₁ p₂ p₃ : ℤ}
    (h₁ : p₁ = p₂) (h₂ : p₂ = p₃) (x : K.X p₁) :
    (K.XIsoOfEq h₂).hom ((K.XIsoOfEq h₁).hom x) = (K.XIsoOfEq (h₁.trans h₂)).hom x := by
  subst h₁ h₂; rfl

private theorem comm_apply_ab {A B : CochainComplex AddCommGrpCat.{u} ℤ} (f : A ⟶ B) (i j : ℤ)
    (x : A.X i) : f.f j (A.d i j x) = B.d i j (f.f i x) := by
  have := ConcreteCategory.congr_hom (f.comm i j) x
  simp only [ConcreteCategory.comp_apply] at this
  exact this.symm

private theorem d_d_apply_ab (K : CochainComplex AddCommGrpCat.{u} ℤ) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d]; rfl

private abbrev dkSet (K : CochainComplex AddCommGrpCat.{u} ℤ) : SSet.{u} :=
  doldKanObj K ⋙ forget AddCommGrpCat.{u}

private abbrev dkMap {A B : CochainComplex AddCommGrpCat.{u} ℤ} (f : A ⟶ B) :
    dkSet A ⟶ dkSet B :=
  Functor.whiskerRight (doldKanMap f) (forget AddCommGrpCat.{u})

private theorem dkMap_comp {A B C : CochainComplex AddCommGrpCat.{u} ℤ} (f : A ⟶ B) (g : B ⟶ C) :
    dkMap (f ≫ g) = dkMap f ≫ dkMap g := by
  dsimp only [dkMap, doldKanMap]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Functor.whiskerRight_comp]

private theorem dkMap_id (A : CochainComplex AddCommGrpCat.{u} ℤ) :
    dkMap (𝟙 A) = 𝟙 (dkSet A) := by
  dsimp only [dkMap, doldKanMap]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Functor.whiskerRight_id']

private theorem kanComplex_dkSet (K : CochainComplex AddCommGrpCat.{u} ℤ) :
    (dkSet K).KanComplex := by
  let : ∀ n : SimplexCategoryᵒᵖ, AddGroup ((dkSet K).obj n) :=
    fun n ↦ inferInstanceAs (AddGroup ((doldKanObj K).obj n))
  exact SSet.kanComplex_of_map_add (X := dkSet K) fun f x y ↦ map_add ((doldKanObj K).map f).hom x y

private theorem geometricWeakEquiv_of_rlp_boundary {A B : CochainComplex AddCommGrpCat.{u} ℤ}
    (f : A ⟶ B) (hf : SSet.modelCategoryQuillen.I.rlp (dkMap f)) :
    simplicialGeometricWeakEquivalences (dkMap f) := by
  have hfib : Fibration (dkMap f) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.rlp_monomorphisms.symm ▸ hf)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    (SSet.rlp_monomorphisms.symm ▸ hf)

private theorem geometricWeakEquiv_of_section_rlp {A B : CochainComplex AddCommGrpCat.{u} ℤ}
    (i : A ⟶ B) (p : B ⟶ A) (hip : i ≫ p = 𝟙 A)
    (hp : SSet.modelCategoryQuillen.I.rlp (dkMap p)) :
    simplicialGeometricWeakEquivalences (dkMap i) := by
  have hw := geometricWeakEquiv_of_rlp_boundary p hp
  refine MorphismProperty.of_postcomp _ _ _ hw ?_
  rw [← dkMap_comp, hip, dkMap_id,
    simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms,
    MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
  exact MorphismProperty.isomorphisms.infer_property _

/-- Explicit degreewise splitting data for a commutative square `p₁ ≫ a = p₂ ≫ b` whose sequence
`0 → E --(p₁, p₂)--> L × M --(a - b)--> K → 0` is degreewise split exact. -/
private structure DegreewiseSplitPullback {E L M K : CochainComplex AddCommGrpCat.{u} ℤ}
    (p₁ : E ⟶ L) (p₂ : E ⟶ M) (a : L ⟶ K) (b : M ⟶ K) where
  w : p₁ ≫ a = p₂ ≫ b
  r₁ : ∀ q : ℤ, L.X q →+ E.X q
  r₂ : ∀ q : ℤ, M.X q →+ E.X q
  s₁ : ∀ q : ℤ, K.X q →+ L.X q
  s₂ : ∀ q : ℤ, K.X q →+ M.X q
  hrp : ∀ (q : ℤ) (e : E.X q), r₁ q (p₁.f q e) + r₂ q (p₂.f q e) = e
  habs : ∀ (q : ℤ) (k : K.X q), a.f q (s₁ q k) - b.f q (s₂ q k) = k
  hrs : ∀ (q : ℤ) (k : K.X q), r₁ q (s₁ q k) + r₂ q (s₂ q k) = 0
  hleft : ∀ (q : ℤ) (x : L.X q) (y : M.X q),
    p₁.f q (r₁ q x + r₂ q y) + s₁ q (a.f q x - b.f q y) = x
  hright : ∀ (q : ℤ) (x : L.X q) (y : M.X q),
    p₂.f q (r₁ q x + r₂ q y) + s₂ q (a.f q x - b.f q y) = y

section ExplicitCospanFactorization

variable {E L M K : CochainComplex AddCommGrpCat.{u} ℤ}
  (a : L ⟶ K) (b : M ⟶ K)

/-- Left fibrant replacement `L' = F(a - 𝟙 K)` with fibration `fiberSnd : L' ⟶ K`. -/
private abbrev leftFibrantObj : CochainComplex AddCommGrpCat.{u} ℤ := fiberComplex a (𝟙 K)

/-- Inclusion `L ⟶ F(a - 𝟙 K)`, `x ↦ (x, a x, 0)`. -/
private def leftFibrantIncl : L ⟶ leftFibrantObj a where
  f q := AddCommGrpCat.ofHom ((AddMonoidHom.id _).prod ((a.f q).hom.prod 0))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun x ↦ ?_
    change (fiberComplex a (𝟙 K)).d i j (x, a.f i x, 0) = (L.d i j x, a.f j (L.d i j x), 0)
    rw [fiberComplex_d_apply a (𝟙 K) i j hij]
    refine Prod.ext rfl (Prod.ext (comm_apply_ab a i j x).symm ?_)
    change (K.XIsoOfEq _).hom (a.f i x - a.f i x) - K.d (i - 1) (j - 1) 0 = 0
    rw [sub_self, map_zero, map_zero, sub_zero]

private theorem leftFibrantIncl_fst : leftFibrantIncl a ≫ fiberFst a (𝟙 K) = 𝟙 L := by
  ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl

private theorem leftFibrantIncl_snd : leftFibrantIncl a ≫ fiberSnd a (𝟙 K) = a := by
  ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl

private theorem cochainRelAcyclicLE_leftFibrantFst : CochainRelAcyclicLE (fiberFst a (𝟙 K)) := by
  intro p q r hpq hqr _ v hv hdv
  obtain ⟨x, k, h⟩ := v
  change x = 0 at hv
  subst hv
  rw [fiberComplex_d_apply a (𝟙 K) q r hqr] at hdv
  have h₃ := congrArg (fun w ↦ w.2.2) hdv
  change (K.XIsoOfEq _).hom (a.f q 0 - k) - K.d (q - 1) (r - 1) h = 0 at h₃
  rw [map_zero, zero_sub] at h₃
  have hk : k = -K.d (q - 1) q h := by
    have e : (K.XIsoOfEq (show q = r - 1 by omega)).hom (-k) =
        (K.XIsoOfEq (show q = r - 1 by omega)).hom (K.d (q - 1) q h) := by
      rw [XIsoOfEq_hom_d_apply', ← sub_eq_zero, ← h₃]
    have := (AddCommGrpCat.mono_iff_injective (K.XIsoOfEq (show q = r - 1 by omega)).hom).mp
      inferInstance e
    rw [← this, neg_neg]
  refine ⟨(0, -(K.XIsoOfEq (show q - 1 = p by omega)).hom h, 0), rfl, ?_⟩
  rw [fiberComplex_d_apply a (𝟙 K) p q hpq]
  refine Prod.ext (map_zero _) (Prod.ext ?_ ?_)
  · change K.d p q (-(K.XIsoOfEq _).hom h) = k
    rw [map_neg, d_XIsoOfEq_hom_apply', hk]
  · change (K.XIsoOfEq _).hom (a.f p 0 - -(K.XIsoOfEq _).hom h) - K.d (p - 1) (q - 1) 0 = h
    rw [map_zero, zero_sub, neg_neg, map_zero, sub_zero, XIsoOfEq_hom_hom_apply']
    rfl

private theorem geometricWeakEquiv_leftFibrantIncl :
    simplicialGeometricWeakEquivalences (dkMap (leftFibrantIncl a)) :=
  geometricWeakEquiv_of_section_rlp (leftFibrantIncl a) (fiberFst a (𝟙 K)) (leftFibrantIncl_fst a)
    (rlp_boundary_Γ_map _
      (truncLE'Map_f_surjective_of_split _ (leftFibrantIncl a) (leftFibrantIncl_fst a))
      (chainRelAcyclic_truncLE'Map _ (cochainRelAcyclicLE_leftFibrantFst a)))

private theorem fibration_leftFibrantSnd : Fibration (dkMap (fiberSnd a (𝟙 K))) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ k ↦ ⟨(0, k, 0), rfl⟩)

/-- Right fibrant replacement `M' = F(𝟙 K - b)` with fibration `fiberFst : M' ⟶ K`. -/
private abbrev rightFibrantObj : CochainComplex AddCommGrpCat.{u} ℤ := fiberComplex (𝟙 K) b

/-- Inclusion `M ⟶ F(𝟙 K - b)`, `y ↦ (b y, y, 0)`. -/
private def rightFibrantIncl : M ⟶ rightFibrantObj b where
  f q := AddCommGrpCat.ofHom ((b.f q).hom.prod ((AddMonoidHom.id _).prod 0))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun y ↦ ?_
    change (fiberComplex (𝟙 K) b).d i j (b.f i y, y, 0) = (b.f j (M.d i j y), M.d i j y, 0)
    rw [fiberComplex_d_apply (𝟙 K) b i j hij]
    refine Prod.ext (comm_apply_ab b i j y).symm (Prod.ext rfl ?_)
    change (K.XIsoOfEq _).hom (b.f i y - b.f i y) - K.d (i - 1) (j - 1) 0 = 0
    rw [sub_self, map_zero, map_zero, sub_zero]

private theorem rightFibrantIncl_snd : rightFibrantIncl b ≫ fiberSnd (𝟙 K) b = 𝟙 M := by
  ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl

private theorem rightFibrantIncl_fst : rightFibrantIncl b ≫ fiberFst (𝟙 K) b = b := by
  ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl

private theorem cochainRelAcyclicLE_rightFibrantSnd : CochainRelAcyclicLE (fiberSnd (𝟙 K) b) := by
  intro p q r hpq hqr _ v hv hdv
  obtain ⟨k, y, h⟩ := v
  change y = 0 at hv
  subst hv
  rw [fiberComplex_d_apply (𝟙 K) b q r hqr] at hdv
  have h₃ := congrArg (fun w ↦ w.2.2) hdv
  change (K.XIsoOfEq _).hom (k - b.f q 0) - K.d (q - 1) (r - 1) h = 0 at h₃
  rw [map_zero, sub_zero] at h₃
  have hk : k = K.d (q - 1) q h := by
    have e : (K.XIsoOfEq (show q = r - 1 by omega)).hom k =
        (K.XIsoOfEq (show q = r - 1 by omega)).hom (K.d (q - 1) q h) := by
      rw [XIsoOfEq_hom_d_apply', ← sub_eq_zero, ← h₃]
    exact (AddCommGrpCat.mono_iff_injective (K.XIsoOfEq (show q = r - 1 by omega)).hom).mp
      inferInstance e
  refine ⟨((K.XIsoOfEq (show q - 1 = p by omega)).hom h, 0, 0), rfl, ?_⟩
  rw [fiberComplex_d_apply (𝟙 K) b p q hpq]
  refine Prod.ext ?_ (Prod.ext (map_zero _) ?_)
  · change K.d p q ((K.XIsoOfEq _).hom h) = k
    rw [d_XIsoOfEq_hom_apply', hk]
  · change (K.XIsoOfEq _).hom ((K.XIsoOfEq _).hom h - b.f p 0) - K.d (p - 1) (q - 1) 0 = h
    rw [map_zero, sub_zero, map_zero, sub_zero, XIsoOfEq_hom_hom_apply']
    rfl

private theorem geometricWeakEquiv_rightFibrantIncl :
    simplicialGeometricWeakEquivalences (dkMap (rightFibrantIncl b)) :=
  geometricWeakEquiv_of_section_rlp (rightFibrantIncl b) (fiberSnd (𝟙 K) b) (rightFibrantIncl_snd b)
    (rlp_boundary_Γ_map _
      (truncLE'Map_f_surjective_of_split _ (rightFibrantIncl b) (rightFibrantIncl_snd b))
      (chainRelAcyclic_truncLE'Map _ (cochainRelAcyclicLE_rightFibrantSnd b)))

private theorem fibration_rightFibrantFst : Fibration (dkMap (fiberFst (𝟙 K) b)) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ k ↦ ⟨(k, 0, 0), rfl⟩)

/-- Differential of the strict pullback `L' ×_K M'`:
`(x, y, k, h₁, h₂) ↦ (dx, dy, dk, a x - k - dh₁, k - b y - dh₂)`. -/
private def doubleFiberDHom (i j : ℤ) (hij : i + 1 = j) :
    (L.X i × M.X i × K.X i × K.X (i - 1) × K.X (i - 1)) →+
      (L.X j × M.X j × K.X j × K.X (j - 1) × K.X (j - 1)) where
  toFun v :=
    (L.d i j v.1, M.d i j v.2.1, K.d i j v.2.2.1,
      (K.XIsoOfEq (show i = j - 1 by omega)).hom (a.f i v.1 - v.2.2.1) - K.d (i - 1) (j - 1) v.2.2.2.1,
      (K.XIsoOfEq (show i = j - 1 by omega)).hom (v.2.2.1 - b.f i v.2.1) - K.d (i - 1) (j - 1) v.2.2.2.2)
  map_zero' := by simp
  map_add' v w := by
    refine Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
      (Prod.ext ?_ ?_)))
    · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel

/-- Explicit strict pullback `P' = L' ×_K M'` in `CochainComplex AddCommGrpCat.{u} ℤ`. -/
private def doubleFiberComplex : CochainComplex AddCommGrpCat.{u} ℤ where
  X q := AddCommGrpCat.of (L.X q × M.X q × K.X q × K.X (q - 1) × K.X (q - 1))
  d i j := if hij : i + 1 = j then AddCommGrpCat.ofHom (doubleFiberDHom a b i j hij) else 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    exact dite_eq_right hij
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, z, h₁, h₂⟩ := v
    refine Prod.ext (d_d_apply_ab L i j k x)
      (Prod.ext (d_d_apply_ab M i j k y) (Prod.ext (d_d_apply_ab K i j k z) (Prod.ext ?_ ?_)))
    · change (K.XIsoOfEq _).hom (a.f j (L.d i j x) - K.d i j z) -
        K.d (j - 1) (k - 1) ((K.XIsoOfEq _).hom (a.f i x - z) - K.d (i - 1) (j - 1) h₁) = 0
      simp only [map_sub, comm_apply_ab, XIsoOfEq_hom_d_apply', d_XIsoOfEq_hom_apply',
        d_d_apply_ab, sub_zero]
      exact sub_self _
    · change (K.XIsoOfEq _).hom (K.d i j z - b.f j (M.d i j y)) -
        K.d (j - 1) (k - 1) ((K.XIsoOfEq _).hom (z - b.f i y) - K.d (i - 1) (j - 1) h₂) = 0
      simp only [map_sub, comm_apply_ab, XIsoOfEq_hom_d_apply', d_XIsoOfEq_hom_apply',
        d_d_apply_ab, sub_zero]
      exact sub_self _

private theorem doubleFiberComplex_d_apply (i j : ℤ) (hij : i + 1 = j)
    (v : L.X i × M.X i × K.X i × K.X (i - 1) × K.X (i - 1)) :
    (doubleFiberComplex a b).d i j v = doubleFiberDHom a b i j hij v := by
  change (if h : i + 1 = j then AddCommGrpCat.ofHom (doubleFiberDHom a b i j h) else 0) v = _
  rw [dite_eq_left hij]
  rfl

private def doubleFiberFst : doubleFiberComplex a b ⟶ leftFibrantObj a where
  f q := AddCommGrpCat.ofHom
    { toFun := fun v ↦ (v.1, v.2.2.1, v.2.2.2.1)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    change (fiberComplex a (𝟙 K)).d i j (v.1, v.2.2.1, v.2.2.2.1) =
      (((doubleFiberComplex a b).d i j v).1, ((doubleFiberComplex a b).d i j v).2.2.1,
        ((doubleFiberComplex a b).d i j v).2.2.2.1)
    rw [fiberComplex_d_apply a (𝟙 K) i j hij, doubleFiberComplex_d_apply a b i j hij]
    rfl

private def doubleFiberSnd : doubleFiberComplex a b ⟶ rightFibrantObj b where
  f q := AddCommGrpCat.ofHom
    { toFun := fun v ↦ (v.2.2.1, v.2.1, v.2.2.2.2)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    change (fiberComplex (𝟙 K) b).d i j (v.2.2.1, v.2.1, v.2.2.2.2) =
      (((doubleFiberComplex a b).d i j v).2.2.1, ((doubleFiberComplex a b).d i j v).2.1,
        ((doubleFiberComplex a b).d i j v).2.2.2.2)
    rw [fiberComplex_d_apply (𝟙 K) b i j hij, doubleFiberComplex_d_apply a b i j hij]
    rfl

private theorem isPullback_doubleFiberComplex :
    IsPullback (doubleFiberFst a b) (doubleFiberSnd a b)
      (fiberSnd a (𝟙 K)) (fiberFst (𝟙 K) b) := by
  refine isPullback_of_f (by ext; rfl) fun q ↦
    (addCommGrp_isPullback_iff _ _ _ _).2 ⟨by ext; rfl, ?_, ?_⟩
  · rintro ⟨x, y, z, h₁, h₂⟩ ⟨x', y', z', h₁', h₂'⟩ hL hR
    have e1 : x = x' := congrArg Prod.fst hL
    have e2 : z = z' := congrArg (fun w ↦ w.2.1) hL
    have e3 : h₁ = h₁' := congrArg (fun w ↦ w.2.2) hL
    have e4 : y = y' := congrArg (fun w ↦ w.2.1) hR
    have e5 : h₂ = h₂' := congrArg (fun w ↦ w.2.2) hR
    rw [e1, e2, e3, e4, e5]
  · rintro ⟨x, z₁, h₁⟩ ⟨z₂, y, h₂⟩ hz
    change z₁ = z₂ at hz
    subst hz
    exact ⟨(x, y, z₁, h₁, h₂), rfl, rfl⟩

/-- Concatenation map `P' ⟶ F(a - b)`, `(x, y, k, h₁, h₂) ↦ (x, y, h₁ + h₂)`. -/
private def doubleFiberToFiber : doubleFiberComplex a b ⟶ fiberComplex a b where
  f q := AddCommGrpCat.ofHom
    { toFun := fun v ↦ (v.1, v.2.1, v.2.2.2.1 + v.2.2.2.2)
      map_zero' := by simp
      map_add' := fun v w ↦ by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change (v.2.2.2.1 + w.2.2.2.1) + (v.2.2.2.2 + w.2.2.2.2) =
          (v.2.2.2.1 + v.2.2.2.2) + (w.2.2.2.1 + w.2.2.2.2)
        abel }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, z, h₁, h₂⟩ := v
    change (fiberComplex a b).d i j (x, y, h₁ + h₂) =
      (((doubleFiberComplex a b).d i j (x, y, z, h₁, h₂)).1,
        ((doubleFiberComplex a b).d i j (x, y, z, h₁, h₂)).2.1,
        ((doubleFiberComplex a b).d i j (x, y, z, h₁, h₂)).2.2.2.1 +
          ((doubleFiberComplex a b).d i j (x, y, z, h₁, h₂)).2.2.2.2)
    rw [fiberComplex_d_apply a b i j hij, doubleFiberComplex_d_apply a b i j hij]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (K.XIsoOfEq _).hom (a.f i x - b.f i y) - K.d (i - 1) (j - 1) (h₁ + h₂) =
      ((K.XIsoOfEq _).hom (a.f i x - z) - K.d (i - 1) (j - 1) h₁) +
      ((K.XIsoOfEq _).hom (z - b.f i y) - K.d (i - 1) (j - 1) h₂)
    rw [map_add, map_sub, map_sub, map_sub]
    abel

/-- Section `F(a - b) ⟶ P'`, `(x, y, h) ↦ (x, y, a x, 0, h)`. -/
private def fiberToDoubleFiber : fiberComplex a b ⟶ doubleFiberComplex a b where
  f q := AddCommGrpCat.ofHom
    { toFun := fun v ↦ (v.1, v.2.1, a.f q v.1, 0, v.2.2)
      map_zero' := by simp
      map_add' := fun v w ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (map_add _ _ _) (Prod.ext (add_zero 0).symm rfl))) }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    change (doubleFiberComplex a b).d i j (x, y, a.f i x, 0, h) =
      (((fiberComplex a b).d i j (x, y, h)).1, ((fiberComplex a b).d i j (x, y, h)).2.1,
        a.f j ((fiberComplex a b).d i j (x, y, h)).1, 0, ((fiberComplex a b).d i j (x, y, h)).2.2)
    rw [doubleFiberComplex_d_apply a b i j hij, fiberComplex_d_apply a b i j hij]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (comm_apply_ab a i j x).symm (Prod.ext ?_ rfl)))
    change (K.XIsoOfEq _).hom (a.f i x - a.f i x) - K.d (i - 1) (j - 1) 0 = 0
    rw [sub_self, map_zero, map_zero, sub_zero]

private theorem fiberToDoubleFiber_comp_toFiber :
    fiberToDoubleFiber a b ≫ doubleFiberToFiber a b = 𝟙 (fiberComplex a b) := by
  ext q : 1
  refine AddCommGrpCat.ext fun v ↦ Prod.ext rfl (Prod.ext rfl (zero_add v.2.2))

private theorem cochainRelAcyclicLE_doubleFiberToFiber :
    CochainRelAcyclicLE (doubleFiberToFiber a b) := by
  intro p q r hpq hqr _ v hv hdv
  obtain ⟨x, y, z, h₁, h₂⟩ := v
  have hx : x = 0 := congrArg Prod.fst hv
  have hy : y = 0 := congrArg (fun w ↦ w.2.1) hv
  have hh : h₁ + h₂ = 0 := congrArg (fun w ↦ w.2.2) hv
  subst hx hy
  have hh₂ : h₂ = -h₁ := eq_neg_of_add_eq_zero_right hh
  rw [doubleFiberComplex_d_apply a b q r hqr] at hdv
  have h₄ := congrArg (fun w ↦ w.2.2.2.1) hdv
  change (K.XIsoOfEq _).hom (a.f q 0 - z) - K.d (q - 1) (r - 1) h₁ = 0 at h₄
  rw [map_zero, zero_sub] at h₄
  have hz : z = -K.d (q - 1) q h₁ := by
    have e : (K.XIsoOfEq (show q = r - 1 by omega)).hom (-z) =
        (K.XIsoOfEq (show q = r - 1 by omega)).hom (K.d (q - 1) q h₁) := by
      rw [XIsoOfEq_hom_d_apply', ← sub_eq_zero, ← h₄]
    have := (AddCommGrpCat.mono_iff_injective (K.XIsoOfEq (show q = r - 1 by omega)).hom).mp
      inferInstance e
    rw [← this, neg_neg]
  refine ⟨(0, 0, -(K.XIsoOfEq (show q - 1 = p by omega)).hom h₁, 0, 0),
    by change (0, 0, (0 : K.X (p - 1)) + 0) = (0, 0, 0); rw [add_zero], ?_⟩
  rw [doubleFiberComplex_d_apply a b p q hpq]
  refine Prod.ext (map_zero _) (Prod.ext (map_zero _) (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change K.d p q (-(K.XIsoOfEq _).hom h₁) = z
    rw [map_neg, d_XIsoOfEq_hom_apply', hz]
  · change (K.XIsoOfEq _).hom (a.f p 0 - -(K.XIsoOfEq _).hom h₁) - K.d (p - 1) (q - 1) 0 = h₁
    rw [map_zero, zero_sub, neg_neg, map_zero, sub_zero, XIsoOfEq_hom_hom_apply']
    rfl
  · change (K.XIsoOfEq _).hom (-(K.XIsoOfEq _).hom h₁ - b.f p 0) - K.d (p - 1) (q - 1) 0 = h₂
    rw [map_zero, sub_zero, map_zero, sub_zero, map_neg, XIsoOfEq_hom_hom_apply', hh₂]
    rfl

private theorem rlp_boundary_doubleFiberToFiber :
    SSet.modelCategoryQuillen.I.rlp (dkMap (doubleFiberToFiber a b)) :=
  rlp_boundary_Γ_map _
    (truncLE'Map_f_surjective_of_split _ (fiberToDoubleFiber a b)
      (fiberToDoubleFiber_comp_toFiber a b))
    (chainRelAcyclic_truncLE'Map _ (cochainRelAcyclicLE_doubleFiberToFiber a b))

/-- Given degreewise splitting data `D` for `0 → E → L × M → K → 0`, the cochain retraction
`ψ : F(a - b) ⟶ E`, `(x, y, h) ↦ r₁(x - d(s₁ h)) + r₂(y - d(s₂ h))`. -/
private def splitFiberRetract {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) : fiberComplex a b ⟶ E where
  f q := AddCommGrpCat.ofHom
    { toFun := fun v ↦
        D.r₁ q (v.1 - L.d (q - 1) q (D.s₁ (q - 1) v.2.2)) +
        D.r₂ q (v.2.1 - M.d (q - 1) q (D.s₂ (q - 1) v.2.2))
      map_zero' := by simp
      map_add' := fun v w ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]
        abel }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    symm
    change D.r₁ j (((fiberComplex a b).d i j (x, y, h)).1 -
        L.d (j - 1) j (D.s₁ (j - 1) ((fiberComplex a b).d i j (x, y, h)).2.2)) +
      D.r₂ j (((fiberComplex a b).d i j (x, y, h)).2.1 -
        M.d (j - 1) j (D.s₂ (j - 1) ((fiberComplex a b).d i j (x, y, h)).2.2)) =
      E.d i j (D.r₁ i (x - L.d (i - 1) i (D.s₁ (i - 1) h)) +
        D.r₂ i (y - M.d (i - 1) i (D.s₂ (i - 1) h)))
    rw [fiberComplex_d_apply a b i j hij]
    subst hij
    simp only [fiberDHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    -- Step 1: rewrite `L.d i (i + 1) (x - s₁(a x - b y))` via `D.hleft`
    have hx_split : x - D.s₁ i (a.f i x - b.f i y) =
        p₁.f i (D.r₁ i x + D.r₂ i y) := by
      have hL := D.hleft i x y
      exact sub_eq_iff_eq_add.2 hL.symm
    have hy_split : y - D.s₂ i (a.f i x - b.f i y) =
        p₂.f i (D.r₁ i x + D.r₂ i y) := by
      have hR := D.hright i x y
      exact sub_eq_iff_eq_add.2 hR.symm
    -- Step 2: rewrite `s₁(K.d (i-1) i h)` using `u = L.d (i-1) i (s₁ (i-1) h)`, `w = M.d (i-1) i (s₂ (i-1) h)`
    set u : L.X i := L.d (i - 1) i (D.s₁ (i - 1) h)
    set w : M.X i := M.d (i - 1) i (D.s₂ (i - 1) h)
    have hauw : a.f i u - b.f i w = K.d (i - 1) i h := by
      rw [comm_apply_ab a (i - 1) i, comm_apply_ab b (i - 1) i, ← map_sub, D.habs]
    have hu_split : u - D.s₁ i (K.d (i - 1) i h) = p₁.f i (D.r₁ i u + D.r₂ i w) := by
      rw [← hauw]
      exact sub_eq_iff_eq_add.2 (D.hleft i u w).symm
    have hw_split : w - D.s₂ i (K.d (i - 1) i h) = p₂.f i (D.r₁ i u + D.r₂ i w) := by
      rw [← hauw]
      exact sub_eq_iff_eq_add.2 (D.hright i u w).symm
    have hdu : L.d i (i + 1) u = 0 := d_d_apply_ab L (i - 1) i (i + 1) _
    have hdw : M.d i (i + 1) w = 0 := d_d_apply_ab M (i - 1) i (i + 1) _
    have h1 : L.d i (i + 1) x - L.d i (i + 1) (D.s₁ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) =
        p₁.f (i + 1) (E.d i (i + 1) ((D.r₁ i x + D.r₂ i y) - (D.r₁ i u + D.r₂ i w))) := by
      have ha1 : L.d i (i + 1) x - L.d i (i + 1) (D.s₁ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) =
          L.d i (i + 1) (x - D.s₁ i (a.f i x - b.f i y)) +
            L.d i (i + 1) (D.s₁ i (K.d (i - 1) i h)) := by
        simp only [map_sub]; abel
      have ha2 : L.d i (i + 1) (D.s₁ i (K.d (i - 1) i h)) =
          -L.d i (i + 1) (u - D.s₁ i (K.d (i - 1) i h)) := by
        rw [map_sub, hdu, zero_sub, neg_neg]
      rw [ha1, ha2, hx_split, hu_split, ← comm_apply_ab p₁ i (i + 1), ← comm_apply_ab p₁ i (i + 1),
        ← sub_eq_add_neg, ← map_sub, ← map_sub]
    have h2 : M.d i (i + 1) y - M.d i (i + 1) (D.s₂ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) =
        p₂.f (i + 1) (E.d i (i + 1) ((D.r₁ i x + D.r₂ i y) - (D.r₁ i u + D.r₂ i w))) := by
      have hb1 : M.d i (i + 1) y - M.d i (i + 1) (D.s₂ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) =
          M.d i (i + 1) (y - D.s₂ i (a.f i x - b.f i y)) +
            M.d i (i + 1) (D.s₂ i (K.d (i - 1) i h)) := by
        simp only [map_sub]; abel
      have hb2 : M.d i (i + 1) (D.s₂ i (K.d (i - 1) i h)) =
          -M.d i (i + 1) (w - D.s₂ i (K.d (i - 1) i h)) := by
        rw [map_sub, hdw, zero_sub, neg_neg]
      rw [hb1, hb2, hy_split, hw_split, ← comm_apply_ab p₂ i (i + 1), ← comm_apply_ab p₂ i (i + 1),
        ← sub_eq_add_neg, ← map_sub, ← map_sub]
    have h1' : ∀ (m : ℤ) (hm : m = i),
        L.d m (i + 1) (D.s₁ m ((K.XIsoOfEq hm.symm).hom (a.f i x - b.f i y) - K.d (i - 1) m h)) =
        L.d i (i + 1) (D.s₁ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) := by
      intro m hm; subst hm; rfl
    have h2' : ∀ (m : ℤ) (hm : m = i),
        M.d m (i + 1) (D.s₂ m ((K.XIsoOfEq hm.symm).hom (a.f i x - b.f i y) - K.d (i - 1) m h)) =
        M.d i (i + 1) (D.s₂ i ((a.f i x - b.f i y) - K.d (i - 1) i h)) := by
      intro m hm; subst hm; rfl
    change D.r₁ (i + 1) (L.d i (i + 1) x -
          L.d (i + 1 - 1) (i + 1) (D.s₁ (i + 1 - 1)
            ((K.XIsoOfEq (show i = i + 1 - 1 by omega)).hom (a.f i x - b.f i y) -
              K.d (i - 1) (i + 1 - 1) h))) +
        D.r₂ (i + 1) (M.d i (i + 1) y -
          M.d (i + 1 - 1) (i + 1) (D.s₂ (i + 1 - 1)
            ((K.XIsoOfEq (show i = i + 1 - 1 by omega)).hom (a.f i x - b.f i y) -
              K.d (i - 1) (i + 1 - 1) h))) =
        E.d i (i + 1) (D.r₁ i (x - u) + D.r₂ i (y - w))
    rw [h1' (i + 1 - 1) (by omega), h2' (i + 1 - 1) (by omega), h1, h2, D.hrp]
    congr 1
    simp only [map_sub]
    abel

/-- Canonical inclusion `E ⟶ F(a - b)`, `e ↦ (p₁ e, p₂ e, 0)`. -/
private def splitFiberIncl {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) : E ⟶ fiberComplex a b where
  f q := AddCommGrpCat.ofHom ((p₁.f q).hom.prod ((p₂.f q).hom.prod 0))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun e ↦ ?_
    change (fiberComplex a b).d i j (p₁.f i e, p₂.f i e, 0) =
      (p₁.f j (E.d i j e), p₂.f j (E.d i j e), 0)
    rw [fiberComplex_d_apply a b i j hij]
    refine Prod.ext (comm_apply_ab p₁ i j e).symm (Prod.ext (comm_apply_ab p₂ i j e).symm ?_)
    have hw : a.f i (p₁.f i e) = b.f i (p₂.f i e) := by
      have := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom D.w i) e
      exact this
    change (K.XIsoOfEq _).hom (a.f i (p₁.f i e) - b.f i (p₂.f i e)) - K.d (i - 1) (j - 1) 0 = 0
    rw [hw, sub_self, map_zero, map_zero, sub_zero]

private theorem splitFiberIncl_retract {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) :
    splitFiberIncl a b D ≫ splitFiberRetract a b D = 𝟙 E := by
  ext q : 1
  refine AddCommGrpCat.ext fun e ↦ ?_
  change D.r₁ q (p₁.f q e - L.d (q - 1) q (D.s₁ (q - 1) 0)) +
    D.r₂ q (p₂.f q e - M.d (q - 1) q (D.s₂ (q - 1) 0)) = e
  simp only [map_zero, sub_zero]
  exact D.hrp q e

private theorem cochainRelAcyclicLE_splitFiberRetract {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) :
    CochainRelAcyclicLE (splitFiberRetract a b D) := by
  intro p q r hpq hqr _ v hv hdv
  obtain ⟨x, y, h⟩ := v
  have hp : p = q - 1 := by omega
  subst hp
  have hr : r = q + 1 := by omega
  subst hr
  change D.r₁ q (x - L.d (q - 1) q (D.s₁ (q - 1) h)) +
    D.r₂ q (y - M.d (q - 1) q (D.s₂ (q - 1) h)) = 0 at hv
  rw [fiberComplex_d_apply a b q (q + 1) rfl] at hdv
  have h₃ := congrArg (fun w ↦ w.2.2) hdv
  change (K.XIsoOfEq (show q = q + 1 - 1 by omega)).hom (a.f q x - b.f q y) -
    K.d (q - 1) (q + 1 - 1) h = 0 at h₃
  have hab : a.f q x - b.f q y = K.d (q - 1) q h := by
    have e : (K.XIsoOfEq (show q = q + 1 - 1 by omega)).hom (a.f q x - b.f q y) =
        (K.XIsoOfEq (show q = q + 1 - 1 by omega)).hom (K.d (q - 1) q h) := by
      rw [XIsoOfEq_hom_d_apply', ← sub_eq_zero, ← h₃]
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance e
  set x' : L.X q := x - L.d (q - 1) q (D.s₁ (q - 1) h)
  set y' : M.X q := y - M.d (q - 1) q (D.s₂ (q - 1) h)
  have hab' : a.f q x' - b.f q y' = 0 := by
    dsimp only [x', y']
    rw [map_sub, map_sub, comm_apply_ab a (q - 1) q, comm_apply_ab b (q - 1) q]
    have hsub : a.f q x - K.d (q - 1) q (a.f (q - 1) (D.s₁ (q - 1) h)) -
        (b.f q y - K.d (q - 1) q (b.f (q - 1) (D.s₂ (q - 1) h))) =
        (a.f q x - b.f q y) - K.d (q - 1) q (a.f (q - 1) (D.s₁ (q - 1) h) -
          b.f (q - 1) (D.s₂ (q - 1) h)) := by
      rw [map_sub]; abel
    rw [hsub, D.habs, hab, sub_self]
  have hx' : x' = 0 := by
    have hL := D.hleft q x' y'
    rw [hv, hab', map_zero, map_zero, add_zero] at hL
    exact hL.symm
  have hy' : y' = 0 := by
    have hR := D.hright q x' y'
    rw [hv, hab', map_zero, map_zero, add_zero] at hR
    exact hR.symm
  have hx : L.d (q - 1) q (D.s₁ (q - 1) h) = x := (sub_eq_zero.1 hx').symm
  have hy : M.d (q - 1) q (D.s₂ (q - 1) h) = y := (sub_eq_zero.1 hy').symm
  refine ⟨(D.s₁ (q - 1) h, D.s₂ (q - 1) h, 0), ?_, ?_⟩
  · change D.r₁ (q - 1) (D.s₁ (q - 1) h - L.d (q - 1 - 1) (q - 1) (D.s₁ (q - 1 - 1) 0)) +
      D.r₂ (q - 1) (D.s₂ (q - 1) h - M.d (q - 1 - 1) (q - 1) (D.s₂ (q - 1 - 1) 0)) = 0
    simp only [map_zero, sub_zero]
    exact D.hrs (q - 1) h
  · rw [fiberComplex_d_apply a b (q - 1) q (by omega)]
    refine Prod.ext hx (Prod.ext hy ?_)
    change (K.XIsoOfEq rfl).hom (a.f (q - 1) (D.s₁ (q - 1) h) - b.f (q - 1) (D.s₂ (q - 1) h)) -
      K.d (q - 1 - 1) (q - 1) 0 = h
    rw [D.habs, map_zero, sub_zero]
    rfl

private theorem rlp_boundary_splitFiberRetract {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) :
    SSet.modelCategoryQuillen.I.rlp (dkMap (splitFiberRetract a b D)) :=
  rlp_boundary_Γ_map _
    (truncLE'Map_f_surjective_of_split _ (splitFiberIncl a b D) (splitFiberIncl_retract a b D))
    (chainRelAcyclic_truncLE'Map _ (cochainRelAcyclicLE_splitFiberRetract a b D))

private theorem geometricWeakEquiv_splitDoubleFiberIncl {p₁ : E ⟶ L} {p₂ : E ⟶ M}
    (D : DegreewiseSplitPullback p₁ p₂ a b) :
    simplicialGeometricWeakEquivalences
      (dkMap (splitFiberIncl a b D ≫ fiberToDoubleFiber a b)) := by
  have hq := geometricWeakEquiv_of_rlp_boundary _ (rlp_boundary_doubleFiberToFiber a b)
  have hψ := geometricWeakEquiv_of_rlp_boundary _ (rlp_boundary_splitFiberRetract a b D)
  have hcomp : simplicialGeometricWeakEquivalences
      (dkMap (doubleFiberToFiber a b ≫ splitFiberRetract a b D)) := by
    rw [dkMap_comp]
    exact MorphismProperty.comp_mem _ _ _ hq hψ
  refine MorphismProperty.of_postcomp _ _ _ hcomp ?_
  rw [← dkMap_comp, Category.assoc, ← Category.assoc (fiberToDoubleFiber a b),
    fiberToDoubleFiber_comp_toFiber, Category.id_comp, splitFiberIncl_retract, dkMap_id,
    simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms,
    MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
  exact MorphismProperty.isomorphisms.infer_property _

end ExplicitCospanFactorization

/-- Minimal description of a 3-object cospan index `l ⟶ s ⟵ r` (covers both `(SpanPoset)ᵒᵖ` and
`CospanPoset`). -/
private structure CospanIndex (J : Type (u + 1)) [SmallCategory J] where
  l : J
  r : J
  s : J
  fl : l ⟶ s
  fr : r ⟶ s
  cases : ∀ j : J, j = l ∨ j = r ∨ j = s
  subsingleton_hom : ∀ x y : J, Subsingleton (x ⟶ y)
  no_sl : IsEmpty (s ⟶ l)
  no_sr : IsEmpty (s ⟶ r)
  no_lr : IsEmpty (l ⟶ r)
  no_rl : IsEmpty (r ⟶ l)

private def cospanIndexSpanOp : CospanIndex (SpanPoset.{u + 1})ᵒᵖ where
  l := op ⟨⟨(1, 0), by decide⟩⟩
  r := op ⟨⟨(0, 1), by decide⟩⟩
  s := op ⟨⟨(0, 0), by decide⟩⟩
  fl := (@homOfLE SpanPoset.{u + 1} _ ⟨⟨(0, 0), by decide⟩⟩ ⟨⟨(1, 0), by decide⟩⟩
    (ULift.up_le.2 (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) from ⟨by decide, by decide⟩))).op
  fr := (@homOfLE SpanPoset.{u + 1} _ ⟨⟨(0, 0), by decide⟩⟩ ⟨⟨(0, 1), by decide⟩⟩
    (ULift.up_le.2 (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) from ⟨by decide, by decide⟩))).op
  cases := by
    rintro ⟨⟨⟨⟨a, b⟩, hne⟩⟩⟩
    fin_cases a <;> fin_cases b
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact absurd rfl hne
  subsingleton_hom := fun _ _ ↦ inferInstance
  no_sl := ⟨fun f ↦ by
    have h : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 0) := ULift.up_le.1 (leOfHom f.unop)
    exact absurd h.1 (by decide)⟩
  no_sr := ⟨fun f ↦ by
    have h : ((0, 1) : Fin 2 × Fin 2) ≤ (0, 0) := ULift.up_le.1 (leOfHom f.unop)
    exact absurd h.2 (by decide)⟩
  no_lr := ⟨fun f ↦ by
    have h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) := ULift.up_le.1 (leOfHom f.unop)
    exact absurd h.2 (by decide)⟩
  no_rl := ⟨fun f ↦ by
    have h : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 1) := ULift.up_le.1 (leOfHom f.unop)
    exact absurd h.1 (by decide)⟩

private def cospanIndexCospan : CospanIndex CospanPoset.{u + 1} where
  l := ⟨⟨(1, 0), by decide⟩⟩
  r := ⟨⟨(0, 1), by decide⟩⟩
  s := ⟨⟨(1, 1), by decide⟩⟩
  fl := homOfLE (ULift.up_le.2 (show (⟨(1, 0), by decide⟩ : { p : Fin 2 × Fin 2 // p ≠ (0, 0) }) ≤
    ⟨(1, 1), by decide⟩ from ⟨by decide, by decide⟩))
  fr := homOfLE (ULift.up_le.2 (show (⟨(0, 1), by decide⟩ : { p : Fin 2 × Fin 2 // p ≠ (0, 0) }) ≤
    ⟨(1, 1), by decide⟩ from ⟨by decide, by decide⟩))
  cases := by
    rintro ⟨⟨⟨a, b⟩, hne⟩⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  subsingleton_hom := fun _ _ ↦ inferInstance
  no_sl := ⟨fun f ↦ by
    have h : ((1, 1) : Fin 2 × Fin 2) ≤ (1, 0) := ULift.up_le.1 (leOfHom f)
    exact absurd h.2 (by decide)⟩
  no_sr := ⟨fun f ↦ by
    have h : ((1, 1) : Fin 2 × Fin 2) ≤ (0, 1) := ULift.up_le.1 (leOfHom f)
    exact absurd h.1 (by decide)⟩
  no_lr := ⟨fun f ↦ by
    have h : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 1) := ULift.up_le.1 (leOfHom f)
    exact absurd h.1 (by decide)⟩
  no_rl := ⟨fun f ↦ by
    have h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) := ULift.up_le.1 (leOfHom f)
    exact absurd h.2 (by decide)⟩

private theorem CospanIndex.l_ne_r {J : Type (u + 1)} [SmallCategory J] (I : CospanIndex J) :
    I.l ≠ I.r := fun h ↦ I.no_lr.false (eqToHom h)

private theorem CospanIndex.l_ne_s {J : Type (u + 1)} [SmallCategory J] (I : CospanIndex J) :
    I.l ≠ I.s := fun h ↦ I.no_sl.false (eqToHom h.symm)

private theorem CospanIndex.r_ne_s {J : Type (u + 1)} [SmallCategory J] (I : CospanIndex J) :
    I.r ≠ I.s := fun h ↦ I.no_sr.false (eqToHom h.symm)

/-- Any 3-object cospan diagram of Kan complexes whose two legs are Kan fibrations is injectively
fibrant (`IsInjectivelyFibrant`) in `J ⥤ SSet.{u + 1}`. -/
private theorem isInjectivelyFibrant_cospan {J : Type (u + 1)} [SmallCategory J]
    (I : CospanIndex J) (G : J ⥤ SSet.{u + 1})
    [Fibration (terminal.from (G.obj I.s))]
    [Fibration (G.map I.fl)]
    [Fibration (G.map I.fr)] :
    IsInjectivelyFibrant G := by
  intro A B i hi
  have htriv : ∀ j, trivialCofibrations SSet.{u + 1} (i.app j) := fun j ↦ ⟨hi.1 j, hi.2 j⟩
  have hlift {X Y : SSet.{u + 1}} (j : J) (p : X ⟶ Y) [Fibration p] :
      HasLiftingProperty (i.app j) p := by
    have hrlp : (trivialCofibrations SSet.{u + 1}).rlp p := by
      rw [trivialCofibrations_rlp]
      exact (fibration_iff p).1 inferInstance
    exact hrlp (i.app j) (htriv j)
  constructor
  intro f t _
  have hts : CommSq (f.app I.s) (i.app I.s) (terminal.from (G.obj I.s))
      (terminal.from (B.obj I.s)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let : HasLiftingProperty (i.app I.s) (terminal.from (G.obj I.s)) := hlift I.s _
  obtain ⟨⟨ls, hls_l, _⟩⟩ := HasLiftingProperty.sq_hasLift hts
  have htl : CommSq (f.app I.l) (i.app I.l) (G.map I.fl) (B.map I.fl ≫ ls) := ⟨by
    rw [← Category.assoc, ← i.naturality I.fl, Category.assoc, hls_l, f.naturality I.fl]⟩
  let : HasLiftingProperty (i.app I.l) (G.map I.fl) := hlift I.l _
  obtain ⟨⟨ll, hll_l, hll_r⟩⟩ := HasLiftingProperty.sq_hasLift htl
  have htr : CommSq (f.app I.r) (i.app I.r) (G.map I.fr) (B.map I.fr ≫ ls) := ⟨by
    rw [← Category.assoc, ← i.naturality I.fr, Category.assoc, hls_l, f.naturality I.fr]⟩
  let : HasLiftingProperty (i.app I.r) (G.map I.fr) := hlift I.r _
  obtain ⟨⟨lr, hlr_l, hlr_r⟩⟩ := HasLiftingProperty.sq_hasLift htr
  let lApp : ∀ j : J, B.obj j ⟶ G.obj j := fun j ↦
    if h1 : j = I.l then eqToHom (congrArg B.obj h1) ≫ ll ≫ eqToHom (congrArg G.obj h1.symm)
    else if h2 : j = I.r then eqToHom (congrArg B.obj h2) ≫ lr ≫ eqToHom (congrArg G.obj h2.symm)
    else eqToHom (congrArg B.obj ((I.cases j).resolve_left h1 |>.resolve_left h2)) ≫ ls ≫
      eqToHom (congrArg G.obj ((I.cases j).resolve_left h1 |>.resolve_left h2).symm)
  have hl_l : lApp I.l = ll := by simp [lApp]
  have hl_r : lApp I.r = lr := by simp [lApp, I.l_ne_r.symm]
  have hl_s : lApp I.s = ls := by simp [lApp, I.l_ne_s.symm, I.r_ne_s.symm]
  let l : B ⟶ G :=
    { app := lApp
      naturality := fun x y m ↦ by
        rcases I.cases x with rfl | rfl | rfl <;> rcases I.cases y with rfl | rfl | rfl
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), B.map_id, G.map_id, Category.id_comp,
            Category.comp_id]
        · exact (I.no_lr.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m I.fl, hl_l, hl_s, hll_r]
        · exact (I.no_rl.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), B.map_id, G.map_id, Category.id_comp,
            Category.comp_id]
        · rw [I.subsingleton_hom _ _ |>.elim m I.fr, hl_r, hl_s, hlr_r]
        · exact (I.no_sl.false m).elim
        · exact (I.no_sr.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), B.map_id, G.map_id, Category.id_comp,
            Category.comp_id] }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := (Functor.isTerminalConst J terminalIsTerminal).hom_ext _ _ }⟩⟩
  ext j : 2
  rcases I.cases j with rfl | rfl | rfl
  · change i.app I.l ≫ lApp I.l = f.app I.l; rw [hl_l, hll_l]
  · change i.app I.r ≫ lApp I.r = f.app I.r; rw [hl_r, hlr_l]
  · change i.app I.s ≫ lApp I.s = f.app I.s; rw [hl_s, hls_l]

/-- Construct a functor `J ⥤ SSet.{u + 1}` on a `CospanIndex J` from three objects and two maps. -/
private def cospanFunctor {J : Type (u + 1)} [SmallCategory J] (I : CospanIndex J)
    {XL XR XS : SSet.{u + 1}} (fL : XL ⟶ XS) (fR : XR ⟶ XS) : J ⥤ SSet.{u + 1} where
  obj j :=
    if j = I.l then XL else if j = I.r then XR else XS
  map {x y} m := by
    by_cases hx1 : x = I.l
    · subst hx1
      by_cases hy1 : y = I.l
      · subst hy1; exact 𝟙 _
      · by_cases hy2 : y = I.r
        · subst hy2; exact (I.no_lr.false m).elim
        · have hy3 : y = I.s := (I.cases y).resolve_left hy1 |>.resolve_left hy2
          subst hy3
          exact eqToHom (ite_eq_left rfl) ≫ fL ≫
            eqToHom (by rw [ite_eq_right I.l_ne_s.symm, ite_eq_right I.r_ne_s.symm])
    · by_cases hx2 : x = I.r
      · subst hx2
        by_cases hy1 : y = I.l
        · subst hy1; exact (I.no_rl.false m).elim
        · by_cases hy2 : y = I.r
          · subst hy2; exact 𝟙 _
          · have hy3 : y = I.s := (I.cases y).resolve_left hy1 |>.resolve_left hy2
            subst hy3
            exact eqToHom (by rw [ite_eq_right I.l_ne_r.symm, ite_eq_left rfl]) ≫ fR ≫
              eqToHom (by rw [ite_eq_right I.l_ne_s.symm, ite_eq_right I.r_ne_s.symm])
      · have hx3 : x = I.s := (I.cases x).resolve_left hx1 |>.resolve_left hx2
        subst hx3
        by_cases hy1 : y = I.l
        · subst hy1; exact (I.no_sl.false m).elim
        · by_cases hy2 : y = I.r
          · subst hy2; exact (I.no_sr.false m).elim
          · have hy3 : y = I.s := (I.cases y).resolve_left hy1 |>.resolve_left hy2
            subst hy3; exact 𝟙 _
  map_id x := by
    rcases I.cases x with rfl | rfl | rfl
    · simp
    · simp [I.l_ne_r.symm]
    · simp [I.l_ne_s.symm, I.r_ne_s.symm]
  map_comp {x y z} f g := by
    rcases I.cases x with rfl | rfl | rfl <;> rcases I.cases y with rfl | rfl | rfl <;>
      rcases I.cases z with rfl | rfl | rfl
    all_goals
      first
      | exact (I.no_lr.false f).elim
      | exact (I.no_lr.false g).elim
      | exact (I.no_rl.false f).elim
      | exact (I.no_rl.false g).elim
      | exact (I.no_sl.false f).elim
      | exact (I.no_sl.false g).elim
      | exact (I.no_sr.false f).elim
      | exact (I.no_sr.false g).elim
      | simp [I.l_ne_r.symm, I.l_ne_s.symm, I.r_ne_s.symm]

/-- A degreewise-split pullback square of `CochainComplex AddCommGrpCat.{u} ℤ` induces a homotopy
limit cone (`IsHomotopyLimit`) on any `CospanIndex J` under `SSet.uliftFunctor ∘ dkSet`. -/
private theorem isHomotopyLimit_of_degreewiseSplitPullback
    {J : Type (u + 1)} [SmallCategory J] (I : CospanIndex J)
    {E L M K : CochainComplex AddCommGrpCat.{u} ℤ}
    {p₁ : E ⟶ L} {p₂ : E ⟶ M} {a : L ⟶ K} {b : M ⟶ K}
    (D : DegreewiseSplitPullback p₁ p₂ a b)
    {F : J ⥤ SSet.{u + 1}} (c : Cone F)
    (eE : c.pt ≅ (SSet.uliftFunctor.{u + 1, u}).obj (dkSet E))
    (eL : F.obj I.l ≅ (SSet.uliftFunctor.{u + 1, u}).obj (dkSet L))
    (eR : F.obj I.r ≅ (SSet.uliftFunctor.{u + 1, u}).obj (dkSet M))
    (eS : F.obj I.s ≅ (SSet.uliftFunctor.{u + 1, u}).obj (dkSet K))
    (hfl : F.map I.fl ≫ eS.hom = eL.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (dkMap a))
    (hfr : F.map I.fr ≫ eS.hom = eR.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (dkMap b))
    (hπl : c.π.app I.l ≫ eL.hom = eE.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (dkMap p₁))
    (hπr : c.π.app I.r ≫ eR.hom = eE.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (dkMap p₂)) :
    IsHomotopyLimit c := by
  let UL := SSet.uliftFunctor.{u + 1, u}
  let XL := UL.obj (dkSet (leftFibrantObj a))
  let XR := UL.obj (dkSet (rightFibrantObj b))
  let XS := UL.obj (dkSet K)
  let fL : XL ⟶ XS := UL.map (dkMap (fiberSnd a (𝟙 K)))
  let fR : XR ⟶ XS := UL.map (dkMap (fiberFst (𝟙 K) b))
  let G : J ⥤ SSet.{u + 1} := cospanFunctor I fL fR
  have hGl : G.obj I.l = XL := ite_eq_left rfl
  have hGr : G.obj I.r = XR := by dsimp only [G, cospanFunctor]; rw [ite_eq_right I.l_ne_r.symm, ite_eq_left rfl]
  have hGs : G.obj I.s = XS := by
    dsimp only [G, cospanFunctor]; rw [ite_eq_right I.l_ne_s.symm, ite_eq_right I.r_ne_s.symm]
  have hGfl : G.map I.fl = eqToHom hGl ≫ fL ≫ eqToHom hGs.symm := by
    dsimp only [G, cospanFunctor]
    simp [I.l_ne_s.symm, I.r_ne_s.symm]
  have hGfr : G.map I.fr = eqToHom hGr ≫ fR ≫ eqToHom hGs.symm := by
    dsimp only [G, cospanFunctor]
    simp [I.l_ne_r.symm, I.l_ne_s.symm, I.r_ne_s.symm]
  -- 1. Build the natural transformation `η : F ⟶ G`
  let ηL : F.obj I.l ⟶ G.obj I.l :=
    eL.hom ≫ UL.map (dkMap (leftFibrantIncl a)) ≫ eqToHom hGl.symm
  let ηR : F.obj I.r ⟶ G.obj I.r :=
    eR.hom ≫ UL.map (dkMap (rightFibrantIncl b)) ≫ eqToHom hGr.symm
  let ηS : F.obj I.s ⟶ G.obj I.s :=
    eS.hom ≫ eqToHom hGs.symm
  let ηApp : ∀ j : J, F.obj j ⟶ G.obj j := fun j ↦
    if h1 : j = I.l then eqToHom (congrArg F.obj h1) ≫ ηL ≫ eqToHom (congrArg G.obj h1.symm)
    else if h2 : j = I.r then eqToHom (congrArg F.obj h2) ≫ ηR ≫ eqToHom (congrArg G.obj h2.symm)
    else eqToHom (congrArg F.obj ((I.cases j).resolve_left h1 |>.resolve_left h2)) ≫ ηS ≫
      eqToHom (congrArg G.obj ((I.cases j).resolve_left h1 |>.resolve_left h2).symm)
  have hηl : ηApp I.l = ηL := by simp [ηApp]
  have hηr : ηApp I.r = ηR := by simp [ηApp, I.l_ne_r.symm]
  have hηs : ηApp I.s = ηS := by simp [ηApp, I.l_ne_s.symm, I.r_ne_s.symm]
  let η : F ⟶ G :=
    { app := ηApp
      naturality := fun x y m ↦ by
        rcases I.cases x with rfl | rfl | rfl <;> rcases I.cases y with rfl | rfl | rfl
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), F.map_id, G.map_id, Category.id_comp,
            Category.comp_id]
        · exact (I.no_lr.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m I.fl, hηl, hηs, hGfl]
          dsimp only [ηL, ηS, fL]
          rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc (UL.map _), ← UL.map_comp, ← dkMap_comp, leftFibrantIncl_snd,
            ← Category.assoc, ← Category.assoc, hfl, Category.assoc]
        · exact (I.no_rl.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), F.map_id, G.map_id, Category.id_comp,
            Category.comp_id]
        · rw [I.subsingleton_hom _ _ |>.elim m I.fr, hηr, hηs, hGfr]
          dsimp only [ηR, ηS, fR]
          rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc (UL.map _), ← UL.map_comp, ← dkMap_comp, rightFibrantIncl_fst,
            ← Category.assoc, ← Category.assoc, hfr, Category.assoc]
        · exact (I.no_sl.false m).elim
        · exact (I.no_sr.false m).elim
        · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), F.map_id, G.map_id, Category.id_comp,
            Category.comp_id] }
  -- 2. Verify `G` is injectively fibrant and `η` is a pointwise weak equivalence
  let : (dkSet K).KanComplex := kanComplex_dkSet K
  let : XS.KanComplex := (LeanFormalizations.Quasicategories.kanComplex_ulift_iff (dkSet K)).2 inferInstance
  let : (G.obj I.s).KanComplex := hGs.symm ▸ inferInstance
  let hFibS : Fibration (terminal.from (G.obj I.s)) := by
    have hter : Fibration (SSet.stdSimplex.isTerminalObj₀.from (G.obj I.s)) :=
      RelativeHomotopySequence.fibration_from_terminal
    let eT : (Δ[0] : SSet.{u + 1}) ≅ ⊤_ SSet.{u + 1} :=
      SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have heq : terminal.from (G.obj I.s) = SSet.stdSimplex.isTerminalObj₀.from (G.obj I.s) ≫ eT.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [heq]
    infer_instance
  let : Fibration (dkMap (fiberSnd a (𝟙 K))) := fibration_leftFibrantSnd a
  let : Fibration fL := RelativeHomotopySequence.fibration_uliftMap _
  let : Fibration (G.map I.fl) := by rw [hGfl]; infer_instance
  let : Fibration (dkMap (fiberFst (𝟙 K) b)) := fibration_rightFibrantFst b
  let : Fibration fR := RelativeHomotopySequence.fibration_uliftMap _
  let : Fibration (G.map I.fr) := by rw [hGfr]; infer_instance
  have hGfib : IsInjectivelyFibrant G := isInjectivelyFibrant_cospan I G
  have hηweq : diagramWeakEquivalences J SSet.{u + 1} η := by
    intro j
    rcases I.cases j with rfl | rfl | rfl
    · change weakEquivalences SSet.{u + 1} (ηApp I.l)
      rw [hηl]
      let : WeakEquivalence (UL.map (dkMap (leftFibrantIncl a))) :=
        (weakEquivalence_iff _).2
          ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2
            (geometricWeakEquiv_leftFibrantIncl a))
      exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence ηL)
    · change weakEquivalences SSet.{u + 1} (ηApp I.r)
      rw [hηr]
      let : WeakEquivalence (UL.map (dkMap (rightFibrantIncl b))) :=
        (weakEquivalence_iff _).2
          ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2
            (geometricWeakEquiv_rightFibrantIncl b))
      exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence ηR)
    · change weakEquivalences SSet.{u + 1} (ηApp I.s)
      rw [hηs]
      exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence ηS)
  let R : InjectiveFibrantReplacement F :=
    { diagram := G
      hom := η
      weakEquivalence := hηweq
      fibrant := hGfib }
  -- 3. Identify `limit G` with `UL (dkSet (doubleFiberComplex a b))`
  have hpb0 : IsPullback (dkMap (doubleFiberFst a b)) (dkMap (doubleFiberSnd a b))
      (dkMap (fiberSnd a (𝟙 K))) (dkMap (fiberFst (𝟙 K) b)) :=
    isPullback_doldKanMap (isPullback_doubleFiberComplex a b)
  have hpb : IsPullback (UL.map (dkMap (doubleFiberFst a b))) (UL.map (dkMap (doubleFiberSnd a b)))
      fL fR := by
    have : PreservesLimitsOfShape WalkingCospan UL := by
      dsimp only [UL, SSet.uliftFunctor, SimplicialObject.whiskering]
      infer_instance
    exact hpb0.map UL
  let P' := UL.obj (dkSet (doubleFiberComplex a b))
  let pL : P' ⟶ G.obj I.l := UL.map (dkMap (doubleFiberFst a b)) ≫ eqToHom hGl.symm
  let pR : P' ⟶ G.obj I.r := UL.map (dkMap (doubleFiberSnd a b)) ≫ eqToHom hGr.symm
  let pS : P' ⟶ G.obj I.s := pL ≫ G.map I.fl
  have hpR_eq : pR ≫ G.map I.fr = pS := by
    dsimp only [pS, pL, pR]
    rw [hGfl, hGfr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc _ fR, ← Category.assoc _ fL, hpb.w]
  let pApp : ∀ j : J, P' ⟶ G.obj j := fun j ↦
    if h1 : j = I.l then pL ≫ eqToHom (congrArg G.obj h1.symm)
    else if h2 : j = I.r then pR ≫ eqToHom (congrArg G.obj h2.symm)
    else pS ≫ eqToHom (congrArg G.obj ((I.cases j).resolve_left h1 |>.resolve_left h2).symm)
  have hp_l : pApp I.l = pL := by simp [pApp]
  have hp_r : pApp I.r = pR := by simp [pApp, I.l_ne_r.symm]
  have hp_s : pApp I.s = pS := by simp [pApp, I.l_ne_s.symm, I.r_ne_s.symm]
  let cP : Cone G :=
    { pt := P'
      π :=
        { app := pApp
          naturality := fun x y m ↦ by
            change 𝟙 P' ≫ pApp y = pApp x ≫ G.map m
            rw [Category.id_comp]
            rcases I.cases x with rfl | rfl | rfl <;> rcases I.cases y with rfl | rfl | rfl
            · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), G.map_id, Category.comp_id]
            · exact (I.no_lr.false m).elim
            · rw [I.subsingleton_hom _ _ |>.elim m I.fl, hp_l, hp_s]
            · exact (I.no_rl.false m).elim
            · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), G.map_id, Category.comp_id]
            · rw [I.subsingleton_hom _ _ |>.elim m I.fr, hp_r, hp_s, hpR_eq]
            · exact (I.no_sl.false m).elim
            · exact (I.no_sr.false m).elim
            · rw [I.subsingleton_hom _ _ |>.elim m (𝟙 _), G.map_id, Category.comp_id] } }
  have hcP : IsLimit cP :=
    { lift := fun s ↦
        hpb.lift (s.π.app I.l ≫ eqToHom hGl) (s.π.app I.r ≫ eqToHom hGr) (by
          have h1 : s.π.app I.l ≫ G.map I.fl = s.π.app I.s := s.w I.fl
          have h2 : s.π.app I.r ≫ G.map I.fr = s.π.app I.s := s.w I.fr
          rw [hGfl] at h1; rw [hGfr] at h2
          have h3 : (s.π.app I.l ≫ eqToHom hGl ≫ fL) ≫ eqToHom hGs.symm =
              (s.π.app I.r ≫ eqToHom hGr ≫ fR) ≫ eqToHom hGs.symm := by
            simpa only [Category.assoc] using h1.trans h2.symm
          exact (cancel_mono (eqToHom hGs.symm)).1 (by simpa only [Category.assoc] using h3))
      fac := fun s j ↦ by
        rcases I.cases j with rfl | rfl | rfl
        · change _ ≫ pApp I.l = _
          rw [hp_l]; dsimp only [pL]
          rw [← Category.assoc, hpb.lift_fst, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
        · change _ ≫ pApp I.r = _
          rw [hp_r]; dsimp only [pR]
          rw [← Category.assoc, hpb.lift_snd, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
        · change _ ≫ pApp I.s = _
          rw [hp_s]; dsimp only [pS, pL]
          rw [← Category.assoc, ← Category.assoc, hpb.lift_fst, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, s.w I.fl]
      uniq := fun s m hm ↦ by
        apply hpb.hom_ext
        · have h1 := hm I.l
          change m ≫ pApp I.l = s.π.app I.l at h1
          rw [hp_l] at h1
          dsimp only [pL] at h1
          rw [hpb.lift_fst, ← h1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
        · have h2 := hm I.r
          change m ≫ pApp I.r = s.π.app I.r at h2
          rw [hp_r] at h2
          dsimp only [pR] at h2
          rw [hpb.lift_snd, ← h2, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id] }
  -- 4. Identify `R.comparison c` with `eE.hom ≫ UL(dkMap(splitFiberIncl ≫ fiberToDoubleFiber)) ≫ iso`
  let eLim : P' ≅ limit G := hcP.conePointUniqueUpToIso (limit.isLimit G)
  have hcomp_eq : R.comparison c =
      eE.hom ≫ UL.map (dkMap (splitFiberIncl a b D ≫ fiberToDoubleFiber a b)) ≫ eLim.hom := by
    apply limit.hom_ext
    intro j
    change limit.lift G ((Cone.postcompose η).obj c) ≫ limit.π G j = _
    rw [limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app, Category.assoc, Category.assoc]
    have hlimj : eLim.hom ≫ limit.π G j = pApp j :=
      hcP.conePointUniqueUpToIso_hom_comp (limit.isLimit G) j
    rw [hlimj]
    rcases I.cases j with rfl | rfl | rfl
    · change c.π.app I.l ≫ ηApp I.l = eE.hom ≫ _ ≫ pApp I.l
      rw [hηl, hp_l]; dsimp only [ηL, pL]
      rw [← Category.assoc, hπl, Category.assoc]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      dsimp only [UL]
      rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, ← (SSet.uliftFunctor.{u + 1, u}).map_comp,
        ← dkMap_comp, ← dkMap_comp]
      have hfst : p₁ ≫ leftFibrantIncl a =
          (splitFiberIncl a b D ≫ fiberToDoubleFiber a b) ≫ doubleFiberFst a b := by
        ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl
      rw [hfst]
    · change c.π.app I.r ≫ ηApp I.r = eE.hom ≫ _ ≫ pApp I.r
      rw [hηr, hp_r]; dsimp only [ηR, pR]
      rw [← Category.assoc, hπr, Category.assoc]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      dsimp only [UL]
      rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, ← (SSet.uliftFunctor.{u + 1, u}).map_comp,
        ← dkMap_comp, ← dkMap_comp]
      have hsnd : p₂ ≫ rightFibrantIncl b =
          (splitFiberIncl a b D ≫ fiberToDoubleFiber a b) ≫ doubleFiberSnd a b := by
        ext q : 1
        refine AddCommGrpCat.ext fun e ↦ ?_
        have hw : a.f q (p₁.f q e) = b.f q (p₂.f q e) :=
          ConcreteCategory.congr_hom (HomologicalComplex.congr_hom D.w q) e
        exact Prod.ext hw.symm (Prod.ext rfl rfl)
      rw [hsnd]
    · change c.π.app I.s ≫ ηApp I.s = eE.hom ≫ _ ≫ pApp I.s
      rw [← c.w I.fl, Category.assoc, η.naturality I.fl, ← Category.assoc]
      have hl_eq : c.π.app I.l ≫ η.app I.l =
          eE.hom ≫ UL.map (dkMap (splitFiberIncl a b D ≫ fiberToDoubleFiber a b)) ≫ pApp I.l := by
        change c.π.app I.l ≫ ηApp I.l = _
        rw [hηl, hp_l]; dsimp only [ηL, pL]
        rw [← Category.assoc, hπl, Category.assoc]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        dsimp only [UL]
        rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, ← (SSet.uliftFunctor.{u + 1, u}).map_comp,
          ← dkMap_comp, ← dkMap_comp]
        have hfst : p₁ ≫ leftFibrantIncl a =
            (splitFiberIncl a b D ≫ fiberToDoubleFiber a b) ≫ doubleFiberFst a b := by
          ext q : 1; exact AddCommGrpCat.ext fun _ ↦ rfl
        rw [hfst]
      rw [hl_eq, Category.assoc, Category.assoc, hp_l, hp_s]
  refine ⟨R, ?_⟩
  rw [hcomp_eq]
  let : WeakEquivalence (UL.map (dkMap (splitFiberIncl a b D ≫ fiberToDoubleFiber a b))) :=
    (weakEquivalence_iff _).2
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2
        (geometricWeakEquiv_splitDoubleFiberIncl a b D))
  infer_instance

end SplitPullbackDoldKan

/-! #### 4b. General short exact squares in `ModCat k` are pushout and pullback squares -/

section ShortExactSquares

variable {k : Type u} [Field k]

/-- Degreewise splitting data for a short exact sequence `0 → A --(f₁, -f₂)--> B₁ ⊞ B₂ --(g₁, g₂)--> C → 0`
in `ModuleCat.{u} k` over a field `k`. -/
private structure FieldModuleSquareSplit {A B₁ B₂ C : ModuleCat.{u} k}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) where
  ρ₁ : B₁ ⟶ A
  ρ₂ : B₂ ⟶ A
  σ₁ : C ⟶ B₁
  σ₂ : C ⟶ B₂
  hA : f₁ ≫ ρ₁ - f₂ ≫ ρ₂ = 𝟙 A
  hC : σ₁ ≫ g₁ + σ₂ ≫ g₂ = 𝟙 C
  hCA : σ₁ ≫ ρ₁ + σ₂ ≫ ρ₂ = 0
  hB₁₁ : ρ₁ ≫ f₁ + g₁ ≫ σ₁ = 𝟙 B₁
  hB₂₁ : ρ₂ ≫ f₁ + g₂ ≫ σ₁ = 0
  hB₁₂ : -(ρ₁ ≫ f₂) + g₁ ≫ σ₂ = 0
  hB₂₂ : -(ρ₂ ≫ f₂) + g₂ ≫ σ₂ = 𝟙 B₂

private lemma exists_fieldModuleSquareSplit {A B₁ B₂ C : ModuleCat.{u} k}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact) :
    Nonempty (FieldModuleSquareSplit f₁ f₂ g₁ g₂) := by
  let S := ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
    (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])
  let : Mono S.f := hS.mono_f
  let : Epi S.g := hS.epi_g
  -- Over a field, every submodule has a complement, giving a section `s : C ⟶ B₁ ⊞ B₂` of `S.g`
  let M : ModuleCat.{u} k := B₁ ⊞ B₂
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker S.g.hom)
  have hgk_inj : Function.Injective (S.g.hom.comp K.subtype) := by
    intro x y hxy
    have hmem : (x : M) - (y : M) ∈ LinearMap.ker S.g.hom ⊓ K := by
      refine ⟨?_, K.sub_mem x.2 y.2⟩
      change S.g.hom ((x : M) - (y : M)) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.1 hmem)
  have hgk_surj : Function.Surjective (S.g.hom.comp K.subtype) := by
    intro c
    obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g c
    have hmem : v ∈ LinearMap.ker S.g.hom ⊔ K := by rw [hK.sup_eq_top]; trivial
    obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.1 hmem
    refine ⟨⟨w', hw'⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.coe_subtype, ← hv, map_add, LinearMap.mem_ker.1 hu,
      zero_add]
  let eK : K ≃ₗ[k] C := LinearEquiv.ofBijective (S.g.hom.comp K.subtype) ⟨hgk_inj, hgk_surj⟩
  let s : C ⟶ M := ModuleCat.ofHom (K.subtype.comp eK.symm.toLinearMap)
  have hs : s ≫ S.g = 𝟙 C := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    exact eK.apply_symm_apply c
  -- Now construct the retraction `r : M ⟶ A` of `S.f` via `𝟙 - S.g ≫ s`
  have hker : ∀ v : M, S.g.hom (v - s.hom (S.g.hom v)) = 0 := by
    intro v
    rw [map_sub]
    have hgs : S.g.hom (s.hom (S.g.hom v)) = S.g.hom v :=
      ConcreteCategory.congr_hom hs (S.g.hom v)
    rw [hgs, sub_self]
  have hf_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have h_ex : ∀ v : M, ∃ a : A, S.f.hom a = v - s.hom (S.g.hom v) := fun v ↦
    (ShortComplex.moduleCat_exact_iff S).1 hS.exact _ (hker v)
  let rFun : M → A := fun v ↦ Classical.choose (h_ex v)
  have hr_spec : ∀ v, S.f.hom (rFun v) = v - s.hom (S.g.hom v) :=
    fun v ↦ Classical.choose_spec (h_ex v)
  let r : M ⟶ A := ModuleCat.ofHom
    { toFun := rFun
      map_add' := fun u v ↦ hf_inj (by
        rw [map_add, hr_spec, hr_spec, hr_spec, map_add, map_add]
        abel)
      map_smul' := fun c v ↦ hf_inj (by
        rw [LinearMap.map_smul, hr_spec, hr_spec, map_smul, map_smul, smul_sub]
        rfl) }
  have hrf : S.f ≫ r = 𝟙 A := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    apply hf_inj
    change S.f.hom (rFun (S.f.hom a)) = S.f.hom a
    rw [hr_spec]
    have h0 : S.g.hom (S.f.hom a) = 0 := ConcreteCategory.congr_hom S.zero a
    rw [h0, map_zero, sub_zero]
  have hrs : s ≫ r = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    apply hf_inj
    change S.f.hom (rFun (s.hom c)) = S.f.hom 0
    rw [hr_spec, map_zero]
    have h1 : S.g.hom (s.hom c) = c := ConcreteCategory.congr_hom hs c
    rw [h1, sub_self]
  have htot : r ≫ S.f + S.g ≫ s = 𝟙 (B₁ ⊞ B₂) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    change S.f.hom (rFun v) + s.hom (S.g.hom v) = v
    rw [hr_spec, sub_add_cancel]
  -- Extract the 4 component maps
  let ρ₁ : B₁ ⟶ A := biprod.inl ≫ r
  let ρ₂ : B₂ ⟶ A := biprod.inr ≫ r
  let σ₁ : C ⟶ B₁ := s ≫ biprod.fst
  let σ₂ : C ⟶ B₂ := s ≫ biprod.snd
  refine ⟨⟨ρ₁, ρ₂, σ₁, σ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- f₁ ≫ ρ₁ - f₂ ≫ ρ₂ = 𝟙 A
    have h : S.f ≫ r = f₁ ≫ ρ₁ + (-f₂) ≫ ρ₂ := by
      dsimp only [S, ρ₁, ρ₂]
      rw [← Category.assoc, ← Category.assoc]
      calc biprod.lift f₁ (-f₂) ≫ r
          = biprod.lift f₁ (-f₂) ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r := by
            rw [biprod.total, Category.id_comp]
        _ = biprod.lift f₁ (-f₂) ≫ biprod.fst ≫ biprod.inl ≫ r +
            biprod.lift f₁ (-f₂) ≫ biprod.snd ≫ biprod.inr ≫ r := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = (biprod.lift f₁ (-f₂) ≫ biprod.fst) ≫ biprod.inl ≫ r +
            (biprod.lift f₁ (-f₂) ≫ biprod.snd) ≫ biprod.inr ≫ r := by
            simp only [Category.assoc]
        _ = _ := by rw [biprod.lift_fst, biprod.lift_snd, Category.assoc, Category.assoc]
    rw [Preadditive.neg_comp, ← sub_eq_add_neg] at h
    exact h.symm.trans hrf
  · -- σ₁ ≫ g₁ + σ₂ ≫ g₂ = 𝟙 C
    calc σ₁ ≫ g₁ + σ₂ ≫ g₂
        = s ≫ (biprod.fst ≫ biprod.inl ≫ S.g + biprod.snd ≫ biprod.inr ≫ S.g) := by
          dsimp only [S, σ₁, σ₂]
          simp only [biprod.inl_desc, biprod.inr_desc, Preadditive.comp_add, Category.assoc]
      _ = s ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ S.g := by
          simp only [Preadditive.add_comp, Category.assoc]
      _ = s ≫ S.g := by rw [biprod.total, Category.id_comp]
      _ = 𝟙 C := hs
  · -- σ₁ ≫ ρ₁ + σ₂ ≫ ρ₂ = 0
    calc σ₁ ≫ ρ₁ + σ₂ ≫ ρ₂
        = s ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r := by
          dsimp only [ρ₁, ρ₂, σ₁, σ₂]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = s ≫ r := by rw [biprod.total, Category.id_comp]
      _ = 0 := hrs
  · -- ρ₁ ≫ f₁ + g₁ ≫ σ₁ = 𝟙 B₁
    have h := congrArg (fun m ↦ biprod.inl ≫ m ≫ biprod.fst) htot
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
      biprod.inl_fst] at h
    simpa only [S, ρ₁, σ₁, Category.assoc, biprod.lift_fst, biprod.inl_desc_assoc] using h
  · -- ρ₂ ≫ f₁ + g₂ ≫ σ₁ = 0
    have h := congrArg (fun m ↦ biprod.inr ≫ m ≫ biprod.fst) htot
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
      biprod.inr_fst] at h
    simpa only [S, ρ₂, σ₁, Category.assoc, biprod.lift_fst, biprod.inr_desc_assoc] using h
  · -- -(ρ₁ ≫ f₂) + g₁ ≫ σ₂ = 0
    have h := congrArg (fun m ↦ biprod.inl ≫ m ≫ biprod.snd) htot
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
      biprod.inl_snd] at h
    simpa only [S, ρ₁, σ₂, Category.assoc, biprod.lift_snd, Preadditive.comp_neg,
      biprod.inl_desc_assoc] using h
  · -- -(ρ₂ ≫ f₂) + g₂ ≫ σ₂ = 𝟙 B₂
    have h := congrArg (fun m ↦ biprod.inr ≫ m ≫ biprod.snd) htot
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
      biprod.inr_snd] at h
    simpa only [S, ρ₂, σ₂, Category.assoc, biprod.lift_snd, Preadditive.comp_neg,
      biprod.inr_desc_assoc] using h

/-- Construct a `Cochain` map by precomposing with a degreewise family `u : ∀ i, X.X (-i) ⟶ Y.X (-i)`. -/
private def cochainPrecompFamily {X Y W : ChainComplex (ModuleCat.{u} k) ℤ}
    (u : ∀ i : ℤ, X.X (-i) ⟶ Y.X (-i)) (q : ℤ) :
    (homCochainComplex Y W).X q →+ (homCochainComplex X W).X q where
  toFun α := CochainComplex.HomComplex.Cochain.mk fun i j hij ↦ u i ≫ α.v i j hij
  map_zero' := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    change u i ≫ (0 : CochainComplex.HomComplex.Cochain (negToCochain Y) (negToCochain W) q).v i j hij = 0
    simp
  map_add' α β := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    change u i ≫ (α + β).v i j hij = u i ≫ α.v i j hij + u i ≫ β.v i j hij
    simp

/-- Construct a `Cochain` map by postcomposing with a degreewise family `u : ∀ j, X.X (-j) ⟶ Y.X (-j)`. -/
private def cochainPostcompFamily {W X Y : ChainComplex (ModuleCat.{u} k) ℤ}
    (u : ∀ j : ℤ, X.X (-j) ⟶ Y.X (-j)) (q : ℤ) :
    (homCochainComplex W X).X q →+ (homCochainComplex W Y).X q where
  toFun α := CochainComplex.HomComplex.Cochain.mk fun i j hij ↦ α.v i j hij ≫ u j
  map_zero' := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    change (0 : CochainComplex.HomComplex.Cochain (negToCochain W) (negToCochain X) q).v i j hij ≫ u j = 0
    simp
  map_add' α β := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    change (α + β).v i j hij ≫ u j = α.v i j hij ≫ u j + β.v i j hij ≫ u j
    simp

/-- Degreewise splitting family for a short exact square in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
private noncomputable def chainSquareSplit
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact)
    (n : ℤ) : FieldModuleSquareSplit (f₁.f n) (f₂.f n) (g₁.f n) (g₂.f n) := by
  have hdeg := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS n
  let ev := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) n
  let eMid : ev.obj (B₁ ⊞ B₂) ≅ B₁.X n ⊞ B₂.X n := additiveMapBiprod ev B₁ B₂
  let S' : ShortComplex (ModuleCat.{u} k) := ShortComplex.mk
    (biprod.lift (f₁.f n) (-f₂.f n)) (biprod.desc (g₁.f n) (g₂.f n))
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← HomologicalComplex.comp_f, w,
        HomologicalComplex.comp_f, add_neg_cancel])
  have hIso : ((ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).map ev) ≅ S' :=
    ShortComplex.isoMk (Iso.refl (A.X n)) eMid (Iso.refl (C.X n))
      (by
        change 𝟙 (A.X n) ≫ S'.f = ev.map (biprod.lift f₁ (-f₂)) ≫ eMid.hom
        rw [Category.id_comp]
        apply biprod.hom_ext
        · have h1 : eMid.hom ≫ biprod.fst = ev.map (biprod.fst (X := B₁) (Y := B₂)) :=
            biprod.lift_fst _ _
          have hL : S'.f ≫ biprod.fst = f₁.f n := biprod.lift_fst _ _
          have hR : ev.map (biprod.lift f₁ (-f₂)) ≫ eMid.hom ≫ biprod.fst = f₁.f n := by
            rw [h1, ← ev.map_comp, biprod.lift_fst]; rfl
          rw [Category.assoc, hL, hR]
        · have h2 : eMid.hom ≫ biprod.snd = ev.map (biprod.snd (X := B₁) (Y := B₂)) :=
            biprod.lift_snd _ _
          have hL : S'.f ≫ biprod.snd = -f₂.f n := biprod.lift_snd _ _
          have hR : ev.map (biprod.lift f₁ (-f₂)) ≫ eMid.hom ≫ biprod.snd = -f₂.f n := by
            rw [h2, ← ev.map_comp, biprod.lift_snd, ev.map_neg]; rfl
          rw [Category.assoc, hL, hR])
      (by
        change eMid.hom ≫ S'.g = ev.map (biprod.desc g₁ g₂) ≫ 𝟙 (ev.obj C)
        rw [Category.comp_id, ← Iso.eq_inv_comp]
        apply biprod.hom_ext'
        · have h1 : biprod.inl ≫ eMid.inv = ev.map (biprod.inl (X := B₁) (Y := B₂)) :=
            biprod.inl_desc _ _
          have hL : biprod.inl ≫ S'.g = g₁.f n := biprod.inl_desc _ _
          have hR : (biprod.inl ≫ eMid.inv) ≫ ev.map (biprod.desc g₁ g₂) = g₁.f n := by
            rw [h1, ← ev.map_comp, biprod.inl_desc]; rfl
          rw [← Category.assoc, hL, hR]
        · have h2 : biprod.inr ≫ eMid.inv = ev.map (biprod.inr (X := B₁) (Y := B₂)) :=
            biprod.inr_desc _ _
          have hL : biprod.inr ≫ S'.g = g₂.f n := biprod.inr_desc _ _
          have hR : (biprod.inr ≫ eMid.inv) ≫ ev.map (biprod.desc g₁ g₂) = g₂.f n := by
            rw [h2, ← ev.map_comp, biprod.inr_desc]; rfl
          rw [← Category.assoc, hL, hR])
  exact Classical.choice (exists_fieldModuleSquareSplit (f₁.f n) (f₂.f n) (g₁.f n) (g₂.f n)
    (by rw [← HomologicalComplex.comp_f, w, HomologicalComplex.comp_f])
    (ShortComplex.shortExact_of_iso hIso hdeg))

private theorem homCochainPrecomp_f_v {C' C W : ChainComplex (ModuleCat.{u} k) ℤ}
    (f : C' ⟶ C) (q : ℤ) (α : CochainComplex.HomComplex.Cochain (negToCochain C) (negToCochain W) q)
    (i j : ℤ) (hij : i + q = j) :
    ((homCochainPrecomp f W).f q α).v i j hij = f.f (-i) ≫ α.v i j hij := by
  change ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp α (zero_add q)).v i j hij = _
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add q) i i j (add_zero i) hij,
    CochainComplex.HomComplex.Cochain.ofHom_v, negToCochainMap_f]

private theorem homCochainPostcomp_f_v {W D D' : ChainComplex (ModuleCat.{u} k) ℤ}
    (g : D ⟶ D') (q : ℤ) (α : CochainComplex.HomComplex.Cochain (negToCochain W) (negToCochain D) q)
    (i j : ℤ) (hij : i + q = j) :
    ((homCochainPostcomp W g).f q α).v i j hij = α.v i j hij ≫ g.f (-j) := by
  change (α.comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap g)) (add_zero q)).v i j hij = _
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero q) i j j hij (add_zero j),
    CochainComplex.HomComplex.Cochain.ofHom_v, negToCochainMap_f]

private theorem fieldSquareSplit_precomp_left {A B₁ B₂ C W : ModuleCat.{u} k}
    {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂} {g₁ : B₁ ⟶ C} {g₂ : B₂ ⟶ C}
    (sp : FieldModuleSquareSplit f₁ f₂ g₁ g₂) (x : B₁ ⟶ W) (y : B₂ ⟶ W) :
    g₁ ≫ (sp.σ₁ ≫ x + sp.σ₂ ≫ y) + sp.ρ₁ ≫ (f₁ ≫ x - f₂ ≫ y) = x := by
  rw [Preadditive.comp_add, Preadditive.comp_sub,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  have h1 : (g₁ ≫ sp.σ₁) ≫ x + (sp.ρ₁ ≫ f₁) ≫ x = x := by
    rw [← Preadditive.add_comp, add_comm, sp.hB₁₁, Category.id_comp]
  have h2 : (g₁ ≫ sp.σ₂) ≫ y - (sp.ρ₁ ≫ f₂) ≫ y = 0 := by
    rw [← Preadditive.sub_comp, sub_eq_add_neg, add_comm, sp.hB₁₂, Limits.zero_comp]
  rw [sub_eq_add_neg, add_assoc, add_left_comm ((g₁ ≫ sp.σ₂) ≫ y), ← add_assoc,
    ← sub_eq_add_neg, h1, h2, add_zero]

private theorem fieldSquareSplit_precomp_right {A B₁ B₂ C W : ModuleCat.{u} k}
    {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂} {g₁ : B₁ ⟶ C} {g₂ : B₂ ⟶ C}
    (sp : FieldModuleSquareSplit f₁ f₂ g₁ g₂) (x : B₁ ⟶ W) (y : B₂ ⟶ W) :
    g₂ ≫ (sp.σ₁ ≫ x + sp.σ₂ ≫ y) + sp.ρ₂ ≫ (f₁ ≫ x - f₂ ≫ y) = y := by
  rw [Preadditive.comp_add, Preadditive.comp_sub,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  have h1 : (g₂ ≫ sp.σ₁) ≫ x + (sp.ρ₂ ≫ f₁) ≫ x = 0 := by
    rw [← Preadditive.add_comp, add_comm, sp.hB₂₁, Limits.zero_comp]
  have h2 : (g₂ ≫ sp.σ₂) ≫ y - (sp.ρ₂ ≫ f₂) ≫ y = y := by
    rw [← Preadditive.sub_comp, sub_eq_add_neg, add_comm, sp.hB₂₂, Category.id_comp]
  rw [sub_eq_add_neg, add_assoc, add_left_comm ((g₂ ≫ sp.σ₂) ≫ y), ← add_assoc,
    ← sub_eq_add_neg, h1, h2, zero_add]

private theorem fieldSquareSplit_postcomp_left {A B₁ B₂ C W : ModuleCat.{u} k}
    {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂} {g₁ : B₁ ⟶ C} {g₂ : B₂ ⟶ C}
    (sp : FieldModuleSquareSplit f₁ f₂ g₁ g₂) (x : W ⟶ B₁) (y : W ⟶ B₂) :
    (x ≫ sp.ρ₁ + y ≫ (-sp.ρ₂)) ≫ f₁ + (x ≫ g₁ - y ≫ g₂) ≫ sp.σ₁ = x := by
  rw [Preadditive.add_comp, Preadditive.sub_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have h1 : x ≫ (sp.ρ₁ ≫ f₁) + x ≫ (g₁ ≫ sp.σ₁) = x := by
    rw [← Preadditive.comp_add, sp.hB₁₁, Category.comp_id]
  have h2 : y ≫ ((-sp.ρ₂) ≫ f₁) - y ≫ (g₂ ≫ sp.σ₁) = 0 := by
    rw [← Preadditive.comp_sub, Preadditive.neg_comp, sub_eq_add_neg, ← neg_add_rev, add_comm,
      sp.hB₂₁, neg_zero, Limits.comp_zero]
  rw [sub_eq_add_neg, add_assoc, add_left_comm (y ≫ ((-sp.ρ₂) ≫ f₁)), ← add_assoc,
    ← sub_eq_add_neg, h1, h2, add_zero]

private theorem fieldSquareSplit_postcomp_right {A B₁ B₂ C W : ModuleCat.{u} k}
    {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂} {g₁ : B₁ ⟶ C} {g₂ : B₂ ⟶ C}
    (sp : FieldModuleSquareSplit f₁ f₂ g₁ g₂) (x : W ⟶ B₁) (y : W ⟶ B₂) :
    (x ≫ sp.ρ₁ + y ≫ (-sp.ρ₂)) ≫ f₂ + (x ≫ g₁ - y ≫ g₂) ≫ (-sp.σ₂) = y := by
  rw [Preadditive.add_comp, Preadditive.sub_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have h1 : x ≫ (sp.ρ₁ ≫ f₂) + x ≫ (g₁ ≫ (-sp.σ₂)) = 0 := by
    have hb : sp.ρ₁ ≫ f₂ - g₁ ≫ sp.σ₂ = 0 := by
      have := congrArg Neg.neg sp.hB₁₂
      simp only [neg_add_rev, neg_neg, neg_zero] at this
      rw [← sub_eq_neg_add] at this
      exact this
    rw [← Preadditive.comp_add, Preadditive.comp_neg, ← sub_eq_add_neg, hb, Limits.comp_zero]
  have h2 : y ≫ ((-sp.ρ₂) ≫ f₂) - y ≫ (g₂ ≫ (-sp.σ₂)) = y := by
    rw [← Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, sub_neg_eq_add,
      sp.hB₂₂, Category.comp_id]
  rw [sub_eq_add_neg, add_assoc, add_left_comm (y ≫ ((-sp.ρ₂) ≫ f₂)), ← add_assoc,
    ← sub_eq_add_neg, h1, h2, zero_add]

private theorem cochainPrecompFamily_apply_v {X Y W : ChainComplex (ModuleCat.{u} k) ℤ}
    (u : ∀ i : ℤ, X.X (-i) ⟶ Y.X (-i)) (q : ℤ)
    (α : (homCochainComplex Y W).X q) (i j : ℤ) (hij : i + q = j) :
    CochainComplex.HomComplex.Cochain.v (cochainPrecompFamily u q α) i j hij =
      u i ≫ CochainComplex.HomComplex.Cochain.v α i j hij := rfl

private theorem cochainPostcompFamily_apply_v {W X Y : ChainComplex (ModuleCat.{u} k) ℤ}
    (u : ∀ j : ℤ, X.X (-j) ⟶ Y.X (-j)) (q : ℤ)
    (α : (homCochainComplex W X).X q) (i j : ℤ) (hij : i + q = j) :
    CochainComplex.HomComplex.Cochain.v (cochainPostcompFamily u q α) i j hij =
      CochainComplex.HomComplex.Cochain.v α i j hij ≫ u j := rfl

private noncomputable def contravariantSplitPullbackOfSplit
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (sp : ∀ n : ℤ, FieldModuleSquareSplit (f₁.f n) (f₂.f n) (g₁.f n) (g₂.f n))
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    DegreewiseSplitPullback
      (homCochainPrecomp g₁ W) (homCochainPrecomp g₂ W)
      (homCochainPrecomp f₁ W) (homCochainPrecomp f₂ W) where
  w := by rw [← homCochainPrecomp_comp, ← homCochainPrecomp_comp, w]
  r₁ q := cochainPrecompFamily (fun i ↦ (sp (-i)).σ₁) q
  r₂ q := cochainPrecompFamily (fun i ↦ (sp (-i)).σ₂) q
  s₁ q := cochainPrecompFamily (fun i ↦ (sp (-i)).ρ₁) q
  s₂ q := cochainPrecompFamily (fun i ↦ (sp (-i)).ρ₂) q
  hrp q e := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v,
      homCochainPrecomp_f_v, homCochainPrecomp_f_v, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, (sp (-i)).hC, Category.id_comp]
  habs q α := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.sub_v, homCochainPrecomp_f_v, homCochainPrecomp_f_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v, ← Category.assoc,
      ← Category.assoc, ← Preadditive.sub_comp, (sp (-i)).hA, Category.id_comp]
  hrs q α := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, CochainComplex.HomComplex.Cochain.zero_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v, ← Category.assoc,
      ← Category.assoc, ← Preadditive.add_comp, (sp (-i)).hCA, Limits.zero_comp]
  hleft q x y := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, homCochainPrecomp_f_v,
      CochainComplex.HomComplex.Cochain.add_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v,
      cochainPrecompFamily_apply_v, CochainComplex.HomComplex.Cochain.sub_v,
      homCochainPrecomp_f_v, homCochainPrecomp_f_v]
    exact fieldSquareSplit_precomp_left (sp (-i)) (x.v i j hij) (y.v i j hij)
  hright q x y := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, homCochainPrecomp_f_v,
      CochainComplex.HomComplex.Cochain.add_v,
      cochainPrecompFamily_apply_v, cochainPrecompFamily_apply_v,
      cochainPrecompFamily_apply_v, CochainComplex.HomComplex.Cochain.sub_v,
      homCochainPrecomp_f_v, homCochainPrecomp_f_v]
    exact fieldSquareSplit_precomp_right (sp (-i)) (x.v i j hij) (y.v i j hij)

/-- Contravariant `DegreewiseSplitPullback` on `homCochainComplex _ W` from a short exact square in
`ChainComplex (ModuleCat.{u} k) ℤ`. -/
private noncomputable def contravariantSplitPullback
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    DegreewiseSplitPullback
      (homCochainPrecomp g₁ W) (homCochainPrecomp g₂ W)
      (homCochainPrecomp f₁ W) (homCochainPrecomp f₂ W) :=
  contravariantSplitPullbackOfSplit f₁ f₂ g₁ g₂ w (chainSquareSplit f₁ f₂ g₁ g₂ w hS) W

private noncomputable def covariantSplitPullbackOfSplit
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (sp : ∀ n : ℤ, FieldModuleSquareSplit (f₁.f n) (f₂.f n) (g₁.f n) (g₂.f n))
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    DegreewiseSplitPullback
      (homCochainPostcomp W f₁) (homCochainPostcomp W f₂)
      (homCochainPostcomp W g₁) (homCochainPostcomp W g₂) where
  w := by rw [← homCochainPostcomp_comp, ← homCochainPostcomp_comp, w]
  r₁ q := cochainPostcompFamily (fun j ↦ (sp (-j)).ρ₁) q
  r₂ q := cochainPostcompFamily (fun j ↦ -(sp (-j)).ρ₂) q
  s₁ q := cochainPostcompFamily (fun j ↦ (sp (-j)).σ₁) q
  s₂ q := cochainPostcompFamily (fun j ↦ -(sp (-j)).σ₂) q
  hrp q e := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v,
      homCochainPostcomp_f_v, homCochainPostcomp_f_v, Category.assoc, Category.assoc,
      Preadditive.comp_neg, Preadditive.comp_neg, ← sub_eq_add_neg, ← Preadditive.comp_sub,
      (sp (-j)).hA, Category.comp_id]
  habs q γ := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.sub_v, homCochainPostcomp_f_v, homCochainPostcomp_f_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v, Category.assoc, Category.assoc,
      Preadditive.neg_comp, Preadditive.comp_neg, sub_neg_eq_add, ← Preadditive.comp_add,
      (sp (-j)).hC, Category.comp_id]
  hrs q γ := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, CochainComplex.HomComplex.Cochain.zero_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v, Category.assoc, Category.assoc,
      Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.comp_neg,
      neg_neg, ← Preadditive.comp_add, (sp (-j)).hCA, Limits.comp_zero]
  hleft q x y := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, homCochainPostcomp_f_v,
      CochainComplex.HomComplex.Cochain.add_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v,
      cochainPostcompFamily_apply_v, CochainComplex.HomComplex.Cochain.sub_v,
      homCochainPostcomp_f_v, homCochainPostcomp_f_v]
    exact fieldSquareSplit_postcomp_left (sp (-j)) (x.v i j hij) (y.v i j hij)
  hright q x y := by
    apply CochainComplex.HomComplex.Cochain.ext; intro i j hij
    rw [CochainComplex.HomComplex.Cochain.add_v, homCochainPostcomp_f_v,
      CochainComplex.HomComplex.Cochain.add_v,
      cochainPostcompFamily_apply_v, cochainPostcompFamily_apply_v,
      cochainPostcompFamily_apply_v, CochainComplex.HomComplex.Cochain.sub_v,
      homCochainPostcomp_f_v, homCochainPostcomp_f_v]
    exact fieldSquareSplit_postcomp_right (sp (-j)) (x.v i j hij) (y.v i j hij)

/-- Covariant `DegreewiseSplitPullback` on `homCochainComplex W _` from a short exact square in
`ChainComplex (ModuleCat.{u} k) ℤ`. -/
private noncomputable def covariantSplitPullback
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    DegreewiseSplitPullback
      (homCochainPostcomp W f₁) (homCochainPostcomp W f₂)
      (homCochainPostcomp W g₁) (homCochainPostcomp W g₂) :=
  covariantSplitPullbackOfSplit f₁ f₂ g₁ g₂ w (chainSquareSplit f₁ f₂ g₁ g₂ w hS) W

/-- The lifted simplicial category of `ChainComplex (ModuleCat.{u} k) ℤ` in universe `u + 1`. -/
private abbrev ModCatEnriched (k : Type u) [Field k] : Type (u + 1) :=
  letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
  ForgetEnrichment SSet.{u + 1}
    (TransportEnrichment (SSet.uliftFunctor.{u + 1, u}) (ChainComplex (ModuleCat.{u} k) ℤ))

private def modCatEnrichedFunctor (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤ ModCatEnriched k :=
  letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
  { obj := fun C ↦ C
    map := fun {C D} f ↦
      (eHomEquiv SSet.{u + 1}).symm
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
          (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} f))
    map_id := fun C ↦ by
      apply (eHomEquiv SSet.{u + 1}).injective
      rw [Equiv.apply_symm_apply, eHomEquiv_id, eHomEquiv_id]
      rfl
    map_comp := fun {C D E} f g ↦ by
      apply (eHomEquiv SSet.{u + 1}).injective
      rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      have hunit : Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
          (SSet.uliftFunctor.{u + 1, u}).map (λ_ (𝟙_ SSet.{u})).inv =
          (λ_ (𝟙_ SSet.{u + 1})).inv ≫
          (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ⊗ₘ
            Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u}) ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        rfl
      change Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫ _ =
        (λ_ (𝟙_ SSet.{u + 1})).inv ≫ _ ≫
          (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
            (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} _ _ _))
      rw [← Category.assoc, ← Category.assoc, hunit]
      simp only [Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_assoc,
        ← MonoidalCategory.tensorHom_comp_tensorHom_assoc] }

private theorem eHomWhiskerRight_modCatEnriched {C' C D : ChainComplex (ModuleCat.{u} k) ℤ}
    (f : C' ⟶ C) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj
      ((modCatEnrichedFunctor k).obj D)).map ((modCatEnrichedFunctor k).map f).op =
      (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPrecomp f D) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  change eHomWhiskerRight SSet.{u + 1} ((modCatEnrichedFunctor k).map f)
    ((modCatEnrichedFunctor k).obj D) = _
  rw [← eHomWhiskerRight_eq_mappingSimplicialSetPrecomp (V := ModuleCat.{u} k) f D]
  dsimp only [eHomWhiskerRight, modCatEnrichedFunctor]
  rw [Equiv.apply_symm_apply]
  have h1 : (λ_ ((SSet.uliftFunctor.{u + 1, u}).obj (C ⟶[SSet.{u}] D))).inv ≫
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ▷ _) ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (𝟙_ SSet.{u}) (C ⟶[SSet.{u}] D) =
      (SSet.uliftFunctor.{u + 1, u}).map (λ_ (C ⟶[SSet.{u}] D)).inv := by
    have hu := Functor.LaxMonoidal.left_unitality (F := SSet.uliftFunctor.{u + 1, u})
      (C ⟶[SSet.{u}] D)
    rw [Iso.inv_comp_eq, hu, Category.assoc, Category.assoc,
      ← (SSet.uliftFunctor.{u + 1, u}).map_comp, Iso.hom_inv_id,
      (SSet.uliftFunctor.{u + 1, u}).map_id, Category.comp_id]
  have hL : (λ_ ((SSet.uliftFunctor.{u + 1, u}).obj (C ⟶[SSet.{u}] D))).inv ≫
      ((Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
          (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} f)) ▷ _) ≫
      (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (C' ⟶[SSet.{u}] C) (C ⟶[SSet.{u}] D) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} C' C D)) =
      (SSet.uliftFunctor.{u + 1, u}).map
        ((λ_ (C ⟶[SSet.{u}] D)).inv ≫ (eHomEquiv SSet.{u} f ▷ (C ⟶[SSet.{u}] D)) ≫
          eComp SSet.{u} C' C D) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} f ▷ (C ⟶[SSet.{u}] D)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} C' C D)) h1
  exact hL

private theorem eHomWhiskerLeft_modCatEnriched (W : ChainComplex (ModuleCat.{u} k) ℤ)
    {D D' : ChainComplex (ModuleCat.{u} k) ℤ} (g : D ⟶ D') :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    (enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) ((modCatEnrichedFunctor k).obj W)).map
      ((modCatEnrichedFunctor k).map g) =
      (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPostcomp W g) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  change eHomWhiskerLeft SSet.{u + 1} ((modCatEnrichedFunctor k).obj W)
    ((modCatEnrichedFunctor k).map g) = _
  rw [← eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp (V := ModuleCat.{u} k) W g]
  dsimp only [eHomWhiskerLeft, modCatEnrichedFunctor]
  rw [Equiv.apply_symm_apply]
  have h1 : (ρ_ ((SSet.uliftFunctor.{u + 1, u}).obj (W ⟶[SSet.{u}] D))).inv ≫
      (_ ◁ Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u}) ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (W ⟶[SSet.{u}] D) (𝟙_ SSet.{u}) =
      (SSet.uliftFunctor.{u + 1, u}).map (ρ_ (W ⟶[SSet.{u}] D)).inv := by
    have hu := Functor.LaxMonoidal.right_unitality (F := SSet.uliftFunctor.{u + 1, u})
      (W ⟶[SSet.{u}] D)
    rw [Iso.inv_comp_eq, hu, Category.assoc, Category.assoc,
      ← (SSet.uliftFunctor.{u + 1, u}).map_comp, Iso.hom_inv_id,
      (SSet.uliftFunctor.{u + 1, u}).map_id, Category.comp_id]
  have hR : (ρ_ ((SSet.uliftFunctor.{u + 1, u}).obj (W ⟶[SSet.{u}] D))).inv ≫
      (_ ◁ (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
          (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} g))) ≫
      (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (W ⟶[SSet.{u}] D) (D ⟶[SSet.{u}] D') ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} W D D')) =
      (SSet.uliftFunctor.{u + 1, u}).map
        ((ρ_ (W ⟶[SSet.{u}] D)).inv ≫ ((W ⟶[SSet.{u}] D) ◁ eHomEquiv SSet.{u} g) ≫
          eComp SSet.{u} W D D') := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map ((W ⟶[SSet.{u}] D) ◁ eHomEquiv SSet.{u} g) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} W D D')) h1
  exact hR

private theorem ordinaryToModCat_eq_ordinaryToSimplicialNerve
    {J : Type (u + 1)} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ordinaryToModCat F =
      nerveMap (F ⋙ modCatEnrichedFunctor k) ≫
        ordinaryToSimplicialNerve (ModCatEnriched k) ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  dsimp only [ordinaryToModCat]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
  exact discreteNerveChain_comp_enriched (F ⋙ modCatEnrichedFunctor k) σ

/-- Build a functor `SquarePoset.{u + 1} ⥤ C` from a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂`. -/
def squareDiagram.{v₁, v₂} {C : Type v₁} [Category.{v₂} C] {A B₁ B₂ D : C}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ D) (g₂ : B₂ ⟶ D) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    SquarePoset.{u + 1} ⥤ C where
  obj p :=
    match p.down.1.val, p.down.2.val with
    | 0, 0 => A
    | 0, _ => B₂
    | _, 0 => B₁
    | _, _ => D
  map {x y} h :=
    match hx1 : x.down.1.val, hx2 : x.down.2.val, hy1 : y.down.1.val, hy2 : y.down.2.val with
    | 0, 0, 0, 0 => 𝟙 A
    | 0, 0, _ + 1, 0 => f₁
    | 0, 0, 0, _ + 1 => f₂
    | 0, 0, _ + 1, _ + 1 => f₁ ≫ g₁
    | _ + 1, 0, _ + 1, 0 => 𝟙 B₁
    | _ + 1, 0, _ + 1, _ + 1 => g₁
    | 0, _ + 1, 0, _ + 1 => 𝟙 B₂
    | 0, _ + 1, _ + 1, _ + 1 => g₂
    | _ + 1, _ + 1, _ + 1, _ + 1 => 𝟙 D
    | _ + 1, _, 0, _ =>
      False.elim (by
        have hle : x.down ≤ y.down := ULift.up_le.1 (leOfHom h)
        have hle1 : x.down.1.val ≤ y.down.1.val := hle.1
        omega)
    | _, _ + 1, _, 0 =>
      False.elim (by
        have hle : x.down ≤ y.down := ULift.up_le.1 (leOfHom h)
        have hle2 : x.down.2.val ≤ y.down.2.val := hle.2
        omega)
  map_id x := by
    rcases x with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨⟨a, b⟩⟩; rcases y with ⟨⟨c, d⟩⟩; rcases z with ⟨⟨e, s⟩⟩
    have hf : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom f)
    have hg : (c, d) ≤ (e, s) := ULift.up_le.1 (leOfHom g)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases s
    all_goals
      first
      | (exfalso; simp_all; done)
      | rfl
      | exact w
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm

/-- The square `Δ[1] ⊗ Δ[1] ⟶ ModCat k` determined by a commutative square in
`ChainComplex (ModuleCat.{u} k) ℤ`. -/
def modCatSquare {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ModCat k :=
  squareIsoNerve.hom ≫ ordinaryToModCat (squareDiagram f₁ f₂ g₁ g₂ w)

private def spanToSquare : SpanPoset.{u + 1} ⥤ SquarePoset.{u + 1} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))

private def cospanToSquare : CospanPoset.{u + 1} ⥤ SquarePoset.{u + 1} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))

private def rightConeSpanToSquare : OrdinaryRightCone SpanPoset.{u + 1} ⥤ SquarePoset.{u + 1} where
  obj x :=
    match x with
    | .left p => ⟨p.down.1⟩
    | .right _ => ⟨(1, 1)⟩
  map {x y} f :=
    homOfLE (by
      cases x with
      | left p =>
        cases y with
        | left q => exact ULift.up_le.2 (ULift.up_le.1 (leOfHom f.down))
        | right _ => exact ULift.up_le.2 ⟨Fin.le_last _, Fin.le_last _⟩
      | right _ =>
        cases y with
        | left _ => exact (f : PEmpty).elim
        | right _ => exact le_rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

private def leftConeCospanToSquare :
    Join (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1} ⥤ SquarePoset.{u + 1} where
  obj x :=
    match x with
    | .left _ => ⟨(0, 0)⟩
    | .right p => ⟨p.down.1⟩
  map {x y} f :=
    homOfLE (by
      cases x with
      | left _ =>
        cases y with
        | left _ => exact le_rfl
        | right q => exact ULift.up_le.2 ⟨Fin.zero_le _, Fin.zero_le _⟩
      | right p =>
        cases y with
        | left _ => exact (f : PEmpty).elim
        | right q => exact ULift.up_le.2 (ULift.up_le.1 (leOfHom f.down)))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem nerve_poset_hom_ext' {X : SSet.{u + 1}} {P : Type (u + 1)} [PartialOrder P]
    {f g : X ⟶ nerve P} (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext d x k
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  have h0' := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0) (h0 (X.map ι.op x))
  exact hf.symm.trans (h0'.trans hg)

private theorem horn20RightCone_comp_squareIsoNerve :
    horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.hom =
      simplicialRightConeFunctor.map horn20IsoNerveSpan.{u + 1}.hom ≫
        (OrdinaryRightCone.nerveIso SpanPoset.{u + 1}).inv ≫
        nerveMap rightConeSpanToSquare := by
  apply nerve_poset_hom_ext'
  intro z
  rcases HigherToposTheory.simplicialJoin_vertex_mem_range
      (SSet.horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hL := congrArg (fun m ↦ m.app (op ⦋0⦌) x) horn20RightConeIsoSquare_hom_inl.{u + 1}
    refine hL.trans ?_
    have hR : simplicialJoinInl (SSet.horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        simplicialRightConeFunctor.map horn20IsoNerveSpan.{u + 1}.hom ≫
        (OrdinaryRightCone.nerveIso SpanPoset.{u + 1}).inv ≫ nerveMap rightConeSpanToSquare =
        horn20IsoNerveSpan.{u + 1}.hom ≫ nerveMap spanToSquare := by
      have hnat : simplicialJoinInl (SSet.horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          simplicialRightConeFunctor.map horn20IsoNerveSpan.{u + 1}.hom =
          horn20IsoNerveSpan.{u + 1}.hom ≫
            simplicialRightConeDiagram.app (nerve SpanPoset.{u + 1}) :=
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
          horn20IsoNerveSpan.{u + 1}.hom (𝟙 (Δ[0] : SSet.{u + 1}))
      rw [← Category.assoc, hnat, Category.assoc, OrdinaryRightCone.nerveIso_inv_base_assoc]
      rfl
    exact (congrArg (fun m ↦ m.app (op ⦋0⦌) x) hR).symm
  · have hL := congrArg (fun m ↦ m.app (op ⦋0⦌) y) horn20RightConeIsoSquare_hom_inr.{u + 1}
    refine hL.trans ?_
    have hR : simplicialJoinInr (SSet.horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        simplicialRightConeFunctor.map horn20IsoNerveSpan.{u + 1}.hom ≫
        (OrdinaryRightCone.nerveIso SpanPoset.{u + 1}).inv ≫ nerveMap rightConeSpanToSquare =
        SSet.const (nerveEquiv.symm (⟨(1, 1)⟩ : SquarePoset.{u + 1})) := by
      have hnat : simplicialJoinInr (SSet.horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          simplicialRightConeFunctor.map horn20IsoNerveSpan.{u + 1}.hom =
          simplicialRightConePoint.app (nerve SpanPoset.{u + 1}) := by
        change simplicialJoinInr _ _ ≫
            simplicialJoinBifunctor.map (horn20IsoNerveSpan.{u + 1}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
          simplicialJoinInr (nerve SpanPoset.{u + 1}) (Δ[0] : SSet.{u + 1})
        rw [HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp]
      rw [← Category.assoc, hnat, OrdinaryRightCone.nerveIso_inv_apex_assoc]
      apply nerve_poset_hom_ext'
      intro _
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact (congrArg (fun m ↦ m.app (op ⦋0⦌) y) hR).symm

private theorem horn22LeftCone_comp_squareIsoNerve :
    horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.hom =
      simplicialLeftConeFunctor.map horn22IsoNerveCospan.{u + 1}.hom ≫
        (ordinaryLeftConeNerveIso CospanPoset.{u + 1}).inv ≫
        nerveMap leftConeCospanToSquare := by
  apply nerve_poset_hom_ext'
  intro z
  rcases HigherToposTheory.simplicialJoin_vertex_mem_range
      (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) z with ⟨y, rfl⟩ | ⟨x, rfl⟩
  · have hL : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.hom =
        stdZeroIsoNerveDiscretePUnit.{u + 1}.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          joinCospanNerveIsoSquare.{u + 1}.hom := by
      dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← Category.assoc, ← Category.assoc,
        HigherToposTheory.simplicialJoinInl_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    have hR : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        simplicialLeftConeFunctor.map horn22IsoNerveCospan.{u + 1}.hom ≫
        (ordinaryLeftConeNerveIso CospanPoset.{u + 1}).inv ≫
        nerveMap leftConeCospanToSquare =
        SSet.const (nerveEquiv.symm (⟨(0, 0)⟩ : SquarePoset.{u + 1})) := by
      have hnat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
          simplicialLeftConeFunctor.map horn22IsoNerveCospan.{u + 1}.hom =
          simplicialLeftConePoint.app (nerve CospanPoset.{u + 1}) := by
        change simplicialJoinInl _ _ ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn22IsoNerveCospan.{u + 1}.hom) =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve CospanPoset.{u + 1})
        rw [HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp]
      rw [← Category.assoc, hnat, ← Category.assoc (simplicialLeftConePoint.app _),
        ordinaryLeftConeNerveIso, ordinaryLeftConeIso_inv_apex]
      apply nerve_poset_hom_ext'
      intro _
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hL' : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) y =
        (SSet.const (nerveEquiv.symm (⟨(0, 0)⟩ : SquarePoset.{u + 1}))).app (op ⦋0⦌) y := by
      rw [hL]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact hL'.trans (congrArg (fun m ↦ m.app (op ⦋0⦌) y) hR).symm
  · have hL : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.hom =
        horn22IsoNerveCospan.{u + 1}.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          joinCospanNerveIsoSquare.{u + 1}.hom := by
      dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← Category.assoc, ← Category.assoc,
        HigherToposTheory.simplicialJoinInr_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    have hR : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        simplicialLeftConeFunctor.map horn22IsoNerveCospan.{u + 1}.hom ≫
        (ordinaryLeftConeNerveIso CospanPoset.{u + 1}).inv ≫
        nerveMap leftConeCospanToSquare =
        horn22IsoNerveCospan.{u + 1}.hom ≫ nerveMap cospanToSquare := by
      have hnat : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (SSet.horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
          simplicialLeftConeFunctor.map horn22IsoNerveCospan.{u + 1}.hom =
          horn22IsoNerveCospan.{u + 1}.hom ≫
            simplicialLeftConeDiagram.app (nerve CospanPoset.{u + 1}) :=
        HigherToposTheory.simplicialJoinInr_naturality
          (𝟙 (Δ[0] : SSet.{u + 1})) horn22IsoNerveCospan.{u + 1}.hom
      rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc (simplicialLeftConeDiagram.app _),
        ordinaryLeftConeNerveIso, ordinaryLeftConeIso_inv_base]
      rfl
    have hEq : nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
        joinCospanNerveIsoSquare.{u + 1}.hom = nerveMap cospanToSquare := by
      apply nerve_poset_hom_ext'
      intro _
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [hEq] at hL
    exact (congrArg (fun m ↦ m.app (op ⦋0⦌) x) hL).trans
      (congrArg (fun m ↦ m.app (op ⦋0⦌) x) hR).symm

private theorem isLimitDiagram_iff_of_iso' {K K' C : SSet.{u + 1}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C) :
    IsLimitDiagram (simplicialLeftConeFunctor.map e.hom ≫ f) ↔ IsLimitDiagram f := by
  let p := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫ f
  let p' := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) K' ≫
    simplicialLeftConeFunctor.map e.hom ≫ f
  have hp' : e.hom ≫ p = p' := by
    dsimp only [p, p']
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f)
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) e.hom).symm
  have hp : e.inv ≫ p' = p := by rw [← hp', Iso.inv_hom_id_assoc]
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryChange p e.hom (𝟙 C) (by rw [Category.comp_id, hp'])
      inv := simplicialOvercategoryChange p' e.inv (𝟙 C) (by rw [Category.comp_id, hp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc]
        have hm : simplicialJoinBifunctor.map (𝟙 T.unop ×ₘ e.inv) ≫
            simplicialJoinBifunctor.map (𝟙 T.unop ×ₘ e.hom) = 𝟙 _ := by
          rw [← simplicialJoinBifunctor.map_comp]
          have hpair : (𝟙 T.unop ×ₘ e.inv) ≫ (𝟙 T.unop ×ₘ e.hom) = 𝟙 (T.unop, K) :=
            Prod.hom_ext (Category.id_comp _) e.inv_hom_id
          rw [hpair, simplicialJoinBifunctor.map_id]
        rw [hm, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p' T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc]
        have hm : simplicialJoinBifunctor.map (𝟙 T.unop ×ₘ e.hom) ≫
            simplicialJoinBifunctor.map (𝟙 T.unop ×ₘ e.inv) = 𝟙 _ := by
          rw [← simplicialJoinBifunctor.map_comp]
          have hpair : (𝟙 T.unop ×ₘ e.hom) ≫ (𝟙 T.unop ×ₘ e.inv) = 𝟙 (T.unop, K') :=
            Prod.hom_ext (Category.id_comp _) e.hom_inv_id
          rw [hpair, simplicialJoinBifunctor.map_id]
        rw [hm, Category.id_comp] }
  have hc : eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv p').symm
        ⟨simplicialLeftConeFunctor.map e.hom ≫ f, rfl⟩ := by
    apply (simplicialOvercategoryVertexEquiv p').injective; apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply]
    have hcomp : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialOvercategoryHomEquiv_change, Category.comp_id]
    have hf : SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hf, Equiv.apply_symm_apply]
    rfl
  rw [IsLimitDiagram, IsLimitDiagram, IsInfinityLimit, IsInfinityLimit]
  constructor
  · intro h
    have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h eOver.symm
    have hinv : eOver.symm.hom.app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p').symm
          ⟨simplicialLeftConeFunctor.map e.hom ≫ f, rfl⟩) =
        (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩ := by
      rw [← hc]
      exact ConcreteCategory.congr_hom (congr_app eOver.hom_inv_id (op ⦋0⦌)) _
    exact hinv ▸ h'
  · intro h
    have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h eOver
    exact hc ▸ h'

private theorem kanComplex_modCatEnriched :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ∀ x y : ModCatEnriched k, (x ⟶[SSet.{u + 1}] y).KanComplex := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  intro x y
  exact (LeanFormalizations.Quasicategories.kanComplex_ulift_iff (mappingSimplicialSet x y)).2
    (kanComplex_mappingSimplicialSet x y)

private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.KanComplex] : Y.KanComplex :=
  (kanComplex_iff_hornFilling Y).2 fun n i σ ↦ by
    obtain ⟨τ, hτ⟩ := (kanComplex_iff_hornFilling X).1 inferInstance n i (σ ≫ e.inv)
    refine ⟨τ ≫ e.hom, ?_⟩
    rw [← Category.assoc, hτ, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem kanComplex_discreteSimplicialIndex (J : Type (u + 1)) [SmallCategory J] :
    ∀ x y : DiscreteSimplicialIndex J, (x ⟶[SSet.{u + 1}] y).KanComplex := fun x y ↦ by
  let hom := (show J from x) ⟶ (show J from y)
  let e : (x ⟶[SSet.{u + 1}] y) ≅ (SimplicialObject.const (Type (u + 1))).obj hom :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      apply ConcreteCategory.hom_ext
      exact DiscreteIndex.restrict α)
  exact kanComplex_of_iso e.symm

private def squareDiagramCocone.{v₁, v₂} {C : Type v₁} [Category.{v₂} C]
    {A B₁ B₂ D : C} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ D) (g₂ : B₂ ⟶ D) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    Cocone (spanToSquare.{u} ⋙ squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w) where
  pt := (squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w).obj ⟨(1, 1)⟩
  ι :=
    { app := fun p ↦ (squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w).map
        (homOfLE (show spanToSquare.{u}.obj p ≤ (⟨(1, 1)⟩ : SquarePoset.{u + 1}) from
          ULift.up_le.2 ⟨Fin.le_last _, Fin.le_last _⟩))
      naturality := fun _ _ h ↦ by
        let F := squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w
        change F.map (spanToSquare.{u}.map h) ≫ F.map _ = F.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }

private def modCatSquareCocone
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    Cocone (spanToSquare.{u} ⋙ squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k) :=
  (modCatEnrichedFunctor k).mapCocone (squareDiagramCocone f₁ f₂ g₁ g₂ w)

private theorem quasicategory_of_iso' {X Y : SSet.{u}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  refine ⟨fun n i f h₀ hₙ ↦ ?_⟩
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (f ≫ e.hom)
  refine ⟨g ≫ e.inv, ?_⟩
  rw [← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem ordinaryRightConeExtension_modCatSquareCocone
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ordinaryRightConeExtension.{u + 1, u + 1} (modCatSquareCocone f₁ f₂ g₁ g₂ w) =
      rightConeSpanToSquare ⋙ squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let Fsq := squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y m ↦ ?_)
  · cases x with
    | left p => rfl
    | right _ => rfl
  · induction m using Join.homInduction with
    | left x y m =>
      have hmor : spanToSquare.map m =
          rightConeSpanToSquare.map
            ((Join.inclLeft SpanPoset.{u + 1} (ULift.{u + 1} (Fin 1))).map m) :=
        Subsingleton.elim _ _
      change Fsq.map (spanToSquare.map m) =
        𝟙 _ ≫
          Fsq.map (rightConeSpanToSquare.map
            ((Join.inclLeft SpanPoset.{u + 1} (ULift.{u + 1} (Fin 1))).map m)) ≫ 𝟙 _
      exact (congrArg Fsq.map hmor).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    | right x y m =>
      have hmor : rightConeSpanToSquare.map
            ((Join.inclRight SpanPoset.{u + 1} (ULift.{u + 1} (Fin 1))).map m) =
          𝟙 (⟨(1, 1)⟩ : SquarePoset.{u + 1}) :=
        Subsingleton.elim _ _
      change 𝟙 (Fsq.obj ⟨(1, 1)⟩) =
        𝟙 _ ≫
          Fsq.map (rightConeSpanToSquare.map
            ((Join.inclRight SpanPoset.{u + 1} (ULift.{u + 1} (Fin 1))).map m)) ≫ 𝟙 _
      exact ((Fsq.map_id _).symm.trans (congrArg Fsq.map hmor.symm)).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    | edge x y =>
      have hmor : (homOfLE (show spanToSquare.{u}.obj x ≤ (⟨(1, 1)⟩ : SquarePoset.{u + 1}) from
            ULift.up_le.2 ⟨Fin.le_last _, Fin.le_last _⟩)) =
          rightConeSpanToSquare.map (Join.edge x y) :=
        Subsingleton.elim _ _
      change Fsq.map (homOfLE (show spanToSquare.{u}.obj x ≤ (⟨(1, 1)⟩ : SquarePoset.{u + 1}) from
            ULift.up_le.2 ⟨Fin.le_last _, Fin.le_last _⟩)) =
        𝟙 _ ≫ Fsq.map (rightConeSpanToSquare.map (Join.edge x y)) ≫ 𝟙 _
      exact (congrArg Fsq.map hmor).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

private theorem isPushoutSquare_modCatSquare_iff_homotopyLimits
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    letI : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
    IsPushoutSquare (modCatSquare f₁ f₂ g₁ g₂ w) ↔
      ∀ W : ModCatEnriched k,
        IsHomotopyLimit
          (((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).mapCone
            (modCatSquareCocone f₁ f₂ g₁ g₂ w).op) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
  let Fsq := squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k
  let c := modCatSquareCocone f₁ f₂ g₁ g₂ w
  have hext := ordinaryRightConeExtension_modCatSquareCocone f₁ f₂ g₁ g₂ w
  let eNerve := simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)
  let : (SimplicialNerve (ChainComplex (ModuleCat.{u} k) ℤ)).Quasicategory :=
    quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let : (simplicialNerveFunctor.obj
      (simplicialEnrichmentULift (ChainComplex (ModuleCat.{u} k) ℤ))).Quasicategory :=
    quasicategory_of_iso' eNerve
  let : (SimplicialNerve (ModCatEnriched k)).Quasicategory := quasicategory_of_iso' eNerve
  have hMod : horn20RightConeIsoSquare.{u + 1}.hom ≫ modCatSquare f₁ f₂ g₁ g₂ w =
      simplicialRightConeFunctor.map
        (horn20IsoNerveSpan.{u + 1}.hom ≫ discreteIndexNerveMap SpanPoset.{u + 1}) ≫
        (ordinaryStrictCocone c).nerve ≫ eNerve.hom := by
    dsimp only [modCatSquare]
    rw [CategoryTheory.Functor.map_comp, Category.assoc,
      ← Category.assoc (simplicialRightConeFunctor.map (discreteIndexNerveMap SpanPoset.{u + 1})),
      ordinaryStrictCocone_nerve c, ← Category.assoc, horn20RightCone_comp_squareIsoNerve,
      Category.assoc, Category.assoc, ordinaryToModCat_eq_ordinaryToSimplicialNerve,
      ← Category.assoc (nerveMap rightConeSpanToSquare),
      show nerveMap rightConeSpanToSquare ≫ nerveMap Fsq =
        nerveMap (rightConeSpanToSquare ⋙ Fsq) from rfl, ← hext]
    simp only [Category.assoc]
    rfl
  rw [IsPushoutSquare, hMod]
  let : IsIso (horn20IsoNerveSpan.{u + 1}.hom ≫ discreteIndexNerveMap SpanPoset.{u + 1}) := by
    let : IsIso (discreteIndexNerveMap SpanPoset.{u + 1}) :=
      inferInstanceAs (IsIso (discreteSimplicialNerveIso SpanPoset.{u + 1}).hom)
    infer_instance
  refine (isColimitDiagram_iff_of_iso
    (asIso (horn20IsoNerveSpan.{u + 1}.hom ≫ discreteIndexNerveMap SpanPoset.{u + 1})) _).symm.trans ?_
  refine (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso eNerve.hom) _).trans ?_
  let := hasTerminal_nativePresheaves
    (EnrichedCat.of SSet.{u + 1} (DiscreteSimplicialIndex SpanPoset.{u + 1}))
  rw [(ordinaryStrictCocone c).isColimitDiagram_nerve_iff_exhibitsHomotopyColimit
      (kanComplex_modCatEnriched (k := k)) (kanComplex_discreteSimplicialIndex SpanPoset.{u + 1}),
    DiscreteIndex.exhibitsHomotopyColimit_iff]

/-- **General Mayer–Vietoris pushout theorem in `ModCat k`**:
if a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂` in `ChainComplex (ModuleCat.{u} k) ℤ` over a field `k`
has short exact sequence `0 → A --(f₁, -f₂)--> B₁ ⊞ B₂ --(g₁, g₂)--> C → 0`, then its square in
`ModCat k` is a pushout square (`IsPushoutSquare`). -/
theorem isPushoutSquare_modCatSquare_of_shortExact
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact) :
    IsPushoutSquare (modCatSquare f₁ f₂ g₁ g₂ w) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
  rw [isPushoutSquare_modCatSquare_iff_homotopyLimits]
  intro W
  let W' : ChainComplex (ModuleCat.{u} k) ℤ := W
  have hD := contravariantSplitPullback f₁ f₂ g₁ g₂ w hS W'
  refine isHomotopyLimit_of_degreewiseSplitPullback cospanIndexSpanOp hD
    (((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).mapCone
      (modCatSquareCocone f₁ f₂ g₁ g₂ w).op)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change ((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).map
        ((modCatEnrichedFunctor k).map f₁).op ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPrecomp f₁ W')
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerRight_modCatEnriched f₁
  · change ((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).map
        ((modCatEnrichedFunctor k).map f₂).op ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPrecomp f₂ W')
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerRight_modCatEnriched f₂
  · change ((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).map
        ((modCatEnrichedFunctor k).map g₁).op ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPrecomp g₁ W')
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerRight_modCatEnriched g₁
  · change ((eHomFunctor SSet.{u + 1} (ModCatEnriched k)).flip.obj W).map
        ((modCatEnrichedFunctor k).map g₂).op ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPrecomp g₂ W')
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerRight_modCatEnriched g₂

private def squareDiagramCone.{v₁, v₂} {C : Type v₁} [Category.{v₂} C]
    {A B₁ B₂ D : C} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ D) (g₂ : B₂ ⟶ D) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    Cone (cospanToSquare.{u} ⋙ squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w) where
  pt := (squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w).obj ⟨(0, 0)⟩
  π :=
    { app := fun p ↦ (squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w).map
        (homOfLE (show (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ≤ cospanToSquare.{u}.obj p from
          ULift.up_le.2 ⟨Fin.zero_le _, Fin.zero_le _⟩))
      naturality := fun _ _ h ↦ by
        let F := squareDiagram.{u, v₁, v₂} f₁ f₂ g₁ g₂ w
        change 𝟙 _ ≫ F.map _ = F.map _ ≫ F.map (cospanToSquare.{u}.map h)
        rw [Category.id_comp, ← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }

private def modCatSquareCone
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    Cone (cospanToSquare.{u} ⋙ squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k) :=
  (modCatEnrichedFunctor k).mapCone (squareDiagramCone f₁ f₂ g₁ g₂ w)

private theorem ordinaryLeftConeExtension_modCatSquareCone
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ordinaryLeftConeExtension.{u + 1, u + 1} (modCatSquareCone f₁ f₂ g₁ g₂ w) =
      leftConeCospanToSquare ⋙ squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let Fsq := squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y m ↦ ?_)
  · cases x with
    | left _ => rfl
    | right p => rfl
  · induction m using Join.homInduction with
    | left x y m =>
      have hmor : leftConeCospanToSquare.map
            ((Join.inclLeft (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1}).map m) =
          𝟙 (⟨(0, 0)⟩ : SquarePoset.{u + 1}) :=
        Subsingleton.elim _ _
      change 𝟙 (Fsq.obj ⟨(0, 0)⟩) =
        𝟙 _ ≫
          Fsq.map (leftConeCospanToSquare.map
            ((Join.inclLeft (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1}).map m)) ≫ 𝟙 _
      exact ((Fsq.map_id _).symm.trans (congrArg Fsq.map hmor.symm)).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    | right x y m =>
      have hmor : cospanToSquare.map m =
          leftConeCospanToSquare.map
            ((Join.inclRight (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1}).map m) :=
        Subsingleton.elim _ _
      change Fsq.map (cospanToSquare.map m) =
        𝟙 _ ≫
          Fsq.map (leftConeCospanToSquare.map
            ((Join.inclRight (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1}).map m)) ≫ 𝟙 _
      exact (congrArg Fsq.map hmor).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    | edge x y =>
      have hmor : (homOfLE (show (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ≤ cospanToSquare.{u}.obj y from
            ULift.up_le.2 ⟨Fin.zero_le _, Fin.zero_le _⟩)) =
          leftConeCospanToSquare.map (Join.edge x y) :=
        Subsingleton.elim _ _
      change Fsq.map (homOfLE (show (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ≤ cospanToSquare.{u}.obj y from
            ULift.up_le.2 ⟨Fin.zero_le _, Fin.zero_le _⟩)) =
        𝟙 _ ≫ Fsq.map (leftConeCospanToSquare.map (Join.edge x y)) ≫ 𝟙 _
      exact (congrArg Fsq.map hmor).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

private theorem isPullbackSquare_modCatSquare_iff_homotopyLimits
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    letI : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
    IsPullbackSquare (modCatSquare f₁ f₂ g₁ g₂ w) ↔
      ∀ W : ModCatEnriched k,
        IsHomotopyLimit
          ((enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).mapCone
            (modCatSquareCone f₁ f₂ g₁ g₂ w)) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
  let Fsq := squareDiagram f₁ f₂ g₁ g₂ w ⋙ modCatEnrichedFunctor k
  let c := modCatSquareCone f₁ f₂ g₁ g₂ w
  have hext := ordinaryLeftConeExtension_modCatSquareCone f₁ f₂ g₁ g₂ w
  let eNerve := simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)
  let : (SimplicialNerve (ChainComplex (ModuleCat.{u} k) ℤ)).Quasicategory :=
    quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let : (simplicialNerveFunctor.obj
      (simplicialEnrichmentULift (ChainComplex (ModuleCat.{u} k) ℤ))).Quasicategory :=
    quasicategory_of_iso' eNerve
  let : (SimplicialNerve (ModCatEnriched k)).Quasicategory := quasicategory_of_iso' eNerve
  have hMod : horn22LeftConeIsoSquare.{u + 1}.hom ≫ modCatSquare f₁ f₂ g₁ g₂ w =
      simplicialLeftConeFunctor.map
        (horn22IsoNerveCospan.{u + 1}.hom ≫ discreteIndexNerveMap CospanPoset.{u + 1}) ≫
        (ordinaryStrictCone c).nerve ≫ eNerve.hom := by
    dsimp only [modCatSquare]
    rw [CategoryTheory.Functor.map_comp, Category.assoc,
      ← Category.assoc (simplicialLeftConeFunctor.map (discreteIndexNerveMap CospanPoset.{u + 1})),
      ordinaryStrictCone_nerve c, ← Category.assoc, horn22LeftCone_comp_squareIsoNerve,
      Category.assoc, Category.assoc, ordinaryToModCat_eq_ordinaryToSimplicialNerve,
      ← Category.assoc (nerveMap leftConeCospanToSquare),
      show nerveMap leftConeCospanToSquare ≫ nerveMap Fsq =
        nerveMap (leftConeCospanToSquare ⋙ Fsq) from rfl, ← hext]
    simp only [Category.assoc]
    rfl
  rw [IsPullbackSquare, hMod]
  let : IsIso (horn22IsoNerveCospan.{u + 1}.hom ≫ discreteIndexNerveMap CospanPoset.{u + 1}) := by
    let : IsIso (discreteIndexNerveMap CospanPoset.{u + 1}) :=
      inferInstanceAs (IsIso (discreteSimplicialNerveIso CospanPoset.{u + 1}).hom)
    infer_instance
  refine (isLimitDiagram_iff_of_iso'
    (asIso (horn22IsoNerveCospan.{u + 1}.hom ≫ discreteIndexNerveMap CospanPoset.{u + 1})) _).trans ?_
  refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso eNerve.hom) _).trans ?_
  let := hasTerminal_nativePresheaves
    (EnrichedCat.of SSet.{u + 1} (DiscreteSimplicialIndex CospanPoset.{u + 1})ᵒᵖ)
  rw [(ordinaryStrictCone c).isLimitDiagram_nerve_iff_exhibitsHomotopyLimit
      (kanComplex_discreteSimplicialIndex CospanPoset.{u + 1}) (kanComplex_modCatEnriched (k := k)),
    DiscreteIndex.exhibitsHomotopyLimit_iff]

/-- **General Mayer–Vietoris pullback theorem in `ModCat k`**:
if a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂` in `ChainComplex (ModuleCat.{u} k) ℤ` over a field `k`
has short exact sequence `0 → A --(f₁, -f₂)--> B₁ ⊞ B₂ --(g₁, g₂)--> C → 0`, then its square in
`ModCat k` is also a pullback square (`IsPullbackSquare`). -/
theorem isPullbackSquare_modCatSquare_of_shortExact
    {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hS : (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel])).ShortExact) :
    IsPullbackSquare (modCatSquare f₁ f₂ g₁ g₂ w) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
  rw [isPullbackSquare_modCatSquare_iff_homotopyLimits]
  intro W
  let W' : ChainComplex (ModuleCat.{u} k) ℤ := W
  have hD := covariantSplitPullback f₁ f₂ g₁ g₂ w hS W'
  refine isHomotopyLimit_of_degreewiseSplitPullback cospanIndexCospan hD
    ((enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).mapCone
      (modCatSquareCone f₁ f₂ g₁ g₂ w))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change (enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).map
        ((modCatEnrichedFunctor k).map g₁) ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPostcomp W' g₁)
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerLeft_modCatEnriched W' g₁
  · change (enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).map
        ((modCatEnrichedFunctor k).map g₂) ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPostcomp W' g₂)
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerLeft_modCatEnriched W' g₂
  · change (enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).map
        ((modCatEnrichedFunctor k).map f₁) ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPostcomp W' f₁)
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerLeft_modCatEnriched W' f₁
  · change (enrichedHomFunctor SSet.{u + 1} (ModCatEnriched k) W).map
        ((modCatEnrichedFunctor k).map f₂) ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, u}).map (mappingSimplicialSetPostcomp W' f₂)
    rw [Category.comp_id, Category.id_comp]
    exact eHomWhiskerLeft_modCatEnriched W' f₂

/-! #### 4c. Initial and final zero objects in `ModCat k` -/

private theorem subsingleton_mappingSimplicialSet_of_isZero_left
    {C : ChainComplex (ModuleCat.{u} k) ℤ} (hC : IsZero C)
    (D : ChainComplex (ModuleCat.{u} k) ℤ) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((mappingSimplicialSet C D).obj d) := by
  have hTzero : IsZero (truncatedHomChainComplex C D) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro p
    ext x
    apply truncatedHomToCochain_injective C D p
    apply CochainComplex.HomComplex.Cochain.ext
    intro a b h
    exact ((HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) (-a)).map_isZero hC).eq_of_src _ _
  let eqv := CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{u})
  have : eqv.inverse.IsRightAdjoint := eqv.toAdjunction.isRightAdjoint
  have hTterm : IsTerminal (truncatedHomChainComplex C D) := hTzero.isTerminal
  have hGterm : IsTerminal (mappingSimplicialAbelianGroup C D) :=
    hTterm.isTerminalObj eqv.inverse
  have hDterm : IsTerminal ((mappingSimplicialAbelianGroup C D).obj d) :=
    hGterm.isTerminalObj ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj d)
  refine ⟨fun a b ↦ ?_⟩
  let a' : (mappingSimplicialAbelianGroup C D).obj d := a
  let b' : (mappingSimplicialAbelianGroup C D).obj d := b
  let fa : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (mappingSimplicialAbelianGroup C D).obj d :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • a'
        map_zero' := zero_zsmul a'
        map_add' := fun x y ↦ add_zsmul a' x.down y.down }
  let fb : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (mappingSimplicialAbelianGroup C D).obj d :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • b'
        map_zero' := zero_zsmul b'
        map_add' := fun x y ↦ add_zsmul b' x.down y.down }
  have h1 : (1 : ℤ) • a' = (1 : ℤ) • b' :=
    ConcreteCategory.congr_hom (hDterm.hom_ext fa fb) (ULift.up 1)
  rw [one_zsmul, one_zsmul] at h1
  exact h1

/-- Any zero object `C` of `ChainComplex (ModuleCat.{u} k) ℤ` is an initial object of `ModCat k`. -/
theorem isInitial_of_isZero {C : ChainComplex (ModuleCat.{u} k) ℤ} (hC : IsZero C) :
    LeanFormalizations.Quasicategories.IsInitial (ModCat k) (modCatVertex C) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  apply (LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace _).2
  intro y
  let D : ChainComplex (ModuleCat.{u} k) ℤ :=
    simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) y
  have hy : (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).symm D = y :=
    Equiv.symm_apply_apply _ y
  rw [← hy]
  let L := SSet.uliftFunctor.{u + 1, u}
  let sing := LeanFormalizations.Quasicategories.rightMappingSingular.{u + 1}
    HigherToposTheory.coherentRealizationObjectsIso
  let K : SSet.{u} := mappingSimplicialSet C D
  have hU : ∀ d, Unique (ULift.{u + 1} (K.obj d)) := fun d ↦
    letI : Subsingleton (K.obj d) := subsingleton_mappingSimplicialSet_of_isZero_left hC D d
    uniqueOfSubsingleton (ULift.up (0 : (mappingSimplicialAbelianGroup C D).obj d))
  have hLift : IsTerminal (L.obj K) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ ({
        app := fun d ↦ ↾fun _ ↦ (hU d).default
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          exact ((hU _).uniq _).trans ((hU _).uniq _).symm } : Y ⟶ L.obj K))
      (fun Y f ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        exact (hU _).uniq _)
  let e := simplicialNerveRightMappingULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ) C D
  let := (LeanFormalizations.Quasicategories.rightMappingAdjunction
    HigherToposTheory.coherentRealizationObjectsIso).isRightAdjoint
  let h := ((hLift.isTerminalObj sing).ofIso e.symm).ofIso (rightMappingSpaceIso _ _)
  let : IsIso (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
      ((simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).symm C)
      ((simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).symm D))) :=
    isIso_of_isTerminal h terminalIsTerminal (terminal.from _)
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact trivialKanFibrations.of_isIso _

/-- The zero chain complex `zeroChainComplex k` is an initial object of `ModCat k`. -/
theorem isInitial_zeroChainComplex (k : Type u) [Field k] :
    LeanFormalizations.Quasicategories.IsInitial (ModCat k) (modCatVertex (zeroChainComplex k)) :=
  isInitial_of_isZero (by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext; intro i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)

/-- Any zero object `C` of `ChainComplex (ModuleCat.{u} k) ℤ` is a final object of `ModCat k`. -/
theorem isFinal_of_isZero {C : ChainComplex (ModuleCat.{u} k) ℤ} (hC : IsZero C) :
    LeanFormalizations.Quasicategories.IsFinal (ModCat k) (modCatVertex C) :=
  isFinal_of_acyclic C fun i ↦ by
    have hz : IsZero (C.homology i) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (C.sc i)
        ((HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) i).map_isZero hC)
    refine ⟨fun a b ↦ ?_⟩
    have h0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 (C.homology i)) 0)
    exact (h0 a).trans (h0 b).symm

end ShortExactSquares

/-! #### 4d. Specialized Borel–Moore Mayer–Vietoris squares and `ordinaryToModCat` compatibility -/

section BorelMooreModCatAPI

variable (X : TopCat.{u}) (k : Type u) [Field k]

/-- Convert an `ℕ`-indexed cochain complex `C^•` to a `ℤ`-indexed chain complex with `C_{-n} = C^n`
and `0` in positive chain degrees (`n > 0`). -/
def natCochainToIntChain :
    CochainComplex (ModuleCat.{u} k) ℕ ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj C :=
    { X := fun i ↦ (C.extend ComplexShape.embeddingUpNat).X (-i)
      d := fun i j ↦ (C.extend ComplexShape.embeddingUpNat).d (-i) (-j)
      shape := fun i j hij ↦ (C.extend ComplexShape.embeddingUpNat).shape (-i) (-j) (by
        simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at hij ⊢; omega)
      d_comp_d' := fun i j l _ _ ↦ (C.extend ComplexShape.embeddingUpNat).d_comp_d (-i) (-j) (-l) }
  map {C D} f :=
    { f := fun i ↦ (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f (-i)
      comm' := fun i j _ ↦
        (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).comm (-i) (-j) }
  map_id C := by
    apply HomologicalComplex.hom_ext; intro i
    exact HomologicalComplex.congr_hom
      (HomologicalComplex.extendMap_id C ComplexShape.embeddingUpNat) (-i)
  map_comp {C D E} f g := by
    apply HomologicalComplex.hom_ext; intro i
    exact HomologicalComplex.congr_hom
      (HomologicalComplex.extendMap_comp f g ComplexShape.embeddingUpNat) (-i)

instance natCochainToIntChain_additive : (natCochainToIntChain k).Additive where
  map_add {C D f g} := by
    apply HomologicalComplex.hom_ext; intro i
    exact HomologicalComplex.congr_hom
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k)).map_add (f := f) (g := g)) (-i)

/-- The covariant Borel–Moore cochain functor `Opens X ⥤ ChainComplex (ModuleCat.{u} k) ℤ`
sending `U ↦ C(U)` placed in nonpositive chain degrees `(-n ↦ C^n(U))`. -/
def borelMooreCochainChainFunctor : Opens X ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  borelMooreCochainFunctor X k ⋙ natCochainToIntChain k

/-- Binary Mayer–Vietoris square of `borelMooreCochainChainFunctor X k` in `ModCat k`:
```
C(U ⊓ V) ──▶ C(U)
   │           │
   ▼           ▼
  C(V)  ──▶ C(U ⊔ V)
``` -/
def borelMooreCochainSquare (U V : Opens X) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ModCat k :=
  let F := borelMooreCochainChainFunctor X k
  modCatSquare
    (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)))
    (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)))
    (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)))
    (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)))
    (by rw [← F.map_comp, ← F.map_comp]; exact congrArg F.map (Subsingleton.elim _ _))

/-- The short complex `0 → C(U ⊓ V) → C(U) ⊞ C(V) → C(U ⊔ V) → 0` in
`ChainComplex (ModuleCat.{u} k) ℤ` is short exact. -/
theorem mayerVietorisCochainChainShortComplex_shortExact (U V : Opens X) :
    let F := borelMooreCochainChainFunctor X k
    let f₁ := F.map (homOfLE (inf_le_left : U ⊓ V ≤ U))
    let f₂ := F.map (homOfLE (inf_le_right : U ⊓ V ≤ V))
    let g₁ := F.map (homOfLE (le_sup_left : U ≤ U ⊔ V))
    let g₂ := F.map (homOfLE (le_sup_right : V ≤ U ⊔ V))
    (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by
        rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp,
          show (homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ homOfLE (le_sup_left : U ≤ U ⊔ V)) =
            homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ homOfLE (le_sup_right : V ≤ U ⊔ V) from
            Subsingleton.elim _ _, add_neg_cancel])).ShortExact := by
  let F := borelMooreCochainChainFunctor X k
  let f₁ := F.map (homOfLE (inf_le_left : U ⊓ V ≤ U))
  let f₂ := F.map (homOfLE (inf_le_right : U ⊓ V ≤ V))
  let g₁ := F.map (homOfLE (le_sup_left : U ≤ U ⊔ V))
  let g₂ := F.map (homOfLE (le_sup_right : V ≤ U ⊔ V))
  let S := ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp,
        show (homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ homOfLE (le_sup_left : U ≤ U ⊔ V)) =
          homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ homOfLE (le_sup_right : V ≤ U ⊔ V) from
          Subsingleton.elim _ _, add_neg_cancel])
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  have hInt := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (mayerVietorisIntCochainShortComplex_shortExact X k U V) (-i)
  let evDn := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℤ) i
  let evUp := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) (-i)
  let T := natCochainToIntChain k
  let extF := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k)
  let CU := (borelMooreCochainFunctor X k).obj U
  let CV := (borelMooreCochainFunctor X k).obj V
  let eUp : (extF.obj (CU ⊞ CV)).X (-i) ≅ (extF.obj CU).X (-i) ⊞ (extF.obj CV).X (-i) :=
    additiveMapBiprod (extF ⋙ evUp) CU CV
  let eDn : (T.obj CU ⊞ T.obj CV).X i ≅ (T.obj CU).X i ⊞ (T.obj CV).X i :=
    additiveMapBiprod evDn (T.obj CU) (T.obj CV)
  let eMid : (extF.obj (CU ⊞ CV)).X (-i) ≅ (T.obj CU ⊞ T.obj CV).X i :=
    eUp ≪≫ eDn.symm
  have hIso : (mayerVietorisIntCochainShortComplex X k U V).map evUp ≅ S.map evDn :=
    ShortComplex.isoMk (Iso.refl _) eMid (Iso.refl _)
      (by
        change 𝟙 _ ≫ evDn.map S.f = evUp.map (extF.map (mayerVietorisCochainShortComplex X k U V).f) ≫ eMid.hom
        rw [Category.id_comp]
        apply (cancel_mono eDn.hom).1
        rw [Category.assoc, show eMid.hom ≫ eDn.hom = eUp.hom by
          dsimp only [eMid]; rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]]
        apply biprod.hom_ext
        · have h1 : eDn.hom ≫ biprod.fst (X := (T.obj CU).X i) (Y := (T.obj CV).X i) =
              evDn.map (biprod.fst (X := T.obj CU) (Y := T.obj CV)) :=
            biprod.lift_fst _ _
          have h2 : eUp.hom ≫ biprod.fst (X := (extF.obj CU).X (-i)) (Y := (extF.obj CV).X (-i)) =
              (extF ⋙ evUp).map (biprod.fst (X := CU) (Y := CV)) :=
            biprod.lift_fst _ _
          have hL : (evDn.map S.f ≫ eDn.hom) ≫ biprod.fst = evDn.map f₁ := by
            rw [Category.assoc, h1, ← evDn.map_comp]
            exact congrArg evDn.map (biprod.lift_fst _ _)
          have hR : ((extF ⋙ evUp).map (mayerVietorisCochainShortComplex X k U V).f ≫ eUp.hom) ≫
              biprod.fst = (extF ⋙ evUp).map ((borelMooreCochainFunctor X k).map
                (homOfLE (inf_le_left : U ⊓ V ≤ U))) := by
            rw [Category.assoc, h2, ← (extF ⋙ evUp).map_comp]
            exact congrArg (extF ⋙ evUp).map (biprod.lift_fst _ _)
          exact hL.trans hR.symm
        · have h1 : eDn.hom ≫ biprod.snd (X := (T.obj CU).X i) (Y := (T.obj CV).X i) =
              evDn.map (biprod.snd (X := T.obj CU) (Y := T.obj CV)) :=
            biprod.lift_snd _ _
          have h2 : eUp.hom ≫ biprod.snd (X := (extF.obj CU).X (-i)) (Y := (extF.obj CV).X (-i)) =
              (extF ⋙ evUp).map (biprod.snd (X := CU) (Y := CV)) :=
            biprod.lift_snd _ _
          have hL : (evDn.map S.f ≫ eDn.hom) ≫ biprod.snd = -evDn.map f₂ := by
            rw [Category.assoc, h1, ← evDn.map_comp]
            exact (congrArg evDn.map (biprod.lift_snd _ _)).trans evDn.map_neg
          have hR : ((extF ⋙ evUp).map (mayerVietorisCochainShortComplex X k U V).f ≫ eUp.hom) ≫
              biprod.snd = -(extF ⋙ evUp).map ((borelMooreCochainFunctor X k).map
                (homOfLE (inf_le_right : U ⊓ V ≤ V))) := by
            rw [Category.assoc, h2, ← (extF ⋙ evUp).map_comp]
            exact (congrArg (extF ⋙ evUp).map (biprod.lift_snd _ _)).trans (extF ⋙ evUp).map_neg
          exact hL.trans hR.symm)
      (by
        change eMid.hom ≫ evDn.map S.g = evUp.map (extF.map (mayerVietorisCochainShortComplex X k U V).g) ≫ 𝟙 _
        rw [Category.comp_id]
        apply (cancel_epi eUp.inv).1
        rw [← Category.assoc, show eUp.inv ≫ eMid.hom = eDn.inv by
          dsimp only [eMid]; rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]]
        apply biprod.hom_ext'
        · have h1 : biprod.inl (X := (T.obj CU).X i) (Y := (T.obj CV).X i) ≫ eDn.inv =
              evDn.map (biprod.inl (X := T.obj CU) (Y := T.obj CV)) :=
            biprod.inl_desc _ _
          have h2 : biprod.inl (X := (extF.obj CU).X (-i)) (Y := (extF.obj CV).X (-i)) ≫ eUp.inv =
              (extF ⋙ evUp).map (biprod.inl (X := CU) (Y := CV)) :=
            biprod.inl_desc _ _
          have hL : biprod.inl ≫ eDn.inv ≫ evDn.map S.g = evDn.map g₁ := by
            rw [← Category.assoc, h1, ← evDn.map_comp]
            exact congrArg evDn.map (biprod.inl_desc _ _)
          have hR : biprod.inl ≫ eUp.inv ≫
              (extF ⋙ evUp).map (mayerVietorisCochainShortComplex X k U V).g =
              (extF ⋙ evUp).map ((borelMooreCochainFunctor X k).map
                (homOfLE (le_sup_left : U ≤ U ⊔ V))) := by
            rw [← Category.assoc, h2, ← (extF ⋙ evUp).map_comp]
            exact congrArg (extF ⋙ evUp).map (biprod.inl_desc _ _)
          exact hL.trans hR.symm
        · have h1 : biprod.inr (X := (T.obj CU).X i) (Y := (T.obj CV).X i) ≫ eDn.inv =
              evDn.map (biprod.inr (X := T.obj CU) (Y := T.obj CV)) :=
            biprod.inr_desc _ _
          have h2 : biprod.inr (X := (extF.obj CU).X (-i)) (Y := (extF.obj CV).X (-i)) ≫ eUp.inv =
              (extF ⋙ evUp).map (biprod.inr (X := CU) (Y := CV)) :=
            biprod.inr_desc _ _
          have hL : biprod.inr ≫ eDn.inv ≫ evDn.map S.g = evDn.map g₂ := by
            rw [← Category.assoc, h1, ← evDn.map_comp]
            exact congrArg evDn.map (biprod.inr_desc _ _)
          have hR : biprod.inr ≫ eUp.inv ≫
              (extF ⋙ evUp).map (mayerVietorisCochainShortComplex X k U V).g =
              (extF ⋙ evUp).map ((borelMooreCochainFunctor X k).map
                (homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
            rw [← Category.assoc, h2, ← (extF ⋙ evUp).map_comp]
            exact congrArg (extF ⋙ evUp).map (biprod.inr_desc _ _)
          exact hL.trans hR.symm)
  exact ShortComplex.shortExact_of_iso hIso hInt

/-- **Binary Mayer–Vietoris pushout square for `C(U)` in `ModCat k`**:
for every space `X`, field `k`, and opens `U, V : Opens X`, the binary square
`C(U ⊓ V) → C(U), C(V) → C(U ⊔ V)` is a pushout square in `ModCat k`. -/
theorem isPushoutSquare_borelMooreCochainSquare (U V : Opens X) :
    IsPushoutSquare (borelMooreCochainSquare X k U V) :=
  isPushoutSquare_modCatSquare_of_shortExact _ _ _ _ _
    (mayerVietorisCochainChainShortComplex_shortExact X k U V)

/-- **Binary Mayer–Vietoris pullback square for `C(U)` in `ModCat k`**. -/
theorem isPullbackSquare_borelMooreCochainSquare (U V : Opens X) :
    IsPullbackSquare (borelMooreCochainSquare X k U V) :=
  isPullbackSquare_modCatSquare_of_shortExact _ _ _ _ _
    (mayerVietorisCochainChainShortComplex_shortExact X k U V)

/-- `C(⊥)` is an initial object of `ModCat k`. -/
theorem isInitial_borelMooreCochainChain_bot :
    LeanFormalizations.Quasicategories.IsInitial (ModCat k)
      (modCatVertex ((borelMooreCochainChainFunctor X k).obj ⊥)) :=
  isInitial_of_isZero ((natCochainToIntChain k).map_isZero (borelMooreCochain_bot_isZero X k))

/-- `C(⊥)` is a final object of `ModCat k`. -/
theorem isFinal_borelMooreCochainChain_bot :
    LeanFormalizations.Quasicategories.IsFinal (ModCat k)
      (modCatVertex ((borelMooreCochainChainFunctor X k).obj ⊥)) :=
  isFinal_of_isZero ((natCochainToIntChain k).map_isZero (borelMooreCochain_bot_isZero X k))

/-- Binary Mayer–Vietoris square of the Borel–Moore homology complex `borelMooreFunctor X k` in
`ModCat k`:
```
H_BM(U ⊔ V) ──▶ H_BM(U)
     │             │
     ▼             ▼
  H_BM(V)   ──▶ H_BM(U ⊓ V)
``` -/
def borelMooreSquare (U V : Opens X) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ModCat k :=
  let F := borelMooreFunctor X k
  modCatSquare
    (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
    (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
    (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
    (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)
    (by rw [← F.map_comp, ← F.map_comp]; exact congrArg F.map (Subsingleton.elim _ _))

/-- Sign-adjusted short exactness of `0 → H_BM(U ⊔ V) --(r₁, -r₂)--> H_BM(U) ⊞ H_BM(V) --(r₃, r₄)--> H_BM(U ⊓ V) → 0`
(obtained by conjugating the second summand by `-𝟙` from `mayerVietorisBorelMooreShortComplex`). -/
private theorem borelMooreSquare_shortExact (U V : Opens X) :
    let F := borelMooreFunctor X k
    let f₁ := F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op
    let f₂ := F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op
    let g₁ := F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    let g₂ := F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    (ShortComplex.mk (biprod.lift f₁ (-f₂)) (biprod.desc g₁ g₂)
      (by
        rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp,
          show (homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_left : U ⊓ V ≤ U)).op =
            (homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_right : U ⊓ V ≤ V)).op from
            Subsingleton.elim _ _, add_neg_cancel])).ShortExact := by
  let F := borelMooreFunctor X k
  let eNeg : borelMooreComplex X k V ≅ borelMooreComplex X k V :=
    { hom := -𝟙 (borelMooreComplex X k V)
      inv := -𝟙 (borelMooreComplex X k V)
      hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
      inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp] }
  let eMid : borelMooreComplex X k U ⊞ borelMooreComplex X k V ≅
      borelMooreComplex X k U ⊞ borelMooreComplex X k V :=
    biprod.mapIso (Iso.refl _) eNeg
  have hIso : mayerVietorisBorelMooreShortComplex X k U V ≅
      ShortComplex.mk
        (biprod.lift (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
          (-(F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)))
        (biprod.desc (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
          (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
        (by
          rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp,
            show (homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_left : U ⊓ V ≤ U)).op =
              (homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫ (homOfLE (inf_le_right : U ⊓ V ≤ V)).op from
              Subsingleton.elim _ _, add_neg_cancel]) :=
    ShortComplex.isoMk (Iso.refl _) eMid (Iso.refl _)
      (by
        apply biprod.hom_ext
        · simp [mayerVietorisBorelMooreShortComplex, eMid, F]
        · simp [mayerVietorisBorelMooreShortComplex, eMid, eNeg, F])
      (by
        apply biprod.hom_ext'
        · simp [mayerVietorisBorelMooreShortComplex, eMid, F]
        · simp [mayerVietorisBorelMooreShortComplex, eMid, eNeg, F])
  exact ShortComplex.shortExact_of_iso hIso (mayerVietorisBorelMooreShortComplex_shortExact X k U V)

/-- **Binary Mayer–Vietoris pullback square for `H_BM(U)` in `ModCat k`**:
for every space `X`, field `k`, and opens `U, V : Opens X`, the binary restriction square
`H_BM(U ⊔ V) → H_BM(U), H_BM(V) → H_BM(U ⊓ V)` is a pullback square in `ModCat k`. -/
theorem isPullbackSquare_borelMooreSquare (U V : Opens X) :
    IsPullbackSquare (borelMooreSquare X k U V) :=
  isPullbackSquare_modCatSquare_of_shortExact _ _ _ _ _ (borelMooreSquare_shortExact X k U V)

/-- **Binary Mayer–Vietoris pushout square for `H_BM(U)` in `ModCat k`**. -/
theorem isPushoutSquare_borelMooreSquare (U V : Opens X) :
    IsPushoutSquare (borelMooreSquare X k U V) :=
  isPushoutSquare_modCatSquare_of_shortExact _ _ _ _ _ (borelMooreSquare_shortExact X k U V)

/-- **Opposite pushout form**: the opposite of `borelMooreSquare X k U V` is a pushout square in
`(ModCat k).op`. -/
theorem isPushoutSquare_borelMooreSquare_op (U V : Opens X) :
    IsPushoutSquare (squareOpIso.inv ≫ SSet.opFunctor.map (borelMooreSquare X k U V)) :=
  (isPullbackSquare_iff_isPushoutSquare_op (borelMooreSquare X k U V)).1
    (isPullbackSquare_borelMooreSquare X k U V)

/-- `H_BM(⊥)` is an initial object of `ModCat k`. -/
theorem isInitial_borelMooreComplex_bot :
    LeanFormalizations.Quasicategories.IsInitial (ModCat k)
      (modCatVertex (borelMooreComplex X k ⊥)) :=
  isInitial_of_isZero (borelMooreComplex_bot_isZero X k)

/-- Covariant inclusion of the binary square `U ⊓ V ≤ U, V ≤ U ⊔ V` into `AsSmall (Opens X)`. -/
def opensSquareFunctor (U V : Opens X) : SquarePoset.{u + 1} ⥤ AsSmall.{u + 1} (Opens X) :=
  squareDiagram
    (AsSmall.up.map (homOfLE (inf_le_left : U ⊓ V ≤ U)))
    (AsSmall.up.map (homOfLE (inf_le_right : U ⊓ V ≤ V)))
    (AsSmall.up.map (homOfLE (le_sup_left : U ≤ U ⊔ V)))
    (AsSmall.up.map (homOfLE (le_sup_right : V ≤ U ⊔ V)))
    (by rw [← AsSmall.up.map_comp, ← AsSmall.up.map_comp]; exact congrArg AsSmall.up.map (Subsingleton.elim _ _))

/-- Contravariant inclusion of the binary square `op (U ⊔ V) → op U, op V → op (U ⊓ V)` into
`AsSmall (Opens X)ᵒᵖ`. -/
def opensOpSquareFunctor (U V : Opens X) : SquarePoset.{u + 1} ⥤ AsSmall.{u + 1} (Opens X)ᵒᵖ :=
  squareDiagram
    (AsSmall.up.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
    (AsSmall.up.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
    (AsSmall.up.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
    (AsSmall.up.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)
    (by rw [← AsSmall.up.map_comp, ← AsSmall.up.map_comp]; exact congrArg AsSmall.up.map (Subsingleton.elim _ _))

private theorem squareDiagram_comp_functor.{v₁, v₂, v₃, v₄}
    {C : Type v₁} [Category.{v₂} C] {D : Type v₃} [Category.{v₄} D]
    {A B₁ B₂ E : C} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ E) (g₂ : B₂ ⟶ E)
    (w : f₁ ≫ g₁ = f₂ ≫ g₂) (F : C ⥤ D) :
    squareDiagram f₁ f₂ g₁ g₂ w ⋙ F =
      squareDiagram (F.map f₁) (F.map f₂) (F.map g₁) (F.map g₂)
        (by rw [← F.map_comp, ← F.map_comp, w]) := by
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun x y h ↦ ?_)
  · rcases p with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> rfl
  · rcases x with ⟨⟨a, b⟩⟩; rcases y with ⟨⟨c, d⟩⟩
    have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom h)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals
      first
      | (exfalso; simp_all; done)
      | (simp [squareDiagram]; done)
      | (simp [squareDiagram]; exact F.map_id _)

/-- `borelMooreCochainSquare X k U V` is the restriction of
`ordinaryToModCat (AsSmall.down ⋙ borelMooreCochainChainFunctor X k)` along
`opensSquareFunctor X U V`. -/
theorem borelMooreCochainSquare_eq_nerveMap_comp_ordinaryToModCat (U V : Opens X) :
    borelMooreCochainSquare X k U V =
      squareIsoNerve.hom ≫ nerveMap (opensSquareFunctor X U V) ≫
        ordinaryToModCat (AsSmall.down ⋙ borelMooreCochainChainFunctor X k) := by
  rw [nerveMap_comp_ordinaryToModCat]
  dsimp only [borelMooreCochainSquare, modCatSquare, opensSquareFunctor]
  rw [squareDiagram_comp_functor]
  rfl

/-- `borelMooreSquare X k U V` is the restriction of
`ordinaryToModCat (AsSmall.down ⋙ borelMooreFunctor X k)` along `opensOpSquareFunctor X U V`. -/
theorem borelMooreSquare_eq_nerveMap_comp_ordinaryToModCat (U V : Opens X) :
    borelMooreSquare X k U V =
      squareIsoNerve.hom ≫ nerveMap (opensOpSquareFunctor X U V) ≫
        ordinaryToModCat (AsSmall.down ⋙ borelMooreFunctor X k) := by
  rw [nerveMap_comp_ordinaryToModCat]
  dsimp only [borelMooreSquare, modCatSquare, opensOpSquareFunctor]
  rw [squareDiagram_comp_functor]
  rfl

end BorelMooreModCatAPI

end ModCatSquares

end

end HigherToposTheory.BorelMooreMayerVietoris
