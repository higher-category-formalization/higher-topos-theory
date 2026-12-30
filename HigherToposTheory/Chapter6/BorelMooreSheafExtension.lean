module

public import HigherToposTheory.Chapter6.BorelMooreMayerVietoris
public import HigherToposTheory.Chapter6.BorelMooreFilteredDescent
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.SheafLimitEquivalence
public import HigherToposTheory.Chapter7.SheafTopos
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.BorelMooreMayerVietoris
import all HigherToposTheory.Chapter6.BorelMooreFilteredDescent
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.SheafLimitEquivalence
import all HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.HomComplexConeFiber
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.StrictKanLimitCones
import HigherToposTheory.Chapter5.StrictKanProductCones
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.StrictCoproducts
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter7.SkyscraperSheaves
import Mathlib.Algebra.Field.ULift

/-!
# Borel–Moore Sheaf Extension and Completion of HTT Counterexample 6.5.4.8

This module completes **Unit C (`6548-C`)** and unconditionally closes
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704)
(April 9, 2017 PDF, printed pp. 685–686):

1. **Small limits in `ModCat k` and small colimits in `(ModCat k).op`**:
   - Pullbacks in `ModCat k` (`admitsPullbacks_modCat`) via mapping-path replacement and Unit A's
     `isPullbackSquare_modCatSquare_of_shortExact`.
   - `u`-small products in `ModCat k` (`isLimitDiagram_piChainComplexCone`,
     `admitsSmallProducts_modCat`) via `piChainComplex` and Unit B's `isLimitDiagram_modCat_of_forall_isHomotopyLimit`.
   - All `u`-small limits in `ModCat k` (`admitsSmallLimits_modCat`) and all `u`-small colimits
     in `(ModCat k).op` (`admitsSmallColimits_modCat_op`) via the dual of HTT Proposition 4.4.2.6.
2. **Unconditional covering-sieve sheaf descent for `borelMoorePresheaf X k`**:
   - Finite-subfamily induction (`isLimitDiagram_posetCone_of_finCover`,
     `isLimitDiagram_posetCone_sieve_iff_finSup`) from Unit A's binary Mayer–Vietoris square.
   - Directed-union descent (`isLimitDiagram_posetCone_of_directed`) wired directly from Unit B's
     `BorelMooreFilteredDescent.isLimitDiagram_borelMoore_filtered`.
   - Unconditional sheaf descent `isSheaf_borelMoorePresheaf : IsSheaf (borelMoorePresheaf X k)`
     for every compact Hausdorff space `X` and field `k`.
3. **Universal colimit-preserving sheaf extension (`exists_colimitPreserving_sheafExtension`)**:
   - Combines HTT Theorem 5.1.5.6 (`PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction`),
     HTT Remark 7.3.3.3 (`SheafLimitEquivalence`), and sheafification localization
     (`PresheafLocalization`) to extend any `D.op`-valued sheaf `F` on `Opens (ULift X)` (for any
     quasicategory `D` admitting `u`-small colimits) to a small-colimit-preserving functor
     `φ : Shv(ULift X) ⟶ D` agreeing with `F^op` on representable open sheaves `smallReprOpen U'`.
4. **Representables, coproducts of chart sheaves, and final-base limit cones**:
   - `isFinal_setSheavesInclusion_smallReprOpen_top`, `isFinal_limitConeApex_of_forall_isFinal`,
     and `exists_coproductDiagram_setSheavesInclusion_reprs` identifying set-sheaf coproducts of
     representable open sheaves with `∞`-categorical coproducts in `Shv(ULift X)`.
5. **Unconditional HTT Counterexample 6.5.4.8 assembly**:
   - `exists_borelMooreSheafExtension_hilbertCube`: for every field `k : Type u`, a
     `u`-small-colimit-preserving functor `φ : Shv(QSpace.{u}) ⟶ (ModCat k).op` sending
     representable open sheaves to `H_BM(U')^op`, final objects to `H_BM(Q)^op`, and every
     hypercovering term `hilbertCubeHypercover(d)` to a final object of `ModCat k`.
   - `not_isFinal_realization_hilbertCubeHypercover`: no geometric realization of
     `hilbertCubeHypercover.{u}` has a final augmentation vertex.
   - `not_isEffectiveHypercovering_hilbertCubeHypercover`: `hilbertCubeHypercover.{u}` is a
     non-effective hypercovering of `Shv(QSpace.{u})`.
   - `hypercompletion_sheavesOfSpace_qSpace_ne_top` and `htt_6_5_4_8`: `Shv(QSpace.{u})` is NOT
     hypercomplete, witnessed directly by `hilbertCubeHypercover.{u}`.

## Attribution

The mathematical route follows `@Yonoha`'s ordinary covering-descent handoff on Hub `#3644`:
- Covering-sieve reduction, field dual, and HTT 5.1.5.6 / 7.3.3.2 sheaf extension:
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206`
- Binary and directed algebraic controls:
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open EnrichedCategory HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.ChainComplexMappingGroups
open HigherToposTheory.ChainComplexMappingComposition
open HigherToposTheory.BorelMooreHypercoverCounterexample
open HigherToposTheory.BorelMooreMayerVietoris
open scoped Simplicial ZeroObject Classical CategoryTheory.Prod

namespace HigherToposTheory.BorelMooreSheafExtension

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Small Limits in `ModCat k` and Small Colimits in `(ModCat k).op` -/

section ModCatSmallLimits

variable (k : Type u) [Field k]

/-! #### 1a. Mapping path complex and pullbacks in `ModCat k` -/

/-- The contractible mapping path complex `Path(C)` of a chain complex `C` of `k`-vector spaces:
`(pathComplex C).X i = C.X i × C.X (i + 1)` with differential
`d (x, y) = (C.d i (i - 1) x, x - C.d (i + 1) i y)`. -/
private def pathComplex (C : ChainComplex (ModuleCat.{u} k) ℤ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X i := ModuleCat.of k (C.X i × C.X (i + 1))
  d i j :=
    if h : j + 1 = i then
      ModuleCat.ofHom
        { toFun := fun v ↦
            ((C.d i j).hom v.1,
              (eqToHom (congrArg C.X h.symm)).hom (v.1 - (C.d (i + 1) i).hom v.2))
          map_add' := fun u v ↦ by
            ext <;> simp [sub_add_sub_comm]
          map_smul' := fun c v ↦ by
            ext <;> simp [smul_sub] }
    else 0
  shape i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    simp [hij]
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    subst hij hjl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [↓reduceDIte, eqToHom_refl, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_apply]
    ext
    · exact ConcreteCategory.congr_hom (C.d_comp_d (l + 1 + 1) (l + 1) l) v.1
    · change (C.d (l + 1 + 1) (l + 1)).hom v.1 -
          (C.d (l + 1 + 1) (l + 1)).hom (v.1 - (C.d (l + 1 + 1 + 1) (l + 1 + 1)).hom v.2) = 0
      rw [map_sub, sub_sub_cancel]
      exact ConcreteCategory.congr_hom (C.d_comp_d (l + 1 + 1 + 1) (l + 1 + 1) (l + 1)) v.2

/-- The degreewise split-surjective chain map `pathComplex C ⟶ C`, `(x, y) ↦ x`. -/
private def pathComplexEval (C : ChainComplex (ModuleCat.{u} k) ℤ) :
    pathComplex k C ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.fst k (C.X i) (C.X (i + 1)))
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    simp [pathComplex]

/-- Explicit contracting homotopy `Homotopy (𝟙 (pathComplex k C)) 0` via `(x, y) ↦ (y, 0)`. -/
private def pathComplexContractingHomotopy (C : ChainComplex (ModuleCat.{u} k) ℤ) :
    Homotopy (𝟙 (pathComplex k C)) 0 where
  hom i j :=
    if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun v ↦ ((eqToHom (congrArg C.X h)).hom v.2, 0)
          map_add' := fun u v ↦ by ext <;> simp
          map_smul' := fun c v ↦ by ext <;> simp }
    else 0
  zero i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    simp [hij]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel]),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    have h1 : (i - 1) + 1 = i := by omega
    change v =
      ((if h : (i - 1) + 1 = i then _ else 0) :
          (pathComplex k C).X (i - 1) ⟶ (pathComplex k C).X i).hom
        (((pathComplex k C).d i (i - 1)).hom v) +
      (((pathComplex k C).d (i + 1) i).hom
        (((if h : i + 1 = i + 1 then _ else 0) :
            (pathComplex k C).X i ⟶ (pathComplex k C).X (i + 1)).hom v)) + 0
    simp only [add_zero, h1, ↓reduceDIte, pathComplex, eqToHom_refl,
      ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    have hcast : ∀ (m : ℤ) (hm : m + 1 = i) (x : C.X i),
        (eqToHom (congrArg C.X hm)).hom ((eqToHom (congrArg C.X hm.symm)).hom x) = x := by
      rintro m rfl x; rfl
    ext
    · change v.1 = (eqToHom (congrArg C.X h1)).hom
          ((eqToHom (congrArg C.X h1.symm)).hom (v.1 - (C.d (i + 1) i).hom v.2)) +
        (C.d (i + 1) i).hom v.2
      rw [hcast (i - 1) h1, sub_add_cancel]
    · change v.2 = 0 + (v.2 - (C.d (i + 1 + 1) (i + 1)).hom 0)
      rw [map_zero, sub_zero, zero_add]

/-- Degreewise split surjectivity of `biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂`. -/
private theorem epi_pathReplacedDesc {B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) :
    Epi (biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂) := by
  refine ⟨fun {Z} h₁ h₂ heq ↦ ?_⟩
  apply HomologicalComplex.hom_ext; intro i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  let p : ((B₁ ⊞ pathComplex k C) ⊞ B₂).X i :=
    (((biprod.inr (X := B₁) (Y := pathComplex k C) ≫
      biprod.inl (X := B₁ ⊞ pathComplex k C) (Y := B₂)).f i).hom) (c, 0)
  have hp : (((biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂).f i).hom) p = c := by
    change (((biprod.inr ≫ biprod.inl ≫ biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂).f i).hom)
        (c, 0) = c
    rw [biprod.inl_desc, biprod.inr_desc]
    rfl
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom heq i) p
  change (h₁.f i).hom (((biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂).f i).hom p) =
    (h₂.f i).hom (((biprod.desc (biprod.desc g₁ (pathComplexEval k C)) g₂).f i).hom p) at h1
  rwa [hp] at h1

/-- Index of a vertex in `CospanPoset` (`0` for `(1,0)`, `1` for `(0,1)`, `2` for `(1,1)`). -/
private def cospanPosetIdx (p : CospanPoset.{u + 1}) : Fin 3 :=
  if p.down.1 = (1, 0) then 0
  else if p.down.1 = (0, 1) then 1
  else 2

/-- Explicit cospan functor `CospanPoset.{u + 1} ⥤ ChainComplex (ModuleCat.{u} k) ℤ`. -/
private def cospanChainFunctor {B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) :
    CospanPoset.{u + 1} ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj p :=
    match cospanPosetIdx p with
    | 0 => B₁
    | 1 => B₂
    | 2 => C
  map {x y} h := by
    have hle : x.down.1 ≤ y.down.1 := ULift.up_le.1 (leOfHom h)
    have hcases : ∀ (p : CospanPoset.{u + 1}),
        (cospanPosetIdx p = 0 → p.down.1 = (1, 0)) ∧
        (cospanPosetIdx p = 1 → p.down.1 = (0, 1)) ∧
        (cospanPosetIdx p = 2 → p.down.1 = (1, 1)) := fun p ↦ by
      rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
      fin_cases a <;> fin_cases b
      · exact (hp rfl).elim
      · refine ⟨fun h0 ↦ by simp [cospanPosetIdx] at h0, fun _ ↦ rfl,
          fun h2 ↦ by simp [cospanPosetIdx] at h2⟩
      · refine ⟨fun _ ↦ rfl, fun h1 ↦ by simp [cospanPosetIdx] at h1,
          fun h2 ↦ by simp [cospanPosetIdx] at h2⟩
      · refine ⟨fun h0 ↦ by simp [cospanPosetIdx] at h0,
          fun h1 ↦ by simp [cospanPosetIdx] at h1, fun _ ↦ rfl⟩
    generalize hx : cospanPosetIdx x = ix
    generalize hy : cospanPosetIdx y = iy
    match ix, iy with
    | 0, 0 => exact 𝟙 B₁
    | 0, 1 =>
        have hxv := (hcases x).1 hx; have hyv := (hcases y).2.1 hy
        rw [hxv, hyv] at hle; exact absurd hle (by decide)
    | 0, 2 => exact g₁
    | 1, 0 =>
        have hxv := (hcases x).2.1 hx; have hyv := (hcases y).1 hy
        rw [hxv, hyv] at hle; exact absurd hle (by decide)
    | 1, 1 => exact 𝟙 B₂
    | 1, 2 => exact g₂
    | 2, 0 =>
        have hxv := (hcases x).2.2 hx; have hyv := (hcases y).1 hy
        rw [hxv, hyv] at hle; exact absurd hle (by decide)
    | 2, 1 =>
        have hxv := (hcases x).2.2 hx; have hyv := (hcases y).2.1 hy
        rw [hxv, hyv] at hle; exact absurd hle (by decide)
    | 2, 2 => exact 𝟙 C
  map_id x := by
    rcases x with ⟨⟨⟨a, b⟩, hx⟩⟩
    fin_cases a <;> fin_cases b
    · exact (hx rfl).elim
    · rfl
    · rfl
    · rfl
  map_comp {x y z} f g := by
    have h1 : x.down.1 ≤ y.down.1 := ULift.up_le.1 (leOfHom f)
    have h2 : y.down.1 ≤ z.down.1 := ULift.up_le.1 (leOfHom g)
    rcases x with ⟨⟨⟨a, b⟩, hx⟩⟩; rcases y with ⟨⟨⟨c, d⟩, hy⟩⟩; rcases z with ⟨⟨⟨e, m⟩, hz⟩⟩
    have h1' : (a, b) ≤ (c, d) := h1
    have h2' : (c, d) ≤ (e, m) := h2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases m
    all_goals
      first
      | exact (hx rfl).elim
      | exact (hy rfl).elim
      | exact (hz rfl).elim
      | exact absurd h1' (by decide)
      | exact absurd h2' (by decide)
      | exact (Category.id_comp _).symm

/-- Every morphism `g : (modCatEnrichedFunctor k).obj X ⟶ (modCatEnrichedFunctor k).obj Y` lifts
uniquely to an actual chain map `X ⟶ Y` in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
private def unliftModCatHom {X Y : ChainComplex (ModuleCat.{u} k) ℤ}
    (g : (modCatEnrichedFunctor k).obj X ⟶ (modCatEnrichedFunctor k).obj Y) : X ⟶ Y :=
  letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
  (eHomEquiv SSet.{u}).symm
    ((SSet.unitHomEquiv _).symm ((SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} g)).down))

private theorem modCatEnrichedFunctor_map_unliftModCatHom {X Y : ChainComplex (ModuleCat.{u} k) ℤ}
    (g : (modCatEnrichedFunctor k).obj X ⟶ (modCatEnrichedFunctor k).obj Y) :
    (modCatEnrichedFunctor k).map (unliftModCatHom k g) = g := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  apply (eHomEquiv SSet.{u + 1}).injective
  apply (SSet.unitHomEquiv _).injective
  apply ULift.ext
  change (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (unliftModCatHom k g))) =
    (SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} g)).down
  dsimp only [unliftModCatHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Applying `nerveMap F` to a 1-simplex `ComposableArrows.mk₁ f` yields `ComposableArrows.mk₁ (F.map f)`. -/
private theorem nerveMap_app_mk₁ {C₁ C₂ : Type (u + 1)} [SmallCategory C₁] [SmallCategory C₂]
    (F : C₁ ⥤ C₂) {x y : C₁} (f : x ⟶ y) :
    (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (F.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Every simplex of `nerve CospanPoset` factors through one of the two cospan legs. -/
private theorem cospanPoset_simplex_factors {n : SimplexCategoryᵒᵖ}
    (c₀ : (nerve CospanPoset.{u + 1}).obj n) :
    let v10 : CospanPoset.{u + 1} := ⟨⟨(1, 0), by decide⟩⟩
    let v01 : CospanPoset.{u + 1} := ⟨⟨(0, 1), by decide⟩⟩
    let v11 : CospanPoset.{u + 1} := ⟨⟨(1, 1), by decide⟩⟩
    let m₁ : v10 ⟶ v11 := homOfLE (ULift.up_le.2 (by decide))
    let m₂ : v01 ⟶ v11 := homOfLE (ULift.up_le.2 (by decide))
    ∃ (σ : n.unop ⟶ ⦋1⦌) (e : ComposableArrows CospanPoset.{u + 1} 1),
      (e = ComposableArrows.mk₁ m₁ ∨ e = ComposableArrows.mk₁ m₂) ∧
      (nerve CospanPoset.{u + 1}).map σ.op e = c₀ := by
  intro v10 v01 v11 m₁ m₂
  have hTri : ∀ p : CospanPoset.{u + 1}, p = v10 ∨ p = v01 ∨ p = v11 := by
    rintro ⟨⟨⟨a, b⟩, hne⟩⟩
    fin_cases a <;> fin_cases b <;> dsimp only at *
    · exact (hne rfl).elim
    · exact Or.inr (Or.inl (ULift.ext (Subtype.ext rfl)))
    · exact Or.inl (ULift.ext (Subtype.ext rfl))
    · exact Or.inr (Or.inr (ULift.ext (Subtype.ext rfl)))
  have hNot10_01 : ¬ (v10 ≤ v01) := by intro h; exact absurd (ULift.up_le.1 h) (by decide)
  have hNot01_10 : ¬ (v01 ≤ v10) := by intro h; exact absurd (ULift.up_le.1 h) (by decide)
  have hNot11_10 : ¬ (v11 ≤ v10) := by intro h; exact absurd (ULift.up_le.1 h) (by decide)
  have hNot11_01 : ¬ (v11 ≤ v01) := by intro h; exact absurd (ULift.up_le.1 h) (by decide)
  by_cases h10 : ∃ i, c₀.obj i = v10
  · let f : Fin (n.unop.len + 1) → Fin 2 := fun i ↦ if c₀.obj i = v10 then 0 else 1
    have hf : Monotone f := by
      intro i j hij
      have hle : c₀.obj i ≤ c₀.obj j := leOfHom (c₀.map (homOfLE hij))
      dsimp only [f]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Fin.zero_le _
      · rw [hj] at hle
        rcases hTri (c₀.obj i) with h | h | h
        · exact (hi h).elim
        · rw [h] at hle; exact (hNot01_10 hle).elim
        · rw [h] at hle; exact (hNot11_10 hle).elim
      · exact le_rfl
    refine ⟨SimplexCategory.Hom.mk ⟨f, hf⟩, ComposableArrows.mk₁ m₁, Or.inl rfl, ?_⟩
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change (ComposableArrows.mk₁ m₁).obj (f i) = c₀.obj i
    dsimp only [f]
    split_ifs with hi
    · exact hi.symm
    · obtain ⟨j, hj⟩ := h10
      rcases hTri (c₀.obj i) with h | h | h
      · exact (hi h).elim
      · exfalso
        by_cases hij : i ≤ j
        · have hle := leOfHom (c₀.map (homOfLE hij)); rw [h, hj] at hle; exact hNot01_10 hle
        · have hle := leOfHom (c₀.map (homOfLE (le_of_not_ge hij))); rw [h, hj] at hle; exact hNot10_01 hle
      · exact h.symm
  · let f : Fin (n.unop.len + 1) → Fin 2 := fun i ↦ if c₀.obj i = v01 then 0 else 1
    have hf : Monotone f := by
      intro i j hij
      have hle : c₀.obj i ≤ c₀.obj j := leOfHom (c₀.map (homOfLE hij))
      dsimp only [f]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Fin.zero_le _
      · rw [hj] at hle
        rcases hTri (c₀.obj i) with h | h | h
        · rw [h] at hle; exact (hNot10_01 hle).elim
        · exact (hi h).elim
        · rw [h] at hle; exact (hNot11_01 hle).elim
      · exact le_rfl
    refine ⟨SimplexCategory.Hom.mk ⟨f, hf⟩, ComposableArrows.mk₁ m₂, Or.inr rfl, ?_⟩
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change (ComposableArrows.mk₁ m₂).obj (f i) = c₀.obj i
    dsimp only [f]
    split_ifs with hi
    · exact hi.symm
    · rcases hTri (c₀.obj i) with h | h | h
      · exact (h10 ⟨i, h⟩).elim
      · exact (hi h).elim
      · exact h.symm

/-- Every cospan `p : Λ[2, 2] ⟶ ModCat k` is strictly of the form
`horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁ g₂)` for two actual chain
maps `g₁, g₂`. -/
private theorem exists_cospanChainFunctor_eq (p : (Λ[2, 2] : SSet.{u + 1}) ⟶ ModCat k) :
    ∃ (B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C),
      p = horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁ g₂) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let eIso := simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)
  let pN : nerve CospanPoset.{u + 1} ⟶ SimplicialNerve (ModCatEnriched k) :=
    horn22IsoNerveCospan.inv ≫ p ≫ eIso.inv
  let v10 : CospanPoset.{u + 1} := ⟨⟨(1, 0), by decide⟩⟩
  let v01 : CospanPoset.{u + 1} := ⟨⟨(0, 1), by decide⟩⟩
  let v11 : CospanPoset.{u + 1} := ⟨⟨(1, 1), by decide⟩⟩
  let m₁ : v10 ⟶ v11 := homOfLE (ULift.up_le.2 (by decide))
  let m₂ : v01 ⟶ v11 := homOfLE (ULift.up_le.2 (by decide))
  let s₁ : (SimplicialNerve (ModCatEnriched k)) _⦋1⦌ :=
    pN.app (op ⦋1⦌) (ComposableArrows.mk₁ m₁)
  let s₂ : (SimplicialNerve (ModCatEnriched k)) _⦋1⦌ :=
    pN.app (op ⦋1⦌) (ComposableArrows.mk₁ m₂)
  have hδ1 : (nerve CospanPoset.{u + 1}).map (SimplexCategory.δ (0 : Fin 2)).op
      (ComposableArrows.mk₁ m₁) = nerveVertex v11 := ComposableArrows.ext₀ rfl
  have hδ2 : (nerve CospanPoset.{u + 1}).map (SimplexCategory.δ (0 : Fin 2)).op
      (ComposableArrows.mk₁ m₂) = nerveVertex v11 := ComposableArrows.ext₀ rfl
  have hC1 : s₁.obj ⟨⟨1⟩⟩ = (pN.app (op ⦋0⦌) (nerveVertex v11)).obj ⟨⟨0⟩⟩ := by
    have h := (congrArg (fun x : (SimplicialNerve (ModCatEnriched k)) _⦋0⦌ ↦
      x.obj ⟨⟨0⟩⟩) (pN.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ m₁))).symm
    rwa [hδ1] at h
  have hC2 : s₂.obj ⟨⟨1⟩⟩ = (pN.app (op ⦋0⦌) (nerveVertex v11)).obj ⟨⟨0⟩⟩ := by
    have h := (congrArg (fun x : (SimplicialNerve (ModCatEnriched k)) _⦋0⦌ ↦
      x.obj ⟨⟨0⟩⟩) (pN.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ m₂))).symm
    rwa [hδ2] at h
  let B₁ : ChainComplex (ModuleCat.{u} k) ℤ := s₁.obj ⟨⟨0⟩⟩
  let B₂ : ChainComplex (ModuleCat.{u} k) ℤ := s₂.obj ⟨⟨0⟩⟩
  let C : ChainComplex (ModuleCat.{u} k) ℤ := (pN.app (op ⦋0⦌) (nerveVertex v11)).obj ⟨⟨0⟩⟩
  let g₁ : B₁ ⟶ C := unliftModCatHom k (X := B₁) (Y := C) (simplicialNerveEdgeHom s₁ ≫ eqToHom hC1)
  let g₂ : B₂ ⟶ C := unliftModCatHom k (X := B₂) (Y := C) (simplicialNerveEdgeHom s₂ ≫ eqToHom hC2)
  refine ⟨B₁, B₂, C, g₁, g₂, ?_⟩
  rw [← Iso.inv_comp_eq]
  apply (cancel_mono eIso.inv).1
  rw [Category.assoc]
  change pN = ordinaryToModCat (cospanChainFunctor k g₁ g₂) ≫ eIso.inv
  let qN : nerve CospanPoset.{u + 1} ⟶ SimplicialNerve (ModCatEnriched k) :=
    nerveMap (cospanChainFunctor k g₁ g₂ ⋙ modCatEnrichedFunctor k) ≫
      ordinaryToSimplicialNerve (ModCatEnriched k)
  have hOrd : ordinaryToModCat (cospanChainFunctor k g₁ g₂) ≫ eIso.inv = qN := by
    rw [ordinaryToModCat_eq_ordinaryToSimplicialNerve, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hOrd]
  have haux : ∀ (s : (SimplicialNerve (ModCatEnriched k)) _⦋1⦌)
      (C' : ModCatEnriched k) (h : s.obj ⟨⟨1⟩⟩ = C'),
      (ordinaryToSimplicialNerve (ModCatEnriched k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (simplicialNerveEdgeHom s ≫ eqToHom h)) = s := by
    rintro s _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact ordinaryToSimplicialNerve_simplicialNerveEdgeHom s
  have hEdge1 : qN.app (op ⦋1⦌) (ComposableArrows.mk₁ m₁) = s₁ := by
    have hm1 : (cospanChainFunctor k g₁ g₂ ⋙ modCatEnrichedFunctor k).map m₁ =
        simplicialNerveEdgeHom s₁ ≫ eqToHom hC1 :=
      modCatEnrichedFunctor_map_unliftModCatHom k _
    change (ordinaryToSimplicialNerve (ModCatEnriched k)).app (op ⦋1⦌)
      ((nerveMap (cospanChainFunctor k g₁ g₂ ⋙ modCatEnrichedFunctor k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ m₁)) = s₁
    rw [nerveMap_app_mk₁, hm1]
    exact haux s₁ C hC1
  have hEdge2 : qN.app (op ⦋1⦌) (ComposableArrows.mk₁ m₂) = s₂ := by
    have hm2 : (cospanChainFunctor k g₁ g₂ ⋙ modCatEnrichedFunctor k).map m₂ =
        simplicialNerveEdgeHom s₂ ≫ eqToHom hC2 :=
      modCatEnrichedFunctor_map_unliftModCatHom k _
    change (ordinaryToSimplicialNerve (ModCatEnriched k)).app (op ⦋1⦌)
      ((nerveMap (cospanChainFunctor k g₁ g₂ ⋙ modCatEnrichedFunctor k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ m₂)) = s₂
    rw [nerveMap_app_mk₁, hm2]
    exact haux s₂ C hC2
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro c
  obtain ⟨σ, e, he, hσ⟩ := cospanPoset_simplex_factors c
  rw [← hσ]
  have h1 := pN.naturality_apply σ.op e
  have h2 := qN.naturality_apply σ.op e
  change pN.app n ((nerve CospanPoset.{u + 1}).map σ.op e) =
    qN.app n ((nerve CospanPoset.{u + 1}).map σ.op e)
  rw [h1, h2]
  congr 1
  rcases he with rfl | rfl
  · exact hEdge1.symm
  · exact hEdge2.symm

/-- Dual of `exists_colimitDiagram_of_areHomotopic_base`: if two diagrams `d₀, d₁ : K ⟶ C` in a
quasicategory `C` are homotopic and `d₀` admits a limit diagram, then `d₁` admits a limit
diagram. -/
private theorem exists_limitDiagram_of_areHomotopic_base {K C : SSet.{u + 1}} [C.Quasicategory]
    {d₀ d₁ : K ⟶ C} (h : AreHomotopic d₀ d₁)
    (q₀ : simplicialLeftCone K ⟶ C) (hq₀_base : simplicialLeftConeDiagram.app K ≫ q₀ = d₀)
    (hq₀ : IsLimitDiagram q₀) :
    ∃ q₁ : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q₁ = d₁ ∧ IsLimitDiagram q₁ := by
  obtain ⟨H, hH₀, hH₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq d₀ d₁).1 h)
  let J : SSet.{u + 1} := SSet.coherentIso.{u + 1}
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ J)).app C ≫
      (pointIhomIsoLocal C).hom
  let H' : K ⟶ (ihom J).obj C := MonoidalClosed.curry ((β_ J K).hom ≫ H)
  have hEv (x : J _⦋0⦌) : H' ≫ ev x = CartesianMonoidalCategory.lift (𝟙 K) (SSet.const x) ≫ H := by
    change MonoidalClosed.curry ((β_ J K).hom ≫ H) ≫
      (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ J)).app C ≫
        (pointIhomIsoLocal C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIsoLocal]
    change CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ J K).hom ≫ H) ≫
        (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ J)).app C) = _
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, ← Category.assoc,
      ← Category.assoc]
    congr 1
  have hEv0 : H' ≫ ev SSet.coherentIso.x₀ = d₀ := (hEv SSet.coherentIso.x₀).trans hH₀
  have hEv1 : H' ≫ ev SSet.coherentIso.x₁ = d₁ := (hEv SSet.coherentIso.x₁).trans hH₁
  have hTriv : trivialKanFibrations (ev SSet.coherentIso.x₀) := by
    have : Mono (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J) :=
      (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun a b _ ↦ by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact Subsingleton.elim (α := Fin 1) _ _
    have hpre : (monomorphisms SSet.{u + 1}).rlp
        ((MonoidalClosed.pre (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J)).app C) :=
      (SSet.categoricalEquivalences_iff_rlp_monomorphisms_pre
        (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J)).1
        (coherentIso_endpoint_catEquiv SSet.coherentIso.x₀) C
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (monomorphisms SSet.{u + 1}).rlp.comp_mem _ _ hpre (MorphismProperty.of_isIso _ _)
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K) := by
    have hEq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K =
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u + 1})) K).hom ≫
          simplicialJoinBifunctor.map (initial.to (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 K) := by
      have hNat := HigherToposTheory.simplicialJoinInr_naturality
        (initial.to (Δ[0] : SSet.{u + 1})) (𝟙 K)
      rw [Category.id_comp] at hNat
      exact hNat.symm
    have : Mono (initial.to (Δ[0] : SSet.{u + 1})) :=
      (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x _ _ ↦ by
        let emptySSet : SSet.{u + 1} := (CategoryTheory.Functor.const _).obj PEmpty
        exact ((initial.to emptySSet).app d x).elim
    have : Mono (simplicialJoinBifunctor.map (initial.to (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 K)) :=
      simplicialJoin_map_mono _ _
    rw [hEq]
    infer_instance
  have hLift : HasLiftingProperty (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)
      (ev SSet.coherentIso.x₀) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv _ inferInstance
  let sq : CommSq H' (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K) (ev SSet.coherentIso.x₀) q₀ :=
    ⟨hEv0.trans hq₀_base.symm⟩
  let Q_cone : simplicialLeftCone K ⟶ (ihom J).obj C := sq.lift
  have hQ_base : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫ Q_cone = H' := sq.fac_left
  have hQ_0 : Q_cone ≫ ev SSet.coherentIso.x₀ = q₀ := sq.fac_right
  let q₁ : simplicialLeftCone K ⟶ C := Q_cone ≫ ev SSet.coherentIso.x₁
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_catEquiv x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have hQ_lim : IsLimitDiagram Q_cone :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (hEvCat SSet.coherentIso.x₀)) Q_cone).1 (hQ_0.symm ▸ hq₀)
  have hq₁_lim : IsLimitDiagram q₁ :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (hEvCat SSet.coherentIso.x₁)) Q_cone).2 hQ_lim
  refine ⟨q₁, ?_, hq₁_lim⟩
  dsimp only [q₁]
  rw [← Category.assoc]
  exact (congrArg (· ≫ ev SSet.coherentIso.x₁) hQ_base).trans hEv1

/-- Pure simplicial identity computing the endpoints of a curried homotopy `H : K ⊗ Δ[1] ⟶ C`. -/
private theorem functionSpace_curry_δ_eq {K C : SSet.{u + 1}} (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C)
    (i : Fin 2) (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (hv : stdSimplex.δ i = SSet.const v) :
    ((ihom K).obj C).δ i (SSet.yonedaEquiv (MonoidalClosed.curry H)) =
      functionSpaceVertexEquiv K C (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ H) := by
  let e0 : (𝟙_ SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 1}) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm (((ihom K).obj C).δ i (SSet.yonedaEquiv (MonoidalClosed.curry H))) =
      stdSimplex.δ i ≫ MonoidalClosed.curry H := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hR : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C
        (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ H)) =
      e0.inv ≫ MonoidalClosed.curry ((ρ_ K).hom ≫
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ H) := by
    simp only [functionSpaceVertexEquiv, e0, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply]
    rfl
  rw [hL, hR]
  have hUncurry_inj {A B D : SSet.{u + 1}} {u w : B ⟶ (ihom A).obj D}
      (h : MonoidalClosed.uncurry u = MonoidalClosed.uncurry w) : u = w :=
    (MonoidalClosed.curry_uncurry u).symm.trans ((congrArg MonoidalClosed.curry h).trans
      (MonoidalClosed.curry_uncurry w))
  apply hUncurry_inj
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hLift : (K ◁ stdSimplex.δ i) =
      (K ◁ e0.inv) ≫ (ρ_ K).hom ≫ CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, hv, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  rw [hLift, Category.assoc, Category.assoc]

/-- Canonical nerve product map `nerve J ⊗ Δ[1] ⟶ nerve (J × ULift (Fin 2))`. -/
private def nerveProdMap (J : Type (u + 1)) [SmallCategory J] :
    nerve J ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve (J × ULift.{u + 1} (Fin 2)) where
  app _ := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ (p.1.obj i, ULift.up (stdSimplex.objEquiv p.2 i))
      map := fun {a b} h ↦
        (p.1.map h, homOfLE (ULift.up_le.2 ((stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h))))
      map_id := fun i ↦ Prod.ext (p.1.map_id i) (Subsingleton.elim _ _)
      map_comp := fun f g ↦ Prod.ext (p.1.map_comp f g) (Subsingleton.elim _ _) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    apply Prod.ext
    · change p.1.map _ = 𝟙 _ ≫ p.1.map _ ≫ 𝟙 _; simp
    · exact Subsingleton.elim _ _

/-- Inclusion `ULift (Fin 2) ⥤ J × ULift (Fin 2)` at a fixed object `j : J`. -/
private def nerveProdIncl {J : Type (u + 1)} [SmallCategory J] (j : J) :
    ULift.{u + 1} (Fin 2) ⥤ J × ULift.{u + 1} (Fin 2) where
  obj i := (j, i)
  map f := (𝟙 j, f)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Category.id_comp _).symm rfl

/-- Pure nerve helper: lifting `(const j, 𝟙 Δ[1])` into `nerve (J × ULift (Fin 2))`. -/
private theorem nerve_prodMap_lift_const {J : Type (u + 1)} [SmallCategory J] (j : J) :
    CartesianMonoidalCategory.lift (SSet.const (nerveVertex j))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ nerveProdMap J =
      (stdSimplex.isoNerve.{u + 1} 1).hom ≫ nerveMap (nerveProdIncl j) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  change 𝟙 j = 𝟙 j ≫ 𝟙 j ≫ 𝟙 j
  rw [Category.id_comp, Category.comp_id]

/-- Chain homotopic maps induce equal morphisms in `h(SimplicialNerve (ModCatEnriched k))`. -/
private theorem homMk_simplicialNerveEdge_eq_of_homotopy_modCatEnriched
    {A B : ChainComplex (ModuleCat.{u} k) ℤ} {f g : A ⟶ B} (h : Homotopy f g) :
    SSet.HomotopyCategory.homMk (simplicialNerveEdge ((modCatEnrichedFunctor k).map f)) =
      SSet.HomotopyCategory.homMk (simplicialNerveEdge ((modCatEnrichedFunctor k).map g)) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have hπ := (homMk_simplicialNerveEdge_eq_iff f g).1 (homMk_simplicialNerveEdge_eq_of_homotopy h)
  let V (v : (A ⟶[SSet.{u}] B) _⦋0⦌) :
      (modCatEnrichedFunctor k).obj A ⟶ (modCatEnrichedFunctor k).obj B :=
    (modCatEnrichedFunctor k).map ((eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm v))
  have hV (v : (A ⟶[SSet.{u}] B) _⦋0⦌) :
      (eHomEquiv SSet.{u + 1} (V v)).app (op ⦋0⦌) PUnit.unit = ULift.up v := by
    apply ULift.ext
    change (eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm v))).app
      (op ⦋0⦌) PUnit.unit = v
    rw [Equiv.apply_symm_apply]
    exact (SSet.unitHomEquiv _).apply_symm_apply v
  have hV' (m : A ⟶ B) : V ((eHomEquiv SSet.{u} m).app (op ⦋0⦌) PUnit.unit) =
      (modCatEnrichedFunctor k).map m := by
    dsimp only [V]
    congr 1
    have h1 : (SSet.unitHomEquiv _).symm ((eHomEquiv SSet.{u} m).app (op ⦋0⦌) PUnit.unit) =
        eHomEquiv SSet.{u} m :=
      (SSet.unitHomEquiv _).symm_apply_apply (eHomEquiv SSet.{u} m)
    rw [h1, Equiv.symm_apply_apply]
  have := congrArg (π₀.lift (X := A ⟶[SSet.{u}] B)
    (fun v ↦ SSet.HomotopyCategory.homMk (simplicialNerveEdge (V v)))
    (fun v w e ↦ homMk_simplicialNerveEdge_eq_of_edge
      ((Edge.mk (X := (modCatEnrichedFunctor k).obj A ⟶[SSet.{u + 1}] (modCatEnrichedFunctor k).obj B)
        (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)).ofEq
        (hV v).symm (hV w).symm))) hπ
  refine Eq.trans ?_ (this.trans ?_)
  · exact congrArg (fun m ↦ SSet.HomotopyCategory.homMk (simplicialNerveEdge m)) (hV' f).symm
  · exact congrArg (fun m ↦ SSet.HomotopyCategory.homMk (simplicialNerveEdge m)) (hV' g)

/-- Evaluating `ordinaryToModCat F` on a `1`-simplex `ComposableArrows.mk₁ f` gives the image under
`simplicialNerveEnrichmentULiftIso.hom` of `simplicialNerveEdge ((modCatEnrichedFunctor k).map (F.map f))`. -/
private theorem ordinaryToModCat_app_mk₁_enriched
    {J : Type (u + 1)} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    {a b : J} (f : a ⟶ b) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    (ordinaryToModCat F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ((simplicialNerveEdge ((modCatEnrichedFunctor k).map (F.map f))).map
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom).edge := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  rw [ordinaryToModCat_eq_ordinaryToSimplicialNerve]
  exact congrArg (fun x ↦ (simplicialNerveEnrichmentULiftIso.{u, u + 1}
      (ChainComplex (ModuleCat.{u} k) ℤ)).hom.app (op ⦋1⦌)
      ((ordinaryToSimplicialNerve (ModCatEnriched k)).app (op ⦋1⦌) x))
    (nerveMap_app_mk₁ (F ⋙ modCatEnrichedFunctor k) f)

/-- Evaluation of a curried cylinder `H = nerveProdMap J ≫ ordinaryToModCat H_cat` at vertex
`nerveVertex j` gives the `1`-simplex `(ordinaryToModCat (nerveProdIncl j ⋙ H_cat)).app (op ⦋1⦌) (mk₁ m01)`. -/
private theorem evalAtVertex_curry_nerveProdMap_ordinaryToModCat
    {J : Type (u + 1)} [SmallCategory J]
    (H_cat : J × ULift.{u + 1} (Fin 2) ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (j : J) :
    let H : nerve J ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ModCat k := nerveProdMap J ≫ ordinaryToModCat H_cat
    let eMap : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (nerve J)).obj (ModCat k) := MonoidalClosed.curry H
    let m01 : (ULift.up (0 : Fin 2) : ULift.{u + 1} (Fin 2)) ⟶ ULift.up (1 : Fin 2) :=
      homOfLE (ULift.up_le.2 (Fin.zero_le (1 : Fin 2)))
    (evalAtVertex (nerveVertex j) (ModCat k)).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) =
      (ordinaryToModCat (nerveProdIncl j ⋙ H_cat)).app (op ⦋1⦌) (ComposableArrows.mk₁ m01) := by
  intro H eMap m01
  have hEv : eMap ≫ evalAtVertex (nerveVertex j) (ModCat k) =
      CartesianMonoidalCategory.lift (SSet.const (nerveVertex j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H := by
    rw [comp_evalAtVertex, MonoidalClosed.uncurry_curry]
  have hVal : (evalAtVertex (nerveVertex j) (ModCat k)).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveVertex j))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H) := by
    rw [← SSet.yonedaEquiv_comp, hEv]
  rw [hVal]
  dsimp only [H]
  rw [← Category.assoc, nerve_prodMap_lift_const j, Category.assoc, nerveMap_comp_ordinaryToModCat,
    SSet.yonedaEquiv_comp]
  have h01 : SSet.yonedaEquiv (stdSimplex.isoNerve.{u + 1} 1).hom = ComposableArrows.mk₁ m01 := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [h01]

/-- Any natural transformation `α : F ⟶ G` of `ChainComplex (ModuleCat.{u} k) ℤ`-valued functors
whose components are chain homotopy equivalences induces a homotopy
`AreHomotopic (ordinaryToModCat F) (ordinaryToModCat G)`. -/
private theorem areHomotopic_ordinaryToModCat_of_natTrans
    {J : Type (u + 1)} [SmallCategory J] {F G : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
    (α : F ⟶ G)
    (hα : ∀ j : J, ∃ (inv : G.obj j ⟶ F.obj j),
      Nonempty (Homotopy (α.app j ≫ inv) (𝟙 (F.obj j))) ∧
      Nonempty (Homotopy (inv ≫ α.app j) (𝟙 (G.obj j)))) :
    AreHomotopic (ordinaryToModCat F) (ordinaryToModCat G) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let H_cat : J × ULift.{u + 1} (Fin 2) ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
    { obj := fun p ↦ match p.2.down with
        | 0 => F.obj p.1
        | 1 => G.obj p.1
      map := fun {p q} f ↦
        match hp : p.2.down, hq : q.2.down with
        | 0, 0 => F.map f.1
        | 1, 1 => G.map f.1
        | 0, 1 => F.map f.1 ≫ α.app q.1
        | 1, 0 =>
            have hle : (1 : Fin 2) ≤ 0 := by
              have h : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
              rwa [hp, hq] at h
            absurd hle (by decide)
      map_id := fun p ↦ by
        rcases p with ⟨j, ⟨i⟩⟩
        fin_cases i
        · exact F.map_id j
        · exact G.map_id j
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨j₁, ⟨i₁⟩⟩; rcases q with ⟨j₂, ⟨i₂⟩⟩; rcases r with ⟨j₃, ⟨i₃⟩⟩
        have h1 : i₁ ≤ i₂ := ULift.up_le.1 (leOfHom f.2)
        have h2 : i₂ ≤ i₃ := ULift.up_le.1 (leOfHom g.2)
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
        · exact F.map_comp f.1 g.1
        · change F.map (f.1 ≫ g.1) ≫ α.app j₃ = F.map f.1 ≫ (F.map g.1 ≫ α.app j₃)
          rw [F.map_comp, Category.assoc]
        · exact absurd h2 (by decide)
        · change F.map (f.1 ≫ g.1) ≫ α.app j₃ = (F.map f.1 ≫ α.app j₂) ≫ G.map g.1
          rw [F.map_comp, Category.assoc, α.naturality, Category.assoc]
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · exact G.map_comp f.1 g.1 }
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let H : nerve J ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ModCat k :=
    nerveProdMap J ≫ ordinaryToModCat H_cat
  have h0 : CartesianMonoidalCategory.lift (𝟙 (nerve J))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = ordinaryToModCat F := by
    let incl0 : J ⥤ J × ULift.{u + 1} (Fin 2) :=
      { obj := fun j ↦ (j, ULift.up 0), map := fun f ↦ (f, 𝟙 _) }
    have hcomp : CartesianMonoidalCategory.lift (𝟙 (nerve J))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ nerveProdMap J = nerveMap incl0 := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
      exact Prod.ext (by change c.map _ = 𝟙 _ ≫ c.map _ ≫ 𝟙 _; simp) (Subsingleton.elim _ _)
    dsimp only [H]
    rw [← Category.assoc, hcomp, nerveMap_comp_ordinaryToModCat]
    rfl
  have h1 : CartesianMonoidalCategory.lift (𝟙 (nerve J))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = ordinaryToModCat G := by
    let incl1 : J ⥤ J × ULift.{u + 1} (Fin 2) :=
      { obj := fun j ↦ (j, ULift.up 1), map := fun f ↦ (f, 𝟙 _) }
    have hcomp : CartesianMonoidalCategory.lift (𝟙 (nerve J))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ nerveProdMap J = nerveMap incl1 := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
      exact Prod.ext (by change c.map _ = 𝟙 _ ≫ c.map _ ≫ 𝟙 _; simp) (Subsingleton.elim _ _)
    dsimp only [H]
    rw [← Category.assoc, hcomp, nerveMap_comp_ordinaryToModCat]
    rfl
  let eMap : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (nerve J)).obj (ModCat k) :=
    MonoidalClosed.curry H
  let eRaw : ((ihom (nerve J)).obj (ModCat k)) _⦋1⦌ := SSet.yonedaEquiv eMap
  have heSrc : ((ihom (nerve J)).obj (ModCat k)).δ 1 eRaw =
      functionSpaceVertexEquiv (nerve J) (ModCat k) (ordinaryToModCat F) :=
    (functionSpace_curry_δ_eq H 1 (stdSimplex.obj₀Equiv.symm 0) stdSimplex.δ_one_eq_const).trans
      (congrArg (functionSpaceVertexEquiv (nerve J) (ModCat k)) h0)
  have heTgt : ((ihom (nerve J)).obj (ModCat k)).δ 0 eRaw =
      functionSpaceVertexEquiv (nerve J) (ModCat k) (ordinaryToModCat G) :=
    (functionSpace_curry_δ_eq H 0 (stdSimplex.obj₀Equiv.symm 1) stdSimplex.δ_zero_eq_const).trans
      (congrArg (functionSpaceVertexEquiv (nerve J) (ModCat k)) h1)
  let e : ((ihom (nerve J)).obj (ModCat k)).Edge
      (functionSpaceVertexEquiv (nerve J) (ModCat k) (ordinaryToModCat F))
      (functionSpaceVertexEquiv (nerve J) (ModCat k) (ordinaryToModCat G)) :=
    Edge.mk eRaw heSrc heTgt
  have : ((ihom (nerve J)).obj (ModCat k)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hIsoE : IsIso (SSet.HomotopyCategory.homMk e) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff e).2 fun x ↦ ?_
    obtain ⟨j, rfl⟩ := nerveVertex_surjective x
    obtain ⟨inv, ⟨h1j⟩, ⟨h2j⟩⟩ := hα j
    let eIso := simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)
    have hEdge : (e.map (evalAtVertex (nerveVertex j) (ModCat k))).edge =
        ((simplicialNerveEdge ((modCatEnrichedFunctor k).map (α.app j))).map eIso.hom).edge := by
      let m01 : (ULift.up (0 : Fin 2) : ULift.{u + 1} (Fin 2)) ⟶ ULift.up (1 : Fin 2) :=
        homOfLE (ULift.up_le.2 (Fin.zero_le (1 : Fin 2)))
      have hEval := evalAtVertex_curry_nerveProdMap_ordinaryToModCat k H_cat j
      have hMap : (nerveProdIncl j ⋙ H_cat).map m01 = α.app j := by
        change F.map (𝟙 j) ≫ α.app j = α.app j
        rw [F.map_id, Category.id_comp]
      exact hEval.trans ((ordinaryToModCat_app_mk₁_enriched k (nerveProdIncl j ⋙ H_cat) m01).trans
        (congrArg (fun g ↦ ((simplicialNerveEdge ((modCatEnrichedFunctor k).map g)).map eIso.hom).edge) hMap))
    have hIsoEnr : IsIso (SSet.HomotopyCategory.homMk
        (simplicialNerveEdge ((modCatEnrichedFunctor k).map (α.app j)))) :=
      ⟨SSet.HomotopyCategory.homMk (simplicialNerveEdge ((modCatEnrichedFunctor k).map inv)),
        by
          rw [homMk_simplicialNerveEdge_comp, ← (modCatEnrichedFunctor k).map_comp,
            homMk_simplicialNerveEdge_eq_of_homotopy_modCatEnriched k h1j,
            (modCatEnrichedFunctor k).map_id, simplicialNerveEdge_id,
            SSet.HomotopyCategory.homMk_id],
        by
          rw [homMk_simplicialNerveEdge_comp, ← (modCatEnrichedFunctor k).map_comp,
            homMk_simplicialNerveEdge_eq_of_homotopy_modCatEnriched k h2j,
            (modCatEnrichedFunctor k).map_id, simplicialNerveEdge_id,
            SSet.HomotopyCategory.homMk_id]⟩
    have hIso : IsIso (SSet.HomotopyCategory.homMk
        ((simplicialNerveEdge ((modCatEnrichedFunctor k).map (α.app j))).map eIso.hom)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact (SSet.mapHomotopyCategory eIso.hom).map_isIso _
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm hIso
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (Quotient.sound ⟨asIso (SSet.HomotopyCategory.homMk e)⟩)

/-- Contracting homotopy `biprod.fst ≫ biprod.inl ≃ 𝟙 (B₁ ⊞ pathComplex k C)`. -/
private def biprodPathComplexHomotopy (B₁ C : ChainComplex (ModuleCat.{u} k) ℤ) :
    _root_.Homotopy (biprod.fst ≫ biprod.inl : B₁ ⊞ pathComplex k C ⟶ _) (𝟙 (B₁ ⊞ pathComplex k C)) := by
  let hc := pathComplexContractingHomotopy k C
  let pSnd : B₁ ⊞ pathComplex k C ⟶ pathComplex k C := biprod.snd
  let iInr : pathComplex k C ⟶ B₁ ⊞ pathComplex k C := biprod.inr
  let htot : _root_.Homotopy (pSnd ≫ iInr) 0 :=
    { hom := fun i j ↦ pSnd.f i ≫ hc.hom i j ≫ iInr.f j
      zero := fun i j hij ↦ by rw [hc.zero i j hij, Limits.zero_comp, Limits.comp_zero]
      comm := fun i ↦ by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel]),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])]
        have hci := hc.comm i
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel]),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])] at hci
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero] at hci ⊢
        calc (pSnd ≫ iInr).f i
            = pSnd.f i ≫ 𝟙 ((pathComplex k C).X i) ≫ iInr.f i := by simp
          _ = pSnd.f i ≫ ((pathComplex k C).d i (i - 1) ≫ hc.hom (i - 1) i +
                hc.hom i (i + 1) ≫ (pathComplex k C).d (i + 1) i) ≫ iInr.f i := by
              rw [← hci]
          _ = (B₁ ⊞ pathComplex k C).d i (i - 1) ≫ (pSnd.f (i - 1) ≫ hc.hom (i - 1) i ≫
                iInr.f i) + (pSnd.f i ≫ hc.hom i (i + 1) ≫ iInr.f (i + 1)) ≫
                (B₁ ⊞ pathComplex k C).d (i + 1) i := by
              simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
              rw [← Category.assoc (pSnd.f i), pSnd.comm i (i - 1), Category.assoc,
                iInr.comm (i + 1) i] }
  have hsub : 𝟙 (B₁ ⊞ pathComplex k C) = biprod.fst ≫ biprod.inl + pSnd ≫ iInr :=
    biprod.total.symm
  have hcomp : _root_.Homotopy (biprod.fst ≫ biprod.inl + 0)
      (biprod.fst ≫ biprod.inl + pSnd ≫ iInr) :=
    (_root_.Homotopy.refl _).add htot.symm
  simpa only [add_zero, ← hsub] using hcomp

/-- Natural transformation `cospanChainFunctor k g₁ g₂ ⟶ cospanChainFunctor k (biprod.desc g₁ (pathComplexEval k C)) g₂`
inserting `biprod.inl : B₁ ⟶ B₁ ⊞ pathComplex k C`. -/
private def cospanPathReplacementNatTrans {B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) :
    cospanChainFunctor k g₁ g₂ ⟶
      cospanChainFunctor k (biprod.desc g₁ (pathComplexEval k C)) g₂ where
  app p := by
    dsimp only [cospanChainFunctor]
    match cospanPosetIdx p with
    | 0 => exact biprod.inl
    | 1 => exact 𝟙 B₂
    | 2 => exact 𝟙 C
  naturality {x y} h := by
    have hle : x.down.1 ≤ y.down.1 := ULift.up_le.1 (leOfHom h)
    rcases x with ⟨⟨⟨a, b⟩, hx⟩⟩; rcases y with ⟨⟨⟨c, d⟩, hy⟩⟩
    have hle' : (a, b) ≤ (c, d) := hle
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> dsimp only at *
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hy rfl).elim
    · dsimp only [cospanChainFunctor, cospanPosetIdx]
      exact (Category.id_comp (𝟙 B₂)).trans (Category.comp_id (𝟙 B₂)).symm
    · exact absurd hle' (by decide)
    · dsimp only [cospanChainFunctor, cospanPosetIdx]
      exact (Category.comp_id g₂).trans (Category.id_comp g₂).symm
    · exact (hy rfl).elim
    · exact absurd hle' (by decide)
    · dsimp only [cospanChainFunctor, cospanPosetIdx]
      exact (Category.id_comp biprod.inl).trans (Category.comp_id biprod.inl).symm
    · dsimp only [cospanChainFunctor, cospanPosetIdx]
      exact (Category.comp_id g₁).trans (biprod.inl_desc (f := g₁) (g := pathComplexEval k C)).symm
    · exact (hy rfl).elim
    · exact absurd hle' (by decide)
    · exact absurd hle' (by decide)
    · dsimp only [cospanChainFunctor, cospanPosetIdx]
      exact (Category.id_comp (𝟙 C)).trans (Category.comp_id (𝟙 C)).symm

/-- The restriction of `horn22LeftConeIsoSquare.hom ≫ modCatSquare f₁ f₂ g₁ g₂ hw` to `Λ[2, 2]`
is `horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁ g₂)`. -/
private theorem modCatSquare_horn22_base {A B₁ B₂ C : ChainComplex (ModuleCat.{u} k) ℤ}
    (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (g₁ : B₁ ⟶ C) (g₂ : B₂ ⟶ C) (hw : f₁ ≫ g₁ = f₂ ≫ g₂) :
    simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.hom ≫ modCatSquare f₁ f₂ g₁ g₂ hw =
      horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁ g₂) := by
  dsimp only [modCatSquare]
  change simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
    horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom ≫
      ordinaryToModCat (BorelMooreMayerVietoris.squareDiagram f₁ f₂ g₁ g₂ hw) = _
  rw [← Category.assoc horn22LeftConeIsoSquare.hom squareIsoNerve.hom,
    horn22LeftCone_comp_squareIsoNerve, Category.assoc, Category.assoc]
  have hInr : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
      simplicialLeftConeFunctor.map horn22IsoNerveCospan.hom ≫
      (ordinaryLeftConeNerveIso.{u + 1} CospanPoset.{u + 1}).inv =
      horn22IsoNerveCospan.hom ≫ nerveMap (Join.inclRight (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1}) := by
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality horn22IsoNerveCospan.hom]
    change horn22IsoNerveCospan.hom ≫
      simplicialLeftConeDiagram.app (nerve CospanPoset.{u + 1}) ≫
        (ordinaryLeftConeIso CospanPoset.{u + 1}).inv = _
    rw [ordinaryLeftConeIso_inv_base]
  change (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
      simplicialLeftConeFunctor.map horn22IsoNerveCospan.hom ≫
      (ordinaryLeftConeNerveIso.{u + 1} CospanPoset.{u + 1}).inv) ≫
      nerveMap leftConeCospanToSquare ≫
      ordinaryToModCat (BorelMooreMayerVietoris.squareDiagram f₁ f₂ g₁ g₂ hw) = _
  rw [hInr, Category.assoc, nerveMap_comp_ordinaryToModCat, nerveMap_comp_ordinaryToModCat]
  congr 1
  have hEq : Join.inclRight (ULift.{u + 1} (Fin 1)) CospanPoset.{u + 1} ⋙
      leftConeCospanToSquare ⋙ BorelMooreMayerVietoris.squareDiagram f₁ f₂ g₁ g₂ hw =
      cospanChainFunctor k g₁ g₂ := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y m ↦ ?_)
    · rcases x with ⟨⟨⟨a, b⟩, hx⟩⟩
      fin_cases a <;> fin_cases b
      · exact (hx rfl).elim
      · rfl
      · rfl
      · rfl
    · rcases x with ⟨⟨⟨a, b⟩, hx⟩⟩; rcases y with ⟨⟨⟨c, d⟩, hy⟩⟩
      have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom m)
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> dsimp only at *
      all_goals
        first
        | exact (hx rfl).elim
        | exact (hy rfl).elim
        | exact absurd hle (by decide)
        | (change _ = 𝟙 _ ≫ _ ≫ 𝟙 _; simp [BorelMooreMayerVietoris.squareDiagram, leftConeCospanToSquare, Join.inclRight, cospanChainFunctor, cospanPosetIdx])
  rw [hEq]

/-- **`ModCat k` admits pullbacks.** Every cospan `p : Λ[2, 2] ⟶ ModCat k` is represented by two
chain maps `g₁ : B₁ ⟶ C` and `g₂ : B₂ ⟶ C`; replacing `B₁` by the chain-homotopy equivalent
`B₁ ⊞ pathComplex k C` yields a degreewise surjective `(g₁', g₂)` whose kernel square is a
pullback square in `ModCat k` by Unit A's `isPullbackSquare_modCatSquare_of_shortExact`, and
transporting along the cospan homotopy gives a limit diagram over `p`. -/
theorem admitsPullbacks_modCat : AdmitsPullbacks (ModCat k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  intro p
  obtain ⟨B₁, B₂, C, g₁, g₂, rfl⟩ := exists_cospanChainFunctor_eq k p
  let B₁' := B₁ ⊞ pathComplex k C
  let g₁' : B₁' ⟶ C := biprod.desc g₁ (pathComplexEval k C)
  have : Epi (biprod.desc g₁' g₂) := epi_pathReplacedDesc k g₁ g₂
  let A := kernel (biprod.desc g₁' g₂)
  let f₁' : A ⟶ B₁' := kernel.ι (biprod.desc g₁' g₂) ≫ biprod.fst
  let f₂ : A ⟶ B₂ := -(kernel.ι (biprod.desc g₁' g₂) ≫ biprod.snd)
  have hw : f₁' ≫ g₁' = f₂ ≫ g₂ := by
    have h0 : kernel.ι (biprod.desc g₁' g₂) ≫ biprod.desc g₁' g₂ = 0 := kernel.condition _
    have h1 : f₁' ≫ g₁' + (-f₂) ≫ g₂ = 0 := by
      rw [← biprod.lift_desc]
      have hlift : biprod.lift f₁' (-f₂) = kernel.ι (biprod.desc g₁' g₂) := by
        apply biprod.hom_ext
        · simp [f₁']
        · simp [f₂]
      rw [hlift, h0]
    rw [Preadditive.neg_comp] at h1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
  have hS : (ShortComplex.mk (biprod.lift f₁' (-f₂)) (biprod.desc g₁' g₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, hw, add_neg_cancel])).ShortExact := by
    have hlift : biprod.lift f₁' (-f₂) = kernel.ι (biprod.desc g₁' g₂) := by
      apply biprod.hom_ext
      · simp [f₁']
      · simp [f₂]
    have hKer : (ShortComplex.mk (kernel.ι (biprod.desc g₁' g₂)) (biprod.desc g₁' g₂)
        (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hIso : ShortComplex.mk (kernel.ι (biprod.desc g₁' g₂)) (biprod.desc g₁' g₂)
        (kernel.condition _) ≅
        ShortComplex.mk (biprod.lift f₁' (-f₂)) (biprod.desc g₁' g₂)
          (by rw [biprod.lift_desc, Preadditive.neg_comp, hw, add_neg_cancel]) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [hlift]) (by simp)
    exact ShortComplex.shortExact_of_iso hIso hKer
  have hPb : IsPullbackSquare (modCatSquare f₁' f₂ g₁' g₂ hw) :=
    isPullbackSquare_modCatSquare_of_shortExact f₁' f₂ g₁' g₂ hw hS
  let q' : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ ModCat k :=
    horn22LeftConeIsoSquare.hom ≫ modCatSquare f₁' f₂ g₁' g₂ hw
  have hq'_base : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ q' =
      horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁' g₂) :=
    modCatSquare_horn22_base k f₁' f₂ g₁' g₂ hw
  let α := cospanPathReplacementNatTrans k g₁ g₂
  have hα : ∀ p : CospanPoset.{u + 1}, ∃ inv,
      Nonempty (Homotopy (α.app p ≫ inv) (𝟙 _)) ∧ Nonempty (Homotopy (inv ≫ α.app p) (𝟙 _)) := by
    intro p
    rcases p with ⟨⟨⟨a, b⟩, hx⟩⟩
    fin_cases a <;> fin_cases b <;> dsimp only at *
    · exact (hx rfl).elim
    · refine ⟨𝟙 B₂, ⟨?_⟩, ⟨?_⟩⟩
      · change _root_.Homotopy (𝟙 B₂ ≫ 𝟙 B₂) (𝟙 B₂); rw [Category.id_comp]
      · change _root_.Homotopy (𝟙 B₂ ≫ 𝟙 B₂) (𝟙 B₂); rw [Category.id_comp]
    · refine ⟨biprod.fst, ⟨?_⟩, ⟨?_⟩⟩
      · change _root_.Homotopy (biprod.inl ≫ biprod.fst) (𝟙 B₁); rw [biprod.inl_fst]
      · exact biprodPathComplexHomotopy k B₁ C
    · refine ⟨𝟙 C, ⟨?_⟩, ⟨?_⟩⟩
      · change _root_.Homotopy (𝟙 C ≫ 𝟙 C) (𝟙 C); rw [Category.id_comp]
      · change _root_.Homotopy (𝟙 C ≫ 𝟙 C) (𝟙 C); rw [Category.id_comp]
  have hHom : AreHomotopic (horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁' g₂))
      (horn22IsoNerveCospan.hom ≫ ordinaryToModCat (cospanChainFunctor k g₁ g₂)) :=
    ((areHomotopic_ordinaryToModCat_of_natTrans k α hα).comp_left horn22IsoNerveCospan.hom).symm
  exact exists_limitDiagram_of_areHomotopic_base hHom q' hq'_base hPb

/-! #### 1b. Small products in `ModCat k` via `piChainComplex` -/

/-- Any `Discrete α`-indexed diagram of Kan complexes in `SSet.{u}` is injectively fibrant. -/
private theorem isInjectivelyFibrant_discrete_kan {α : Type u}
    (G : Discrete α ⥤ SSet.{u}) [∀ a : Discrete α, (G.obj a).KanComplex] :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory
    IsInjectivelyFibrant G := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  intro X Y i hi
  have htriv : ∀ a : Discrete α, HasLiftingProperty (i.app a) (terminal.from (G.obj a)) := fun a ↦ by
    have : Cofibration (i.app a) := (cofibration_iff _).2 (hi.1 a)
    have : WeakEquivalence (i.app a) := (weakEquivalence_iff _).2 (hi.2 a)
    have : Fibration (terminal.from (G.obj a)) :=
      (HomotopicalAlgebra.isFibrant_iff (X := G.obj a)).1 (inferInstance : (G.obj a).KanComplex)
    infer_instance
  refine ⟨fun {f g} sq ↦ ⟨⟨{
    l :=
      { app := fun a ↦
          let sqa : CommSq (f.app a) (i.app a) (terminal.from (G.obj a)) (g.app a) :=
            ⟨by apply terminal.hom_ext⟩
          sqa.lift
        naturality := fun {a b} h ↦ by
          have hab : a = b := Discrete.ext (Discrete.eq_of_hom h)
          subst hab
          have hh : h = 𝟙 a := Subsingleton.elim _ _
          subst hh
          simp }
    fac_left := by
      apply NatTrans.ext; funext a
      exact CommSq.fac_left _
    fac_right := by
      apply NatTrans.ext; funext a
      exact terminal.hom_ext _ _ }⟩⟩⟩

/-- Every strict limit cone over a `Discrete α`-indexed diagram of Kan complexes is a homotopy limit. -/
private theorem isHomotopyLimit_discrete_of_isLimit {α : Type u}
    {G : Discrete α ⥤ SSet.{u}} [∀ a : Discrete α, (G.obj a).KanComplex]
    (c : Cone G) (hc : IsLimit c) :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory
    IsHomotopyLimit c := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let R : InjectiveFibrantReplacement G :=
    { diagram := G
      hom := 𝟙 G
      weakEquivalence := fun _ ↦ (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence (𝟙 _))
      fibrant := isInjectivelyFibrant_discrete_kan G }
  refine ⟨R, ?_⟩
  have hEq : R.comparison c = (hc.conePointUniqueUpToIso (limit.isLimit G)).hom := by
    apply limit.hom_ext; intro a
    change limit.lift G ((Cone.postcompose (𝟙 G)).obj c) ≫ limit.π G a = _
    rw [limit.lift_π, Cone.postcompose_obj_π, Category.comp_id]
    exact (hc.conePointUniqueUpToIso_hom_comp (limit.isLimit G) a).symm
  rw [hEq]
  infer_instance

/-- Projection chain map `piChainComplex F ⟶ F a`. -/
def piChainComplexProj {α : Type u} (F : α → ChainComplex (ModuleCat.{u} k) ℤ) (a : α) :
    piChainComplex F ⟶ F a where
  f _ := ModuleCat.ofHom
    { toFun := fun v ↦ v a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm' _ _ _ := rfl

/-- Universal lift into `piChainComplex F`. -/
def piChainComplexLift {α : Type u} {W : ChainComplex (ModuleCat.{u} k) ℤ}
    {F : α → ChainComplex (ModuleCat.{u} k) ℤ} (g : ∀ a : α, W ⟶ F a) :
    W ⟶ piChainComplex F where
  f i := ModuleCat.ofHom
    { toFun := fun w a ↦ ((g a).f i).hom w
      map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun a ↦ map_smul _ _ _ }
  comm' i j _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
    exact ConcreteCategory.congr_hom ((g a).comm i j) w

/-- Helper: projection of `truncatedHomToCochain` on `piChainComplex F`. -/
private theorem truncatedHomToCochain_pi_proj {α : Type u}
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (F : α → ChainComplex (ModuleCat.{u} k) ℤ)
    (n : ℕ) (a : α)
    (x : ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj
      ((negToCochain W).HomComplex (negToCochain (piChainComplex F)))).X n) :
    truncatedHomToCochain W (F a) n
      (((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).map
        (HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
          (negToCochainMap (piChainComplexProj k F a)))).f n x) =
      (HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
        (negToCochainMap (piChainComplexProj k F a))).f (-(n : ℤ))
        (truncatedHomToCochain W (piChainComplex F) n x) := by
  let e := ComplexShape.embeddingDownNat
  have he0 : e.f 0 = 0 := by simp [e]
  have hb0 : e.BoundaryLE 0 :=
    e.boundaryLE (k' := 1) (by simp [e]) (fun i ↦ by simp [e]; omega)
  have hem (m : ℕ) : e.f (m + 1) = -(m + 1 : ℤ) := by simp [e]
  have hnb (m : ℕ) : ¬ e.BoundaryLE (m + 1) := by
    intro h
    have hrel : (ComplexShape.down ℕ).Rel (m + 1) m := rfl
    exact e.not_boundaryLE_prev hrel h
  let K_pi := (negToCochain W).HomComplex (negToCochain (piChainComplex F))
  let Ka := (negToCochain W).HomComplex (negToCochain (F a))
  let pra : K_pi ⟶ Ka :=
    HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
      (negToCochainMap (piChainComplexProj k F a))
  cases n with
  | zero =>
    have hmap : (HomologicalComplex.truncLE'Map pra e).f 0 =
        (K_pi.truncLE'XIsoCycles e he0 hb0).hom ≫ HomologicalComplex.cyclesMap pra 0 ≫
          (Ka.truncLE'XIsoCycles e he0 hb0).inv :=
      HomologicalComplex.truncLE'Map_f_eq_cyclesMap pra e hb0 he0
    have hcomp : (HomologicalComplex.truncLE'Map pra e).f 0 ≫
        (Ka.truncLE'XIsoCycles e he0 hb0).hom ≫ Ka.iCycles 0 =
        (K_pi.truncLE'XIsoCycles e he0 hb0).hom ≫ K_pi.iCycles 0 ≫ pra.f 0 := by
      rw [hmap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        HomologicalComplex.cyclesMap_i]
    exact ConcreteCategory.congr_hom hcomp x
  | succ m =>
    have hmap : (HomologicalComplex.truncLE'Map pra e).f (m + 1) =
        (K_pi.truncLE'XIso e (hem m) (hnb m)).hom ≫ pra.f (-(m + 1 : ℤ)) ≫
          (Ka.truncLE'XIso e (hem m) (hnb m)).inv :=
      HomologicalComplex.truncLE'Map_f_eq pra e (hnb m) (hem m)
    have hcomp : (HomologicalComplex.truncLE'Map pra e).f (m + 1) ≫
        (Ka.truncLE'XIso e (hem m) (hnb m)).hom =
        (K_pi.truncLE'XIso e (hem m) (hnb m)).hom ≫ pra.f (-(m + 1 : ℤ)) := by
      rw [hmap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom hcomp x

/-- Degreewise lift into `truncLE' (HomComplex (negToCochain W) (negToCochain (piChainComplex F)))`
for any fan over the individual truncated Hom complexes. -/
private def piTruncLift_f {α : Type u}
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (F : α → ChainComplex (ModuleCat.{u} k) ℤ)
    (s : Fan fun a : α ↦ (ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj
      (CochainComplex.HomComplex (negToCochain W) (negToCochain (F a)))) :
    ∀ n : ℕ, s.pt.X n ⟶
      ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj
        (CochainComplex.HomComplex (negToCochain W) (negToCochain (piChainComplex F)))).X n := by
  let e := ComplexShape.embeddingDownNat
  have he0 : e.f 0 = 0 := by simp [e]
  have hb0 : e.BoundaryLE 0 :=
    e.boundaryLE (k' := 1) (by simp [e]) (fun i ↦ by simp [e]; omega)
  have hem (m : ℕ) : e.f (m + 1) = -(m + 1 : ℤ) := by simp [e]
  have hnb (m : ℕ) : ¬ e.BoundaryLE (m + 1) := by
    intro h
    have hrel : (ComplexShape.down ℕ).Rel (m + 1) m := rfl
    exact e.not_boundaryLE_prev hrel h
  let K_pi := CochainComplex.HomComplex (negToCochain W) (negToCochain (piChainComplex F))
  let K (a : α) := CochainComplex.HomComplex (negToCochain W) (negToCochain (F a))
  let pr (a : α) : K_pi ⟶ K a :=
    HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
      (negToCochainMap (piChainComplexProj k F a))
  have hpr_v (a : α) (n : ℤ) (z : K_pi.X n) (p q : ℤ) (hpq : p + n = q) (w : (negToCochain W).X p) :
      (((pr a).f n z).v p q hpq).hom w = (z.v p q hpq).hom w a := by
    change ((z.comp (CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (piChainComplexProj k F a))) (add_zero n)).v p q hpq).hom w = _
    rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q)]
    rfl
  let toX0 (a : α) : s.pt.X 0 ⟶ (K a).X 0 :=
    (s.proj a).f 0 ≫ ((K a).truncLE'XIsoCycles e he0 hb0).hom ≫ (K a).iCycles 0
  let u0 : s.pt.X 0 ⟶ K_pi.X 0 :=
    AddCommGrpCat.ofHom
      { toFun := fun x ↦
          CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
            ModuleCat.ofHom
              { toFun := fun w a ↦ ((toX0 a x).v p q hpq).hom w
                map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
                map_smul' := fun r v ↦ funext fun a ↦ map_smul _ _ _ }
        map_zero' := by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
          change ((toX0 a 0).v p q hpq).hom w = 0; rw [map_zero]; rfl
        map_add' := fun x y ↦ by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
          change ((toX0 a (x + y)).v p q hpq).hom w = _; rw [map_add]; rfl }
  have hu0_cyc : u0 ≫ K_pi.d 0 1 = 0 := by
    apply AddCommGrpCat.ext; intro x
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
    have h0a : (K a).d 0 1 (toX0 a x) = 0 := by
      have hc : (K a).iCycles 0 ≫ (K a).d 0 1 = 0 := (K a).iCycles_d 0 1
      exact ConcreteCategory.congr_hom hc _
    have hpr : (pr a).f 1 (K_pi.d 0 1 (u0 x)) = (K a).d 0 1 ((pr a).f 0 (u0 x)) :=
      ConcreteCategory.congr_hom ((pr a).comm 0 1).symm (u0 x)
    have hpr0 : (pr a).f 0 (u0 x) = toX0 a x := by
      apply CochainComplex.HomComplex.Cochain.ext; intro p' q' hpq'
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro w'
      exact hpr_v a 0 (u0 x) p' q' hpq' w'
    have hpr1 := hpr_v a 1 (K_pi.d 0 1 (u0 x)) p q hpq w
    change ((K_pi.d 0 1 (u0 x)).v p q hpq).hom w a = 0
    rw [← hpr1, hpr, hpr0, h0a]; rfl
  let toXm (m : ℕ) (a : α) : s.pt.X (m + 1) ⟶ (K a).X (-(m + 1 : ℤ)) :=
    (s.proj a).f (m + 1) ≫ ((K a).truncLE'XIso e (hem m) (hnb m)).hom
  let um (m : ℕ) : s.pt.X (m + 1) ⟶ K_pi.X (-(m + 1 : ℤ)) :=
    AddCommGrpCat.ofHom
      { toFun := fun x ↦
          CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
            ModuleCat.ofHom
              { toFun := fun w a ↦ ((toXm m a x).v p q hpq).hom w
                map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
                map_smul' := fun r v ↦ funext fun a ↦ map_smul _ _ _ }
        map_zero' := by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
          change ((toXm m a 0).v p q hpq).hom w = 0; rw [map_zero]; rfl
        map_add' := fun x y ↦ by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
          change ((toXm m a (x + y)).v p q hpq).hom w = _; rw [map_add]; rfl }
  intro n
  match n with
  | 0 => exact K_pi.liftCycles u0 1 (by simp) hu0_cyc ≫ (K_pi.truncLE'XIsoCycles e he0 hb0).inv
  | m + 1 => exact um m ≫ (K_pi.truncLE'XIso e (hem m) (hnb m)).inv

private theorem piTruncLift_f_proj {α : Type u}
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (F : α → ChainComplex (ModuleCat.{u} k) ℤ)
    (s : Fan fun a : α ↦ (ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj
      (CochainComplex.HomComplex (negToCochain W) (negToCochain (F a))))
    (n : ℕ) (a : α) (z : s.pt.X n) :
    ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).map
      (HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
        (negToCochainMap (piChainComplexProj k F a)))).f n (piTruncLift_f k W F s n z) =
      (s.proj a).f n z := by
  let e := ComplexShape.embeddingDownNat
  have he0 : e.f 0 = 0 := by simp [e]
  have hb0 : e.BoundaryLE 0 :=
    e.boundaryLE (k' := 1) (by simp [e]) (fun i ↦ by simp [e]; omega)
  have hem (m : ℕ) : e.f (m + 1) = -(m + 1 : ℤ) := by simp [e]
  have hnb (m : ℕ) : ¬ e.BoundaryLE (m + 1) := by
    intro h
    have hrel : (ComplexShape.down ℕ).Rel (m + 1) m := rfl
    exact e.not_boundaryLE_prev hrel h
  let K_pi := CochainComplex.HomComplex (negToCochain W) (negToCochain (piChainComplex F))
  let pr (b : α) := HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
    (negToCochainMap (piChainComplexProj k F b))
  have hpr_v (n' : ℤ) (x : K_pi.X n') (p q : ℤ) (hpq : p + n' = q) (w : (negToCochain W).X p) :
      (((pr a).f n' x).v p q hpq).hom w = (x.v p q hpq).hom w a := by
    change ((x.comp (CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (piChainComplexProj k F a))) (add_zero n')).v p q hpq).hom w = _
    rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n') p q q hpq (add_zero q)]
    rfl
  apply truncatedHomToCochain_injective W (F a) n
  rw [truncatedHomToCochain_pi_proj k W F n a (piTruncLift_f k W F s n z)]
  apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
  rw [hpr_v (-(n : ℤ)) _ p q hpq w]
  cases n with
  | zero =>
    let toX0 (b : α) : s.pt.X 0 ⟶ (CochainComplex.HomComplex (negToCochain W) (negToCochain (F b))).X 0 :=
      (s.proj b).f 0 ≫ ((CochainComplex.HomComplex (negToCochain W) (negToCochain (F b))).truncLE'XIsoCycles e he0 hb0).hom ≫
        (CochainComplex.HomComplex (negToCochain W) (negToCochain (F b))).iCycles 0
    have hcomp : piTruncLift_f k W F s 0 ≫ (K_pi.truncLE'XIsoCycles e he0 hb0).hom ≫ K_pi.iCycles 0 =
        AddCommGrpCat.ofHom
          { toFun := fun x ↦
              CochainComplex.HomComplex.Cochain.mk fun p' q' hpq' ↦
                ModuleCat.ofHom
                  { toFun := fun w' b ↦ ((toX0 b x).v p' q' hpq').hom w'
                    map_add' := fun u v ↦ funext fun b ↦ map_add _ _ _
                    map_smul' := fun r v ↦ funext fun b ↦ map_smul _ _ _ }
            map_zero' := by
              apply CochainComplex.HomComplex.Cochain.ext; intro p' q' hpq'
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro w'; funext b
              change ((toX0 b 0).v p' q' hpq').hom w' = 0; rw [map_zero]; rfl
            map_add' := fun x y ↦ by
              apply CochainComplex.HomComplex.Cochain.ext; intro p' q' hpq'
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro w'; funext b
              change ((toX0 b (x + y)).v p' q' hpq').hom w' = _; rw [map_add]; rfl } := by
      dsimp only [piTruncLift_f]
      rw [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i]
    have hcancel : truncatedHomToCochain W (piChainComplex F) 0 (piTruncLift_f k W F s 0 z) = _ :=
      ConcreteCategory.congr_hom hcomp z
    rw [hcancel]; rfl
  | succ m =>
    let toXm (b : α) : s.pt.X (m + 1) ⟶
        (CochainComplex.HomComplex (negToCochain W) (negToCochain (F b))).X (-(m + 1 : ℤ)) :=
      (s.proj b).f (m + 1) ≫
        ((CochainComplex.HomComplex (negToCochain W) (negToCochain (F b))).truncLE'XIso e (hem m) (hnb m)).hom
    let um : s.pt.X (m + 1) ⟶ K_pi.X (-(m + 1 : ℤ)) :=
      AddCommGrpCat.ofHom
        { toFun := fun x ↦
            CochainComplex.HomComplex.Cochain.mk fun p' q' hpq' ↦
              ModuleCat.ofHom
                { toFun := fun w' b ↦ ((toXm b x).v p' q' hpq').hom w'
                  map_add' := fun u v ↦ funext fun b ↦ map_add _ _ _
                  map_smul' := fun r v ↦ funext fun b ↦ map_smul _ _ _ }
          map_zero' := by
            apply CochainComplex.HomComplex.Cochain.ext; intro p' q' hpq'
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro w'; funext b
            change ((toXm b 0).v p' q' hpq').hom w' = 0; rw [map_zero]; rfl
          map_add' := fun x y ↦ by
            apply CochainComplex.HomComplex.Cochain.ext; intro p' q' hpq'
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro w'; funext b
            change ((toXm b (x + y)).v p' q' hpq').hom w' = _; rw [map_add]; rfl }
    have hcomp : piTruncLift_f k W F s (m + 1) ≫ (K_pi.truncLE'XIso e (hem m) (hnb m)).hom = um := by
      dsimp only [piTruncLift_f]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hcancel : truncatedHomToCochain W (piChainComplex F) (m + 1) (piTruncLift_f k W F s (m + 1) z) = um z :=
      ConcreteCategory.congr_hom hcomp z
    rw [hcancel]; rfl

/-- `ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}` preserves products of
`HomComplex (negToCochain W) (negToCochain (piChainComplex F))`. -/
private def isLimit_truncatedHomChainComplex_pi {α : Type u}
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (F : α → ChainComplex (ModuleCat.{u} k) ℤ) :
    IsLimit (Fan.mk ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj
        (CochainComplex.HomComplex (negToCochain W) (negToCochain (piChainComplex F))))
      (fun a : α ↦ (ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).map
        (HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
          (negToCochainMap (piChainComplexProj k F a))))) := by
  let e := ComplexShape.embeddingDownNat
  let K_pi := CochainComplex.HomComplex (negToCochain W) (negToCochain (piChainComplex F))
  let K (a : α) := CochainComplex.HomComplex (negToCochain W) (negToCochain (F a))
  let pr (a : α) : K_pi ⟶ K a :=
    HigherToposTheory.HomComplexConeFiber.homComplexPostcomp (negToCochain W)
      (negToCochainMap (piChainComplexProj k F a))
  have hpr_v (a : α) (n : ℤ) (z : K_pi.X n) (p q : ℤ) (hpq : p + n = q) (w : (negToCochain W).X p) :
      (((pr a).f n z).v p q hpq).hom w = (z.v p q hpq).hom w a := by
    change ((z.comp (CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (piChainComplexProj k F a))) (add_zero n)).v p q hpq).hom w = _
    rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q)]
    rfl
  have hInj : ∀ (n : ℕ) (x y : ((e.truncLE'Functor AddCommGrpCat.{u}).obj K_pi).X n),
      (∀ a : α, ((e.truncLE'Functor AddCommGrpCat.{u}).map (pr a)).f n x =
        ((e.truncLE'Functor AddCommGrpCat.{u}).map (pr a)).f n y) → x = y := by
    intro n x y hxy
    apply truncatedHomToCochain_injective W (piChainComplex F) n
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext a
    have ha := congrArg (truncatedHomToCochain W (F a) n) (hxy a)
    rw [truncatedHomToCochain_pi_proj k W F n a x, truncatedHomToCochain_pi_proj k W F n a y] at ha
    have hv := congrArg (fun c : CochainComplex.HomComplex.Cochain (negToCochain W)
      (negToCochain (F a)) (-(n : ℤ)) ↦ (c.v p q hpq).hom w) ha
    rwa [hpr_v a (-(n : ℤ)) _ p q hpq w, hpr_v a (-(n : ℤ)) _ p q hpq w] at hv
  let liftF (s : Fan fun a : α ↦ (e.truncLE'Functor AddCommGrpCat.{u}).obj (K a)) :
      s.pt ⟶ (e.truncLE'Functor AddCommGrpCat.{u}).obj K_pi :=
    { f := piTruncLift_f k W F s
      comm' := fun i j _ ↦ by
        apply AddCommGrpCat.ext; intro z
        apply hInj j; intro a
        have h1 := ConcreteCategory.congr_hom
          (((e.truncLE'Functor AddCommGrpCat.{u}).map (pr a)).comm i j) (piTruncLift_f k W F s i z)
        have h2 := ConcreteCategory.congr_hom ((s.proj a).comm i j) z
        simp only [ConcreteCategory.comp_apply] at h1 h2
        change ((e.truncLE'Functor AddCommGrpCat.{u}).map (pr a)).f j
            (((e.truncLE'Functor AddCommGrpCat.{u}).obj K_pi).d i j (piTruncLift_f k W F s i z)) =
          ((e.truncLE'Functor AddCommGrpCat.{u}).map (pr a)).f j (piTruncLift_f k W F s j (s.pt.d i j z))
        rw [piTruncLift_f_proj k W F s j a (s.pt.d i j z), ← h1, piTruncLift_f_proj k W F s i a z, h2] }
  refine Fan.IsLimit.mk _ liftF
    (fun s a ↦ by apply HomologicalComplex.hom_ext; intro n; apply AddCommGrpCat.ext; intro z; exact piTruncLift_f_proj k W F s n a z)
    (fun s m hm ↦ by
      apply HomologicalComplex.hom_ext; intro n; apply AddCommGrpCat.ext; intro z
      apply hInj n; intro a
      have ha := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hm a) n) z
      exact ha.trans (piTruncLift_f_proj k W F s n a z).symm)

/-- `mappingSimplicialSet W (piChainComplex F)` is a literal product cone of
`fun a ↦ mappingSimplicialSet W (F a)` in `SSet.{u}`. -/
private def isLimit_mappingSimplicialSet_pi {α : Type u}
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (F : α → ChainComplex (ModuleCat.{u} k) ℤ) :
    IsLimit (Fan.mk (mappingSimplicialSet W (piChainComplex F))
      (fun a : α ↦ mappingSimplicialSetPostcomp W (piChainComplexProj k F a))) := by
  let T := CategoryTheory.Abelian.DoldKan.Γ ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
      (forget AddCommGrpCat.{u})
  have : PreservesLimitsOfShape (Discrete α)
      (CategoryTheory.Abelian.DoldKan.Γ (A := AddCommGrpCat.{u})) :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{u})).toAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesLimitsOfShape (Discrete α)
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
        (forget AddCommGrpCat.{u})) := inferInstance
  have : PreservesLimitsOfShape (Discrete α) T := comp_preservesLimitsOfShape _ _
  let hLim := isLimitOfPreserves T (isLimit_truncatedHomChainComplex_pi k W F)
  let eF : Discrete.functor (fun a : α ↦ truncatedHomChainComplex W (F a)) ⋙ T ≅
      Discrete.functor (fun a : α ↦ mappingSimplicialSet W (F a)) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  exact IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv eF _).2 hLim)
    (Cone.ext (Iso.refl _) fun a ↦ by
      cases a with | mk a =>
      simp only [Iso.refl_hom, Category.id_comp, Cone.postcompose_obj_π, NatTrans.comp_app,
        Functor.mapCone_π_app, eF, Discrete.natIso_hom_app, Category.comp_id]
      rfl)

/-- Canonical isomorphism `nerve (Discrete A) ≅ ULift (nerve (Discrete (Shrink A)))`. -/
def discreteNerveShrinkIso (A : Type (u + 1)) [Small.{u} A] :
    nerve (Discrete A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Discrete (Shrink.{u} A))) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦
        ULift.up (c ⋙ (Discrete.equivalence (equivShrink A)).functor)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦
        c.down ⋙ (Discrete.equivalence (equivShrink A)).inverse
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun i ↦ Discrete.ext ((equivShrink A).symm_apply_apply _))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun i ↦ Discrete.ext ((equivShrink A).apply_symm_apply _))
      (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The product cone in `ModCat k` for any `u`-small family `F : A → ChainComplex (ModuleCat k) ℤ`. -/
def piChainComplexCone {A : Type (u + 1)} [Small.{u} A]
    (F : A → ChainComplex (ModuleCat.{u} k) ℤ) :
    simplicialLeftCone (nerve (Discrete A)) ⟶ ModCat k :=
  let α := Shrink.{u} A
  let eA : A ≃ α := equivShrink A
  let F' : α → ChainComplex (ModuleCat.{u} k) ℤ := fun i ↦ F (eA.symm i)
  let c : Cone (Discrete.functor F') := Fan.mk (piChainComplex F') (piChainComplexProj k F')
  simplicialLeftConeFunctor.map (discreteNerveShrinkIso A).hom ≫
    BorelMooreFilteredDescent.modCatConeNerve c

/-- The base of `piChainComplexCone k F` is `discreteDiagram (fun a ↦ modCatVertex (F a))`. -/
theorem simplicialLeftConeDiagram_piChainComplexCone {A : Type (u + 1)} [Small.{u} A]
    (F : A → ChainComplex (ModuleCat.{u} k) ℤ) :
    simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ piChainComplexCone k F =
      discreteDiagram (fun a : A ↦ modCatVertex (F a)) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let α := Shrink.{u} A
  let eA : A ≃ α := equivShrink A
  let F' : α → ChainComplex (ModuleCat.{u} k) ℤ := fun i ↦ F (eA.symm i)
  let c : Cone (Discrete.functor F') := Fan.mk (piChainComplex F') (piChainComplexProj k F')
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ piChainComplexCone k F =
      (discreteNerveShrinkIso A).hom ≫
        BorelMooreFilteredDescent.modCatDiagramNerve (Discrete.functor F') := by
    dsimp only [piChainComplexCone]
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality (discreteNerveShrinkIso A).hom,
      Category.assoc, BorelMooreFilteredDescent.modCatConeNerve_base]
    rfl
  rw [hBase]
  apply SSet.hom_ext; intro n; cases n with | op n =>
  apply ConcreteCategory.hom_ext; intro x
  let a := (x.obj 0).as
  have hx : x = (nerve (Discrete A)).map (SimplexCategory.const n ⦋0⦌ 0).op
      (nerveVertex (Discrete.mk a)) := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le i)))).symm
  rw [hx]
  have h1 := ((discreteNerveShrinkIso A).hom ≫
    BorelMooreFilteredDescent.modCatDiagramNerve (Discrete.functor F')).naturality_apply
      (SimplexCategory.const n ⦋0⦌ 0).op (nerveVertex (Discrete.mk a))
  have h2 := (discreteDiagram (fun b : A ↦ modCatVertex (F b))).naturality_apply
    (SimplexCategory.const n ⦋0⦌ 0).op (nerveVertex (Discrete.mk a))
  rw [h1, h2]
  congr 1
  change (((discreteNerveShrinkIso A).hom ≫
      BorelMooreFilteredDescent.modCatDiagramNerve (Discrete.functor F')).app (op ⦋0⦌)
        (nerveVertex (Discrete.mk a))) =
    (discreteDiagram (fun b : A ↦ modCatVertex (F b))).app (op ⦋0⦌) (discreteVertex a)
  rw [discreteDiagram_app_zero]
  apply (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).injective
  have hL : simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)
      (((discreteNerveShrinkIso A).hom ≫
        BorelMooreFilteredDescent.modCatDiagramNerve (Discrete.functor F')).app (op ⦋0⦌)
          (nerveVertex (Discrete.mk a))) = F' (eA a) := by
    change simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom.app (op ⦋0⦌)
        ((liftedStrictDiagramNerve.{u, u + 1}
          (Discrete.functor F' ⋙ BorelMooreFilteredDescent.liftedModCatOrdinary k)).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm (Discrete.mk (eA a)))))) = F' (eA a)
    rw [simplicialNerveEnrichmentULiftIso_vertex, coherentNerveVertexEquiv_eval,
      liftedStrictDiagramNerve_vertex]
    rfl
  have hR : simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) (modCatVertex (F a)) =
      F a := rfl
  exact hL.trans ((congrArg F (eA.symm_apply_apply a)).trans hR.symm)

/-- **`piChainComplexCone k F` is a limit (product) diagram in `ModCat k`.** -/
theorem isLimitDiagram_piChainComplexCone {A : Type (u + 1)} [Small.{u} A]
    (F : A → ChainComplex (ModuleCat.{u} k) ℤ) :
    IsLimitDiagram (piChainComplexCone k F) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let α := Shrink.{u} A
  let eA : A ≃ α := equivShrink A
  let F' : α → ChainComplex (ModuleCat.{u} k) ℤ := fun i ↦ F (eA.symm i)
  let c : Cone (Discrete.functor F') := Fan.mk (piChainComplex F') (piChainComplexProj k F')
  dsimp only [piChainComplexCone]
  refine (isLimitDiagram_iff_of_iso' (discreteNerveShrinkIso A) _).2 ?_
  apply BorelMooreFilteredDescent.isLimitDiagram_modCat_of_forall_isHomotopyLimit
  intro W
  let G : Discrete α ⥤ SSet.{u} :=
    Discrete.functor F' ⋙ enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) W
  let : ∀ a : Discrete α, (G.obj a).KanComplex :=
    fun _ ↦ kanComplex_mappingSimplicialSet W _
  refine isHomotopyLimit_discrete_of_isLimit (G := G) _ ?_
  let hLim := isLimit_mappingSimplicialSet_pi k W F'
  let eDiag : Discrete.functor (fun i : α ↦ mappingSimplicialSet W (F' i)) ≅ G :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦ by
      have hab : a = b := Discrete.ext (Discrete.eq_of_hom f)
      subst hab
      have hf : f = 𝟙 a := Subsingleton.elim _ _
      subst hf
      simp
  let cMap : Cone G :=
    (enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) W).mapCone c
  let eCone : (Cone.postcompose eDiag.hom).obj
        (Fan.mk (mappingSimplicialSet W (piChainComplex F'))
          (fun i ↦ mappingSimplicialSetPostcomp W (piChainComplexProj k F' i))) ≅ cMap :=
    Cone.ext (Iso.refl _) fun i ↦ by
      cases i with | mk i =>
      change 𝟙 _ ≫ mappingSimplicialSetPostcomp W (piChainComplexProj k F' i) ≫ 𝟙 _ =
        eHomWhiskerLeft SSet.{u} W (piChainComplexProj k F' i)
      rw [Category.id_comp, Category.comp_id]
      exact (eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp W
        (piChainComplexProj k F' i)).symm
  exact IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv eDiag _).2 hLim) eCone

/-- **`ModCat k` admits all `u`-small products.** -/
theorem admitsSmallProducts_modCat : AdmitsSmallProducts.{u, u + 1} (ModCat k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  intro A _ X
  let F : A → ChainComplex (ModuleCat.{u} k) ℤ := fun a ↦
    simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) (X a)
  refine ⟨piChainComplexCone k F, ?_, isLimitDiagram_piChainComplexCone k F⟩
  rw [simplicialLeftConeDiagram_piChainComplexCone]
  congr 1
  funext a
  exact Equiv.symm_apply_apply _ _

/-- **`ModCat k` admits all `u`-small limits** (dual of HTT Proposition 4.4.2.6). -/
theorem admitsSmallLimits_modCat : AdmitsSmallLimitsOfSize.{u, u + 1} (ModCat k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  intro K _ d
  exact admitsSmallLimitsOfSize_of_admitsPullbacks_and_products.{u, u + 1}
    (admitsPullbacks_modCat k) (admitsSmallProducts_modCat k) d

/-- **`(ModCat k).op` admits all `u`-small colimits** (needed for HTT Theorem 5.1.5.6). -/
theorem admitsSmallColimits_modCat_op :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (ModCat k).op := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  intro K _ d
  have : FunctorToTypes.Small.{u} K.op := fun n ↦
    small_of_injective (SSet.opObjEquiv (X := K) (n := n)).injective
  let d' : K.op ⟶ ModCat k :=
    SSet.opFunctor.map d ≫ (SSet.opFunctorCompOpFunctorIso.app (ModCat k)).hom
  obtain ⟨q, hq_base, hq_lim⟩ := admitsSmallLimits_modCat k d'
  let e : K ≅ K.op.op := (SSet.opFunctorCompOpFunctorIso.app K).symm
  let r : simplicialRightCone K ⟶ (ModCat k).op :=
    simplicialRightConeFunctor.map e.hom ≫ oppositeLimitConeDiagram q
  refine ⟨r, ?_, ?_⟩
  · have hstep : simplicialRightConeDiagram.app K.op.op ≫ oppositeLimitConeDiagram q =
        SSet.opFunctor.map d' := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        ← CategoryTheory.Functor.map_comp, hq_base]
    calc simplicialRightConeDiagram.app K ≫ r
        = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.hom) ≫
            oppositeLimitConeDiagram q := (Category.assoc _ _ _).symm
      _ = (e.hom ≫ simplicialRightConeDiagram.app K.op.op) ≫ oppositeLimitConeDiagram q := by
            rw [← simplicialRightConeDiagram.naturality e.hom]; rfl
      _ = e.hom ≫ SSet.opFunctor.map d' := by rw [Category.assoc, hstep]
      _ = d := by
            dsimp only [e, d']
            rw [CategoryTheory.Functor.map_comp]
            have hcomp : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (ModCat k)).hom =
                (SSet.opFunctorCompOpFunctorIso.app (ModCat k).op).hom := rfl
            have hnat : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
                SSet.opFunctor.map (SSet.opFunctor.map d) =
                d ≫ (SSet.opFunctorCompOpFunctorIso.app (ModCat k).op).inv :=
              SSet.opFunctorCompOpFunctorIso.inv.naturality d
            rw [hcomp, ← Category.assoc, Iso.symm_hom, hnat,
              Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (isColimitDiagram_iff_of_iso e _).1 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq_lim)

end ModCatSmallLimits

/-! ### Section 2: Finite-Subfamily Induction, Field Duality, and Directed-Union Descent -/

section BorelMooreFiniteDescent

variable (X : TopCat.{u}) (k : Type u) [Field k]

/-- Order isomorphism `Opens (ULift.{u + 1} X) ≃o Opens X` induced by `Homeomorph.ulift`. -/
def uliftOpensEquiv : Opens (ULift.{u + 1} X) ≃o Opens X :=
  (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr

/-- The contravariant Borel–Moore presheaf `N(Opens (ULift X)ᵒᵖ) ⟶ ModCat k`. -/
def borelMoorePresheaf : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ ModCat k :=
  ordinaryToModCat ((uliftOpensEquiv X).monotone.functor.op ⋙ borelMooreFunctor X k)

/-- The covariant Borel–Moore cochain presheaf `N(Opens (ULift X)) ⟶ ModCat k`. -/
def borelMooreCochainPresheaf : nerve (Opens (ULift.{u + 1} X)) ⟶ ModCat k :=
  ordinaryToModCat ((uliftOpensEquiv X).monotone.functor ⋙ borelMooreCochainChainFunctor X k)

/-- `borelMoorePresheaf X k` sends `⊥` to a final object of `ModCat k`. -/
theorem isFinal_borelMoorePresheaf_bot :
    IsFinal (ModCat k) ((borelMoorePresheaf X k).app (Opposite.op ⦋0⦌) (posetOpVertex ⊥)) := by
  have hv : (borelMoorePresheaf X k).app (Opposite.op ⦋0⦌) (posetOpVertex ⊥) =
      modCatVertex (borelMooreComplex X k (uliftOpensEquiv X ⊥)) :=
    ordinaryToModCat_vertex _ (Opposite.op (⊥ : Opens (ULift.{u + 1} X)))
  rw [hv, map_bot]
  exact isFinal_borelMooreComplex_bot X k

/-- `borelMoorePresheaf X k` sends every binary union/intersection square to a pullback square in
`ModCat k`. -/
theorem isPullbackSquare_borelMoorePresheaf_union (U V : Opens (ULift.{u + 1} X)) :
    IsPullbackSquare
      (posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
        le_sup_left le_sup_right inf_le_left inf_le_right ≫ borelMoorePresheaf X k) := by
  let U' := uliftOpensEquiv X U
  let V' := uliftOpensEquiv X V
  have hSq : posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
        le_sup_left le_sup_right inf_le_left inf_le_right ≫ borelMoorePresheaf X k =
      borelMooreSquare X k U' V' := by
    rw [borelMooreSquare_eq_nerveMap_comp_ordinaryToModCat]
    dsimp only [posetSquare, borelMoorePresheaf]
    rw [Category.assoc, nerveMap_comp_ordinaryToModCat, nerveMap_comp_ordinaryToModCat]
    refine congrArg (squareIsoNerve.hom ≫ ·) (congrArg ordinaryToModCat ?_)
    refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun x y h ↦ ?_)
    · rcases p with ⟨⟨a, b⟩⟩
      fin_cases a <;> fin_cases b
      · change borelMooreComplex X k (uliftOpensEquiv X (U ⊔ V)) = borelMooreComplex X k (U' ⊔ V')
        rw [map_sup]
      · rfl
      · rfl
      · change borelMooreComplex X k (uliftOpensEquiv X (U ⊓ V)) = borelMooreComplex X k (U' ⊓ V')
        rw [map_inf]
    · have hObj : ∀ p : SquarePoset.{u + 1},
          (uliftOpensEquiv X).monotone.functor.op.obj
            ((posetSquareFunctor (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
              le_sup_left le_sup_right inf_le_left inf_le_right).obj p) =
          AsSmall.down.obj ((opensOpSquareFunctor X U' V').obj p) := by
        rintro ⟨⟨a, b⟩⟩
        fin_cases a <;> fin_cases b
        · exact congrArg Opposite.op (map_sup (uliftOpensEquiv X) U V)
        · rfl
        · rfl
        · exact congrArg Opposite.op (map_inf (uliftOpensEquiv X) U V)
      have hFun : posetSquareFunctor (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right ⋙
            (uliftOpensEquiv X).monotone.functor.op =
          opensOpSquareFunctor X U' V' ⋙ AsSmall.down :=
        CategoryTheory.Functor.ext hObj (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hEq : ∀ (G₁ G₂ : SquarePoset.{u + 1} ⥤ (Opens X)ᵒᵖ) (hG : G₁ = G₂),
          (borelMooreFunctor X k).map (G₁.map h) =
            eqToHom (by rw [hG]) ≫ (borelMooreFunctor X k).map (G₂.map h) ≫
              eqToHom (by rw [hG]) := by
        rintro _ _ rfl; simp
      exact hEq _ _ hFun
  rw [hSq]
  exact isPullbackSquare_borelMooreSquare X k U' V'

private theorem nerve_poset_op_hom_ext {P : Type (u + 1)} [PartialOrder P] {K : SSet.{u + 1}}
    {f g : K ⟶ nerve Pᵒᵖ}
    (h : ∀ x : K _⦋0⦌, f.app (Opposite.op ⦋0⦌) x = g.app (Opposite.op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop i
  have hv := (f.naturality_apply v.op x).symm.trans ((h _).trans (g.naturality_apply v.op x))
  exact congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) hv

/-- **Unconditional finite-subfamily induction for `borelMoorePresheaf X k`**:
for every topological space `X`, field `k`, integer `n : ℕ`, open `T : Opens (ULift X)`, downward-closed
set `S`, and finite family `s : Fin n → Opens (ULift X)` in `S` covering `T`, the restriction cone
`posetCone (· ∈ S) T ≫ borelMoorePresheaf X k` is a limit diagram in `ModCat k`. -/
theorem isLimitDiagram_posetCone_of_finCover :
    ∀ (n : ℕ) (T : Opens (ULift.{u + 1} X)) (S : Set (Opens (ULift.{u + 1} X))),
      IsLowerSet S → ∀ (s : Fin n → Opens (ULift.{u + 1} X)),
      (∀ i, s i ∈ S) → (T : Set (ULift.{u + 1} X)) ⊆ ⋃ i : Fin n, (s i : Set (ULift.{u + 1} X)) →
      IsLimitDiagram (posetCone (· ∈ S) T ≫ borelMoorePresheaf X k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  intro n
  induction n with
  | zero =>
    intro T S hS s _ hCov
    have hT : T = ⊥ := by
      apply Opens.ext; apply Set.Subset.antisymm _ (Set.empty_subset _)
      intro x hx; have := hCov hx; simp at this
    subst hT
    by_cases hSne : S.Nonempty
    · obtain ⟨w, hw⟩ := hSne
      exact isLimitDiagram_posetCone_of_mem (borelMoorePresheaf X k) (hS bot_le hw)
    · have : IsEmpty (posetSubBelow (· ∈ S) (⊥ : Opens (ULift.{u + 1} X))) :=
        ⟨fun ⟨v, _, hv⟩ ↦ hSne ⟨v, hv⟩⟩
      exact (isFinal_iff_isLimitDiagram_posetCone_empty (· ∈ S) (borelMoorePresheaf X k) ⊥).1
        (isFinal_borelMoorePresheaf_bot X k)
  | succ n ih =>
    intro T S hS s hs hCov
    cases n with
    | zero =>
      have hle : T ≤ s 0 := fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov hx)
        rwa [Fin.eq_zero i] at hi
      exact isLimitDiagram_posetCone_of_mem (borelMoorePresheaf X k) (hS hle (hs 0))
    | succ m =>
      let V : Opens (ULift.{u + 1} X) := Finset.univ.sup (fun j : Fin (m + 1) ↦ s j.succ)
      have hVCov : (V : Set (ULift.{u + 1} X)) ⊆ ⋃ j : Fin (m + 1), (s j.succ : Set (ULift.{u + 1} X)) := by
        intro x hx
        have hVeq : (V : Set (ULift.{u + 1} X)) = ⋃ j : Fin (m + 1), (s j.succ : Set (ULift.{u + 1} X)) := by
          have hAux : ∀ (fs : Finset (Fin (m + 1))),
              ((fs.sup (fun j ↦ s j.succ) : Opens (ULift.{u + 1} X)) : Set (ULift.{u + 1} X)) =
                ⋃ j ∈ fs, (s j.succ : Set (ULift.{u + 1} X)) := by
            intro fs
            induction fs using Finset.induction_on with
            | empty => simp
            | insert a fs' _ ihfs =>
              rw [Finset.sup_insert, Opens.coe_sup, ihfs]
              ext y; simp [Finset.mem_insert]
          rw [show V = Finset.univ.sup (fun j : Fin (m + 1) ↦ s j.succ) from rfl, hAux Finset.univ]
          simp
        rw [hVeq] at hx
        exact hx
      let P_T := { A : Opens (ULift.{u + 1} X) // A ≤ T }
      let F_T : nerve P_Tᵒᵖ ⟶ ModCat k := nerveMap (posetBelowIncl T) ≫ borelMoorePresheaf X k
      let Q_pair : P_T → Prop := fun A ↦ A.1 ≤ s 0 ∨ A.1 ≤ V
      let Q_S : P_T → Prop := fun A ↦ A.1 ∈ S
      let Q_aug : P_T → Prop := fun A ↦ Q_S A ∨ A.1 ≤ V
      have hPairCov (A : P_T) : A.1 = (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V) := by
        apply Opens.ext; ext x
        simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov (A.2 hx))
          refine i.cases (fun hi ↦ Or.inl ⟨hx, hi⟩) (fun j hj ↦ Or.inr ⟨hx, ?_⟩) hi
          exact (Finset.le_sup (f := fun l : Fin (m + 1) ↦ s l.succ) (Finset.mem_univ j)) hj
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hPairAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_pair A ≫ F_T) := by
        intro A
        apply (isLimitDiagram_posetCone_sub_iff T (fun B ↦ B ≤ s 0 ∨ B ≤ V)
          (borelMoorePresheaf X k) A).2
        have hEqA : A.1 = (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V) := hPairCov A
        have hInf : ∀ B : Opens (ULift.{u + 1} X), B ≤ A.1 ⊓ s 0 → B ≤ A.1 ⊓ V →
            B ≤ (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V) := fun _ h1 h2 ↦ le_inf h1 h2
        have hQiff : ∀ B : Opens (ULift.{u + 1} X), B ≤ A.1 →
            ((B ≤ s 0 ∨ B ≤ V) ↔ B ≤ A.1 ⊓ s 0 ∨ B ≤ A.1 ⊓ V) := fun B hBA ↦ by
          constructor
          · rintro (h | h)
            · exact Or.inl (le_inf hBA h)
            · exact Or.inr (le_inf hBA h)
          · rintro (h | h)
            · exact Or.inl (h.trans inf_le_right)
            · exact Or.inr (h.trans inf_le_right)
        rw [isLimitDiagram_posetCone_union_iff_isPullbackSquare (fun B ↦ B ≤ s 0 ∨ B ≤ V)
          (borelMoorePresheaf X k)
          (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V) (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V))
          inf_le_left inf_le_left inf_le_left inf_le_right hInf hQiff]
        have hPb := isPullbackSquare_borelMoorePresheaf_union X k (A.1 ⊓ s 0) (A.1 ⊓ V)
        have hSqEq : posetSquare (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
            (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) inf_le_left inf_le_left inf_le_left inf_le_right =
            posetSquare (w := (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V)) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
            (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) le_sup_left le_sup_right inf_le_left inf_le_right := by
          apply nerve_poset_op_hom_ext
          intro p
          dsimp only [posetSquare]
          change (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p) =
            (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p)
          generalize squareIsoNerve.hom.app (op ⦋0⦌) p = q
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          rw [Fin.eq_zero i]
          change (posetSquareFunctor (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
              (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) inf_le_left inf_le_left inf_le_left inf_le_right).obj
              (q.obj 0) =
            (posetSquareFunctor (w := (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V)) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
              (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) le_sup_left le_sup_right inf_le_left inf_le_right).obj
              (q.obj 0)
          cases hq0 : q.obj 0 with
          | up ab =>
            rcases ab with ⟨a, b⟩
            fin_cases a <;> fin_cases b
            · exact congrArg Opposite.op hEqA
            · rfl
            · rfl
            · rfl
        rw [hSqEq]
        exact hPb
      have hPairLeAug : ∀ A, Q_pair A → Q_aug A := fun A hA ↦
        hA.imp (fun h0 ↦ hS h0 (hs 0)) id
      have hAugAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_aug A ≫ F_T) :=
        (isLimitDiagram_posetCone_of_middle hPairLeAug F_T (fun A _ ↦ hPairAll A)).2 hPairAll
      have hMidS : ∀ A : P_T, Q_aug A → IsLimitDiagram (posetCone Q_S A ≫ F_T) := by
        intro A hA
        rcases hA with hAS | hAV
        · exact isLimitDiagram_posetCone_of_mem F_T hAS
        · apply (isLimitDiagram_posetCone_sub_iff T (· ∈ S) (borelMoorePresheaf X k) A).2
          exact ih A.1 S hS (fun j ↦ s j.succ) (fun j ↦ hs j.succ) (fun x hx ↦ hVCov (hAV hx))
      have hSAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_S A ≫ F_T) :=
        (isLimitDiagram_posetCone_of_middle (fun _ h ↦ Or.inl h) F_T hMidS).1 hAugAll
      exact (isLimitDiagram_posetCone_sub_iff T (· ∈ S) (borelMoorePresheaf X k) ⟨T, le_rfl⟩).1
        (hSAll ⟨T, le_rfl⟩)

/-- The finite-union closure `finSupSieve S` of a sieve `S`: opens contained in a finite union
of elements of `S`. -/
def finSupSieve {Y : Type (u + 1)} [TopologicalSpace Y] (S : Set (Opens Y)) : Set (Opens Y) :=
  { V | ∃ t : Finset (Opens Y), (∀ W ∈ t, W ∈ S) ∧ V ≤ t.sup id }

theorem isCoveringSieve_finSupSieve {Y : Type (u + 1)} [TopologicalSpace Y]
    {U : Opens Y} {S : Set (Opens Y)} (hS : IsCoveringSieve U S) :
    IsCoveringSieve U (finSupSieve S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hBA ⟨t, ht, hAt⟩
    exact ⟨t, ht, hBA.trans hAt⟩
  · rintro V ⟨t, ht, hVt⟩
    exact hVt.trans (Finset.sup_le fun W hW ↦ hS.2.1 W (ht W hW))
  · intro x hx
    obtain ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hS.2.2 hx)
    exact Set.mem_iUnion₂.mpr ⟨W, ⟨{W}, by simp [hWS], by simp⟩, hxW⟩

theorem finSupSieve_nonempty {Y : Type (u + 1)} [TopologicalSpace Y] (S : Set (Opens Y)) :
    (finSupSieve S).Nonempty :=
  ⟨⊥, ∅, by simp, bot_le⟩

theorem finSupSieve_sup_mem {Y : Type (u + 1)} [TopologicalSpace Y] (S : Set (Opens Y))
    {V₁ V₂ : Opens Y} (h₁ : V₁ ∈ finSupSieve S) (h₂ : V₂ ∈ finSupSieve S) :
    V₁ ⊔ V₂ ∈ finSupSieve S := by
  rcases h₁ with ⟨t₁, ht₁, hV₁⟩
  rcases h₂ with ⟨t₂, ht₂, hV₂⟩
  refine ⟨t₁ ∪ t₂, fun W hW ↦ (Finset.mem_union.mp hW).elim (ht₁ W) (ht₂ W), ?_⟩
  rw [Finset.sup_union]
  exact sup_le_sup hV₁ hV₂

/-- **Unconditional reduction of arbitrary covering-sieve descent to directed-union descent**:
for every space `X`, field `k`, open `U`, and covering sieve `S` on `U`,
`posetCone (· ∈ S) U ≫ borelMoorePresheaf X k` is a limit diagram in `ModCat k` if and only if
`posetCone (· ∈ finSupSieve S) U ≫ borelMoorePresheaf X k` is a limit diagram in `ModCat k`. -/
theorem isLimitDiagram_posetCone_sieve_iff_finSup
    (U : Opens (ULift.{u + 1} X)) (S : Set (Opens (ULift.{u + 1} X)))
    (hS : IsCoveringSieve U S) :
    IsLimitDiagram (posetCone (· ∈ S) U ≫ borelMoorePresheaf X k) ↔
      IsLimitDiagram (posetCone (· ∈ finSupSieve S) U ≫ borelMoorePresheaf X k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let P_S := { A : Opens (ULift.{u + 1} X) // A = U ∨ A ∈ finSupSieve S }
  let inclS : P_Sᵒᵖ ⥤ (Opens (ULift.{u + 1} X))ᵒᵖ :=
    { obj := fun A ↦ op A.unop.1
      map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
  let F_S : nerve P_Sᵒᵖ ⟶ ModCat k := nerveMap inclS ≫ borelMoorePresheaf X k
  let Q₀ : P_S → Prop := fun A ↦ A.1 ∈ S
  let Q₁ : P_S → Prop := fun A ↦ A.1 ∈ finSupSieve S
  have hQ01 : ∀ A, Q₀ A → Q₁ A := fun A hA ↦
    ⟨{A.1}, fun W hW ↦ by rwa [Finset.mem_singleton.mp hW], by simp⟩
  have hSubIff : ∀ (Q : Opens (ULift.{u + 1} X) → Prop) (hQ : ∀ V, Q V → V = U ∨ V ∈ finSupSieve S)
      (A : P_S),
      IsLimitDiagram (posetCone (fun B : P_S ↦ Q B.1) A ≫ F_S) ↔
        IsLimitDiagram (posetCone Q A.1 ≫ borelMoorePresheaf X k) := by
    intro Q hQ A
    let eCat : nerve (posetSubBelow (fun B : P_S ↦ Q B.1) A)ᵒᵖ ≅
        nerve (posetSubBelow Q A.1)ᵒᵖ :=
      { hom := nerveMap
          { obj := fun v ↦ op ⟨v.unop.1.1, v.unop.2.1, v.unop.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        inv := nerveMap
          { obj := fun v ↦ op ⟨⟨v.unop.1, hQ _ v.unop.2.2⟩, v.unop.2.1, v.unop.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        hom_inv_id := by
          apply nerve_poset_op_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        inv_hom_id := by
          apply nerve_poset_op_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    have hCone : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eCat.hom) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫ posetCone Q A.1 =
        posetCone (fun B : P_S ↦ Q B.1) A ≫ nerveMap inclS := by
      apply nerve_join_hom_ext
      · intro _
        rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
          posetCone_inl, ← Category.assoc, posetCone_inl, SSet.const_comp]
        rfl
      · intro _
        rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
          posetCone_inr, ← Category.assoc, posetCone_inr]
        rfl
    have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eCat.hom) ≫
        (posetCone Q A.1 ≫ borelMoorePresheaf X k) =
        posetCone (fun B : P_S ↦ Q B.1) A ≫ F_S :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ borelMoorePresheaf X k) hCone).trans
        (Category.assoc _ _ _))
    exact Eq.mp (congrArg (fun d ↦ IsLimitDiagram d ↔ IsLimitDiagram (posetCone Q A.1 ≫ borelMoorePresheaf X k)) hConeF)
      (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (SSet.opFunctor.mapIso eCat).hom)
        (posetCone Q A.1 ≫ borelMoorePresheaf X k)).symm
  have hQ0sub : ∀ V, V ∈ S → V = U ∨ V ∈ finSupSieve S := fun V hV ↦ Or.inr ⟨{V}, by simp [hV], by simp⟩
  have hQ1sub : ∀ V, V ∈ finSupSieve S → V = U ∨ V ∈ finSupSieve S := fun _ hV ↦ Or.inr hV
  have hMid : ∀ A : P_S, Q₁ A → IsLimitDiagram (posetCone Q₀ A ≫ F_S) := by
    intro A ⟨t, ht, hAt⟩
    apply (hSubIff (· ∈ S) hQ0sub A).2
    let e := (Fintype.equivFin t).symm
    refine isLimitDiagram_posetCone_of_finCover X k (Fintype.card t) A.1 S hS.1
      (fun i ↦ (e i).1) (fun i ↦ ht _ (e i).2) ?_
    intro x hx
    have hxt : x ∈ ((t.sup id : Opens (ULift.{u + 1} X)) : Set (ULift.{u + 1} X)) := hAt hx
    have hsup : ∀ (fs : Finset (Opens (ULift.{u + 1} X))),
        ((fs.sup id : Opens (ULift.{u + 1} X)) : Set (ULift.{u + 1} X)) =
          ⋃ W ∈ fs, (W : Set (ULift.{u + 1} X)) := by
      intro fs
      induction fs using Finset.induction_on with
      | empty => simp
      | insert a s _ ihs =>
        rw [Finset.sup_insert, Opens.coe_sup, ihs]
        ext y; simp [Finset.mem_insert]
    rw [hsup t] at hxt
    obtain ⟨W, hWt, hxW⟩ := Set.mem_iUnion₂.mp hxt
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨W, hWt⟩, by simpa using hxW⟩
  have hTrans := isLimitDiagram_posetCone_of_middle hQ01 F_S hMid
  let uP : P_S := ⟨U, Or.inl rfl⟩
  constructor
  · intro h
    have h0All : ∀ A : P_S, IsLimitDiagram (posetCone Q₀ A ≫ F_S) := fun A ↦ by
      rcases A.2 with hAU | hAfin
      · have hEq : A = uP := Subtype.ext hAU
        subst hEq
        exact (hSubIff (· ∈ S) hQ0sub uP).2 h
      · exact hMid A hAfin
    exact (hSubIff (· ∈ finSupSieve S) hQ1sub uP).1 (hTrans.2 h0All uP)
  · intro h
    have h1All : ∀ A : P_S, IsLimitDiagram (posetCone Q₁ A ≫ F_S) := fun A ↦ by
      rcases A.2 with hAU | hAfin
      · have hEq : A = uP := Subtype.ext hAU
        subst hEq
        exact (hSubIff (· ∈ finSupSieve S) hQ1sub uP).2 h
      · exact isLimitDiagram_posetCone_of_mem F_S hAfin
    exact (hSubIff (· ∈ S) hQ0sub uP).1 (hTrans.1 h1All uP)

/-- Helper: left inclusion into the ordinary left cone `ordinaryLeftConeIso`. -/
private theorem simplicialJoinInl_comp_ordinaryLeftConeIso_inv {C : Type u} [SmallCategory C] :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C) ≫ (ordinaryLeftConeIso C).inv =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap (Join.inclLeft (ULift.{u} (Fin 1)) C) := by
  dsimp only [ordinaryLeftConeIso]
  rw [Iso.trans_inv, ← Category.assoc]
  exact (congrArg (· ≫ (nerveJoinIso (ULift.{u} (Fin 1)) C).inv)
    (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
      (stdSimplex.isoNerve.{u} 0).hom (𝟙 (nerve C)))).trans
    ((Category.assoc _ _ _).trans
      (congrArg ((stdSimplex.isoNerve.{u} 0).hom ≫ ·) (nerveJoinIso_inl' (ULift.{u} (Fin 1)) C)))

/-- Helper: left inclusion commutes with `simplicialLeftConeFunctor.map`. -/
private theorem simplicialJoinInl_comp_simplicialLeftConeFunctor_map {K L : SSet.{u + 1}}
    (f : K ⟶ L) :
    simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ simplicialLeftConeFunctor.map f =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) L :=
  (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
    (𝟙 (Δ[0] : SSet.{u + 1})) f).trans (Category.id_comp _)

/-- Helper: right inclusion commutes with `simplicialLeftConeFunctor.map`. -/
private theorem simplicialJoinInr_comp_simplicialLeftConeFunctor_map {K L : SSet.{u + 1}}
    (f : K ⟶ L) :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫ simplicialLeftConeFunctor.map f =
      f ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) L :=
  LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (Δ[0] : SSet.{u + 1})) f

/-- Helper: left inclusion into the lifted left cone `liftedLeftConeIso`. -/
private theorem simplicialJoinInl_comp_liftedLeftConeIso_inv {C : Type u} [SmallCategory C] :
    simplicialJoinInl (Δ[0] : SSet.{u + 1}) ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≫
        (liftedLeftConeIso C).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C) ≫ (ordinaryLeftConeIso C).inv) := by
  rw [Iso.comp_inv_eq]
  have h1 : (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C)) ≫
      (uliftJoinIso.{u, u + 1} (Δ[0] : SSet.{u}) (nerve C)).hom =
      simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))
        ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) :=
    uliftJoinIso_inl (Δ[0] : SSet.{u}) (nerve C)
  have h2 : simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))
        ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≫
      simplicialJoinBifunctor.map ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ×ₘ
        𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))) =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom (𝟙 _)
  have hstep : (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C) ≫ (ordinaryLeftConeIso C).inv) ≫
      (liftedLeftConeIso C).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) := by
    calc (SSet.uliftFunctor.{u + 1, u}).map
            (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C) ≫ (ordinaryLeftConeIso C).inv) ≫
          (liftedLeftConeIso C).hom
        = ((SSet.uliftFunctor.{u + 1, u}).map
            (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C) ≫
              (ordinaryLeftConeIso C).inv ≫ (ordinaryLeftConeIso C).hom) ≫
            (uliftJoinIso.{u, u + 1} (Δ[0] : SSet.{u}) (nerve C)).hom) ≫
          simplicialJoinBifunctor.map ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ×ₘ
            𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))) := by
          simp only [liftedLeftConeIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
            CategoryTheory.Functor.map_comp, Category.assoc]
          rfl
      _ = ((SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve C)) ≫
            (uliftJoinIso.{u, u + 1} (Δ[0] : SSet.{u}) (nerve C)).hom) ≫
          simplicialJoinBifunctor.map ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ×ₘ
            𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))) := by
          rw [Iso.inv_hom_id, Category.comp_id]
      _ = (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) :=
          (congrArg (· ≫ _) h1).trans h2
  rw [Category.assoc, hstep, Iso.inv_hom_id_assoc]

/-- Left-vertex comparison for `posetCone_eq_liftedLeftConeIso`. -/
private theorem posetCone_eq_liftedLeftConeIso_inl
    (U : Opens (ULift.{u + 1} X)) (D : Set (Opens (ULift.{u + 1} X)))
    {J : Type u} [PartialOrder J]
    (eSub : nerve (posetSubBelow (· ∈ D) U)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve Jᵒᵖ))
    (eOpensIso : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)ᵒᵖ))
    (heOpensInv : ∀ y : Opens X,
      eOpensIso.inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op y))) =
        posetOpVertex ((uliftOpensEquiv X).symm y))
    (Gcone : Join (ULift.{u} (Fin 1)) Jᵒᵖ ⥤ (Opens X)ᵒᵖ)
    (hGleft : Gcone.obj (Join.left (ULift.up 0)) = op (uliftOpensEquiv X U))
    (x : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
        posetCone (· ∈ D) U).app (op ⦋0⦌) x =
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
        simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv).app (op ⦋0⦌) x := by
  have hL : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      posetCone (· ∈ D) U).app (op ⦋0⦌) x = posetOpVertex U := by
    rw [posetCone_inl]; rfl
  have hR1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve Jᵒᵖ) ≫ (ordinaryLeftConeIso Jᵒᵖ).inv) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (liftedLeftConeIso Jᵒᵖ).inv)
        (simplicialJoinInl_comp_simplicialLeftConeFunctor_map eSub.hom)).trans
        simplicialJoinInl_comp_liftedLeftConeIso_inv)
  have hInlOrd : (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve Jᵒᵖ) ≫
      (ordinaryLeftConeIso Jᵒᵖ).inv).app (op ⦋0⦌)
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv.app (op ⦋0⦌) x).down =
      nerveEquiv.symm (Join.left (ULift.up 0)) := by
    rw [ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinInl_comp_ordinaryLeftConeIso_inv (C := Jᵒᵖ)) (op ⦋0⦌))]
    refine ComposableArrows.ext₀ ?_
    change Join.left _ = Join.left (ULift.up 0)
    congr 1; apply ULift.ext; exact Fin.eq_zero _
  have hcomp : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve Jᵒᵖ) ≫ (ordinaryLeftConeIso Jᵒᵖ).inv) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv := by
    have h0 := congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv) hR1
    simpa only [Category.assoc] using h0
  have hG0 : (nerveMap Gcone).app (op ⦋0⦌) (nerveEquiv.symm (Join.left (ULift.up 0))) =
      nerveEquiv.symm (op (uliftOpensEquiv X U)) :=
    ComposableArrows.ext₀ hGleft
  have hR : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv).app (op ⦋0⦌) x =
      posetOpVertex U := by
    rw [hcomp]
    change eOpensIso.inv.app (op ⦋0⦌)
      (ULift.up ((nerveMap Gcone).app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) (nerve Jᵒᵖ) ≫
          (ordinaryLeftConeIso Jᵒᵖ).inv).app (op ⦋0⦌)
          ((uliftStdIso.{u, u + 1} ⦋0⦌).inv.app (op ⦋0⦌) x).down))) = posetOpVertex U
    rw [hInlOrd, hG0, heOpensInv, OrderIso.symm_apply_apply]
  exact hL.trans hR.symm

/-- Right-vertex comparison for `posetCone_eq_liftedLeftConeIso`. -/
private theorem posetCone_eq_liftedLeftConeIso_inr
    (U : Opens (ULift.{u + 1} X)) (D : Set (Opens (ULift.{u + 1} X)))
    {J : Type u} [PartialOrder J]
    (eJ : posetSubBelow (· ∈ D) U ≃o J)
    (eSub : nerve (posetSubBelow (· ∈ D) U)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve Jᵒᵖ))
    (heSub : ∀ x : (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) _⦋0⦌,
      eSub.hom.app (op ⦋0⦌) x = ULift.up (nerveEquiv.symm (op (eJ (nerveEquiv x).unop))))
    (eOpensIso : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)ᵒᵖ))
    (heOpensInv : ∀ y : Opens X,
      eOpensIso.inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op y))) =
        posetOpVertex ((uliftOpensEquiv X).symm y))
    (Gcone : Join (ULift.{u} (Fin 1)) Jᵒᵖ ⥤ (Opens X)ᵒᵖ)
    (hGright : ∀ v : posetSubBelow (· ∈ D) U,
      Gcone.obj (Join.right (op (eJ v))) = op (uliftOpensEquiv X v.1))
    (x : (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) _⦋0⦌) :
    (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
        posetCone (· ∈ D) U).app (op ⦋0⦌) x =
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
        simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv).app (op ⦋0⦌) x := by
  have hBaseR : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv =
      eSub.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (Join.inclRight (ULift.{u} (Fin 1)) Jᵒᵖ)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (liftedLeftConeIso Jᵒᵖ).inv)
        (simplicialJoinInr_comp_simplicialLeftConeFunctor_map eSub.hom)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (eSub.hom ≫ ·) ((Iso.comp_inv_eq _).2 (liftedLeftConeIso_base Jᵒᵖ).symm))))
  have hL : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      posetCone (· ∈ D) U).app (op ⦋0⦌) x =
      posetOpVertex (nerveEquiv x).unop.1 := by
    rw [posetCone_inr]
    exact ComposableArrows.ext₀ rfl
  have hcomp : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv =
      eSub.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (Join.inclRight (ULift.{u} (Fin 1)) Jᵒᵖ)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv := by
    have h0 := congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv) hBaseR
    simpa only [Category.assoc] using h0
  have hG0 : (nerveMap Gcone).app (op ⦋0⦌)
      ((nerveMap (Join.inclRight (ULift.{u} (Fin 1)) Jᵒᵖ)).app (op ⦋0⦌)
        (nerveEquiv.symm (op (eJ (nerveEquiv x).unop)))) =
      nerveEquiv.symm (op (uliftOpensEquiv X (nerveEquiv x).unop.1)) :=
    ComposableArrows.ext₀ (hGright (nerveEquiv x).unop)
  have hR : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ≫
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv).app (op ⦋0⦌) x =
      posetOpVertex (nerveEquiv x).unop.1 := by
    rw [hcomp]
    change eOpensIso.inv.app (op ⦋0⦌)
      (ULift.up ((nerveMap Gcone).app (op ⦋0⦌)
        ((nerveMap (Join.inclRight (ULift.{u} (Fin 1)) Jᵒᵖ)).app (op ⦋0⦌)
          (eSub.hom.app (op ⦋0⦌) x).down))) = _
    rw [heSub x, hG0, heOpensInv, OrderIso.symm_apply_apply]
  exact hL.trans hR.symm

/-- Pure poset cone comparison relating `posetCone` on `Opens (ULift X)` to `liftedLeftConeIso`
on `J = posetSubBelow (· ∈ D₀) U₀`. -/
private theorem posetCone_eq_liftedLeftConeIso
    (U : Opens (ULift.{u + 1} X)) (D : Set (Opens (ULift.{u + 1} X)))
    {J : Type u} [PartialOrder J]
    (eJ : posetSubBelow (· ∈ D) U ≃o J)
    (eSub : nerve (posetSubBelow (· ∈ D) U)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve Jᵒᵖ))
    (heSub : ∀ x : (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) _⦋0⦌,
      eSub.hom.app (op ⦋0⦌) x = ULift.up (nerveEquiv.symm (op (eJ (nerveEquiv x).unop))))
    (eOpensIso : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)ᵒᵖ))
    (heOpensInv : ∀ y : Opens X,
      eOpensIso.inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op y))) =
        posetOpVertex ((uliftOpensEquiv X).symm y))
    (Gcone : Join (ULift.{u} (Fin 1)) Jᵒᵖ ⥤ (Opens X)ᵒᵖ)
    (hGleft : Gcone.obj (Join.left (ULift.up 0)) = op (uliftOpensEquiv X U))
    (hGright : ∀ v : posetSubBelow (· ∈ D) U,
      Gcone.obj (Join.right (op (eJ v))) = op (uliftOpensEquiv X v.1)) :
    posetCone (· ∈ D) U ≫ eOpensIso.hom =
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) := by
  suffices h : (posetCone (· ∈ D) U : simplicialLeftCone (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) ⟶ _) =
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv by
    calc posetCone (· ∈ D) U ≫ eOpensIso.hom
        = (simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫ eOpensIso.inv) ≫ eOpensIso.hom :=
          congrArg (· ≫ eOpensIso.hom) h
      _ = simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact nerve_join_hom_ext
    (posetCone_eq_liftedLeftConeIso_inl X U D eSub eOpensIso heOpensInv Gcone hGleft)
    (posetCone_eq_liftedLeftConeIso_inr X U D eJ eSub heSub eOpensIso heOpensInv Gcone hGright)

/-- Abstract `modCatConeNerve` factorization through `modCatDiagramNerve`. -/
private theorem modCatConeNerve_eq_comp_modCatDiagramNerve
    {J C : Type u} [SmallCategory J] [SmallCategory C]
    {F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Limits.Cone F)
    (G : Join (ULift.{u} (Fin 1)) J ⥤ C)
    (H : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (hExt : ∀ {Dcat : Type (u + 1)} [SmallCategory Dcat]
      (L : ChainComplex (ModuleCat.{u} k) ℤ ⥤ Dcat),
      ordinaryLeftConeExtension.{u, u + 1} (L.mapCone c) = G ⋙ (H ⋙ L)) :
    BorelMooreFilteredDescent.modCatConeNerve c =
      (liftedLeftConeIso J).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫
        BorelMooreFilteredDescent.modCatDiagramNerve H := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have h1 : strictConeNerve ((BorelMooreFilteredDescent.liftedModCatOrdinary k).mapCone c) =
      (liftedLeftConeIso J).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫
        liftedStrictDiagramNerve.{u, u + 1} (H ⋙ BorelMooreFilteredDescent.liftedModCatOrdinary k) := by
    dsimp only [strictConeNerve]
    rw [hExt (BorelMooreFilteredDescent.liftedModCatOrdinary k),
      ← liftedStrictDiagramNerve_restrict.{u, u + 1} G]
  dsimp only [BorelMooreFilteredDescent.modCatConeNerve,
    BorelMooreFilteredDescent.modCatDiagramNerve]
  rw [h1, Category.assoc, Category.assoc]

/-- Canonical isomorphism `nerve (Opens (ULift X))ᵒᵖ ≅ ulift (nerve (Opens X)ᵒᵖ)`. -/
private def nerveOpensULiftIso :
    nerve (Opens (ULift.{u + 1} X))ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)ᵒᵖ) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦ ULift.up (c ⋙ (uliftOpensEquiv X).monotone.functor.op)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦ c.down ⋙ (uliftOpensEquiv X).symm.monotone.functor.op
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun i ↦ congrArg Opposite.op ((uliftOpensEquiv X).symm_apply_apply _))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun i ↦ congrArg Opposite.op ((uliftOpensEquiv X).apply_symm_apply _))
      (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Factoring `borelMoorePresheaf X k` through `BorelMooreFilteredDescent.modCatDiagramNerve`. -/
private theorem borelMoorePresheaf_eq_comp_modCatDiagramNerve :
    borelMoorePresheaf X k =
      (nerveOpensULiftIso X).hom ≫
        BorelMooreFilteredDescent.modCatDiagramNerve (borelMooreFunctor X k) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let M := ForgetEnrichment SSet.{u + 1}
    (TransportEnrichment SSet.uliftFunctor.{u + 1, u} (ChainComplex (ModuleCat.{u} k) ℤ))
  let hLift : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)ᵒᵖ) ⟶ nerve M :=
    { app := fun _ ↦ ↾fun c ↦ c.down ⋙ (borelMooreFunctor X k ⋙ BorelMooreFilteredDescent.liftedModCatOrdinary k)
      naturality := fun _ _ _ ↦ rfl }
  have h1 : nerveMap (((uliftOpensEquiv X).monotone.functor.op ⋙ borelMooreFunctor X k) ⋙
      modCatEnrichedFunctor k) = (nerveOpensULiftIso X).hom ≫ hLift := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  dsimp only [borelMoorePresheaf, BorelMooreFilteredDescent.modCatDiagramNerve,
    liftedStrictDiagramNerve]
  exact (ordinaryToModCat_eq_ordinaryToSimplicialNerve _).trans
    ((congrArg (· ≫ ordinaryToSimplicialNerve M ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom) h1).trans
      (by simp only [Category.assoc]; rfl))

private theorem eq_comp_of_tri {A B C D E : SSet.{u + 1}}
    (p : A ⟶ B) (e : B ⟶ C) (q : A ⟶ D) (r : D ⟶ C) (f : C ⟶ E) (t : A ⟶ E) (u : D ⟶ E)
    (h1 : t = p ≫ e ≫ f) (h2 : p ≫ e = q ≫ r) (h3 : u = r ≫ f) : t = q ≫ u := by
  rw [h1, ← Category.assoc, h2, Category.assoc, h3]

private theorem posetCone_borelMoorePresheaf_eq
    (U : Opens (ULift.{u + 1} X)) (D : Set (Opens (ULift.{u + 1} X)))
    {U₀ : Opens X} {D₀ : Set (Opens X)}
    (hU₀ : U₀ = uliftOpensEquiv X U)
    (Ufun : posetSubBelow (· ∈ D₀) U₀ ⥤ Opens X)
    (hUfun_obj : ∀ j, Ufun.obj j = j.1)
    (hUV : (⨆ j : posetSubBelow (· ∈ D₀) U₀, Ufun.obj j) = U₀)
    (eJ : posetSubBelow (· ∈ D) U ≃o posetSubBelow (· ∈ D₀) U₀)
    (heJ : ∀ v, (eJ v).1 = uliftOpensEquiv X v.1)
    (eSub : nerve (posetSubBelow (· ∈ D) U)ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (posetSubBelow (· ∈ D₀) U₀)ᵒᵖ))
    (heSub : ∀ x : (nerve (posetSubBelow (· ∈ D) U)ᵒᵖ) _⦋0⦌,
      eSub.hom.app (op ⦋0⦌) x = ULift.up (posetOpVertex (eJ (x.obj 0).unop))) :
    posetCone (· ∈ D) U ≫ borelMoorePresheaf X k =
      simplicialLeftConeFunctor.map eSub.hom ≫
        BorelMooreFilteredDescent.modCatConeNerve
          (BorelMooreFilteredDescent.borelMooreCone (k := k) Ufun U₀ hUV) := by
  let J := posetSubBelow (· ∈ D₀) U₀
  have hUfun_eq : Ufun =
      { obj := Subtype.val
        map := fun f ↦ homOfLE (leOfHom f) } :=
    CategoryTheory.Functor.ext hUfun_obj (fun _ _ _ ↦ Subsingleton.elim _ _)
  subst hUfun_eq
  let Gcone : Join (ULift.{u} (Fin 1)) Jᵒᵖ ⥤ (Opens X)ᵒᵖ :=
    Join.mkFunctor
      ((CategoryTheory.Functor.const _).obj (op U₀))
      (CategoryTheory.Functor.op { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) })
      { app := fun p ↦ (homOfLE p.2.unop.2.1).op
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hExtGen : ∀ {Dcat : Type (u + 1)} [SmallCategory Dcat]
      (L : ChainComplex (ModuleCat.{u} k) ℤ ⥤ Dcat),
      ordinaryLeftConeExtension.{u, u + 1} (L.mapCone
        (BorelMooreFilteredDescent.borelMooreCone (k := k)
          { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV)) =
      Gcone ⋙ (borelMooreFunctor X k ⋙ L) := by
    intro Dcat _ L
    have hπ (b : Jᵒᵖ) :
        (BorelMooreFilteredDescent.borelMooreCone (k := k)
          { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV).π.app b =
          (borelMooreFunctor X k).map (homOfLE b.unop.2.1).op := rfl
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y m ↦ ?_)
    induction m using Join.homInduction with
    | left a b f =>
      have hab : a = b := ULift.ext (Subsingleton.elim a.down b.down)
      subst hab
      have hf : f = 𝟙 a := Subsingleton.elim _ _
      subst hf
      change 𝟙 _ = 𝟙 _ ≫ L.map ((borelMooreFunctor X k).map (𝟙 (op U₀))) ≫ 𝟙 _
      rw [(borelMooreFunctor X k).map_id, L.map_id, Category.id_comp, Category.comp_id]
    | right a b f =>
      change L.map ((borelMooreFunctor X k).map (homOfLE (leOfHom f.unop)).op) =
        𝟙 _ ≫ L.map ((borelMooreFunctor X k).map (homOfLE (leOfHom f.unop)).op) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    | edge a b =>
      change L.map ((BorelMooreFilteredDescent.borelMooreCone (k := k)
          { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV).π.app b) =
        𝟙 _ ≫ L.map ((borelMooreFunctor X k).map (homOfLE b.unop.2.1).op) ≫ 𝟙 _
      rw [hπ b, Category.id_comp, Category.comp_id]
  have hRHS : BorelMooreFilteredDescent.modCatConeNerve
        (BorelMooreFilteredDescent.borelMooreCone (k := k)
          { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV) =
      (liftedLeftConeIso Jᵒᵖ).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) ≫
        BorelMooreFilteredDescent.modCatDiagramNerve (borelMooreFunctor X k) :=
    modCatConeNerve_eq_comp_modCatDiagramNerve k
      (BorelMooreFilteredDescent.borelMooreCone (k := k)
        { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV)
      Gcone (borelMooreFunctor X k) hExtGen
  have hPoset : posetCone (· ∈ D) U ≫ (nerveOpensULiftIso X).hom =
      simplicialLeftConeFunctor.map eSub.hom ≫ (liftedLeftConeIso Jᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone) :=
    posetCone_eq_liftedLeftConeIso X U D eJ eSub heSub
      (nerveOpensULiftIso X) (fun _ ↦ ComposableArrows.ext₀ rfl) Gcone
      (congrArg Opposite.op hU₀) (fun v ↦ congrArg Opposite.op (heJ v))
  exact eq_comp_of_tri
    (posetCone (· ∈ D) U) (nerveOpensULiftIso X).hom
    (simplicialLeftConeFunctor.map eSub.hom)
    ((liftedLeftConeIso Jᵒᵖ).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap Gcone))
    (BorelMooreFilteredDescent.modCatDiagramNerve (borelMooreFunctor X k))
    (posetCone (· ∈ D) U ≫ borelMoorePresheaf X k)
    (BorelMooreFilteredDescent.modCatConeNerve
      (BorelMooreFilteredDescent.borelMooreCone (k := k)
        { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } U₀ hUV))
    (congrArg (posetCone (· ∈ D) U ≫ ·) (borelMoorePresheaf_eq_comp_modCatDiagramNerve X k))
    hPoset
    (hRHS.trans (Category.assoc _ _ _).symm)

/-- **Unconditional directed-union descent for `borelMoorePresheaf X k`** on any compact Hausdorff
space `X` and field `k`, wired directly from Unit B's `BorelMooreFilteredDescent.isLimitDiagram_borelMoore_filtered`. -/
theorem isLimitDiagram_posetCone_of_directed [CompactSpace X] [T2Space X]
    (U : Opens (ULift.{u + 1} X)) (D : Set (Opens (ULift.{u + 1} X)))
    (hD : IsCoveringSieve U D) (hNe : D.Nonempty)
    (hSup : ∀ V₁ ∈ D, ∀ V₂ ∈ D, V₁ ⊔ V₂ ∈ D) :
    IsLimitDiagram (posetCone (· ∈ D) U ≫ borelMoorePresheaf X k) := by
  let U₀ : Opens X := uliftOpensEquiv X U
  let D₀ : Set (Opens X) := (uliftOpensEquiv X) '' D
  let J := posetSubBelow (· ∈ D₀) U₀
  have hFilt : CategoryTheory.IsFiltered J := by
    refine
      { nonempty := by
          obtain ⟨V, hV⟩ := hNe
          exact ⟨⟨uliftOpensEquiv X V, (uliftOpensEquiv X).monotone (hD.2.1 V hV), ⟨V, hV, rfl⟩⟩⟩
        cocone_objs := fun a b ↦ by
          rcases a.2.2 with ⟨V₁, hV₁, h1⟩
          rcases b.2.2 with ⟨V₂, hV₂, h2⟩
          let c : J := ⟨uliftOpensEquiv X (V₁ ⊔ V₂),
            (uliftOpensEquiv X).monotone (sup_le (hD.2.1 V₁ hV₁) (hD.2.1 V₂ hV₂)),
            ⟨V₁ ⊔ V₂, hSup V₁ hV₁ V₂ hV₂, rfl⟩⟩
          have ha : a ≤ c := by
            show a.1 ≤ uliftOpensEquiv X (V₁ ⊔ V₂)
            rw [← h1, map_sup]; exact le_sup_left
          have hb : b ≤ c := by
            show b.1 ≤ uliftOpensEquiv X (V₁ ⊔ V₂)
            rw [← h2, map_sup]; exact le_sup_right
          exact ⟨c, homOfLE ha, homOfLE hb, trivial⟩
        cocone_maps := fun _ _ f g ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩ }
  let Ufun : J ⥤ Opens X :=
    { obj := Subtype.val
      map := fun f ↦ homOfLE (leOfHom f) }
  have hUV : (⨆ j : J, Ufun.obj j) = U₀ := by
    apply le_antisymm
    · exact iSup_le fun j ↦ j.2.1
    · intro x hx
      have hx' : ULift.up x ∈ (U : Set (ULift.{u + 1} X)) := hx
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hD.2.2 hx')
      let j : J := ⟨uliftOpensEquiv X V, (uliftOpensEquiv X).monotone (hD.2.1 V hV), ⟨V, hV, rfl⟩⟩
      exact Opens.mem_iSup.2 ⟨j, hxV⟩
  have hLimB : IsLimitDiagram (BorelMooreFilteredDescent.modCatConeNerve
      (BorelMooreFilteredDescent.borelMooreCone (k := k) Ufun U₀ hUV)) :=
    BorelMooreFilteredDescent.isLimitDiagram_borelMoore_filtered (k := k) Ufun U₀ hUV
  let eJ : posetSubBelow (· ∈ D) U ≃o J :=
    { toFun := fun v ↦ ⟨uliftOpensEquiv X v.1, (uliftOpensEquiv X).monotone v.2.1, ⟨v.1, v.2.2, rfl⟩⟩
      invFun := fun w ↦ ⟨(uliftOpensEquiv X).symm w.1,
        by
          have h := (uliftOpensEquiv X).symm.monotone w.2.1
          rwa [OrderIso.symm_apply_apply] at h,
        by
          rcases w.2.2 with ⟨V, hV, hVw⟩
          rw [← hVw, OrderIso.symm_apply_apply]; exact hV⟩
      left_inv := fun v ↦ Subtype.ext ((uliftOpensEquiv X).symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext ((uliftOpensEquiv X).apply_symm_apply w.1)
      map_rel_iff' := fun {a b} ↦ (uliftOpensEquiv X).le_iff_le }
  let eSub : nerve (posetSubBelow (· ∈ D) U)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve Jᵒᵖ) :=
    { hom :=
        { app := fun _ ↦ TypeCat.ofHom fun c ↦ ULift.up (c ⋙ eJ.monotone.functor.op)
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ TypeCat.ofHom fun c ↦ c.down ⋙ eJ.symm.monotone.functor.op
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        refine CategoryTheory.Functor.ext (fun i ↦ congrArg Opposite.op (eJ.left_inv _))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        apply ULift.ext
        refine CategoryTheory.Functor.ext (fun i ↦ congrArg Opposite.op (eJ.right_inv _))
          (fun _ _ _ ↦ Subsingleton.elim _ _) }
  have hEq : posetCone (· ∈ D) U ≫ borelMoorePresheaf X k =
      simplicialLeftConeFunctor.map eSub.hom ≫
        BorelMooreFilteredDescent.modCatConeNerve
          (BorelMooreFilteredDescent.borelMooreCone (k := k) Ufun U₀ hUV) :=
    posetCone_borelMoorePresheaf_eq X k U D rfl Ufun (fun _ ↦ rfl) hUV eJ (fun _ ↦ rfl) eSub
      (fun _ ↦ congrArg ULift.up (ComposableArrows.ext₀ rfl))
  rw [hEq]
  exact (isLimitDiagram_iff_of_iso' eSub _).2 hLimB

/-- **Unconditional covering-sieve sheaf descent for `borelMoorePresheaf X k`** (Unit A + Unit B):
for any compact Hausdorff space `X : TopCat.{u}` and any field `k : Type u`, the Borel–Moore
presheaf `borelMoorePresheaf X k : nerve (Opens (ULift X))ᵒᵖ ⟶ ModCat k` satisfies HTT Definition
7.3.3.1 (`IsSheaf`). -/
theorem isSheaf_borelMoorePresheaf [CompactSpace X] [T2Space X] :
    IsSheaf (borelMoorePresheaf X k) := by
  intro U S hS
  exact (isLimitDiagram_posetCone_sieve_iff_finSup X k U S hS).2
    (isLimitDiagram_posetCone_of_directed X k U (finSupSieve S) (isCoveringSieve_finSupSieve hS)
      (finSupSieve_nonempty S) (fun _ h₁ _ h₂ ↦ finSupSieve_sup_mem S h₁ h₂))

end BorelMooreFiniteDescent

/-! ### Section 3: Universal Colimit-Preserving Sheaf Extension (HTT 5.1.5.6 + 7.3.3.3) -/

section SheafUniversalExtension

open HigherToposTheory.SpacesVsSetSheaves

private theorem yonedaEquiv_symm_map_local {X : SSet.{u + 1}} {m n : SimplexCategory}
    (f : op m ⟶ op n) (s : X.obj (op m)) :
    SSet.yonedaEquiv.symm (X.map f s) = SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm s := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hNat := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm s).naturality f)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m)))
  have hApp : (SSet.yonedaEquiv.symm s).app (op m) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m))) = s :=
    Equiv.apply_symm_apply SSet.yonedaEquiv s
  exact (congrArg (X.map f) hApp.symm).trans hNat.symm

/-- Postcomposition functor `C_{d/} ⟶ D_{(d ≫ F)/}` on simplicial undercategories. -/
private def simplicialUndercategoryPostcomp {K C D : SSet.{u + 1}}
    (d : K ⟶ C) (F : C ⟶ D) :
    simplicialUndercategory d ⟶ simplicialUndercategory (d ≫ F) where
  app n := ↾fun s ↦
    SSet.yonedaEquiv
      ((simplicialUndercategoryHomEquiv (d ≫ F) (SSet.stdSimplex.obj n.unop)).symm
        ⟨(simplicialUndercategoryHomEquiv d (SSet.stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm s)).val ≫ F,
          by
            rw [← Category.assoc,
              (simplicialUndercategoryHomEquiv d (SSet.stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm s)).property]⟩)
  naturality m n f := by
    rcases m with ⟨m⟩; rcases n with ⟨n⟩
    apply ConcreteCategory.hom_ext; intro s
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) =
      SSet.yonedaEquiv.symm ((simplicialUndercategory (d ≫ F)).map f (SSet.yonedaEquiv _))
    rw [Equiv.symm_apply_apply, yonedaEquiv_symm_map_local, Equiv.symm_apply_apply]
    apply (simplicialUndercategoryHomEquiv (d ≫ F) (SSet.stdSimplex.obj n)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply,
      simplicialUndercategoryHomEquiv_naturality (d ≫ F) (SSet.stdSimplex.map f.unop),
      Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc]
    congr 1
    have hs : SSet.yonedaEquiv.symm ((simplicialUndercategory d).map f s) =
        SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm s :=
      yonedaEquiv_symm_map_local f s
    change (simplicialUndercategoryHomEquiv d (SSet.stdSimplex.obj n)
      (SSet.yonedaEquiv.symm ((simplicialUndercategory d).map f s))).val = _
    rw [hs, simplicialUndercategoryHomEquiv_naturality d (SSet.stdSimplex.map f.unop)]

/-- `simplicialUndercategoryPostcomp d F` commutes with the projections to `C` and `D`. -/
private theorem simplicialUndercategoryPostcomp_projection {K C D : SSet.{u + 1}}
    (d : K ⟶ C) (F : C ⟶ D) :
    simplicialUndercategoryPostcomp d F ≫ simplicialUndercategoryProjection (d ≫ F) =
      simplicialUndercategoryProjection d ≫ F := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro s
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm
      (((simplicialUndercategoryPostcomp d F ≫
        simplicialUndercategoryProjection (d ≫ F)).app (op n)) s) =
      (SSet.yonedaEquiv.symm ((simplicialUndercategoryPostcomp d F).app (op n) s)) ≫
        simplicialUndercategoryProjection (d ≫ F) := by
    change SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection (d ≫ F)).app (op n)
      ((simplicialUndercategoryPostcomp d F).app (op n) s)) = _
    exact (SSet.yonedaEquiv_symm_comp _ _).symm
  have hR : SSet.yonedaEquiv.symm (((simplicialUndercategoryProjection d ≫ F).app (op n)) s) =
      (SSet.yonedaEquiv.symm s ≫ simplicialUndercategoryProjection d) ≫ F := by
    change SSet.yonedaEquiv.symm (F.app (op n) ((simplicialUndercategoryProjection d).app (op n) s)) = _
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  rw [hL, hR, simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryProjection_homEquiv]
  change simplicialJoinInr K (SSet.stdSimplex.obj n) ≫
      (simplicialUndercategoryHomEquiv (d ≫ F) (SSet.stdSimplex.obj n)
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc]

/-- On vertices, `simplicialUndercategoryPostcomp d F` sends `⟨c, hc⟩` to `⟨c ≫ F, ...⟩`. -/
private theorem simplicialUndercategoryPostcomp_vertex {K C D : SSet.{u + 1}}
    (d : K ⟶ C) (F : C ⟶ D) (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ C)
    (hc : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ c = d) :
    (simplicialUndercategoryPostcomp d F).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩) =
      (simplicialUndercategoryVertexEquiv (d ≫ F)).symm
        ⟨c ≫ F, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hc)⟩ := by
  apply (simplicialUndercategoryVertexEquiv (d ≫ F)).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply]
  have h1 : (simplicialUndercategoryVertexEquiv d
      ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩)).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv d) ⟨c, hc⟩)
  have h2 : (simplicialUndercategoryHomEquiv d Δ[0]
      (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩))).val = c :=
    (simplicialUndercategoryVertexEquiv_apply_val d _).symm.trans h1
  refine (simplicialUndercategoryVertexEquiv_apply_val (d ≫ F) _).trans ?_
  change (simplicialUndercategoryHomEquiv (d ≫ F) Δ[0]
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = c ≫ F
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact congrArg (· ≫ F) h2

/-- If two colimit cocones `q ≫ F` and `r ≫ F` in `D` are connected by the image of an
undercategory edge `eS : qV ⟶ rV` in `C_{d/}`, then the apex edge `wS ≫ F` is an equivalence edge. -/
private theorem isEquivalenceEdge_coconeEdge_postcomp {K C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    {d : K ⟶ C} (F : C ⟶ D)
    {q r : simplicialRightCone K ⟶ C}
    {hq : simplicialRightConeDiagram.app K ≫ q = d}
    {hr : simplicialRightConeDiagram.app K ≫ r = d}
    (hqF : IsColimitDiagram (q ≫ F)) (hrF : IsColimitDiagram (r ≫ F))
    (e : (simplicialUndercategory d).Edge
      ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩)
      ((simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (e.map (simplicialUndercategoryProjection d)).edge ≫ F) := by
  let : (simplicialUndercategory (d ≫ F)).Quasicategory :=
    quasicategory_simplicialUndercategory (d ≫ F)
  let eF := e.map (simplicialUndercategoryPostcomp d F)
  have hInitQ : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory (d ≫ F))
      ((simplicialUndercategoryPostcomp d F).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩)) := by
    rw [simplicialUndercategoryPostcomp_vertex d F q hq]
    exact (isInfinityColimit_iff_isColimitDiagram (d ≫ F) _).2 (by rw [Equiv.apply_symm_apply]; exact hqF)
  have hInitR : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory (d ≫ F))
      ((simplicialUndercategoryPostcomp d F).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩)) := by
    rw [simplicialUndercategoryPostcomp_vertex d F r hr]
    exact (isInfinityColimit_iff_isColimitDiagram (d ≫ F) _).2 (by rw [Equiv.apply_symm_apply]; exact hrF)
  obtain ⟨hIQ⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hInitQ).isInitial_homotopyCategory
  obtain ⟨hIR⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hInitR).isInitial_homotopyCategory
  have hIsoEF : IsIso (SSet.HomotopyCategory.homMk eF) :=
    isIso_of_isInitial hIQ hIR (SSet.HomotopyCategory.homMk eF)
  have hIsoProj : IsIso (SSet.HomotopyCategory.homMk
      (eF.map (simplicialUndercategoryProjection (d ≫ F)))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (d ≫ F))).map_isIso _
  have hEdgeEq : (eF.map (simplicialUndercategoryProjection (d ≫ F))).edge =
      SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (e.map (simplicialUndercategoryProjection d)).edge ≫ F) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (simplicialUndercategoryPostcomp d F ≫
      simplicialUndercategoryProjection (d ≫ F)).app (op ⦋1⦌) e.edge =
      (simplicialUndercategoryProjection d ≫ F).app (op ⦋1⦌) e.edge
    rw [simplicialUndercategoryPostcomp_projection d F]
  exact isIso_homMk_of_edge_eq _ _ hEdgeEq hIsoProj

/-- Equivalence edges under composition match `IsIso (homMk (e.map F))`. -/
private theorem isEquivalenceEdge_comp_iff_map_local {C D : SSet.{u + 1}} [D.Quasicategory]
    (F : C ⟶ D) {x y : C _⦋0⦌} (e : C.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ F) ↔
      IsIso (SSet.HomotopyCategory.homMk (e.map F)) := by
  have heq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ F) = (e.map F).edge := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  exact ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ F))) (e.map F) heq h,
    fun h ↦ isIso_homMk_of_edge_eq (e.map F) (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ F))) heq.symm h⟩

/-- A functor `F : P ⟶ D` which preserves small colimits and inverts generators of a strongly
saturated localization class factors through the localization `R` by a small-colimit-preserving
functor (adapted from `ColimitPreservingFunctorAccessibility.exists_comp_areHomotopic`). -/
private theorem exists_factor_through_localization
    {P Y D : SSet.{u + 1}} [P.Quasicategory] [Y.Quasicategory] [D.Quasicategory]
    (hP : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D)
    {R : P ⟶ Y} {G : Y ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint R G) (hG : SimplicialMap.IsFullyFaithful G)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ P)}
    (hS : stronglySaturatedClosure.{u + 1, u} S = {m | IsEquivalenceEdge (m ≫ R)})
    {t : P ⟶ D} (ht : PresheafAmbient.PreservesSmallColimits.{u, u + 1} t)
    (htS : S ⊆ {m | IsEquivalenceEdge (m ≫ t)}) :
    ∃ f : Y ⟶ D, PresheafAmbient.PreservesSmallColimits.{u, u + 1} f ∧ AreHomotopic (R ≫ f) t := by
  have hL : IsLocalizationFunctor R := ⟨G, adj, hG⟩
  have htR : InvertsLocalizationEdges R t := fun x y e he ↦ by
    have h : SSet.yonedaEquiv.symm e.edge ∈ stronglySaturatedClosure.{u + 1, u} S := by
      rw [hS]
      exact (isEquivalenceEdge_comp_iff_map_local R e).2 he
    exact (isEquivalenceEdge_comp_iff_map_local t e).1 (mem_stronglySaturatedClosure_iff.1 h _
      (isStronglySaturated_equivalenceKernel t hP hD ht) htS)
  obtain ⟨y, ⟨e⟩⟩ := (hL.mem_essImage_precomposition_iff t).2 htR
  obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv Y D).surjective y
  have he : AreHomotopic (R ≫ f) t := by
    refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨?_⟩)
    have h := congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre (C := D) R f)
    exact (eqToIso h).symm ≪≫ e
  refine ⟨f, (adj.preservesSmallColimits_comp_iff hG hP).1 ?_, he⟩
  intro K _ c hc
  exact (isColimitDiagram_iff_of_areHomotopic (he.comp_left c)).2 (ht c hc)

/-- A 2-simplex `σ : Δ[2] ⟶ C` with `d₂ σ` and `d₀ σ` equivalence edges has `d₁ σ` an
equivalence edge too (2-out-of-3 in `hC`). -/
private theorem isEquivalenceEdge_d1_of_d2_d0 {C : SSet.{u + 1}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ C)
    (h₂ : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h₀ : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let s := SSet.yonedaEquiv σ
  let e₂ : C.Edge (C.δ 1 (C.δ 2 s)) (C.δ 0 (C.δ 2 s)) := Edge.mk (C.δ (2 : Fin 3) s) rfl rfl
  let e₀ : C.Edge (C.δ 1 (C.δ 0 s)) (C.δ 0 (C.δ 0 s)) := Edge.mk (C.δ (0 : Fin 3) s) rfl rfl
  have hδ (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = C.δ i s := by
    rw [SSet.yonedaEquiv_comp]
    exact ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.δ i).op)
      (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1})))
  have h2eq : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) = e₂.edge := hδ 2
  have h0eq : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) = e₀.edge := hδ 0
  have h1eq : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) = C.δ (1 : Fin 3) s := hδ 1
  have hIso2 : IsIso (SSet.HomotopyCategory.homMk e₂) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))) e₂ h2eq h₂
  have hIso0 : IsIso (SSet.HomotopyCategory.homMk e₀) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))) e₀ h0eq h₀
  have hδ02 : C.δ (0 : Fin 2) (C.δ (2 : Fin 3) s) = C.δ (1 : Fin 2) (C.δ (0 : Fin 3) s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := C) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) s
  have hδ11 : C.δ (1 : Fin 2) (C.δ (1 : Fin 3) s) = C.δ (1 : Fin 2) (C.δ (2 : Fin 3) s) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := C) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) s).symm
  have hδ01 : C.δ (0 : Fin 2) (C.δ (1 : Fin 3) s) = C.δ (0 : Fin 2) (C.δ (0 : Fin 3) s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := C) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) s
  let e₂' : C.Edge (C.δ 1 (C.δ 2 s)) (C.δ 1 (C.δ 0 s)) := Edge.mk (C.δ (2 : Fin 3) s) rfl hδ02
  let e₁' : C.Edge (C.δ 1 (C.δ 2 s)) (C.δ 0 (C.δ 0 s)) := Edge.mk (C.δ (1 : Fin 3) s) hδ11 hδ01
  have hComp : SSet.HomotopyCategory.homMk e₂' ≫ SSet.HomotopyCategory.homMk e₀ =
      SSet.HomotopyCategory.homMk e₁' :=
    SSet.HomotopyCategory.homMk_comp_homMk ⟨s, rfl, rfl, rfl⟩
  have hIso2' : IsIso (SSet.HomotopyCategory.homMk e₂') :=
    isIso_homMk_of_edge_eq e₂ e₂' rfl hIso2
  have hIso1' : IsIso (SSet.HomotopyCategory.homMk e₁') := by
    rw [← hComp]; exact IsIso.comp_isIso
  exact isIso_homMk_of_edge_eq e₁' (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) h1eq.symm hIso1'

private theorem exists_edge_of_map_edge_of_isFullyFaithful {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] {g : X ⟶ Y} (hg : SimplicialMap.IsFullyFaithful g)
    {x y : X _⦋0⦌} (e : Y.Edge (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)) :
    Nonempty (X.Edge x y) := by
  obtain ⟨ff⟩ := hg.ordinary
  let f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y :=
    ff.preimage (SSet.HomotopyCategory.homMk e)
  obtain ⟨ef, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  exact ⟨ef⟩

private theorem exists_edge_of_printedYonedaEdge {A : SSet.{u}} [A.Quasicategory]
    {x y : A _⦋0⦌}
    (e : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj A.op)).obj spaces.{u}).Edge
      ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up x))
      ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up y))) :
    Nonempty (A.Edge x y) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨ef⟩ := exists_edge_of_map_edge_of_isFullyFaithful (printedYonedaEmbedding_isFullyFaithful A) e
  exact ⟨Edge.mk ef.edge.down (congrArg ULift.down ef.src_eq) (congrArg ULift.down ef.tgt_eq)⟩

private noncomputable def mapIso_vertex {C D : SSet.{u + 1}} (f : C ⟶ D) {x y : C _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) y) :=
  (SSet.mapHomotopyCategory f).mapIso e

private noncomputable def counitVertexIso {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adjHo : SSet.mapHomotopyCategory L ⊣ SSet.mapHomotopyCategory R)
    [IsIso adjHo.counit] (y : D _⦋0⦌) :
    SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)) ≅ SSet.HomotopyCategory.mk y :=
  have : IsIso (adjHo.counit.app (SSet.HomotopyCategory.mk y)) :=
    NatIso.isIso_app_of_isIso adjHo.counit _
  asIso (adjHo.counit.app (SSet.HomotopyCategory.mk y))

private def printedYonedaEdge_of_edge {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    (presheaves A).Edge (printedYonedaVertex x) (printedYonedaVertex y) :=
  let eU : ((SSet.uliftFunctor.{u + 1, u}).obj A).Edge (ULift.up x) (ULift.up y) :=
    Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  eU.map (printedYonedaEmbedding A)

/-- On `Opens X`, the image in `presheaves (nerve (Opens X))` of the representable set-sheaf
`smallReprOpen U'` is isomorphic in `h(presheaves (nerve (Opens X)))` to `printedYonedaVertex (posetVertex U)`
where `U = Homeomorph.ulift.opensCongr U'`. -/
private theorem nonempty_iso_presheavesOpensIso_inv_smallReprOpen
    {X : Type u} [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)]
    (U' : Opens (ULift.{u + 1} X)) :
    let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
    let U : Opens X := eU.opensCongr U'
    Nonempty (SSet.HomotopyCategory.mk
        ((presheavesOpensIso eU).inv.app (op ⦋0⦌)
          ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
            (nerveVertex (smallReprOpen U'))).val) ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex (posetVertex U))) := by
  intro eU U
  let S_U' := (setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌) (nerveVertex (smallReprOpen U'))
  let R_U := (presheavesOpensIso eU).inv.app (op ⦋0⦌) S_U'.val
  have hDiag : presheaves.vertexEquiv (nerve (Opens X)) R_U =
      (nerveOpensOpLiftIso eU).inv ≫ discreteSpacesDiagram (smallReprOpen U').obj := by
    have h1 := presheavesOpensIso_hom_vertex eU R_U
    have h2 : (presheavesOpensIso eU).hom.app (op ⦋0⦌) R_U = S_U'.val := by
      change ((presheavesOpensIso eU).inv ≫ (presheavesOpensIso eU).hom).app (op ⦋0⦌) S_U'.val = _
      rw [Iso.inv_hom_id]; rfl
    rw [h2] at h1
    have h3 : (functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} X))ᵒᵖ) spaces.{u}).symm S_U'.val =
        discreteSpacesDiagram (smallReprOpen U').obj :=
      sheafDiagram_setSheavesInclusion_vertex (smallReprOpen U')
    rw [h3] at h1
    rw [← Category.id_comp (presheaves.vertexEquiv _ R_U), ← Iso.inv_hom_id (nerveOpensOpLiftIso eU),
      Category.assoc, ← h1]
  have hVal (d : (nerve (Opens X)) _⦋0⦌) :
      (presheaves.vertexEquiv (nerve (Opens X)) R_U).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm d)) =
        spaces.ofKan (discreteKan (ULift.{u} (PLift (eU.opensCongr.symm (d.obj 0) ≤ U')))) := by
    rw [hDiag]
    have hInv : (nerveOpensOpLiftIso eU).inv.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm d)) =
        posetOpVertex (eU.opensCongr.symm (d.obj 0)) := by
      have hInj : Function.Injective ((nerveOpensOpLiftIso eU).hom.app (op ⦋0⦌)) :=
        ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((nerveOpensOpLiftIso eU).hom.app (op ⦋0⦌))))).1
      apply hInj
      have hId : (nerveOpensOpLiftIso eU).hom.app (op ⦋0⦌)
          ((nerveOpensOpLiftIso eU).inv.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm d))) =
          ULift.up (SSet.opObjEquiv.symm d) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOpensOpLiftIso eU).inv_hom_id (op ⦋0⦌)) _
      rw [hId]
      apply ULift.ext
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine ComposableArrows.ext₀ ?_
      have hOp : (SSet.opObjEquiv ((nerveOpIso (Opens X)).hom.app (op ⦋0⦌)
          (posetOpVertex (eU.opensCongr (eU.opensCongr.symm (d.obj 0)))))).obj 0 =
          eU.opensCongr (eU.opensCongr.symm (d.obj 0)) :=
        nerveOpIso_hom_app_obj (Opens X) (posetOpVertex (eU.opensCongr (eU.opensCongr.symm (d.obj 0)))) 0
      exact (eU.opensCongr.apply_symm_apply (d.obj 0)).symm.trans hOp.symm
    change (discreteSpacesDiagram (smallReprOpen U').obj).app (op ⦋0⦌)
      ((nerveOpensOpLiftIso eU).inv.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm d))) = _
    rw [hInv]
    exact discreteSpacesDiagram_vertex (smallReprOpen U').obj (op (eU.opensCongr.symm (d.obj 0)))
  have hTruncR : IsTruncatedObject (-1) R_U := by
    have hEq : R_U = functionSpaceVertexEquiv _ spaces.{u} (presheaves.vertexEquiv _ R_U) :=
      (Equiv.apply_symm_apply _ R_U).symm
    rw [hEq]
    refine isTruncatedObject_functionSpaceVertexEquiv
      (K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op) _ fun x ↦ ?_
    obtain ⟨d, hd⟩ := SSet.opObjEquiv.symm.surjective x.down
    have hx : x = ULift.up (SSet.opObjEquiv.symm d) := ULift.ext hd.symm
    rw [hx, hVal d]
    by_cases hle : eU.opensCongr.symm (d.obj 0) ≤ U'
    · let : Unique (ULift.{u} (PLift (eU.opensCongr.symm (d.obj 0) ≤ U'))) :=
        { default := ULift.up ⟨hle⟩
          uniq := fun a ↦ by cases a with | up a => cases a; rfl }
      exact ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_ofKan_discreteKan _)).mono (by omega)
    · rw [isTruncatedObject_spaces_iff (-1) (discreteKan _).obj]
      have : IsEmpty ((discreteKan (ULift.{u} (PLift (eU.opensCongr.symm (d.obj 0) ≤ U')))).obj _⦋0⦌) :=
        ⟨fun ⟨⟨h⟩⟩ ↦ hle h⟩
      exact isHomotopyTruncated_of_isEmpty (by omega)
  have hTruncJ : IsTruncatedObject (-1) (printedYonedaVertex (posetVertex U)) :=
    isTruncatedObject_printedYonedaVertex_opens (posetVertex U)
  have hSupp : presheaves.supportSieve R_U =
      presheaves.supportSieve (printedYonedaVertex (posetVertex U)) := by
    apply InfinitySieve.ext; intro c
    obtain ⟨d, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective c
    change Nonempty ((presheaves.kanValue R_U d).obj _⦋0⦌) ↔
      Nonempty ((presheaves.kanValue (printedYonedaVertex (posetVertex U)) d).obj _⦋0⦌)
    have hRne : Nonempty ((presheaves.kanValue R_U d).obj _⦋0⦌) ↔ d.obj 0 ≤ U := by
      have hk : presheaves.kanValue R_U d =
          discreteKan (ULift.{u} (PLift (eU.opensCongr.symm (d.obj 0) ≤ U'))) := by
        dsimp only [presheaves.kanValue]
        rw [hVal d, spaces.vertexEquiv_ofKan]
      rw [hk]
      refine ⟨fun ⟨⟨⟨h⟩⟩⟩ ↦ ?_, fun h ↦ ⟨ULift.up ⟨?_⟩⟩⟩
      · rw [← OrderIso.apply_symm_apply eU.opensCongr (d.obj 0)]
        exact eU.opensCongr.monotone h
      · rw [← OrderIso.symm_apply_apply eU.opensCongr U']
        exact eU.opensCongr.symm.monotone h
    have hJne : Nonempty ((presheaves.kanValue (printedYonedaVertex (posetVertex U)) d).obj _⦋0⦌) ↔
        d.obj 0 ≤ U := by
      rw [presheaves.nonempty_kanValue_iff_nonempty_edge]
      constructor
      · rintro ⟨e⟩
        obtain ⟨ef⟩ := exists_edge_of_printedYonedaEdge (A := nerve (Opens X)) e
        exact nerve_opens_le_of_edge ef
      · intro h
        exact ⟨printedYonedaEdge_of_edge
          ((nerve_opens_edge_of_le h).ofEq (nerve_opens_vertex_eq d).symm rfl)⟩
    exact hRne.trans hJne.symm
  exact presheaves.iso_of_supportSieve_eq hTruncR hTruncJ hSupp

private def liftedRightConeIsoSSet (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialRightCone K) ≅
      simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) :=
  uliftJoinIso.{u, u + 1} K Δ[0] ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (uliftStdIso.{u, u + 1} ⦋0⦌))

private theorem liftedRightConeIsoSSet_inl (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInl K (Δ[0] : SSet.{u})) ≫
      (liftedRightConeIsoSSet K).hom =
      simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj K) (Δ[0] : SSet.{u + 1}) := by
  change (SSet.uliftFunctor.{u + 1, u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ _ = _
  rw [liftedRightConeIsoSSet, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inl]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 _)
    (uliftStdIso.{u, u + 1} ⦋0⦌).hom).trans (Category.id_comp _)

private theorem liftedRightConeIsoSSet_inr (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      (liftedRightConeIsoSSet K).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj K) (Δ[0] : SSet.{u + 1}) := by
  change (SSet.uliftFunctor.{u + 1, u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ _ = _
  rw [liftedRightConeIsoSSet, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
  exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _)
    (uliftStdIso.{u, u + 1} ⦋0⦌).hom

private theorem liftedRightConeIsoSSet_inv_inl (K : SSet.{u}) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫
      (liftedRightConeIsoSSet K).inv =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  exact (liftedRightConeIsoSSet_inl K).symm

private theorem liftedRightConeIsoSSet_inv_inr (K : SSet.{u}) :
    simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫
      (liftedRightConeIsoSSet K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInr K (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  exact ((congrArg ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ·) (liftedRightConeIsoSSet_inr K)).trans
    (Iso.inv_hom_id_assoc _ _)).symm

private theorem uliftStdIso_inv_comp_map_const {A : SSet.{u}} (x : A _⦋0⦌) :
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (SSet.const x) =
      SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective; rfl

private def eSubCovIso {X : Type u} [TopologicalSpace X]
    (U : Opens X) (S : Set (Opens X)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (posetSubBelow (· ∈ S) U)) ≅
      nerve (posetSubBelow (· ∈ (Homeomorph.ulift.{u + 1, u}.opensCongr.symm '' S))
        (Homeomorph.ulift.{u + 1, u}.opensCongr.symm U)) :=
  let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
  let U' : Opens (ULift.{u + 1} X) := eU.opensCongr.symm U
  let S' : Set (Opens (ULift.{u + 1} X)) := eU.opensCongr.symm '' S
  let eSubO : posetSubBelow (· ∈ S) U ≃o posetSubBelow (· ∈ S') U' :=
    { toFun := fun v ↦ ⟨eU.opensCongr.symm v.1, eU.opensCongr.symm.monotone v.2.1, ⟨v.1, v.2.2, rfl⟩⟩
      invFun := fun w ↦ ⟨eU.opensCongr w.1,
        by rw [← eU.opensCongr.apply_symm_apply U]; exact eU.opensCongr.monotone w.2.1,
        by rcases w.2.2 with ⟨V, hV, hVw⟩; rw [← hVw, OrderIso.apply_symm_apply]; exact hV⟩
      left_inv := fun v ↦ Subtype.ext (eU.opensCongr.apply_symm_apply v.1)
      right_inv := fun w ↦ Subtype.ext (eU.opensCongr.symm_apply_apply w.1)
      map_rel_iff' := fun {a b} ↦ eU.opensCongr.symm.le_iff_le }
  { hom :=
      { app := fun _ ↦ ↾fun c ↦ c.down ⋙ eSubO.monotone.functor
        naturality := fun _ _ _ ↦ rfl }
    inv :=
      { app := fun _ ↦ ↾fun c ↦ ULift.up (c ⋙ eSubO.symm.monotone.functor)
        naturality := fun _ _ _ ↦ rfl }
    hom_inv_id := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun _ ↦ eSubO.left_inv _)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    inv_hom_id := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
      exact CategoryTheory.Functor.ext (fun _ ↦ eSubO.right_inv _)
        (fun _ _ _ ↦ Subsingleton.elim _ _) }

private theorem cS_comp_eOpensCov_eq
    {X : Type u} [TopologicalSpace X]
    (eOpensCov : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)) ≅ nerve (Opens (ULift.{u + 1} X)))
    (heOpensCov : ∀ (U : Opens X), eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
      posetVertex (Homeomorph.ulift.{u + 1, u}.opensCongr.symm U))
    (U : Opens X) (S : Set (Opens X)) :
    let U₁ := SSet.uliftFunctor.{u + 1, u}
    let KS := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
    let cS : simplicialRightCone KS ⟶ U₁.obj (nerve (Opens X)) :=
      (liftedRightConeIsoSSet (nerve (posetSubBelow (· ∈ S) U))).inv ≫
        U₁.map (posetRightCone (· ∈ S) U)
    cS ≫ eOpensCov.hom =
      simplicialRightConeFunctor.map (eSubCovIso U S).hom ≫
        posetRightCone (· ∈ (Homeomorph.ulift.{u + 1, u}.opensCongr.symm '' S))
          (Homeomorph.ulift.{u + 1, u}.opensCongr.symm U) := by
  intro U₁ KS cS
  let U' : Opens (ULift.{u + 1} X) := Homeomorph.ulift.{u + 1, u}.opensCongr.symm U
  let S' : Set (Opens (ULift.{u + 1} X)) := Homeomorph.ulift.{u + 1, u}.opensCongr.symm '' S
  let ι := nerveMap (posetSubBelowCovIncl (· ∈ S) U)
  have hcBase : simplicialRightConeDiagram.app KS ≫ cS = U₁.map ι := by
    dsimp only [cS]
    rw [← Category.assoc, liftedRightConeIsoSSet_inv_inl, ← U₁.map_comp, posetRightCone_inl]
  have hcApex : simplicialRightConePoint.app KS ≫ cS = SSet.const (ULift.up (posetVertex U)) := by
    dsimp only [cS]
    rw [← Category.assoc, liftedRightConeIsoSSet_inv_inr, Category.assoc, ← U₁.map_comp,
      posetRightCone_inr]
    exact uliftStdIso_inv_comp_map_const (posetVertex U)
  apply nerve_join_hom_ext
  · intro x
    change ((simplicialRightConeDiagram.app KS ≫ cS) ≫ eOpensCov.hom).app (op ⦋0⦌) x =
      ((simplicialRightConeDiagram.app KS ≫ simplicialRightConeFunctor.map (eSubCovIso U S).hom ≫
        posetRightCone (· ∈ S') U').app (op ⦋0⦌)) x
    rw [hcBase, ← Category.assoc, ← simplicialRightConeDiagram.naturality (eSubCovIso U S).hom,
      Category.assoc]
    have h2 : simplicialRightConeDiagram.app (nerve (posetSubBelow (· ∈ S') U')) ≫
        posetRightCone (· ∈ S') U' = nerveMap (posetSubBelowCovIncl (· ∈ S') U') :=
      posetRightCone_inl (· ∈ S') U'
    rw [h2]
    have hxU : (U₁.map ι).app (op ⦋0⦌) x = ULift.up (posetVertex (x.down.obj 0).1) :=
      congrArg ULift.up (ComposableArrows.ext₀ rfl)
    change eOpensCov.hom.app (op ⦋0⦌) ((U₁.map ι).app (op ⦋0⦌) x) = _
    rw [hxU, heOpensCov]
    exact ComposableArrows.ext₀ rfl
  · intro x
    change ((simplicialRightConePoint.app KS ≫ cS) ≫ eOpensCov.hom).app (op ⦋0⦌) x =
      ((simplicialRightConePoint.app KS ≫ simplicialRightConeFunctor.map (eSubCovIso U S).hom ≫
        posetRightCone (· ∈ S') U').app (op ⦋0⦌)) x
    rw [hcApex, ← Category.assoc, ← simplicialRightConePoint.naturality (eSubCovIso U S).hom,
      Category.assoc]
    change eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
      (simplicialRightConePoint.app (nerve (posetSubBelow (· ∈ S') U')) ≫
        posetRightCone (· ∈ S') U').app (op ⦋0⦌) x
    have h2 : simplicialRightConePoint.app (nerve (posetSubBelow (· ∈ S') U')) ≫
        posetRightCone (· ∈ S') U' = SSet.const (posetVertex U') :=
      posetRightCone_inr (· ∈ S') U'
    rw [h2]
    exact heOpensCov U

private theorem isColimitDiagram_cS_of_isSheaf
    {X : Type u} [TopologicalSpace X] {D : SSet.{u + 1}} [D.Quasicategory]
    {F : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ D.op} (hF : IsSheaf F)
    (eOpensCov : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)) ≅ nerve (Opens (ULift.{u + 1} X)))
    (heOpensCov : ∀ (U : Opens X), eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
      posetVertex (Homeomorph.ulift.opensCongr.symm U))
    (U : Opens X) (S : Set (Opens X)) (hcov : IsCoveringSieve U S) :
    let U₁ := SSet.uliftFunctor.{u + 1, u}
    let KS := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
    let cS : simplicialRightCone KS ⟶ U₁.obj (nerve (Opens X)) :=
      (liftedRightConeIsoSSet (nerve (posetSubBelow (· ∈ S) U))).inv ≫
        U₁.map (posetRightCone (· ∈ S) U)
    IsColimitDiagram (cS ≫ (eOpensCov.hom ≫ presheafOp F ≫ (SSet.opFunctorCompOpFunctorIso.app D).hom)) := by
  intro U₁ KS cS
  let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
  let oD : D.op.op ≅ D := SSet.opFunctorCompOpFunctorIso.app D
  have : D.op.Quasicategory := quasicategory_op
  have : D.op.op.Quasicategory := quasicategory_op
  let U' : Opens (ULift.{u + 1} X) := eU.opensCongr.symm U
  let S' : Set (Opens (ULift.{u + 1} X)) := eU.opensCongr.symm '' S
  have hcov' : IsCoveringSieve U' S' := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab ha
      rcases ha with ⟨a', ha', rfl⟩
      have hba : eU.opensCongr b ≤ a' := by
        rw [← eU.opensCongr.apply_symm_apply a']
        exact eU.opensCongr.monotone hab
      exact ⟨eU.opensCongr b, hcov.1 hba ha', eU.opensCongr.symm_apply_apply b⟩
    · rintro _ ⟨a', ha', rfl⟩
      exact eU.opensCongr.symm.monotone (hcov.2.1 a' ha')
    · intro y hy
      have hy' : eU y ∈ (U : Set X) := hy
      obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.1 (hcov.2.2 hy')
      exact Set.mem_iUnion₂.2 ⟨eU.opensCongr.symm V, ⟨V, hV, rfl⟩, hyV⟩
  have hColimOp : IsColimitDiagram (posetRightCone (· ∈ S') U' ≫ presheafOp F) :=
    (isSheaf_iff_isColimitDiagram_op F).1 hF U' S' hcov'
  have hCompF0 : cS ≫ (eOpensCov.hom ≫ presheafOp F ≫ oD.hom) =
      simplicialRightConeFunctor.map (eSubCovIso U S).hom ≫
        (posetRightCone (· ∈ S') U' ≫ presheafOp F) ≫ oD.hom := by
    rw [← Category.assoc, cS_comp_eOpensCov_eq eOpensCov heOpensCov U S, Category.assoc, Category.assoc]
  rw [hCompF0]
  have hColimD : IsColimitDiagram ((posetRightCone (· ∈ S') U' ≫ presheafOp F) ≫ oD.hom) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso oD.hom) _).2 hColimOp
  have : IsIso (eSubCovIso U S).hom := Iso.isIso_hom (eSubCovIso U S)
  exact (isColimitDiagram_restrict_iff (C := D) (isCofinal_of_isIso (eSubCovIso U S).hom)
    ((posetRightCone (· ∈ S') U' ≫ presheafOp F) ≫ oD.hom)).1 hColimD

private theorem objectSieve_eq_of_isCoveringSieve {X : Type u} [TopologicalSpace X]
    {U : Opens X} (R : ObjectSieve (posetVertex U))
    (hcov : IsCoveringSieve U (objectSieveOpens R)) :
    R = objectSieveOfLowerSet (objectSieveOpens R) hcov.1 hcov.2.1 := by
  let S := objectSieveOpens R
  apply (sieveEquivObjectSieve (posetVertex U)).symm.injective
  ext d f
  obtain ⟨a, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective d
  obtain ⟨ef, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  have hle : a.obj 0 ≤ U := nerve_opens_le_of_edge ef
  have hEq : f = eqToHom (congrArg SSet.HomotopyCategory.mk (nerve_opens_vertex_eq a)) ≫
      SSet.HomotopyCategory.homMk (nerve_opens_edge_of_le hle) :=
    (nerve_opens_hom_subsingleton _ _).elim _ _
  have h1 : ((sieveEquivObjectSieve (posetVertex U)).symm R).arrows f ↔ a.obj 0 ∈ S := by
    rw [overHomotopyFunctor_sieve_iff]
    constructor
    · intro hf
      refine ⟨hle, ?_⟩
      have hEq' : SSet.HomotopyCategory.homMk (nerve_opens_edge_of_le hle) =
          eqToHom (congrArg SSet.HomotopyCategory.mk (nerve_opens_vertex_eq a).symm) ≫ f :=
        (nerve_opens_hom_subsingleton _ _).elim _ _
      rw [hEq']
      exact ((sieveEquivObjectSieve (posetVertex U)).symm R).downward_closed hf _
    · rintro ⟨_, hS⟩
      rw [hEq]
      exact ((sieveEquivObjectSieve (posetVertex U)).symm R).downward_closed hS _
  rw [h1]
  let S₀ : Sieve (SSet.HomotopyCategory.mk (posetVertex U)) :=
    { arrows := fun d _ ↦ (SSet.HomotopyCategory.objEquiv d).obj 0 ∈ S
      downward_closed := fun {d₁ d₂} {_} hd₁ g ↦ by
        obtain ⟨a₁, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective d₁
        obtain ⟨a₂, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective d₂
        obtain ⟨eg, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
        exact hcov.1 (nerve_opens_le_of_edge eg) hd₁ }
  have hS₀ : (sieveEquivObjectSieve (posetVertex U)).symm
      (objectSieveOfLowerSet S hcov.1 hcov.2.1) = S₀ :=
    (sieveEquivObjectSieve (posetVertex U)).symm_apply_apply S₀
  rw [hS₀]; rfl

private theorem isEquivalenceEdge_monoOfSieve_of_wS
    {X : Type u} [TopologicalSpace X] {D : SSet.{u + 1}} [D.Quasicategory]
    {U : Opens X} (R : ObjectSieve (posetVertex U))
    {S : Set (Opens X)} (hcov : IsCoveringSieve U S)
    (hRw' : SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) (monoOfSieve R))
    {F_hat : presheaves (nerve (Opens X)) ⟶ D}
    {wS : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X))}
    (hwMono : IsMonomorphism (edgeOfMap wS))
    (hwCorr : SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) wS)
    (hwSF : IsEquivalenceEdge (wS ≫ F_hat)) :
    IsEquivalenceEdge (monoOfSieve R ≫ F_hat) := by
  let A := nerve (Opens X)
  have hm : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R))) := isMonomorphism_monoOfSieve R
  have hTarget : IsTruncatedObject (-1) (printedYonedaVertex (posetVertex U)) :=
    isTruncatedObject_printedYonedaVertex_opens (posetVertex U)
  have hT₁ : IsTruncatedObject (-1) (edgeVertex (monoOfSieve R) 0) := by
    have hTgtEq : (presheaves A).δ (0 : Fin 2) (SSet.yonedaEquiv (monoOfSieve R)) =
        printedYonedaVertex (posetVertex U) :=
      (edge_δ_zero (monoOfSieve R)).trans hRw'.1
    have hSrc := (isTruncatedObject_source_iff_isTruncatedMorphism
      (hTgtEq.symm ▸ hTarget) (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R)))).2 hm
    rwa [edge_δ_one] at hSrc
  have hT₂ : IsTruncatedObject (-1) (edgeVertex wS 0) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (hwCorr.1.symm ▸ hTarget) (edgeOfMap wS)).2 hwMono
  have hSupp : presheaves.supportSieve (edgeVertex (monoOfSieve R) 0) =
      presheaves.supportSieve (edgeVertex wS 0) :=
    (supportSieve_of_correspondsToSieve hRw').trans (supportSieve_of_correspondsToSieve hwCorr).symm
  obtain ⟨iso⟩ := presheaves.iso_of_supportSieve_eq hT₁ hT₂ hSupp
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  have heIso : IsIso (SSet.HomotopyCategory.homMk e) := he.symm ▸ inferInstanceAs (IsIso iso.hom)
  let w₁' : (presheaves A).Edge (edgeVertex (monoOfSieve R) 0) (printedYonedaVertex (posetVertex U)) :=
    (edgeOfMap (monoOfSieve R)).ofEq rfl hRw'.1
  let w₂' : (presheaves A).Edge (edgeVertex wS 0) (printedYonedaVertex (posetVertex U)) :=
    (edgeOfMap wS).ofEq rfl hwCorr.1
  have hComp : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk w₂' =
      SSet.HomotopyCategory.homMk w₁' :=
    (subterminalHom_subsingleton hTarget (edgeVertex (monoOfSieve R) 0)).elim _ _
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves A := SSet.yonedaEquiv.symm t.simplex
  have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg SSet.yonedaEquiv.symm t.d₂
  have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = wS := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    change SSet.yonedaEquiv.symm ((presheaves A).δ 0 t.simplex) = wS
    rw [t.d₀]; exact Equiv.symm_apply_apply _ wS
  have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = monoOfSieve R := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    change SSet.yonedaEquiv.symm ((presheaves A).δ 1 t.simplex) = monoOfSieve R
    rw [t.d₁]; exact Equiv.symm_apply_apply _ (monoOfSieve R)
  have h2F : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ (σ ≫ F_hat)) := by
    rw [← Category.assoc, hd₂]
    refine (isEquivalenceEdge_comp_iff_map_local F_hat e).2 ?_
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory F_hat).map_isIso _
  have h0F : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ (σ ≫ F_hat)) := by
    rw [← Category.assoc, hd₀]; exact hwSF
  have h1F := isEquivalenceEdge_d1_of_d2_d0 (σ ≫ F_hat) h2F h0F
  rwa [← Category.assoc, hd₁] at h1F

private theorem inverts_coveringMonos_of_isSheaf
    {X : Type u} [TopologicalSpace X] {D : SSet.{u + 1}} [D.Quasicategory]
    {F : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ D.op} (hF : IsSheaf F)
    (eOpensCov : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)) ≅ nerve (Opens (ULift.{u + 1} X)))
    (heOpensCov : ∀ (U : Opens X), eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
      posetVertex (Homeomorph.ulift.opensCongr.symm U))
    {F_hat : presheaves (nerve (Opens X)) ⟶ D}
    (hF_hat_colim : PresheafAmbient.PreservesSmallColimits.{u, u + 1} F_hat)
    (hF_hat_hom : AreHomotopic (printedYonedaEmbedding (nerve (Opens X)) ≫ F_hat)
      (eOpensCov.hom ≫ presheafOp F ≫ (SSet.opFunctorCompOpFunctorIso.app D).hom)) :
    coveringMonos (openGrothendieckTopology X) ⊆ {m | IsEquivalenceEdge (m ≫ F_hat)} := by
  let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
  let A := nerve (Opens X)
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  let oD : D.op.op ≅ D := SSet.opFunctorCompOpFunctorIso.app D
  have : D.op.Quasicategory := quasicategory_op
  have : D.op.op.Quasicategory := quasicategory_op
  let f₀ : U₁.obj A ⟶ D := eOpensCov.hom ≫ presheafOp F ≫ oD.hom
  rintro w ⟨c, R, hRcov, rfl⟩
  generalize hU : c.obj 0 = U
  have hc : c = posetVertex U := by rw [← hU]; exact nerve_opens_vertex_eq c
  subst hc
  have hRw : SiteSheaves.CorrespondsToSieve R (monoOfSieve R) := correspondsToSieve_monoOfSieve R
  have hcov : IsCoveringSieve U (objectSieveOpens R) :=
    (mem_openGrothendieckTopology_iff_isCoveringSieve R).1 hRcov
  let S := objectSieveOpens R
  have hR' : R = objectSieveOfLowerSet S hcov.1 hcov.2.1 :=
    objectSieve_eq_of_isCoveringSieve R hcov
  have hRw' : SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) (monoOfSieve R) := by
    rwa [← hR']
  -- Construct canonical colimit cocone `qS` and representable cocone `rS` on `KS`.
  let ι := nerveMap (posetSubBelowCovIncl (· ∈ S) U)
  let KS := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
  let dS : KS ⟶ presheaves A := U₁.map ι ≫ printedYonedaEmbedding A
  let W := presheaves.ofSieve (infinitySieveOfLowerSet S hcov.1)
  obtain ⟨qS, hqBase, hqApex, hqColim⟩ := exists_sieveColimitCone U S hcov.1 hcov.2.1
  let cS : simplicialRightCone KS ⟶ U₁.obj A :=
    (liftedRightConeIsoSSet (nerve (posetSubBelow (· ∈ S) U))).inv ≫
      U₁.map (posetRightCone (· ∈ S) U)
  let rS : simplicialRightCone KS ⟶ presheaves A := cS ≫ printedYonedaEmbedding A
  have hcBase : simplicialRightConeDiagram.app KS ≫ cS = U₁.map ι := by
    dsimp only [cS]
    rw [← Category.assoc, liftedRightConeIsoSSet_inv_inl, ← U₁.map_comp, posetRightCone_inl]
  have hcApex : simplicialRightConePoint.app KS ≫ cS = SSet.const (ULift.up (posetVertex U)) := by
    dsimp only [cS]
    rw [← Category.assoc, liftedRightConeIsoSSet_inv_inr, Category.assoc, ← U₁.map_comp,
      posetRightCone_inr]
    exact uliftStdIso_inv_comp_map_const (posetVertex U)
  have hrBase : simplicialRightConeDiagram.app KS ≫ rS = dS := by
    dsimp only [rS, dS]; rw [← Category.assoc, hcBase]
  have hrApex : simplicialRightConePoint.app KS ≫ rS =
      SSet.const (printedYonedaVertex (posetVertex U)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ printedYonedaEmbedding A) hcApex).trans (SSet.const_comp _ _))
  let qV : (simplicialUndercategory dS) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dS).symm ⟨qS, hqBase⟩
  let rV : (simplicialUndercategory dS) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dS).symm ⟨rS, hrBase⟩
  have hqInit : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory dS) qV :=
    (isInfinityColimit_iff_isColimitDiagram dS qV).2 (by rw [Equiv.apply_symm_apply]; exact hqColim)
  obtain ⟨eRaw, heSrc, heTgt⟩ := hqInit.exists_hom rV
  let eS : (simplicialUndercategory dS).Edge qV rV := Edge.mk eRaw heSrc heTgt
  let wS : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
    SSet.yonedaEquiv.symm (eS.map (simplicialUndercategoryProjection dS)).edge
  have hproj (c : simplicialRightCone KS ⟶ presheaves A)
      (hc : simplicialRightConeDiagram.app KS ≫ c = dS) (a : (presheaves A) _⦋0⦌)
      (ha : simplicialRightConePoint.app KS ≫ c = SSet.const a) :
      (simplicialUndercategoryProjection dS).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) = a := by
    have h0 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) ≫
        simplicialUndercategoryProjection dS = simplicialRightConePoint.app KS ≫ c := by
      rw [simplicialUndercategoryProjection_homEquiv]
      have hv : (simplicialUndercategoryHomEquiv dS Δ[0]
          (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩))).val = c := by
        have h1 := simplicialUndercategoryVertexEquiv_apply_val dS
          ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩)
        rw [Equiv.apply_symm_apply] at h1; exact h1.symm
      rw [hv]; rfl
    have h1 := congrArg SSet.yonedaEquiv (h0.trans ha)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h1
  have hwSrc : edgeVertex wS 0 = W := by
    rw [← edge_δ_one, Equiv.apply_symm_apply]
    exact (eS.map (simplicialUndercategoryProjection dS)).src_eq.trans (hproj qS hqBase W hqApex)
  have hwTgt : edgeVertex wS 1 = printedYonedaVertex (posetVertex U) := by
    rw [← edge_δ_zero, Equiv.apply_symm_apply]
    exact (eS.map (simplicialUndercategoryProjection dS)).tgt_eq.trans
      (hproj rS hrBase (printedYonedaVertex (posetVertex U)) hrApex)
  have ⟨hwMem, hwCorr⟩ := mem_coveringSubobjectMaps_of_supportSieve hcov
    (hwSrc.symm ▸ presheaves.ofSieve_isTruncatedObject _)
    (hwSrc.symm ▸ presheaves.supportSieve_ofSieve _) hwTgt
  -- `qS ≫ F_hat` is a colimit diagram since `KS` is `u`-small and `F_hat` preserves small colimits.
  have hqF : IsColimitDiagram (qS ≫ F_hat) := hF_hat_colim qS hqColim
  -- `rS ≫ F_hat` is a colimit diagram because `rS ≫ F_hat ~ cS ≫ f₀` and `F` is a sheaf!
  have hrF : IsColimitDiagram (rS ≫ F_hat) := by
    have hHomR : AreHomotopic (rS ≫ F_hat) (cS ≫ f₀) := by
      change AreHomotopic ((cS ≫ printedYonedaEmbedding A) ≫ F_hat) (cS ≫ f₀)
      rw [Category.assoc]
      exact hF_hat_hom.comp_left cS
    exact (isColimitDiagram_iff_of_areHomotopic hHomR).2
      (isColimitDiagram_cS_of_isSheaf hF eOpensCov heOpensCov U S hcov)
  have hwSF : IsEquivalenceEdge (wS ≫ F_hat) :=
    isEquivalenceEdge_coconeEdge_postcomp F_hat hqF hrF eS
  exact isEquivalenceEdge_monoOfSieve_of_wS R hcov hRw' hwMem.1 hwCorr hwSF

private theorem evalAtVertex_iso_of_areHomotopic {A D : SSet.{u + 1}} [D.Quasicategory]
    {F G : A ⟶ D} (h : AreHomotopic F G) (a : A _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅
      SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) a)) := by
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq F G).1 h)
  let ev := evalAtVertex a D
  have hL1 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F) = F.app (op ⦋0⦌) a :=
    evalAtVertex_app_functionSpaceVertexEquiv F a
  have hR1 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv A D G) = G.app (op ⦋0⦌) a :=
    evalAtVertex_app_functionSpaceVertexEquiv G a
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hL1.symm) ≪≫
    (SSet.mapHomotopyCategory ev).mapIso e ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hR1)⟩

private theorem sheafExtension_on_smallReprOpen
    {X : Type u} [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)]
    {D : SSet.{u + 1}} [D.Quasicategory]
    {F : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ D.op}
    {f₀ : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)) ⟶ D}
    (hf₀_vertex : ∀ U : Opens X,
      f₀.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
        SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex (Homeomorph.ulift.opensCongr.symm U))))
    {L : presheaves (nerve (Opens X)) ⟶ (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (siteSheaves (openGrothendieckTopology X)).ι)
    {F_hat : presheaves (nerve (Opens X)) ⟶ D}
    (hF_hat_hom : AreHomotopic (printedYonedaEmbedding (nerve (Opens X)) ≫ F_hat) f₀)
    {φ₀ : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}) ⟶ D}
    (hφ₀Hom : AreHomotopic (L ≫ φ₀) F_hat)
    (U' : Opens (ULift.{u + 1} X)) :
    let eShv : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}) ≅
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
      Subcomplex.eqToIso (siteSheaves_eq_sheavesOnSite _) ≪≫ sheavesOnSiteIsoSheavesOfSpaceULift X
    Nonempty (SSet.HomotopyCategory.mk
        ((eShv.inv ≫ φ₀).app (op ⦋0⦌)
          ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
            (nerveVertex (smallReprOpen U')))) ≅
      SSet.HomotopyCategory.mk (SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex U')))) := by
  intro eShv
  let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
  let A := nerve (Opens X)
  let : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let U : Opens X := eU.opensCongr U'
  let S_U' := (setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌) (nerveVertex (smallReprOpen U'))
  let R_U := eShv.inv.app (op ⦋0⦌) S_U'
  have hR_val : R_U.val = (presheavesOpensIso eU).inv.app (op ⦋0⦌) S_U'.val := by
    have hι : eShv.inv ≫ (siteSheaves (openGrothendieckTopology X)).ι =
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (presheavesOpensIso eU).inv := by
      dsimp only [eShv]
      rw [Iso.trans_inv, Category.assoc]
      exact sheavesOnSiteIsoSheavesOfSpace_inv_ι eU
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) S_U'
  obtain ⟨isoPre⟩ := nonempty_iso_presheavesOpensIso_inv_smallReprOpen U'
  have isoPre' : SSet.HomotopyCategory.mk R_U.val ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex (posetVertex U)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hR_val) ≪≫ isoPre
  obtain ⟨adjHo⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := presheaves A)
    (siteSheafProperty (openGrothendieckTopology X))).ordinary
  let : (SSet.mapHomotopyCategory (siteSheaves (openGrothendieckTopology X)).ι).Full := ff.full
  let : (SSet.mapHomotopyCategory (siteSheaves (openGrothendieckTopology X)).ι).Faithful := ff.faithful
  have hIsoCounit : IsIso adjHo.counit := adjHo.counit_isIso_of_R_fully_faithful
  have isoCounit : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) R_U.val) ≅
      SSet.HomotopyCategory.mk R_U :=
    @counitVertexIso _ _ _ _ _ _ adjHo hIsoCounit R_U
  have isoLR : SSet.HomotopyCategory.mk R_U ≅
      SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (printedYonedaVertex (posetVertex U))) :=
    isoCounit.symm ≪≫ mapIso_vertex L isoPre'
  have isoPhi1 : SSet.HomotopyCategory.mk ((eShv.inv ≫ φ₀).app (op ⦋0⦌) S_U') ≅
      SSet.HomotopyCategory.mk ((L ≫ φ₀).app (op ⦋0⦌) (printedYonedaVertex (posetVertex U))) :=
    mapIso_vertex φ₀ isoLR
  obtain ⟨isoPhi2⟩ := evalAtVertex_iso_of_areHomotopic hφ₀Hom (printedYonedaVertex (posetVertex U))
  obtain ⟨isoPhi3⟩ := evalAtVertex_iso_of_areHomotopic hF_hat_hom (ULift.up (posetVertex U))
  have hU'Eq : eU.opensCongr.symm U = U' := eU.opensCongr.symm_apply_apply U'
  exact ⟨isoPhi1 ≪≫ isoPhi2 ≪≫ isoPhi3 ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk ((hf₀_vertex U).trans (by rw [hU'Eq])))⟩

/-- **Universal colimit-preserving sheaf extension** (HTT Theorem 5.1.5.6 + HTT Remark 7.3.3.3 +
sheafification localization):
For any topological space `X : Type u`, any quasicategory `D : SSet.{u + 1}` admitting `u`-small
colimits, and any sheaf `F : nerve (Opens (ULift X))ᵒᵖ ⟶ D.op` (`IsSheaf F`), there exists a
`u`-small-colimit-preserving functor `φ : Shv(ULift X) ⟶ D` whose value on every representable
open sheaf `smallReprOpen U'` is isomorphic in `h(D)` to `F(U')^op`. -/
theorem exists_colimitPreserving_sheafExtension
    {X : Type u} [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D)
    {F : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ D.op} (hF : IsSheaf F) :
    ∃ φ : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶ D,
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} φ ∧
      ∀ U' : Opens (ULift.{u + 1} X),
        Nonempty (SSet.HomotopyCategory.mk
            (φ.app (op ⦋0⦌)
              ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
                (nerveVertex (smallReprOpen U')))) ≅
          SSet.HomotopyCategory.mk (SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex U')))) := by
  let eU : ULift.{u + 1} X ≃ₜ X := Homeomorph.ulift
  let A := nerve (Opens X)
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  let oD : D.op.op ≅ D := SSet.opFunctorCompOpFunctorIso.app D
  have : D.op.Quasicategory := quasicategory_op
  have : D.op.op.Quasicategory := quasicategory_op
  let eOpensCov : U₁.obj A ≅ nerve (Opens (ULift.{u + 1} X)) :=
    { hom :=
        { app := fun _ ↦ ↾fun c ↦ c.down ⋙ eU.opensCongr.symm.monotone.functor
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun c ↦ ULift.up (c ⋙ eU.opensCongr.monotone.functor)
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        apply ULift.ext
        exact CategoryTheory.Functor.ext (fun _ ↦ eU.opensCongr.apply_symm_apply _)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        exact CategoryTheory.Functor.ext (fun _ ↦ eU.opensCongr.symm_apply_apply _)
          (fun _ _ _ ↦ Subsingleton.elim _ _) }
  let f₀ : U₁.obj A ⟶ D := eOpensCov.hom ≫ presheafOp F ≫ oD.hom
  have hf₀_vertex (U : Opens X) :
      f₀.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
        SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex (eU.opensCongr.symm U))) := by
    have h1 : eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)) =
        posetVertex (eU.opensCongr.symm U) := ComposableArrows.ext₀ rfl
    change oD.hom.app (op ⦋0⦌) ((presheafOp F).app (op ⦋0⦌)
      (eOpensCov.hom.app (op ⦋0⦌) (ULift.up (posetVertex U)))) = _
    rw [h1]
    have h2 : (presheafOp F).app (op ⦋0⦌) (posetVertex (eU.opensCongr.symm U)) =
        SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex (eU.opensCongr.symm U))) := by
      dsimp only [presheafOp]
      have h3 : (nerveOpOpIso (Opens (ULift.{u + 1} X))).inv.app (op ⦋0⦌)
          (posetVertex (eU.opensCongr.symm U)) =
          SSet.opObjEquiv.symm (posetOpVertex (eU.opensCongr.symm U)) := by
        have hInj : Function.Injective ((nerveOpOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌)) :=
          ((isIso_iff_bijective _).1
            (inferInstanceAs (IsIso ((nerveOpOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌))))).1
        apply hInj
        have hId : (nerveOpOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌)
            ((nerveOpOpIso (Opens (ULift.{u + 1} X))).inv.app (op ⦋0⦌)
              (posetVertex (eU.opensCongr.symm U))) = posetVertex (eU.opensCongr.symm U) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (nerveOpOpIso (Opens (ULift.{u + 1} X))).inv_hom_id (op ⦋0⦌)) _
        rw [hId]
        refine ComposableArrows.ext₀ ?_
        have hV := nerveOpOpIso_hom_vertex (P := Opens (ULift.{u + 1} X))
          (SSet.opObjEquiv.symm (posetOpVertex (eU.opensCongr.symm U)))
        rw [Equiv.apply_symm_apply] at hV
        exact hV.symm
      change (SSet.opFunctor.map F).app (op ⦋0⦌)
        ((nerveOpOpIso (Opens (ULift.{u + 1} X))).inv.app (op ⦋0⦌)
          (posetVertex (eU.opensCongr.symm U))) = _
      rw [h3]
      rfl
    rw [h2]
    exact Equiv.apply_symm_apply SSet.opObjEquiv _
  -- Step 1: Extend `f₀` to a colimit-preserving functor `F_hat : presheaves A ⟶ D` via HTT 5.1.5.6.
  have hYEq : SimplicialMap.IsCategoricalEquivalence
      (PresheafUniversalProperty.yonedaRestriction A D) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A hD)
  let : (PresheafUniversalProperty.colimitPreservingFunctors A D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A D)).IsEquivalence :=
    hYEq.isEquivalence_mapHomotopyCategory
  let targetV := functionSpaceVertexEquiv (U₁.obj A) D f₀
  let preObj := (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A D)).objPreimage
    (SSet.HomotopyCategory.mk targetV)
  have ePre : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A D)).obj preObj ≅
      SSet.HomotopyCategory.mk targetV :=
    (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A D)).objObjPreimageIso _
  let v := SSet.HomotopyCategory.objEquiv preObj
  have hvEq : SSet.HomotopyCategory.mk v = preObj := SSet.HomotopyCategory.objEquiv.symm_apply_apply preObj
  let F_hat : presheaves A ⟶ D := (functionSpaceVertexEquiv (presheaves A) D).symm v.val
  have hF_hat_colim : PresheafAmbient.PreservesSmallColimits.{u, u + 1} F_hat :=
    (mem_fullSubcategory_obj_zero _ v.val).1 v.2
  have hF_hat_hom : AreHomotopic (printedYonedaEmbedding A ≫ F_hat) f₀ := by
    refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨?_⟩)
    have hpre : ((PresheafUniversalProperty.yonedaRestriction A D).app (op ⦋0⦌) v) =
        functionSpaceVertexEquiv (U₁.obj A) D (printedYonedaEmbedding A ≫ F_hat) := by
      have hv' : v.val = functionSpaceVertexEquiv (printedPresheaves A) D F_hat :=
        (Equiv.apply_symm_apply _ v.val).symm
      rw [PresheafUniversalProperty.yonedaRestriction_eq]
      change ((MonoidalClosed.pre (printedYonedaEmbedding A)).app D).app (op ⦋0⦌) v.val = _
      rw [hv']
      exact SSet.functionSpaceVertexEquiv_pre (printedYonedaEmbedding A) F_hat
    exact eqToIso (congrArg SSet.HomotopyCategory.mk hpre.symm) ≪≫
      eqToIso (congrArg (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A D)).obj hvEq) ≪≫
      ePre
  -- Step 2: Show `F_hat` inverts every `w ∈ coveringMonos (openGrothendieckTopology X)`.
  have hInv : coveringMonos (openGrothendieckTopology X) ⊆ {m | IsEquivalenceEdge (m ≫ F_hat)} :=
    inverts_coveringMonos_of_isSheaf hF eOpensCov (fun _ ↦ ComposableArrows.ext₀ rfl)
      hF_hat_colim hF_hat_hom
  -- Step 3: Factor `F_hat` through sheafification `L : presheaves A ⟶ siteSheaves (openGrothendieckTopology X)`.
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_siteSheaves (openGrothendieckTopology X)
  let : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hS : stronglySaturatedClosure.{u + 1, u} (coveringMonos (openGrothendieckTopology X)) =
      {m | IsEquivalenceEdge (m ≫ L)} := by
    rw [← invertedArrows_sheafification_eq_stronglySaturatedClosure (openGrothendieckTopology X) hL]
    ext m
    exact (isIso_homMk_iff_nonempty_invStruct _).symm
  have hP : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (presheaves A) :=
    fun {_} _ d ↦ exists_colimitDiagram_functorSpaces d
  obtain ⟨φ₀, hφ₀Colim, hφ₀Hom⟩ := exists_factor_through_localization hP hD hL
    (isFullyFaithful_fullSubcategory_ι _) hS hF_hat_colim hInv
  -- Step 4: Transport `φ₀` along `eShv : siteSheaves ≅ sheavesOfSpace (ULift X) spaces`.
  let eShv : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}) ≅
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.eqToIso (siteSheaves_eq_sheavesOnSite _) ≪≫ sheavesOnSiteIsoSheavesOfSpaceULift X
  let φ : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶ D := eShv.inv ≫ φ₀
  refine ⟨φ, ?_, fun U' ↦ sheafExtension_on_smallReprOpen hf₀_vertex hL hF_hat_hom hφ₀Hom U'⟩
  intro K _ q hq
  rw [← Category.assoc]
  exact hφ₀Colim (q ≫ eShv.inv)
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eShv.inv) q).2 hq)

end SheafUniversalExtension

/-! ### Section 4: Representable Finality, Chart Coproducts, and Final-Base Limit Cones -/

section ChartCoproductsAndFinality

open HigherToposTheory.SpacesVsSetSheaves

/-- **Finality of the top representable sheaf `smallReprOpen ⊤`** in `Shv(ULift X)`. -/
theorem isFinal_setSheavesInclusion_smallReprOpen_top
    (X : Type u) [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)] :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
        (nerveVertex (smallReprOpen (X := ULift.{u + 1} X) ⊤))) := by
  let S_top := (setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
    (nerveVertex (smallReprOpen (X := ULift.{u + 1} X) ⊤))
  refine (isTruncatedObject_neg_two_iff_isFinal S_top).1 ?_
  refine IsTruncatedObject.of_fullSubcategory (C := (ihom (nerve (Opens (ULift.{u + 1} X))ᵒᵖ)).obj spaces.{u})
    (P := sheafObjects (ULift.{u + 1} X) spaces.{u}) ?_
  have hv : S_top.val = functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} X))ᵒᵖ) spaces.{u}
      (discreteSpacesDiagram (smallReprOpen (X := ULift.{u + 1} X) ⊤).obj) := by
    rw [← sheafDiagram_setSheavesInclusion_vertex (smallReprOpen ⊤), sheafDiagram, Equiv.apply_symm_apply]
  rw [hv]
  refine isTruncatedObject_functionSpaceVertexEquiv _ fun j ↦ ?_
  obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective j
  change IsTruncatedObject (-2)
    ((discreteSpacesDiagram (smallReprOpen (X := ULift.{u + 1} X) ⊤).obj).app (op ⦋0⦌) (nerveVertex (op V)))
  rw [discreteSpacesDiagram_vertex]
  let : Unique (ULift.{u} (PLift (V ≤ ⊤))) :=
    { default := ULift.up ⟨le_top⟩
      uniq := fun x ↦ by cases x with | up x => cases x; rfl }
  exact (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_ofKan_discreteKan _)

private theorem isFinal_of_nonempty_iso {C : SSet.{u + 1}} [C.Quasicategory]
    {x y : C _⦋0⦌} (hx : IsFinal C x)
    (h : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)) :
    IsFinal C y := by
  obtain ⟨iso⟩ := h
  exact (isTruncatedObject_neg_two_iff_isFinal y).1
    ((isTruncatedObject_iff_of_iso iso (-2)).1 ((isTruncatedObject_neg_two_iff_isFinal x).2 hx))

/-- **Final-base limit cone lemma**: If `q : simplicialLeftCone K ⟶ C` is a limit diagram in a
quasicategory `C`, every base vertex `(simplicialLeftConeDiagram.app K ≫ q)(x)` is final in `C`,
and `C` admits some final object `c₀`, then `limitConeApex q` is final in `C`. -/
theorem isFinal_limitConeApex_of_forall_isFinal
    {K C : SSet.{u + 1}} [C.Quasicategory]
    {q : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q)
    (hBase : ∀ x : K _⦋0⦌, IsFinal C ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x))
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) :
    IsFinal C (limitConeApex q) := by
  let F : C.Subcomplex := fullSubcategory C (stronglyFinal C)
  have hTriv : trivialKanFibrations (terminal.from (F : SSet.{u + 1})) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨SSet.HomotopyCategory.mk c₀, (stronglyFinal_iff_isFinal _).2 hc₀⟩).2
  let p : K ⟶ C := simplicialLeftConeDiagram.app K ≫ q
  let pF : K ⟶ (F : SSet.{u + 1}) :=
    Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (stronglyFinal_iff_isFinal _).2 (hBase x))
  have : Mono (simplicialLeftConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{u + 1}) K
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have hLift : HasLiftingProperty (simplicialLeftConeDiagram.app K) (terminal.from (F : SSet.{u + 1})) :=
    hTriv _ (monomorphisms.infer_property _)
  have sq : CommSq pF (simplicialLeftConeDiagram.app K) (terminal.from (F : SSet.{u + 1}))
      (terminal.from (simplicialLeftCone K)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let qF : simplicialLeftCone K ⟶ (F : SSet.{u + 1}) := sq.lift
  let q' : simplicialLeftCone K ⟶ C := qF ≫ F.ι
  have hq'All : ∀ z : (simplicialLeftCone K) _⦋0⦌, IsFinal C (q'.app (op ⦋0⦌) z) := fun z ↦
    (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 (qF.app (op ⦋0⦌) z).2)
  have hq'Lim : IsLimitDiagram q' := isLimitDiagram_of_forall_isFinal q' hq'All
  have hSameBase : simplicialLeftConeDiagram.app K ≫ q' = simplicialLeftConeDiagram.app K ≫ q := by
    dsimp only [q']
    rw [← Category.assoc, sq.fac_left, Subcomplex.lift_ι]
  obtain ⟨iso⟩ := IsLimitDiagram.iso_apex hq'Lim hq hSameBase
  exact isFinal_of_nonempty_iso (hq'All (simplicialLeftConeVertex K)) ⟨iso⟩

private theorem oppositeLimitConeDiagram_inl {K C : SSet.{u + 1}}
    (p : simplicialLeftCone K ⟶ C) :
    LeanFormalizations.Quasicategories.simplicialJoinInl K.op (Δ[0] : SSet.{u + 1}) ≫
        oppositeLimitConeDiagram p =
      SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ p) := by
  change simplicialRightConeDiagram.app K.op ≫
    (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map p = _
  rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← SSet.opFunctor.map_comp]

private theorem simplicialJoinInl_comp_map_opLimit {K K' C D : SSet.{u + 1}}
    (e : K' ⟶ K.op) (p : simplicialLeftCone K ⟶ C) (o : C.op ⟶ D) :
    simplicialJoinInl K' (Δ[0] : SSet.{u + 1}) ≫
        (simplicialJoinBifunctor.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          oppositeLimitConeDiagram p ≫ o) =
      e ≫ SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ p) ≫ o := by
  change (LeanFormalizations.Quasicategories.simplicialJoinInl K' (Δ[0] : SSet.{u + 1}) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (e ×ₘ 𝟙 _)) ≫
    oppositeLimitConeDiagram p ≫ o = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  refine congrArg (e ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ o) ?_))
  exact oppositeLimitConeDiagram_inl p

private theorem discreteNerveOpIso_inv_discreteVertex_local {α : Type (u + 1)} (a : α) :
    (discreteNerveOpIso α).inv.app (op ⦋0⦌) (discreteVertex a) =
      SSet.opObjEquiv.symm (discreteVertex a) := by
  let X (b : α) : (nerve (Discrete α)) _⦋0⦌ := discreteVertex b
  have hX (v : (nerve (Discrete α)) _⦋0⦌) : (discreteDiagram X).app (op ⦋0⦌) v = v := by
    have hv : v = discreteVertex (v.obj 0).as := ComposableArrows.ext₀ rfl
    rw [hv]; exact discreteDiagram_app_zero X _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (discreteNerveOpIso_inv_comp_op_discreteDiagram X) (op ⦋0⦌)) (discreteVertex a)
  refine SSet.opObjEquiv.injective ?_
  refine (hX _).symm.trans ((congrArg SSet.opObjEquiv h).trans ?_)
  exact congrArg SSet.opObjEquiv (discreteDiagram_app_zero (fun b ↦ SSet.opObjEquiv.symm (X b)) a)

private theorem eHomWhiskerRight_uliftKan {X Y Z : KanCat.{u}} (f : X ⟶ Y) :
    let U₁ := SSet.uliftFunctor.{u + 1, u}
    let X' : ForgetEnrichment SSet.{u + 1} (TransportEnrichment U₁ KanCat.{u}) := X
    let Y' : ForgetEnrichment SSet.{u + 1} (TransportEnrichment U₁ KanCat.{u}) := Y
    let Z' : ForgetEnrichment SSet.{u + 1} (TransportEnrichment U₁ KanCat.{u}) := Z
    let g : X' ⟶ Y' :=
      (eHomEquiv SSet.{u + 1}).symm (Functor.LaxMonoidal.ε U₁ ≫ U₁.map (eHomEquiv SSet.{u} f))
    eHomWhiskerRight SSet.{u + 1} g Z' =
      U₁.map ((MonoidalClosed.pre f.hom).app Z.obj) := by
  intro U₁ X' Y' Z' g
  dsimp only [eHomWhiskerRight, g]
  rw [Equiv.apply_symm_apply, TransportEnrichment.eComp_eq,
    MonoidalCategory.comp_whiskerRight_assoc]
  change (λ_ (U₁.obj (Y ⟶[SSet.{u}] Z))).inv ≫
      (Functor.LaxMonoidal.ε U₁ ▷ U₁.obj (Y ⟶[SSet.{u}] Z)) ≫
      (U₁.map (eHomEquiv SSet.{u} f) ▷ U₁.obj (Y ⟶[SSet.{u}] Z)) ≫
      Functor.LaxMonoidal.μ U₁ (X ⟶[SSet.{u}] Y) (Y ⟶[SSet.{u}] Z) ≫
      U₁.map (eComp SSet.{u} X Y Z) = _
  rw [Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← U₁.map_comp, ← U₁.map_comp]
  congr 1
  have hEqHom :
      @eHomEquiv SSet.{u} _ _ SSet.{u} _ SimplicialObject.instSimplicialCategorySSet _ _ f.hom =
      @eHomEquiv SSet.{u} _ _ SSet.{u} _ (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}) _ _ f.hom := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; rfl
  have hEqComp :
      @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
        X.obj Y.obj Z.obj =
      MonoidalClosed.comp X.obj Y.obj Z.obj := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, a, b⟩; rfl
  change (λ_ _).inv ≫
      (@eHomEquiv SSet.{u} _ _ SSet.{u} _ SimplicialObject.instSimplicialCategorySSet _ _ f.hom ▷ _) ≫
      @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
        X.obj Y.obj Z.obj = _
  rw [hEqHom, hEqComp]
  exact MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight SSet.{u} f.hom Z.obj

private theorem isIso_piLift_eHomWhiskerRight_discreteKan {A : Type u} (T : A → Type u)
    (z : ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})) :
    let B : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
    let x : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} B := fun a ↦ discreteKan (T a.down)
    let s : ForgetEnrichment SSet.{u + 1} B := discreteKan (Σ a : A, T a)
    let inclSSet (a : ULift.{u + 1} A) : (discreteKan (T a.down)).obj ⟶ (discreteKan (Σ a : A, T a)).obj :=
      (SimplicialObject.const (Type u)).map (↾fun t ↦ (⟨a.down, t⟩ : Σ a : A, T a))
    let inclKan (a : ULift.{u + 1} A) : discreteKan (T a.down) ⟶ discreteKan (Σ a : A, T a) :=
      ObjectProperty.homMk (inclSSet a)
    let i (a : ULift.{u + 1} A) : x a ⟶ s :=
      (eHomEquiv SSet.{u + 1}).symm (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} (inclKan a)))
    IsIso (Pi.lift fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z) := by
  intro B x s inclSSet inclKan i
  let zK : KanCat.{u} := z
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  have heWhisk (a : ULift.{u + 1} A) :
      eHomWhiskerRight SSet.{u + 1} (i a) z = U₁.map ((MonoidalClosed.pre (inclSSet a)).app zK.obj) :=
    eHomWhiskerRight_uliftKan (Z := zK) (inclKan a)
  let φ : (s ⟶[SSet.{u + 1}] z) ⟶ ∏ᶜ (fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z) :=
    Pi.lift fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z
  have (n : SimplexCategoryᵒᵖ) : IsIso (φ.app n) := by
    rw [isIso_iff_bijective]
    let Fobj : ULift.{u + 1} A → Type (u + 1) := fun a ↦ (x a ⟶[SSet.{u + 1}] z).obj n
    let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj n
    let hLimPi : IsLimit (ev.mapCone (limit.cone (Discrete.functor fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z))) :=
      isLimitOfPreserves ev (limit.isLimit _)
    let cFn : Cone ((Discrete.functor fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z) ⋙ ev) :=
      { pt := ∀ a : ULift.{u + 1} A, Fobj a
        π :=
          { app := fun a ↦ ↾fun g ↦ g a.as
            naturality := fun a b f ↦ by
              rcases a with ⟨a⟩; rcases b with ⟨b⟩
              obtain rfl : a = b := Discrete.eq_of_hom f
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf
              simp } }
    let hLimFn : IsLimit cFn :=
      { lift := fun c ↦ ↾fun y a ↦ c.π.app ⟨a⟩ y
        fac := fun c a ↦ by rcases a with ⟨a⟩; rfl
        uniq := fun c m hm ↦ ConcreteCategory.hom_ext _ _ fun y ↦ funext fun a ↦
          ConcreteCategory.congr_hom (hm ⟨a⟩) y }
    let hPi : (∏ᶜ fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z).obj n ≅
        (∀ a : ULift.{u + 1} A, Fobj a) :=
      hLimPi.conePointUniqueUpToIso hLimFn
    let evalN : (s ⟶[SSet.{u + 1}] z).obj n → (∀ a : ULift.{u + 1} A, Fobj a) :=
      fun f a ↦ ((Pi.π (fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z) a).app n) (φ.app n f)
    let yS := @SSet.yonedaEquiv ((ihom (discreteKan (Σ a : A, T a)).obj).obj zK.obj) n.unop
    let yT (a : A) := @SSet.yonedaEquiv ((ihom (discreteKan (T a)).obj).obj zK.obj) n.unop
    have hEvalEq : ∀ (f : (s ⟶[SSet.{u + 1}] z).obj n) (a : ULift.{u + 1} A),
        evalN f a =
          ULift.up (yT a.down (MonoidalClosed.curry ((inclSSet a ▷ SSet.stdSimplex.obj n.unop) ≫
            MonoidalClosed.uncurry (yS.symm f.down)))) := by
      intro f a
      dsimp only [evalN, φ]
      have hπ : ((Pi.lift fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z) ≫
          Pi.π (fun a : ULift.{u + 1} A ↦ x a ⟶[SSet.{u + 1}] z) a).app n f =
          (eHomWhiskerRight SSet.{u + 1} (i a) z).app n f :=
        congrArg (fun g : (s ⟶[SSet.{u + 1}] z) ⟶ (x a ⟶[SSet.{u + 1}] z) ↦ g.app n f)
          (Pi.lift_comp_π (fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z) a)
      refine hπ.trans ?_
      rw [heWhisk a]
      apply ULift.ext
      apply (yT a.down).symm.injective
      dsimp only [U₁]
      rw [Equiv.symm_apply_apply]
      have hCompY : (yT a.down).symm (((MonoidalClosed.pre (inclSSet a)).app zK.obj).app n f.down) =
          yS.symm f.down ≫ (MonoidalClosed.pre (inclSSet a)).app zK.obj := by
        apply (yT a.down).injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (yT a.down).symm (((MonoidalClosed.pre (inclSSet a)).app zK.obj).app n f.down) = _
      rw [hCompY]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app]
    have hEvalBij : Function.Bijective evalN := by
      refine ⟨fun f₁ f₂ hEq ↦ ?_, fun g ↦ ?_⟩
      · apply ULift.ext
        apply yS.symm.injective
        apply MonoidalClosed.uncurry_injective
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, t⟩, σ⟩
        have hEqA := (hEvalEq f₁ (ULift.up a)).symm.trans
          ((congrFun hEq (ULift.up a)).trans (hEvalEq f₂ (ULift.up a)))
        have hDown := congrArg (fun u : Fobj (ULift.up a) ↦
          (MonoidalClosed.uncurry ((yT a).symm u.down)).app m (t, σ)) hEqA
        dsimp only at hDown
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hDown
        exact hDown
      · let gMap (a : A) : (discreteKan (T a)).obj ⊗ SSet.stdSimplex.obj n.unop ⟶ zK.obj :=
          MonoidalClosed.uncurry ((yT a).symm (g (ULift.up a)).down)
        let u : (discreteKan (Σ a : A, T a)).obj ⊗ SSet.stdSimplex.obj n.unop ⟶ zK.obj :=
          { app := fun m ↦ ↾fun p ↦ (gMap p.1.1).app m (p.1.2, p.2)
            naturality := fun m₁ m₂ α ↦ by
              apply ConcreteCategory.hom_ext; rintro ⟨⟨a, t⟩, σ⟩
              exact congrArg (fun h ↦ h ((t, σ) :
                ((discreteKan (T a)).obj ⊗ SSet.stdSimplex.obj n.unop).obj m₁))
                ((gMap a).naturality α) }
        refine ⟨ULift.up (yS (MonoidalClosed.curry u)), funext fun a ↦ ?_⟩
        rw [hEvalEq]
        apply ULift.ext
        apply (yT a.down).symm.injective
        dsimp only
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨t, σ⟩
        rfl
    have hFact : evalN = hPi.hom ∘ φ.app n := by
      funext f; funext a
      have hcomp := ConcreteCategory.congr_hom (hLimPi.conePointUniqueUpToIso_hom_comp hLimFn ⟨a⟩) (φ.app n f)
      exact hcomp.symm
    rw [hFact] at hEvalBij
    exact (Function.Bijective.of_comp_iff' ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso hPi.hom)))
      (φ.app n)).1 hEvalBij
  exact NatIso.isIso_of_isIso_app φ

private theorem colimitConeApex_map_opLimit
    {K L C : SSet.{u + 1}} (e : K ⟶ L.op) (p : simplicialLeftCone L ⟶ C.op) :
    colimitConeApex (simplicialJoinBifunctor.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      oppositeLimitConeDiagram p ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom) =
      SSet.opObjEquiv (limitConeApex p) := by
  have hInr : simplicialRightConePoint.app L.op ≫ (simplicialLeftConeOpIso L).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialLeftConePoint.app L) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInr L.op Δ[0] =
      (stdSimplex.opIso ⦋0⦌).inv ≫
      (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] L) ≫
        (simplicialJoinOpIso Δ[0] L).hom) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 L.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
    rw [simplicialJoinOpIso_inl,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hComp : simplicialRightConePoint.app K ≫
      simplicialRightConeFunctor.map e ≫
      oppositeLimitConeDiagram p ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialLeftConePoint.app L ≫ p) ≫
        (SSet.opFunctorCompOpFunctorIso.app C).hom := by
    rw [← Category.assoc, ← simplicialRightConePoint.naturality e]
    simp only [Functor.const_obj_map, Category.assoc]
    change simplicialRightConePoint.app L.op ≫ ((simplicialLeftConeOpIso L).inv ≫
      SSet.opFunctor.map p) ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom = _
    rw [← Category.assoc, ← Category.assoc, hInr, Category.assoc, Category.assoc,
      SSet.opFunctor.map_comp, Category.assoc]
  have hApp := congrArg SSet.yonedaEquiv hComp
  refine hApp.trans ?_
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv ((simplicialLeftConePoint.app L ≫ p).app (op ⦋0⦌)
    (SSet.opObjEquiv ((stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))) = _
  have hPt : SSet.opObjEquiv ((stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) := by
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact congrArg SSet.opObjEquiv
    (congrArg ((simplicialLeftConePoint.app L ≫ p).app (op ⦋0⦌)) hPt)

private theorem simplicialNerveOppositeIso_inv_vertex
    (B : SmallSimplicialCategory.{u + 1}) (s : ForgetEnrichment SSet.{u + 1} B) :
    (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)).inv.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm (Opposite.op s)) =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm s) := by
  let eOp := simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)
  have hHom : eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm s)) =
      (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm (Opposite.op s) := by
    apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).injective
    rw [Equiv.apply_symm_apply]
    refine (coherentNerveVertexEquiv_eval _).trans ?_
    change Opposite.op (((coherentNerveVertexEquiv B).symm s).obj ⟨⟨0⟩⟩) = Opposite.op s
    exact congrArg Opposite.op ((coherentNerveVertexEquiv_eval _).symm.trans
      (Equiv.apply_symm_apply _ s))
  rw [← hHom]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eOp.hom_inv_id (op ⦋0⦌)) _

private theorem isLimitDiagram_discreteKan_sigma_op {A : Type u} (T : A → Type u) :
    let B : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
    let x : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} B := fun a ↦ discreteKan (T a.down)
    let s : ForgetEnrichment SSet.{u + 1} B := discreteKan (Σ a : A, T a)
    let inclSSet (a : ULift.{u + 1} A) : (discreteKan (T a.down)).obj ⟶ (discreteKan (Σ a : A, T a)).obj :=
      (SimplicialObject.const (Type u)).map (↾fun t ↦ (⟨a.down, t⟩ : Σ a : A, T a))
    let inclKan (a : ULift.{u + 1} A) : discreteKan (T a.down) ⟶ discreteKan (Σ a : A, T a) :=
      ObjectProperty.homMk (inclSSet a)
    let i (a : ULift.{u + 1} A) : x a ⟶ s :=
      (eHomEquiv SSet.{u + 1}).symm (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} (inclKan a)))
    let x' : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) :=
      fun a ↦ Opposite.op (x a)
    let s' : ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) := Opposite.op s
    let i' (a : ULift.{u + 1} A) : s' ⟶ x' a :=
      (forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} B).map (i a).op
    let t : Limits.Cone (Discrete.functor x') := Limits.Fan.mk s' i'
    IsLimitDiagram (nerveLeftCone t ≫ nerveMap (𝟭 _) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B))) := by
  intro B x s inclSSet inclKan i x' s' i' t
  have hKan : ∀ a b : B, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦ by
    have : ((ihom a.obj).obj b.obj).KanComplex := by
      have : b.obj.KanComplex := b.property
      exact inferInstanceAs ((ihom a.obj).obj b.obj).KanComplex
    exact (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 this
  have hKan' (a b : NativeCoherentOpposite.O B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    hKan b.unop a.unop
  refine isLimitDiagram_strictCoherentCone_of_strictKanCone hKan' (𝟭 _) (nerveLeftCone t) fun z ↦ ?_
  let F := enrichedDiagramHomFunctor (NativeCoherentOpposite.O B) (𝟭 _) z
  let P : Limits.Cone (Discrete.functor x' ⋙ F) :=
    { pt := ∏ᶜ fun a : ULift.{u + 1} A ↦ (z ⟶[SSet.{u + 1}] x' a)
      π := Discrete.natTrans fun a ↦ Pi.π (fun a ↦ (z ⟶[SSet.{u + 1}] x' a)) a.as }
  let hP : Limits.IsLimit P :=
    { lift := fun c ↦ Pi.lift fun a ↦ c.π.app ⟨a⟩
      fac := fun c a ↦ Pi.lift_comp_π _ _
      uniq := fun c m hm ↦ Pi.hom_ext _ _ fun a ↦ (hm ⟨a⟩).trans
        (Pi.lift_comp_π (fun a ↦ c.π.app ⟨a⟩) a).symm }
  refine (isLimitDiagram_strictKanCone_discrete_iff t F (fun d ↦ hKan' z d) hP).2 ?_
  have hEq (a : ULift.{u + 1} A) :
      eHomWhiskerLeft SSet.{u + 1} z (i' a) = eHomWhiskerRight SSet.{u + 1} (i a) z.unop := by
    have hu : (ρ_ (s ⟶[SSet.{u + 1}] z.unop)).inv ≫
        (β_ (s ⟶[SSet.{u + 1}] z.unop) (𝟙_ SSet.{u + 1})).hom =
        (λ_ (s ⟶[SSet.{u + 1}] z.unop)).inv := by
      rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_leftUnitor]
    change (ρ_ _).inv ≫ _ ◁ eHomEquiv SSet.{u + 1} (i a) ≫ (β_ _ _).hom ≫ eComp SSet.{u + 1} _ _ _ =
      (λ_ _).inv ≫ eHomEquiv SSet.{u + 1} (i a) ▷ _ ≫ eComp SSet.{u + 1} _ _ _
    rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hu]
  have hLiftEq : hP.lift (F.mapCone t) =
      Pi.lift fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z.unop := by
    refine Pi.hom_ext _ _ fun a ↦ ?_
    exact (hP.fac (F.mapCone t) ⟨a⟩).trans
      ((hEq a).trans (Pi.lift_comp_π (fun a ↦ eHomWhiskerRight SSet.{u + 1} (i a) z.unop) a).symm)
  rw [hLiftEq]
  have : IsIso (Pi.lift fun a : ULift.{u + 1} A ↦ eHomWhiskerRight SSet.{u + 1} (i a) z.unop) :=
    isIso_piLift_eHomWhiskerRight_discreteKan T z.unop
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem discreteKan_sigma_apex_vertex {A : Type u}
    (x : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}))
    (s : ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}))
    (i : ∀ a : ULift.{u + 1} A, x a ⟶ s) :
    let B : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
    let N := simplicialNerveFunctor.obj B
    let N' := simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)
    let eOp : N.op ≅ N' := simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)
    let x' : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) :=
      fun a ↦ Opposite.op (x a)
    let s' : ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) := Opposite.op s
    let i' (a : ULift.{u + 1} A) : s' ⟶ x' a :=
      (forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} B).map (i a).op
    let t : Limits.Cone (Discrete.functor x') := Limits.Fan.mk s' i'
    let p : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} A))) ⟶ N' :=
      nerveLeftCone t ≫ nerveMap (𝟭 _) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B))
    let pN : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} A))) ⟶ N.op := p ≫ eOp.inv
    let oN : N.op.op ≅ N := SSet.opFunctorCompOpFunctorIso.app N
    let kIso : nerve (Discrete (ULift.{u + 1} A)) ≅ (nerve (Discrete (ULift.{u + 1} A))).op :=
      (discreteNerveOpIso (ULift.{u + 1} A)).symm
    let eSpaces : N ≅ spaces.{u} := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
    let qN : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ N :=
      simplicialJoinBifunctor.map (kIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        oppositeLimitConeDiagram pN ≫ oN.hom
    colimitConeApex (qN ≫ eSpaces.hom) = spaces.ofKan (s : KanCat.{u}) := by
  intro B N N' eOp x' s' i' t p pN oN kIso eSpaces qN
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  change simplicialNerveVertexEquiv KanCat.{u} (eSpaces.hom.app (op ⦋0⦌) (colimitConeApex qN)) = s
  rw [simplicialNerveEnrichmentULiftIso_vertex]
  have hApexV : colimitConeApex qN = SSet.opObjEquiv (limitConeApex pN) :=
    colimitConeApex_map_opLimit kIso.hom pN
  rw [hApexV]
  have hpPoint : simplicialLeftConePoint.app (nerve (Discrete (ULift.{u + 1} A))) ≫ p =
      nervePoint s' ≫ nerveMap (𝟭 _) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B)) := by
    dsimp only [p]
    rw [← Category.assoc, ← Category.assoc, simplicialLeftConePoint_nerveLeftCone, Category.assoc]
    rfl
  have hpApex : limitConeApex p = (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm s' := by
    apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).injective
    rw [Equiv.apply_symm_apply]
    change coherentNerveVertexEquiv (NativeCoherentOpposite.O B)
      (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ p)) = s'
    rw [hpPoint]
    exact (coherentNerveVertexEquiv_eval _).trans rfl
  change coherentNerveVertexEquiv B (SSet.opObjEquiv (eOp.inv.app (op ⦋0⦌) (limitConeApex p))) = s
  rw [hpApex]
  change coherentNerveVertexEquiv B (SSet.opObjEquiv
    ((simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)).inv.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm (Opposite.op s)))) = s
  rw [simplicialNerveOppositeIso_inv_vertex B s, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Strict coproduct of discrete Kan complexes in `spaces.{u}`: for any `A : Type u` and
`T : A → Type u`, `spaces.ofKan (discreteKan (Σ a : A, T a))` is the `∞`-categorical coproduct
of `fun a : ULift.{u + 1} A ↦ spaces.ofKan (discreteKan (T a.down))` in `spaces.{u}`. -/
private theorem exists_coproduct_discreteKan_sigma {A : Type u} (T : A → Type u) :
    ∃ q : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u},
      IsCoproductDiagram q ∧
      (∀ a : ULift.{u + 1} A,
        (simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) =
          spaces.ofKan (discreteKan (T a.down))) ∧
      colimitConeApex q = spaces.ofKan (discreteKan (Σ a : A, T a)) := by
  let B : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  have hKan : ∀ x y : B, (x ⟶[SSet.{u + 1}] y).KanComplex := fun x y ↦ by
    have : ((ihom x.obj).obj y.obj).KanComplex := by
      have : y.obj.KanComplex := y.property
      exact inferInstanceAs ((ihom x.obj).obj y.obj).KanComplex
    exact (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 this
  let x : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} B := fun a ↦ discreteKan (T a.down)
  let s : ForgetEnrichment SSet.{u + 1} B := discreteKan (Σ a : A, T a)
  let inclSSet (a : ULift.{u + 1} A) : (discreteKan (T a.down)).obj ⟶ (discreteKan (Σ a : A, T a)).obj :=
    (SimplicialObject.const (Type u)).map (↾fun t ↦ (⟨a.down, t⟩ : Σ a : A, T a))
  let inclKan (a : ULift.{u + 1} A) : discreteKan (T a.down) ⟶ discreteKan (Σ a : A, T a) :=
    ObjectProperty.homMk (inclSSet a)
  let i (a : ULift.{u + 1} A) : x a ⟶ s :=
    (eHomEquiv SSet.{u + 1}).symm (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
      SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} (inclKan a)))
  let N := simplicialNerveFunctor.obj B
  have : N.Quasicategory := @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} B) _ _ hKan
  have hKan' (x y : NativeCoherentOpposite.O B) : (x ⟶[SSet.{u + 1}] y).KanComplex :=
    hKan y.unop x.unop
  let N' := simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)
  have : N'.Quasicategory := @SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B)) _ _ hKan'
  have : N.op.Quasicategory := quasicategory_op
  have : N.op.op.Quasicategory := quasicategory_op
  let eOp : N.op ≅ N' := simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)
  let x' : ULift.{u + 1} A → ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) :=
    fun a ↦ Opposite.op (x a)
  let s' : ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B) := Opposite.op s
  let i' (a : ULift.{u + 1} A) : s' ⟶ x' a :=
    (forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} B).map (i a).op
  let t : Limits.Cone (Discrete.functor x') := Limits.Fan.mk s' i'
  let p : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} A))) ⟶ N' :=
    nerveLeftCone t ≫ nerveMap (𝟭 _) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O B))
  have hpLim : IsLimitDiagram p := isLimitDiagram_discreteKan_sigma_op T
  let pN : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} A))) ⟶ N.op := p ≫ eOp.inv
  have hpNLim : IsLimitDiagram pN :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (MorphismProperty.of_isIso _ eOp.inv) p).2 hpLim
  let oN : N.op.op ≅ N := SSet.opFunctorCompOpFunctorIso.app N
  let kIso : nerve (Discrete (ULift.{u + 1} A)) ≅ (nerve (Discrete (ULift.{u + 1} A))).op :=
    (discreteNerveOpIso (ULift.{u + 1} A)).symm
  let eSpaces : N ≅ spaces.{u} := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let qN : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ N :=
    simplicialJoinBifunctor.map (kIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      oppositeLimitConeDiagram pN ≫ oN.hom
  let q : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
    qN ≫ eSpaces.hom
  have hqColimN : IsColimitDiagram qN :=
    (isColimitDiagram_iff_of_iso kIso _).1
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (MorphismProperty.of_isIso _ oN.hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite pN).1 hpNLim))
  have hqColim : IsCoproductDiagram q :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSpaces.hom) qN).2 hqColimN
  refine ⟨q, hqColim, ?_, ?_⟩
  · intro a
    have hBase : simplicialJoinInl (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ≫ qN =
        kIso.hom ≫ SSet.opFunctor.map (simplicialLeftConeDiagram.app _ ≫ pN) ≫ oN.hom :=
      simplicialJoinInl_comp_map_opLimit kIso.hom pN oN.hom
    have hpBase : simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u + 1} A))) ≫ p =
        nerveMap (Discrete.functor x') ≫ ordinaryToSimplicialNerve _ := by
      dsimp only [p]
      rw [← Category.assoc, ← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone]
      rfl
    have hka : kIso.hom.app (op ⦋0⦌) (discreteVertex a) = SSet.opObjEquiv.symm (discreteVertex a) :=
      discreteNerveOpIso_inv_discreteVertex_local a
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    change simplicialNerveVertexEquiv KanCat.{u} (eSpaces.hom.app (op ⦋0⦌)
      ((simplicialJoinInl _ _ ≫ qN).app (op ⦋0⦌) (discreteVertex a))) = _
    rw [simplicialNerveEnrichmentULiftIso_vertex, hBase]
    change coherentNerveVertexEquiv B (SSet.opObjEquiv
      ((SSet.opFunctor.map (simplicialLeftConeDiagram.app _ ≫ pN)).app (op ⦋0⦌)
        (kIso.hom.app (op ⦋0⦌) (discreteVertex a)))) = _
    rw [hka]
    change coherentNerveVertexEquiv B (SSet.opObjEquiv
      ((simplicialLeftConeDiagram.app _ ≫ p ≫ eOp.inv).app (op ⦋0⦌) (discreteVertex a))) = _
    rw [← Category.assoc, hpBase]
    have hV : (nerveMap (Discrete.functor x') ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
        (discreteVertex a) = (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm (Opposite.op (x a)) := by
      apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).injective
      rw [Equiv.apply_symm_apply]
      exact (coherentNerveVertexEquiv_eval _).trans rfl
    change coherentNerveVertexEquiv B (SSet.opObjEquiv
      (eOp.inv.app (op ⦋0⦌) ((nerveMap (Discrete.functor x') ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
        (discreteVertex a)))) = x a
    rw [hV]
    change coherentNerveVertexEquiv B (SSet.opObjEquiv
      ((simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} B)).inv.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm (Opposite.op (x a))))) = x a
    rw [simplicialNerveOppositeIso_inv_vertex B (x a), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · exact discreteKan_sigma_apex_vertex x s i

private theorem exists_presheafCoproduct_smallReprOpen
    {X : Type u} [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)] {A : Type u}
    (W : A → Opens (ULift.{u + 1} X)) :
    let Y := ULift.{u + 1} X
    let K := nerve (Discrete (ULift.{u + 1} A))
    let dPre : K ⟶ (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u} :=
      discreteDiagram fun a : ULift.{u + 1} A ↦
        ((setSheavesInclusion Y).app (op ⦋0⦌) (nerveVertex (smallReprOpen (W a.down)))).val
    ∃ qPre : simplicialRightCone K ⟶ functorSimplicialSet (nerve (Opens Y)ᵒᵖ) spaces.{u},
      simplicialRightConeDiagram.app K ≫ qPre = dPre ∧
      IsColimitDiagram qPre ∧
      IsTruncatedObject 0 (colimitConeApex qPre) := by
  intro Y K dPre
  let reprShv (a : ULift.{u + 1} A) : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (setSheavesInclusion Y).app (op ⦋0⦌) (nerveVertex (smallReprOpen (W a.down)))
  have hPointwise (v : (nerve (Opens Y)ᵒᵖ) _⦋0⦌) :
      ∃ cV : simplicialRightCone K ⟶ spaces.{u},
        simplicialRightConeDiagram.app K ≫ cV = dPre ≫ evalAtVertex v spaces.{u} ∧
        IsColimitDiagram cV ∧ IsTruncatedObject 0 (colimitConeApex cV) := by
    obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨qV, hqVColim, hqVBase, hqVApex⟩ :=
      exists_coproduct_discreteKan_sigma (fun a : A ↦ ULift.{u} (PLift (V ≤ W a)))
    have hBaseEq : simplicialRightConeDiagram.app K ≫ qV =
        dPre ≫ evalAtVertex (posetOpVertex V) spaces.{u} := by
      apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro x
      have hx : x = (nerve (Discrete (ULift.{u + 1} A))).map (SimplexCategory.const n ⦋0⦌ 0).op
          (discreteVertex (x.obj 0).as) := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        exact (Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le i))))).symm
      rw [hx]
      have hNat1 := ConcreteCategory.congr_hom ((simplicialRightConeDiagram.app K ≫ qV).naturality
        (SimplexCategory.const n ⦋0⦌ 0).op) (discreteVertex (x.obj 0).as)
      have hNat2 := ConcreteCategory.congr_hom ((dPre ≫ evalAtVertex (posetOpVertex V) spaces.{u}).naturality
        (SimplexCategory.const n ⦋0⦌ 0).op) (discreteVertex (x.obj 0).as)
      have hL : (simplicialRightConeDiagram.app K ≫ qV).app (op ⦋0⦌) (discreteVertex (x.obj 0).as) =
          spaces.ofKan (discreteKan (ULift.{u} (PLift (V ≤ W (x.obj 0).as.down)))) :=
        hqVBase (x.obj 0).as
      have hR : (dPre ≫ evalAtVertex (posetOpVertex V) spaces.{u}).app (op ⦋0⦌)
            (discreteVertex (x.obj 0).as) =
          spaces.ofKan (discreteKan (ULift.{u} (PLift (V ≤ W (x.obj 0).as.down)))) := by
        change (evalAtVertex (posetOpVertex V) spaces.{u}).app (op ⦋0⦌)
          (dPre.app (op ⦋0⦌) (discreteVertex (x.obj 0).as)) = _
        rw [discreteDiagram_app_zero]
        have hval : (reprShv (x.obj 0).as).val =
            functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}
              (discreteSpacesDiagram (smallReprOpen (W (x.obj 0).as.down)).obj) := by
          rw [← sheafDiagram_setSheavesInclusion_vertex, sheafDiagram, Equiv.apply_symm_apply]
        rw [hval, evalAtVertex_app_functionSpaceVertexEquiv]
        exact discreteSpacesDiagram_vertex (smallReprOpen (W (x.obj 0).as.down)).obj (op V)
      exact hNat1.trans ((congrArg (spaces.map (SimplexCategory.const n ⦋0⦌ 0).op) (hL.trans hR.symm)).trans hNat2.symm)
    refine ⟨qV, hBaseEq, hqVColim, ?_⟩
    exact hqVApex ▸ isTruncatedObject_ofKan_discreteKan _
  obtain ⟨qPre, hqPreBase, hqPreColim⟩ :=
    exists_colimitDiagram_functorSimplicialSet dPre (fun v ↦ by
      obtain ⟨cV, hb, hcV, _⟩ := hPointwise v
      exact ⟨cV, hb, hcV⟩)
  refine ⟨qPre, hqPreBase, hqPreColim, ?_⟩
  have hEq : colimitConeApex qPre = functionSpaceVertexEquiv _ spaces.{u}
      ((functionSpaceVertexEquiv _ spaces.{u}).symm (colimitConeApex qPre)) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hEq]
  refine isTruncatedObject_functionSpaceVertexEquiv _ fun v ↦ ?_
  obtain ⟨cV, hb, hcV, htrV⟩ := hPointwise v
  have hEvColim : IsColimitDiagram (qPre ≫ evalAtVertex v spaces.{u}) :=
    (isColimitDiagram_functorSimplicialSet_iff qPre (by
      rw [hqPreBase]; intro w; obtain ⟨cw, hbw, hcw, _⟩ := hPointwise w; exact ⟨cw, hbw, hcw⟩)).1
      hqPreColim v
  have hSameBase : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ (qPre ≫ evalAtVertex v spaces.{u}) =
      simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ cV := by
    change (simplicialRightConeDiagram.app K ≫ qPre) ≫ evalAtVertex v spaces.{u} =
      simplicialRightConeDiagram.app K ≫ cV
    rw [hqPreBase, hb]
  obtain ⟨iso⟩ := nonempty_iso_colimitConeApex hEvColim hcV hSameBase
  have hApexEq : colimitConeApex (qPre ≫ evalAtVertex v spaces.{u}) =
      ((functionSpaceVertexEquiv _ spaces.{u}).symm (colimitConeApex qPre)).app (op ⦋0⦌) v := by
    change (evalAtVertex v spaces.{u}).app (op ⦋0⦌) (colimitConeApex qPre) = _
    exact (congrArg ((evalAtVertex v spaces.{u}).app (op ⦋0⦌)) hEq).trans
      (evalAtVertex_app_functionSpaceVertexEquiv _ v)
  exact (isTruncatedObject_iff_of_iso
    (eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq.symm) ≪≫ iso) 0).2 htrV

private theorem nonempty_iso_cofan_of_fullSubcategory {C D : Type*} [Category C] [Category D]
    (ι₀ : C ⥤ D) [ι₀.Full] [ι₀.Faithful] {I : Type*}
    {summandC : I → C} {summandD : I → D}
    {apexC : C} {apexD : D} (hApex : ι₀.obj apexC = apexD)
    (hSummand : ∀ i, summandD i ≅ ι₀.obj (summandC i))
    {legD : ∀ i, summandD i ⟶ apexD}
    (hColimD : IsColimit (Cofan.mk apexD legD))
    {cC : Cofan summandC} (hColimC : IsColimit cC) :
    Nonempty (ι₀.obj apexC ≅ ι₀.obj cC.pt) := by
  let legInD (i : I) : ι₀.obj (summandC i) ⟶ ι₀.obj apexC :=
    (hSummand i).inv ≫ legD i ≫ eqToHom hApex.symm
  let cofanC : Cofan summandC := Cofan.mk apexC fun i ↦ ι₀.preimage (legInD i)
  have hColimC' : IsColimit cofanC := by
    refine Cofan.IsColimit.mk cofanC
      (fun s ↦ ι₀.preimage (eqToHom hApex ≫ hColimD.desc (Cofan.mk (ι₀.obj s.pt) fun i ↦
        (hSummand i).hom ≫ ι₀.map (s.inj i))))
      (fun s i ↦ ι₀.map_injective (by
        change ι₀.map (ι₀.preimage (legInD i) ≫ _) = _
        rw [ι₀.map_comp, ι₀.map_preimage, ι₀.map_preimage]
        dsimp only [legInD]
        rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hfac : legD i ≫ hColimD.desc (Cofan.mk (ι₀.obj s.pt) fun j ↦
            (hSummand j).hom ≫ ι₀.map (s.inj j)) = (hSummand i).hom ≫ ι₀.map (s.inj i) :=
          hColimD.fac (Cofan.mk (ι₀.obj s.pt) fun j ↦ (hSummand j).hom ≫ ι₀.map (s.inj j)) ⟨i⟩
        change (hSummand i).inv ≫ (legD i ≫ hColimD.desc _) = _
        rw [hfac, Iso.inv_hom_id_assoc]))
      (fun s m hm ↦ ι₀.map_injective (by
        rw [ι₀.map_preimage]
        rw [← eqToHom_comp_iff hApex.symm]
        refine hColimD.uniq (Cofan.mk (ι₀.obj s.pt) fun j ↦ (hSummand j).hom ≫ ι₀.map (s.inj j))
          (eqToHom hApex.symm ≫ ι₀.map m) fun ⟨i⟩ ↦ ?_
        have ha := congrArg ι₀.map (hm i)
        change ι₀.map (ι₀.preimage (legInD i) ≫ m) = _ at ha
        rw [ι₀.map_comp, ι₀.map_preimage] at ha
        dsimp only [legInD] at ha
        change legD i ≫ eqToHom hApex.symm ≫ ι₀.map m = (hSummand i).hom ≫ ι₀.map (s.inj i)
        have ha' := congrArg ((hSummand i).hom ≫ ·) ha
        simpa only [Category.assoc, Iso.hom_inv_id_assoc] using ha'))
  exact ⟨ι₀.mapIso (IsColimit.coconePointUniqueUpToIso hColimC' hColimC)⟩

private def toNerveHomotopyCategory_local (J : Type (u + 1)) [SmallCategory J] :
    J ⥤ (nerve J).HomotopyCategory where
  obj j := SSet.HomotopyCategory.mk (nerveVertex j)
  map f := SSet.HomotopyCategory.homMk (nerve.edgeMk f)
  map_id j := (congrArg SSet.HomotopyCategory.homMk (nerve.edgeMk_id j)).trans
    (SSet.HomotopyCategory.homMk_id _)
  map_comp f g := (SSet.HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

private instance (J : Type (u + 1)) [SmallCategory J] :
    (toNerveHomotopyCategory_local J).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ by
    have key (f : X ⟶ Y) : (SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve J)))).map (SSet.HomotopyCategory.homMk (nerve.edgeMk f)) = f :=
      (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
        (nerve.homEquiv_edgeMk f)
    rw [← key f, ← key g]
    exact congrArg _ h⟩
  full := ⟨fun f ↦ by
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨nerveEquiv (SSet.HomotopyCategory.objEquiv X),
    ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (nerveEquiv.symm_apply_apply _))⟩⟩⟩

/-- **Set-sheaf coproducts of representable open sheaves are `∞`-categorical coproducts in `Shv(ULift X)`**:
For any `X : Type u` `[TopologicalSpace X]`, any `A : Type u`, any family `W : A → Opens (ULift X)`,
and any set-valued sheaf `P : SetSheaves (ULift X)` exhibited as the coproduct `∐_a smallReprOpen (W a)`
in `SetSheaves (ULift X)`, there exists a coproduct diagram in `Shv(ULift X)` with summands
isomorphic to `setSheavesInclusion (ULift X) (smallReprOpen (W a.down))` and apex isomorphic to
`setSheavesInclusion (ULift X) P` in `h(Shv(ULift X))`. -/
theorem exists_coproductDiagram_setSheavesInclusion_reprs
    {X : Type u} [TopologicalSpace X] [Small.{u} (ULift.{u + 1} X)] {A : Type u}
    (W : A → Opens (ULift.{u + 1} X))
    {P : SetSheaves (ULift.{u + 1} X)}
    (c : Limits.Cofan fun a : A ↦ smallReprOpen (W a))
    (hc : Limits.IsColimit c) (hPt : c.pt = P) :
    ∃ q : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}),
      IsCoproductDiagram q ∧
      (∀ a : ULift.{u + 1} A,
        Nonempty (SSet.HomotopyCategory.mk ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) ≅
          SSet.HomotopyCategory.mk ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
            (nerveVertex (smallReprOpen (W a.down)))))) ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
        SSet.HomotopyCategory.mk ((setSheavesInclusion (ULift.{u + 1} X)).app (op ⦋0⦌)
          (nerveVertex P))) := by
  let Y := ULift.{u + 1} X
  let eU : Y ≃ₜ X := Homeomorph.ulift
  let Pre := (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}
  let Shv := (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
  let K := nerve (Discrete (ULift.{u + 1} A))
  have : FunctorToTypes.Small.{u} K := fun n ↦
    small_of_injective (f := fun c : K.obj n ↦ (c.obj 0).as.down) fun c₁ c₂ hEq ↦ by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have h0 : (c₁.obj 0).as = (c₂.obj 0).as := ULift.ext hEq
      have h1 : c₁.obj i = c₁.obj 0 := Discrete.ext (Discrete.eq_of_hom (c₁.map (homOfLE (Fin.zero_le i)))).symm
      have h2 : c₂.obj i = c₂.obj 0 := Discrete.ext (Discrete.eq_of_hom (c₂.map (homOfLE (Fin.zero_le i)))).symm
      rw [h1, h2]; exact Discrete.ext h0
  let reprShv (a : ULift.{u + 1} A) : Shv _⦋0⦌ :=
    (setSheavesInclusion Y).app (op ⦋0⦌) (nerveVertex (smallReprOpen (W a.down)))
  let dPre : K ⟶ Pre := discreteDiagram (fun a : ULift.{u + 1} A ↦ (reprShv a).val)
  -- Step 1: Build the `0`-truncated presheaf coproduct `qPre` in `Pre`.
  obtain ⟨qPre, hqPreBase, hqPreColim, hPreTrunc⟩ :=
    exists_presheafCoproduct_smallReprOpen W
  -- Step 2: Apply left-exact sheafification `L_space : Pre ⟶ Shv` to `qPre`.
  obtain ⟨L₀, hL₀⟩ := isReflectiveSubcategory_siteSheaves (openGrothendieckTopology X)
  let : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let eShv : (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}) ≅ Shv :=
    Subcomplex.eqToIso (siteSheaves_eq_sheavesOnSite _) ≪≫ sheavesOnSiteIsoSheavesOfSpaceULift X
  let ePre : presheaves (nerve (Opens X)) ≅ Pre := presheavesOpensIso eU
  let L_space : Pre ⟶ Shv := ePre.inv ≫ L₀ ≫ eShv.hom
  have hAdjSpace : IsQuasicategoryLeftAdjoint L_space (sheavesOfSpace Y spaces.{u}).ι := by
    refine hL₀.of_endpointIso ePre.symm eShv.symm ?_ ?_
    · change ePre.inv ≫ L₀ = (ePre.inv ≫ L₀ ≫ eShv.hom) ≫ eShv.inv
      simp [Category.assoc]
    · dsimp only [eShv, ePre]
      rw [Iso.symm_hom, Iso.trans_inv, Category.assoc]
      exact sheavesOnSiteIsoSheavesOfSpace_inv_ι eU
  let qShv : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ Shv := qPre ≫ L_space
  have hqShvColim : IsCoproductDiagram qShv :=
    hAdjSpace.isColimitDiagram_comp qPre hqPreColim
  -- `L_space` is left exact, so `colimitConeApex qShv = L_space (colimitConeApex qPre)` is `0`-truncated!
  have hLexL₀ : IsLeftExact L₀ :=
    SiteSheafUniversalProperty.isLeftExact_of_isQuasicategoryLeftAdjoint_siteSheaves
      (openGrothendieckTopology X) hL₀
  have hTruncApex : IsDiscreteObject (colimitConeApex qShv) := by
    let xPre : Pre _⦋0⦌ := colimitConeApex qPre
    let x₀ : (presheaves (nerve (Opens X))) _⦋0⦌ := ePre.inv.app (op ⦋0⦌) xPre
    have hApexEq : colimitConeApex qShv = eShv.hom.app (op ⦋0⦌) (L₀.app (op ⦋0⦌) x₀) := rfl
    rw [hApexEq]
    have h1 : IsTruncatedObject 0 x₀ :=
      (isTruncatedObject_iff_of_categoricalEquivalence (k := 0)
        (MorphismProperty.of_isIso SSet.categoricalEquivalences ePre.inv) xPre).2 hPreTrunc
    have h2 : IsTruncatedObject 0 (L₀.app (op ⦋0⦌) x₀) :=
      hLexL₀.isTruncatedObject_map (presheaves_hasFiniteLimits (nerve (Opens X))) 0 h1
    exact (isTruncatedObject_iff_of_categoricalEquivalence (k := 0)
      (MorphismProperty.of_isIso SSet.categoricalEquivalences eShv.hom) (L₀.app (op ⦋0⦌) x₀)).2 h2
  -- Summands `L_space (reprShv a).val ≅ reprShv a` via counit of `L_space ⊣ ι`.
  obtain ⟨adjHo⟩ := hAdjSpace.nonempty_adjunction
  obtain ⟨ffShv⟩ := (isFullyFaithful_fullSubcategory_ι (C := Pre)
    (sheafObjects Y spaces.{u})).ordinary
  let : (SSet.mapHomotopyCategory (sheavesOfSpace Y spaces.{u}).ι).Full := ffShv.full
  let : (SSet.mapHomotopyCategory (sheavesOfSpace Y spaces.{u}).ι).Faithful := ffShv.faithful
  have hIsoCounit : IsIso adjHo.counit := adjHo.counit_isIso_of_R_fully_faithful
  have hSummandIso (a : ULift.{u + 1} A) :
      SSet.HomotopyCategory.mk ((simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ qShv).app (op ⦋0⦌)
          (discreteVertex a)) ≅
        SSet.HomotopyCategory.mk (reprShv a) := by
    have hEq : (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ qShv).app (op ⦋0⦌) (discreteVertex a) =
        L_space.app (op ⦋0⦌) (reprShv a).val := by
      change ((simplicialRightConeDiagram.app K ≫ qPre) ≫ L_space).app (op ⦋0⦌) (discreteVertex a) = _
      rw [hqPreBase]
      change L_space.app (op ⦋0⦌) (dPre.app (op ⦋0⦌) (discreteVertex a)) = _
      rw [discreteDiagram_app_zero]
    exact eqToIso (congrArg SSet.HomotopyCategory.mk hEq) ≪≫
      @counitVertexIso _ _ _ _ _ _ adjHo hIsoCounit (reprShv a)
  -- Step 3: Compare the two coproducts in `discreteObjectsCategory Shv = h(τ_≤0 Shv)`!
  refine ⟨qShv, hqShvColim, fun a ↦ ⟨hSummandIso a⟩, ?_⟩
  let : (SSet.mapHomotopyCategory (setSheavesToTruncated Y)).IsEquivalence :=
    (isCategoricalEquivalence_setSheavesToTruncated (X := Y)).isEquivalence_mapHomotopyCategory
  let E : SetSheaves Y ≌ discreteObjectsCategory Shv :=
    (toNerveHomotopyCategory_local (SetSheaves Y) ⋙
      SSet.mapHomotopyCategory (setSheavesToTruncated Y)).asEquivalence
  let : (truncatedObjects 0 Shv : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨ffTrunc⟩ := (isFullyFaithful_fullSubcategory_ι (C := Shv) (truncatedObjectProperty 0 Shv)).ordinary
  let : (SSet.mapHomotopyCategory (truncatedObjects 0 Shv).ι).Full := ffTrunc.full
  let : (SSet.mapHomotopyCategory (truncatedObjects 0 Shv).ι).Faithful := ffTrunc.faithful
  let ι₀ := SSet.mapHomotopyCategory (truncatedObjects 0 Shv).ι
  let cU : Cofan (fun a : ULift.{u + 1} A ↦ smallReprOpen (W a.down)) :=
    Cofan.mk c.pt fun a ↦ c.inj a.down
  have hcU : IsColimit cU :=
    Cofan.IsColimit.mk cU
      (fun s ↦ hc.desc (Cofan.mk s.pt fun a ↦ s.inj (ULift.up a)))
      (fun s a ↦ hc.fac (Cofan.mk s.pt fun b ↦ s.inj (ULift.up b)) ⟨a.down⟩)
      (fun s m hm ↦ hc.uniq (Cofan.mk s.pt fun b ↦ s.inj (ULift.up b)) m
        fun ⟨a⟩ ↦ hm (ULift.up a))
  have hColimE : IsColimit (E.functor.mapCocone cU) :=
    isColimit_mapCocone_of_equivalence E hcU
  let summandDisc (a : ULift.{u + 1} A) : discreteObjectsCategory Shv :=
    E.functor.obj (smallReprOpen (W a.down))
  let cE : Cofan summandDisc := Cofan.mk (E.functor.obj c.pt) fun a ↦ E.functor.map (c.inj a.down)
  have hColimCE : IsColimit cE :=
    Cofan.IsColimit.mk cE
      (fun s ↦ hColimE.desc (Cocone.mk s.pt (Discrete.natTrans fun a ↦ s.inj a.as)))
      (fun s a ↦ hColimE.fac (Cocone.mk s.pt (Discrete.natTrans fun b ↦ s.inj b.as)) ⟨a⟩)
      (fun s m hm ↦ hColimE.uniq (Cocone.mk s.pt (Discrete.natTrans fun b ↦ s.inj b.as)) m
        fun ⟨a⟩ ↦ hm a)
  obtain ⟨hColimShv⟩ := hqShvColim.nonempty_isColimit_cofan
  let apexDisc : discreteObjectsCategory Shv :=
    SSet.HomotopyCategory.mk ⟨colimitConeApex qShv, (mem_fullSubcategory_obj_zero _ _).2 hTruncApex⟩
  have hι₀Obj (F : SetSheaves Y) :
      ι₀.obj (E.functor.obj F) = SSet.HomotopyCategory.mk ((setSheavesInclusion Y).app (op ⦋0⦌) (nerveVertex F)) := by
    change SSet.HomotopyCategory.mk (((setSheavesToTruncated Y ≫ (truncatedObjects 0 Shv).ι).app (op ⦋0⦌))
      (nerveVertex F)) = _
    rw [setSheavesToTruncated_comp_ι]
  obtain ⟨isoApex⟩ := nonempty_iso_cofan_of_fullSubcategory ι₀ (apexC := apexDisc) rfl
    (fun a ↦ hSummandIso a ≪≫ eqToIso (hι₀Obj (smallReprOpen (W a.down))).symm)
    hColimShv hColimCE
  exact ⟨isoApex ≪≫ eqToIso (hι₀Obj c.pt) ≪≫ eqToIso (by rw [hPt])⟩

end ChartCoproductsAndFinality

/-! ### Section 5: Unconditional Assembly of HTT Counterexample 6.5.4.8 -/

section HTT6548Assembly

open HigherToposTheory.SpacesVsSetSheaves

/-- Convert an isomorphism in `A.op.HomotopyCategory` to an isomorphism in `A.HomotopyCategory`. -/
private def iso_opObjEquiv_of_iso {A : SSet.{u + 1}} {x y : A.op _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    SSet.HomotopyCategory.mk (SSet.opObjEquiv x) ≅ SSet.HomotopyCategory.mk (SSet.opObjEquiv y) :=
  (((opHomotopyToOp A).mapIso e).unop).symm

private def mapIso_opObjEquiv {C A : SSet.{u + 1}} (φ : C ⟶ A.op) {x y : C _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌) x)) ≅
      SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌) y)) :=
  iso_opObjEquiv_of_iso ((SSet.mapHomotopyCategory φ).mapIso e)

/-- Every Hilbert-cube chart `c : ChartData` has final (contractible) Borel–Moore complex
`borelMooreComplex (TopCat.of HilbertCube.{u}) k c.openOpens` in `ModCat k`. -/
theorem isFinal_borelMooreComplex_chart (k : Type u) [Field k] (c : ChartData) :
    IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k c.openOpens)) :=
  isFinal_of_homotopy_id_zero
    (nonempty_homotopy_id_zero_of_acyclic _ (borelMooreComplex_chart_acyclic k c))

/-- The total Borel–Moore complex `borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤` of the
Hilbert cube is NOT final in `ModCat k` for any field `k : Type u` (since `H_0(H_BM(Q)) ≠ 0`). -/
theorem not_isFinal_borelMooreComplex_hilbertCube_top (k : Type u) [Field k] :
    ¬ IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) := by
  intro hFinalQ
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  obtain ⟨htermQ⟩ : Nonempty (Limits.IsTerminal (SSet.HomotopyCategory.mk
      (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)))) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinalQ)).isTerminal_homotopyCategory
  have hEnd : SSet.HomotopyCategory.homMk
        (simplicialNerveEdge (𝟙 (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤))) =
      SSet.HomotopyCategory.homMk
        (simplicialNerveEdge (0 : borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ _)) :=
    htermQ.hom_ext _ _
  obtain ⟨ht⟩ := nonempty_homotopy_of_homMk_simplicialNerveEdge_eq hEnd
  have hsub0 : Subsingleton ((borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤).homology 0) := by
    have hmap : HomologicalComplex.homologyMap
          (𝟙 (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) 0 =
        HomologicalComplex.homologyMap
          (0 : borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ _) 0 :=
      ht.homologyMap_eq 0
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hmap
    refine ⟨fun a b ↦ ?_⟩
    exact (ConcreteCategory.congr_hom hmap a).trans (ConcreteCategory.congr_hom hmap b).symm
  exact @false_of_nontrivial_of_subsingleton _
    (nontrivial_borelMooreComplex_hilbertCube_zero k) hsub0

private theorem limitConeApex_oppositeCoconeDiagram {K C : SSet.{u + 1}}
    (f : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ C) :
    limitConeApex (oppositeCoconeDiagram f) = SSet.opObjEquiv.symm (colimitConeApex f) := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map
            (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u + 1})) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
  have hComp : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫
      oppositeCoconeDiagram f =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map
            (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ f) := by
    rw [oppositeCoconeDiagram, ← Category.assoc, h, Category.assoc, SSet.opFunctor.map_comp]
  have hApp := congrArg SSet.yonedaEquiv hComp
  refine hApp.trans ?_
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv.symm ((LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ f).app
    (op ⦋0⦌) (SSet.opObjEquiv ((stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))) = _
  have hPt : SSet.opObjEquiv ((stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) := by
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hPt]
  rfl

private theorem hilbertCubeHypercover_app_zero_simplexVertex (m : ℕ) :
    hilbertCubeHypercover.{u}.app (op ⦋0⦌) (simplexVertex.{u + 1} m) =
      (setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
        (nerveVertex (hilbertCubeOrdHypercover.{u}.obj (op ⦋m⦌))) := by
  dsimp only [hilbertCubeHypercover]
  change (setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
    ((ordinarySimplicialObjectToNerve hilbertCubeOrdHypercover.{u}).app (op ⦋0⦌)
      (simplexVertex.{u + 1} m)) = _
  congr 1
  dsimp only [ordinarySimplicialObjectToNerve]
  have hxm : (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv.app (op ⦋0⦌)
      (simplexVertex.{u + 1} m) = nerveVertex (op (AsSmall.up.obj ⦋m⦌)) := by
    have h1 : (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom.app (op ⦋0⦌)
        (nerveVertex (op (AsSmall.up.obj ⦋m⦌))) = simplexVertex.{u + 1} m := by
      apply (SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory))).injective
      have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory))
          (simplexVertex.{u + 1} m) = nerveVertex (AsSmall.up.obj ⦋m⦌) :=
        Equiv.apply_symm_apply (SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory)))
          (nerveVertex (AsSmall.up.obj ⦋m⦌))
      rw [hs]
      apply ComposableArrows.ext₀
      exact nerveOpIso_hom_app_obj _ _ 0
    rw [← h1]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
  change (nerveMap _).app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv.app (op ⦋0⦌) (simplexVertex.{u + 1} m)) = _
  rw [hxm]
  exact ComposableArrows.ext₀ rfl

private theorem isFinal_borelMooreSheafExtension_hilbertCube_term
    (k : Type u) [Field k]
    (φ : (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶ (ModCat k).op)
    (hφColim : PresheafAmbient.PreservesSmallColimits.{u, u + 1} φ)
    (hReprMod : ∀ U' : Opens QSpace.{u},
      Nonempty (SSet.HomotopyCategory.mk
          (SSet.opObjEquiv (φ.app (op ⦋0⦌)
            ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
              (nerveVertex (smallReprOpen U'))))) ≅
        SSet.HomotopyCategory.mk
          (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k (qSpaceOpensEquiv U')))))
    (d : (simplexCategoryNerve.{u + 1}).op _⦋0⦌) :
    IsFinal (ModCat k) (SSet.opObjEquiv (φ.app (op ⦋0⦌) (hilbertCubeHypercover.{u}.app (op ⦋0⦌) d))) := by
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let : (ModCat k).op.Quasicategory := quasicategory_op
  let : (ModCat k).op.op.Quasicategory := quasicategory_op
  let oM : (ModCat k).op.op ≅ ModCat k := SSet.opFunctorCompOpFunctorIso.app (ModCat k)
  obtain ⟨m, rfl⟩ := exists_eq_simplexVertex d
  let n : SimplexCategory := ⦋m⦌
  let A := (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj (op n)
  obtain ⟨q, hqColim, hqSummand, ⟨hqApex⟩⟩ :=
    exists_coproductDiagram_setSheavesInclusion_reprs
      (fun a : A ↦ qSpaceChartOpen.{u} (op n) a)
      (hilbertCubeOrdHypercoverCofan.{u} (op n))
      (hilbertCubeOrdHypercover_isColimit.{u} (op n)) rfl
  have hSmallDisc : FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{u + 1} A))) := fun l ↦
    small_of_injective (f := fun c ↦ (c.obj 0).as.down) fun c₁ c₂ hEq ↦ by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have h0 : (c₁.obj 0).as = (c₂.obj 0).as := ULift.ext hEq
      have h1 : c₁.obj i = c₁.obj 0 := Discrete.ext (Discrete.eq_of_hom (c₁.map (homOfLE (Fin.zero_le i)))).symm
      have h2 : c₂.obj i = c₂.obj 0 := Discrete.ext (Discrete.eq_of_hom (c₂.map (homOfLE (Fin.zero_le i)))).symm
      rw [h1, h2]; exact Discrete.ext h0
  have hqPhiColim : IsColimitDiagram (q ≫ φ) := @hφColim _ hSmallDisc q hqColim
  let pMod : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} A))).op ⟶ ModCat k :=
    oppositeCoconeDiagram (q ≫ φ) ≫ oM.hom
  have hpModLim : IsLimitDiagram pMod :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso oM.hom) _).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ φ)).1 hqPhiColim)
  have hpModBase : ∀ z : (nerve (Discrete (ULift.{u + 1} A))).op _⦋0⦌,
      IsFinal (ModCat k) ((simplicialLeftConeDiagram.app _ ≫ pMod).app (op ⦋0⦌) z) := by
    intro z
    let v : (nerve (Discrete (ULift.{u + 1} A))) _⦋0⦌ := SSet.opObjEquiv z
    have hv : v = discreteVertex (v.obj 0).as := ComposableArrows.ext₀ rfl
    let a : ULift.{u + 1} A := (v.obj 0).as
    have hBaseV : (simplicialLeftConeDiagram.app _ ≫ pMod).app (op ⦋0⦌) z =
        SSet.opObjEquiv (φ.app (op ⦋0⦌)
          ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) := by
      dsimp only [pMod]
      change ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ oppositeCoconeDiagram (q ≫ φ)) ≫
        oM.hom).app (op ⦋0⦌) z = _
      rw [oppositeCoconeDiagram_restrict (q ≫ φ)]
      change SSet.opObjEquiv ((q ≫ φ).app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) v)) = _
      rw [hv]; rfl
    rw [hBaseV]
    obtain ⟨isoS⟩ := hqSummand a
    obtain ⟨isoM⟩ := hReprMod (qSpaceChartOpen.{u} (op n) a.down)
    have hChartEq : qSpaceOpensEquiv (qSpaceChartOpen.{u} (op n) a.down) =
        (chartOfSimplex.{u} (op n) a.down).openOpens :=
      qSpaceOpensEquiv.apply_symm_apply _
    have hIsoMod : SSet.HomotopyCategory.mk
          (SSet.opObjEquiv (φ.app (op ⦋0⦌)
            ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)))) ≅
        SSet.HomotopyCategory.mk
          (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k
            (chartOfSimplex.{u} (op n) a.down).openOpens)) :=
      mapIso_opObjEquiv φ isoS ≪≫
        isoM ≪≫
        eqToIso (congrArg (fun V ↦ SSet.HomotopyCategory.mk
          (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k V))) hChartEq)
    exact isFinal_of_nonempty_iso
      (isFinal_borelMooreComplex_chart k (chartOfSimplex.{u} (op n) a.down)) ⟨hIsoMod.symm⟩
  have hApexFinal : IsFinal (ModCat k) (limitConeApex pMod) :=
    isFinal_limitConeApex_of_forall_isFinal hpModLim hpModBase (isFinal_zeroChainComplex k)
  have hApexEq : limitConeApex pMod = SSet.opObjEquiv (φ.app (op ⦋0⦌) (colimitConeApex q)) := by
    dsimp only [pMod]
    change oM.hom.app (op ⦋0⦌) (limitConeApex (oppositeCoconeDiagram (q ≫ φ))) = _
    rw [limitConeApex_oppositeCoconeDiagram (q ≫ φ)]
    change SSet.opObjEquiv (SSet.opObjEquiv (SSet.opObjEquiv.symm (colimitConeApex (q ≫ φ)))) = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [hilbertCubeHypercover_app_zero_simplexVertex m]
  have hIsoFinal : SSet.HomotopyCategory.mk (limitConeApex pMod) ≅
      SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌)
        ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
          (nerveVertex (hilbertCubeOrdHypercover.{u}.obj (op n)))))) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq) ≪≫
      mapIso_opObjEquiv φ hqApex
  exact isFinal_of_nonempty_iso hApexFinal ⟨hIsoFinal⟩

/-- **Unconditional Borel–Moore sheaf extension on `Shv(QSpace.{u})`** (HTT Counterexample 6.5.4.8):
For every field `k : Type u`, there exists a `u`-small-colimit-preserving functor
`φ : Shv(QSpace.{u}) ⟶ (ModCat k).op` such that:
1. On every representable open sheaf `smallReprOpen U'`, `(φ(smallReprOpen U'))^op ≅ H_BM(U')` in `h(ModCat k)`.
2. On every final object `t` of `Shv(QSpace.{u})`, `(φ(t))^op ≅ H_BM(Q)` in `h(ModCat k)`.
3. On every simplicial degree `d`, `(φ(hilbertCubeHypercover(d)))^op` is final in `ModCat k`. -/
theorem exists_borelMooreSheafExtension_hilbertCube (k : Type u) [Field k] :
    ∃ φ : (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶ (ModCat k).op,
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} φ ∧
      (∀ U' : Opens QSpace.{u},
        Nonempty (SSet.HomotopyCategory.mk
            (SSet.opObjEquiv (φ.app (op ⦋0⦌)
              ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
                (nerveVertex (smallReprOpen U'))))) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k (qSpaceOpensEquiv U'))))) ∧
      (∀ t : (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        IsFinal (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) t →
        Nonempty (SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌) t)) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)))) ∧
      (∀ d : (simplexCategoryNerve.{u + 1}).op _⦋0⦌,
        IsFinal (ModCat k)
          (SSet.opObjEquiv (φ.app (op ⦋0⦌) (hilbertCubeHypercover.{u}.app (op ⦋0⦌) d)))) := by
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let : (ModCat k).op.Quasicategory := quasicategory_op
  let : (ModCat k).op.op.Quasicategory := quasicategory_op
  let oM : (ModCat k).op.op ≅ ModCat k := SSet.opFunctorCompOpFunctorIso.app (ModCat k)
  let F : nerve (Opens QSpace.{u})ᵒᵖ ⟶ (ModCat k).op.op :=
    borelMoorePresheaf (TopCat.of HilbertCube.{u}) k ≫ oM.inv
  have hF : IsSheaf F := fun U S hS ↦ by
    rw [← Category.assoc]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso oM.inv) _).2
      (isSheaf_borelMoorePresheaf (TopCat.of HilbertCube.{u}) k U S hS)
  obtain ⟨φ, hφColim, hφRepr⟩ := exists_colimitPreserving_sheafExtension (admitsSmallColimits_modCat_op k) hF
  have hReprMod (U' : Opens QSpace.{u}) :
      Nonempty (SSet.HomotopyCategory.mk
          (SSet.opObjEquiv (φ.app (op ⦋0⦌)
            ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
              (nerveVertex (smallReprOpen U'))))) ≅
        SSet.HomotopyCategory.mk
          (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k (qSpaceOpensEquiv U')))) := by
    obtain ⟨iso⟩ := hφRepr U'
    have hIsoOp : SSet.HomotopyCategory.mk
          (SSet.opObjEquiv (φ.app (op ⦋0⦌)
            ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
              (nerveVertex (smallReprOpen U'))))) ≅
        SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex U')))) :=
      iso_opObjEquiv_of_iso iso
    have hFVal : SSet.opObjEquiv (SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex U'))) =
        modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k (qSpaceOpensEquiv U')) := by
      have h1 : SSet.opObjEquiv (SSet.opObjEquiv (F.app (op ⦋0⦌) (posetOpVertex U'))) =
          (borelMoorePresheaf (TopCat.of HilbertCube.{u}) k).app (op ⦋0⦌) (posetOpVertex U') := by
        change oM.hom.app (op ⦋0⦌) (oM.inv.app (op ⦋0⦌) _) = _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app oM.inv_hom_id (op ⦋0⦌)) _
      have hU'Eq : uliftOpensEquiv (TopCat.of HilbertCube.{u}) U' = qSpaceOpensEquiv U' := by
        apply Opens.ext; ext x
        exact ⟨fun hx ↦ ⟨ULift.up x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
      rw [h1]
      exact (ordinaryToModCat_vertex _ (op U')).trans (by
        congr 1
        exact congrArg (borelMooreComplex (TopCat.of HilbertCube.{u}) k) hU'Eq)
    exact ⟨hIsoOp ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hFVal)⟩
  refine ⟨φ, hφColim, hReprMod, ?_, ?_⟩
  · intro t ht
    have hTopFin := isFinal_setSheavesInclusion_smallReprOpen_top HilbertCube.{u}
    obtain ⟨hTT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    obtain ⟨hTopT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hTopFin).isTerminal_homotopyCategory
    let isoT : SSet.HomotopyCategory.mk t ≅
        SSet.HomotopyCategory.mk ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
          (nerveVertex (smallReprOpen (X := QSpace.{u}) ⊤))) :=
      Limits.IsTerminal.uniqueUpToIso hTT hTopT
    let isoPhiT : SSet.HomotopyCategory.mk (φ.app (op ⦋0⦌) t) ≅
        SSet.HomotopyCategory.mk (φ.app (op ⦋0⦌)
          ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
            (nerveVertex (smallReprOpen (X := QSpace.{u}) ⊤)))) :=
      (SSet.mapHomotopyCategory φ).mapIso isoT
    obtain ⟨isoMod⟩ := hReprMod ⊤
    have hTopEq : qSpaceOpensEquiv (⊤ : Opens QSpace.{u}) = ⊤ := map_top qSpaceOpensEquiv
    exact ⟨iso_opObjEquiv_of_iso isoPhiT ≪≫ isoMod ≪≫ eqToIso (by rw [hTopEq])⟩
  · exact isFinal_borelMooreSheafExtension_hilbertCube_term k φ hφColim hReprMod

/-- **HTT Counterexample 6.5.4.8 (failure of finality of geometric realization)**:
For ANY geometric realization `W` of the Hilbert-cube chart hypercovering `hilbertCubeHypercover.{u}`
in `Shv(QSpace.{u})`, its augmentation vertex `W(∅)` is NOT a final object of `Shv(QSpace.{u})`. -/
theorem not_isFinal_realization_hilbertCubeHypercover
    {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})}
    (hW : IsGeometricRealization hilbertCubeHypercover.{u} W) :
    ¬ IsFinal (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})
      (W.app (op ⦋0⦌) augmentedEmptyVertex) := by
  intro hFinalW
  let k := ULift.{u} ℚ
  let : (ModCat k).Quasicategory := quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  let : (ModCat k).op.Quasicategory := quasicategory_op
  let : (ModCat k).op.op.Quasicategory := quasicategory_op
  let oM : (ModCat k).op.op ≅ ModCat k := SSet.opFunctorCompOpFunctorIso.app (ModCat k)
  obtain ⟨φ, hφColim, _, hφFinal, hφHyp⟩ := exists_borelMooreSheafExtension_hilbertCube k
  have hSmallSimp : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := fun d ↦ by
    let e := (nerveAsSmallIso.{0, 0, u + 1} SimplexCategory).app d
    exact small_of_injective (f := fun s ↦ ULift.up.{u} (e.inv (SSet.opObjEquiv s)).down)
      (ULift.up_injective.{0, u}.comp (ULift.down_injective.comp
        (e.toEquiv.symm.injective.comp SSet.opObjEquiv.injective)))
  let cW := augmentedSimplicialObjectConeEquiv (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) W
  have hcWPhi : IsColimitDiagram (cW ≫ φ) := @hφColim _ hSmallSimp cW hW.2
  let pMod : simplicialLeftCone (simplexCategoryNerve.{u + 1}).op.op ⟶ ModCat k :=
    oppositeCoconeDiagram (cW ≫ φ) ≫ oM.hom
  have hpModLim : IsLimitDiagram pMod :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso oM.hom) _).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite (cW ≫ φ)).1 hcWPhi)
  have hpModBase : ∀ z : (simplexCategoryNerve.{u + 1}).op.op _⦋0⦌,
      IsFinal (ModCat k) ((simplicialLeftConeDiagram.app _ ≫ pMod).app (op ⦋0⦌) z) := by
    intro z
    have h2 : (simplicialLeftConeDiagram.app _ ≫ pMod).app (op ⦋0⦌) z =
        SSet.opObjEquiv (φ.app (op ⦋0⦌)
          (hilbertCubeHypercover.{u}.app (op ⦋0⦌) (SSet.opObjEquiv z))) := by
      dsimp only [pMod]
      change ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ oppositeCoconeDiagram (cW ≫ φ)) ≫
        oM.hom).app (op ⦋0⦌) z = _
      rw [oppositeCoconeDiagram_restrict (cW ≫ φ), ← Category.assoc,
        augmentedSimplicialObjectConeEquiv_inl, hW.1]
      rfl
    rw [h2]
    exact hφHyp (SSet.opObjEquiv z)
  have hApexFinal : IsFinal (ModCat k) (limitConeApex pMod) :=
    isFinal_limitConeApex_of_forall_isFinal hpModLim hpModBase (isFinal_zeroChainComplex k)
  have hApexEq : limitConeApex pMod =
      SSet.opObjEquiv (φ.app (op ⦋0⦌) (W.app (op ⦋0⦌) augmentedEmptyVertex)) := by
    have h1 : colimitConeApex cW = W.app (op ⦋0⦌) augmentedEmptyVertex := by
      rw [colimitConeApex, augmentedSimplicialObjectConeEquiv_inr,
        AugmentedSimplicialObjectIn.augmentationVertex, SSet.yonedaEquiv_comp,
        simplicialObjectAugmentationPoint]
      rfl
    dsimp only [pMod]
    change oM.hom.app (op ⦋0⦌) (limitConeApex (oppositeCoconeDiagram (cW ≫ φ))) = _
    rw [limitConeApex_oppositeCoconeDiagram (cW ≫ φ)]
    change SSet.opObjEquiv (SSet.opObjEquiv (SSet.opObjEquiv.symm (colimitConeApex (cW ≫ φ)))) = _
    rw [Equiv.apply_symm_apply]
    change SSet.opObjEquiv (φ.app (op ⦋0⦌) (colimitConeApex cW)) = _
    rw [h1]
  obtain ⟨isoTop⟩ := hφFinal (W.app (op ⦋0⦌) augmentedEmptyVertex) hFinalW
  have hFinalQ : IsFinal (ModCat k)
      (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) :=
    isFinal_of_nonempty_iso hApexFinal
      ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq) ≪≫ isoTop⟩
  exact not_isFinal_borelMooreComplex_hilbertCube_top k hFinalQ

/-- **HTT Counterexample 6.5.4.8 (non-effectiveness of `hilbertCubeHypercover.{u}`)**:
The Hilbert-cube chart hypercovering `hilbertCubeHypercover.{u}` in `Shv(QSpace.{u})` is NOT an
effective hypercovering. -/
theorem not_isEffectiveHypercovering_hilbertCubeHypercover :
    ¬ IsEffectiveHypercovering hilbertCubeHypercover.{u} := by
  rintro ⟨_, W, hW, hFin⟩
  exact not_isFinal_realization_hilbertCubeHypercover hW hFin

/-- **HTT Counterexample 6.5.4.8 (non-hypercompleteness of `Shv(QSpace.{u})`)**:
The `∞`-topos `Shv(QSpace.{u})` of space-valued sheaves on the Hilbert cube is NOT hypercomplete
(`hypercompletion (sheavesOfSpace QSpace.{u} spaces.{u}) ≠ ⊤`), witnessed unconditionally by the
`∞`-connective realization of `hilbertCubeHypercover.{u}`. -/
theorem hypercompletion_sheavesOfSpace_qSpace_ne_top :
    hypercompletion (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) ≠ ⊤ := by
  intro hTop
  let Shv := (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})
  have hShv : IsInfinityTopos.{u, u + 1} Shv := isInfinityTopos_sheavesOfSpace QSpace.{u}
  have hSmallSimp : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := fun d ↦ by
    let e := (nerveAsSmallIso.{0, 0, u + 1} SimplexCategory).app d
    exact small_of_injective (f := fun s ↦ ULift.up.{u} (e.inv (SSet.opObjEquiv s)).down)
      (ULift.up_injective.{0, u}.comp (ULift.down_injective.comp
        (e.toEquiv.symm.injective.comp SSet.opObjEquiv.injective)))
  obtain ⟨c, hcBase, hcColim⟩ :=
    @IsInfinityTopos.admitsSmallColimits Shv hShv _ hSmallSimp hilbertCubeHypercover.{u}
  let eAug := augmentedSimplicialObjectConeEquiv Shv
  let W : AugmentedSimplicialObjectIn Shv := eAug.symm c
  have hW : IsGeometricRealization hilbertCubeHypercover.{u} W :=
    ⟨by rw [← augmentedSimplicialObjectConeEquiv_inl, Equiv.apply_symm_apply]; exact hcBase,
      by change IsColimitDiagram (eAug (eAug.symm c)); rw [Equiv.apply_symm_apply]; exact hcColim⟩
  have hConn : IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) :=
    isNConnectiveObject_realization_hilbertCubeHypercover hW
  obtain ⟨t, e, ht, he⟩ := isNConnectiveObject_iff_exists.1 hConn
  have heMem : SSet.yonedaEquiv.symm e.edge ∈ infinityConnectiveEdges Shv := by
    rw [infinityConnectiveEdges, Set.mem_ofPred_eq]
    exact isNConnective_iff_of_edge_eq (Equiv.apply_symm_apply _ e.edge) ⊤ |>.2 he
  have heEq : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) :=
    (hypercompletion_eq_top_iff.1 hTop) _ heMem
  have hIsoE : IsIso (SSet.HomotopyCategory.homMk e) :=
    isIso_homMk_of_edge_eq _ e (Equiv.apply_symm_apply _ e.edge) heEq
  have hFinalW : IsFinal Shv (W.app (op ⦋0⦌) augmentedEmptyVertex) :=
    isFinal_of_nonempty_iso ht ⟨(asIso (SSet.HomotopyCategory.homMk e)).symm⟩
  exact not_isFinal_realization_hilbertCubeHypercover hW hFinalW

/-- **HTT Counterexample 6.5.4.8 (complete bundled statement)**:
In the `∞`-topos `Shv(QSpace.{u})` of sheaves of spaces on the Hilbert cube `QSpace.{u} = ULift Q`,
1. `hilbertCubeHypercover.{u}` is a hypercovering (`IsHypercovering`);
2. `hilbertCubeHypercover.{u}` is NOT effective (`¬ IsEffectiveHypercovering`);
3. every geometric realization `W` of `hilbertCubeHypercover.{u}` has an `∞`-connective
   augmentation vertex `W(∅)` which is NOT final in `Shv(QSpace.{u})`;
4. consequently, `Shv(QSpace.{u})` is NOT hypercomplete (`hypercompletion ≠ ⊤`). -/
theorem htt_6_5_4_8 :
    IsHypercovering hilbertCubeHypercover.{u} ∧
    ¬ IsEffectiveHypercovering hilbertCubeHypercover.{u} ∧
    (∀ {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})},
      IsGeometricRealization hilbertCubeHypercover.{u} W →
        IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) ∧
        ¬ IsFinal (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})
          (W.app (op ⦋0⦌) augmentedEmptyVertex)) ∧
    hypercompletion (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
  ⟨isHypercovering_hilbertCubeHypercover.{u},
    not_isEffectiveHypercovering_hilbertCubeHypercover.{u},
    fun hW ↦ ⟨isNConnectiveObject_realization_hilbertCubeHypercover hW,
      not_isFinal_realization_hilbertCubeHypercover hW⟩,
    hypercompletion_sheavesOfSpace_qSpace_ne_top.{u}⟩

end HTT6548Assembly

end

end HigherToposTheory.BorelMooreSheafExtension
