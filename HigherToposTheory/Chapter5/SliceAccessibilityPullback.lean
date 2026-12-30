module

public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
public import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter6.LiteralAccessibility

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Symmetric homotopy-pullback reduction for accessibility of overcategories and undercategories

Formalizes [HTT Remark 5.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=453)
(April 9, 2017, printed p. 435).

Remark 5.4.5.1 observes that the accessibility of overcategories `C_{/p}` (HTT Corollary 5.4.6.7)
can be proved in §5.4.6 from Proposition 5.4.4.3 (accessibility of functor `∞`-categories) and
Proposition 5.4.6.6 (stability of accessible `∞`-categories under Joyal homotopy pullbacks), and
that the *exact same* pullback argument yields a second proof of Corollary 5.4.5.16 (accessibility
of undercategories `C_{p/}`), although HTT needs Corollary 5.4.5.16 in its proof of Proposition
5.4.6.6.

Using the corrected two-endpoint fat-slice pullback squares of `Chapter4/FatSliceEndpointPullbacks`
(Hub `#2872`),
```
  C^{/p}  ---> Fun(K × Δ¹, C)         and         C^{p/}  ---> Fun(K × Δ¹, C)
    |               |                                |               |
    v               v                                v               v
    C    ---> Fun(K, C) × Fun(K, C)                 C    ---> Fun(K, C) × Fun(K, C)
```
and identifying `Fun(K, C) ⊗ Fun(K, C) ≅ Fun(K ⨿ K, C)`, this module proves **unconditionally**
(without invoking Corollary 5.4.5.16 or Corollary 5.4.6.7):

1. `categoricalFibrations_fatSliceEndpointRestrictions`: the right vertical map
   `fatSliceEndpointRestrictions K C : Fun(K ⊗ Δ[1], C) ⟶ Fun(K, C) ⊗ Fun(K, C)` is a
   categorical fibration whenever `C` is a quasicategory, so both strict pullback squares are
   Joyal homotopy Cartesian.
2. `isIndAccessible_functorQuasicategory_cylinder` and `isIndAccessible_functorQuasicategory_prod`:
   for `C : SSet.{u + 1}` accessible (`IsIndAccessible`) and `u`-small `K`, both
   `Fun(K ⊗ Δ[1], C)` and `Fun(K, C) ⊗ Fun(K, C)` are accessible by Proposition 5.4.4.3.
3. `isSmallKappaContinuous_fatSliceEndpointRestrictions`,
   `isSmallKappaContinuous_fatOvercategoryEndpointValues`, and
   `isSmallKappaContinuous_fatUndercategoryEndpointValues` (and their `IsAccessibleFunctor`
   corollaries): all three cospan legs are `κ`-continuous for every regular cardinal `κ` such that
   `C` admits small `κ`-filtered colimits, hence accessible functors (HTT Definition 5.4.2.5).
4. `isIndAccessible_simplicialOvercategory_of_pullbackPrinciple` and
   `isIndAccessible_simplicialUndercategory_of_pullbackPrinciple`: given any Joyal
   homotopy-pullback accessibility principle matching HTT Proposition 5.4.6.6
   (`AccessiblePullbackPrinciple`), the identical pullback argument yields both
   `IsIndAccessible C_{/p}` (Corollary 5.4.6.7) and a second proof of `IsIndAccessible C_{p/}`
   (Corollary 5.4.5.16).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.SliceAccessibilityPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Endpoint isomorphism `Fun(K ⨿ K, C) ≅ Fun(K, C) ⊗ Fun(K, C)` and categorical fibration -/

/-- The canonical isomorphism `Fun(K ⨿ K, C) ≅ Fun(K, C) ⊗ Fun(K, C)`. -/
def ihomCoprodIsoProd (K C : SSet.{u}) :
    (ihom (K ⨿ K)).obj C ≅ (ihom K).obj C ⊗ (ihom K).obj C where
  hom := lift ((pre (coprod.inl : K ⟶ K ⨿ K)).app C) ((pre (coprod.inr : K ⟶ K ⨿ K)).app C)
  inv := curry ((β_ (K ⨿ K) ((ihom K).obj C ⊗ (ihom K).obj C)).hom ≫
    uncurry (coprod.desc
      (curry ((β_ ((ihom K).obj C ⊗ (ihom K).obj C) K).hom ≫
        uncurry (fst ((ihom K).obj C) ((ihom K).obj C))))
      (curry ((β_ ((ihom K).obj C ⊗ (ihom K).obj C) K).hom ≫
        uncurry (snd ((ihom K).obj C) ((ihom K).obj C))))))
  hom_inv_id := by
    let hL := isLimit_diagramCategories_of_isColimit (coprodIsCoprod K K) C
    apply hL.hom_ext
    rintro ⟨⟨⟨⟩⟩⟩
    · change (_ ≫ _) ≫ (pre (coprod.inl : K ⟶ K ⨿ K)).app C =
        𝟙 _ ≫ (pre (coprod.inl : K ⟶ K ⨿ K)).app C
      apply MonoidalClosed.uncurry_injective
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
        ← MonoidalClosed.uncurry_natural_left, coprod.inl_desc, MonoidalClosed.uncurry_curry,
        SymmetricCategory.symmetry_assoc, ← MonoidalClosed.uncurry_natural_left,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]
    · change (_ ≫ _) ≫ (pre (coprod.inr : K ⟶ K ⨿ K)).app C =
        𝟙 _ ≫ (pre (coprod.inr : K ⟶ K ⨿ K)).app C
      apply MonoidalClosed.uncurry_injective
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
        ← MonoidalClosed.uncurry_natural_left, coprod.inr_desc, MonoidalClosed.uncurry_curry,
        SymmetricCategory.symmetry_assoc, ← MonoidalClosed.uncurry_natural_left,
        CartesianMonoidalCategory.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
        BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
        coprod.inl_desc, MonoidalClosed.uncurry_curry,
        SymmetricCategory.symmetry_assoc]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
        BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
        coprod.inr_desc, MonoidalClosed.uncurry_curry,
        SymmetricCategory.symmetry_assoc]

@[reassoc (attr := simp)]
theorem ihomCoprodIsoProd_hom_fst (K C : SSet.{u}) :
    (ihomCoprodIsoProd K C).hom ≫ fst ((ihom K).obj C) ((ihom K).obj C) =
      (pre (coprod.inl : K ⟶ K ⨿ K)).app C :=
  CartesianMonoidalCategory.lift_fst _ _

@[reassoc (attr := simp)]
theorem ihomCoprodIsoProd_hom_snd (K C : SSet.{u}) :
    (ihomCoprodIsoProd K C).hom ≫ snd ((ihom K).obj C) ((ihom K).obj C) =
      (pre (coprod.inr : K ⟶ K ⨿ K)).app C :=
  CartesianMonoidalCategory.lift_snd _ _

theorem pre_coprod_endpoints_comp_ihomCoprodIsoProd (K C : SSet.{u}) :
    (pre (coprod.desc (SSet.ι₀ (X := K)) (SSet.ι₁ (X := K)))).app C ≫
        (ihomCoprodIsoProd K C).hom =
      fatSliceEndpointRestrictions K C := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, ihomCoprodIsoProd_hom_fst, fatSliceEndpointRestrictions,
      CartesianMonoidalCategory.lift_fst]
    rw [← NatTrans.comp_app, ← pre_map, coprod.inl_desc]
  · simp only [Category.assoc, ihomCoprodIsoProd_hom_snd, fatSliceEndpointRestrictions,
      CartesianMonoidalCategory.lift_snd]
    rw [← NatTrans.comp_app, ← pre_map, coprod.inr_desc]

/-- **HTT Remark 5.4.5.1 / Corollary 5.4.6.7 (homotopy-Cartesian leg)**:
for every simplicial set `K` and quasicategory `C`, the two-endpoint restriction
`fatSliceEndpointRestrictions K C : Fun(K ⊗ Δ[1], C) ⟶ Fun(K, C) ⊗ Fun(K, C)` is a categorical
fibration, so the strict pullback squares for `C^{/p}` and `C^{p/}` are Joyal homotopy Cartesian. -/
theorem categoricalFibrations_fatSliceEndpointRestrictions (K C : SSet.{u}) [C.Quasicategory] :
    categoricalFibrations (fatSliceEndpointRestrictions K C) := by
  have hMono : Mono (coprod.desc (SSet.ι₀ (X := K)) (SSet.ι₁ (X := K))) :=
    mono_coprod_desc_const_endpoints K Δ[1] fun h ↦ by
      simpa using stdSimplex.obj₀Equiv.symm.injective h
  have hPre : categoricalFibrations
      ((pre (coprod.desc (SSet.ι₀ (X := K)) (SSet.ι₁ (X := K)))).app C) :=
    categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono _ C)
  rw [← pre_coprod_endpoints_comp_ihomCoprodIsoProd K C]
  exact categoricalFibrations.comp_mem _ _ hPre (categoricalFibrations.of_isIso _)

/-! ### Section 2: Accessibility of the cospan corners (HTT Proposition 5.4.4.3) -/

private theorem small_prod_stdSimplexOne (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⊗ (Δ[1] : SSet.{u + 1})) := by
  intro d
  change Small.{u} (K.obj d × (Δ[1] : SSet.{u + 1}).obj d)
  infer_instance

private def coprodObjEquivSum (K : SSet.{u + 1}) (d : SimplexCategoryᵒᵖ) :
    (K ⨿ K).obj d ≃ K.obj d ⊕ K.obj d :=
  ((PreservesColimitPair.iso ((evaluation _ _).obj d) K K).symm ≪≫
    Types.binaryCoproductIso (K.obj d) (K.obj d)).toEquiv

private theorem small_coprod_self (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⨿ K) := by
  intro d
  exact small_of_injective (coprodObjEquivSum K d).injective

/-- For accessible `C` and `u`-small `K`, `Fun(K ⊗ Δ[1], C)` is accessible
(HTT Proposition 5.4.4.3). -/
theorem isIndAccessible_functorQuasicategory_cylinder {K C : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hC : IsIndAccessible.{u} C) :
    letI : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
    IsIndAccessible.{u} ((ihom (K ⊗ Δ[1])).obj C) := by
  let : FunctorToTypes.Small.{u} (K ⊗ (Δ[1] : SSet.{u + 1})) := small_prod_stdSimplexOne K
  exact hC.functorQuasicategory

/-- For accessible `C` and `u`-small `K`, `Fun(K, C) ⊗ Fun(K, C)` is accessible
(via `Fun(K, C) ⊗ Fun(K, C) ≅ Fun(K ⨿ K, C)` and HTT Proposition 5.4.4.3). -/
theorem isIndAccessible_functorQuasicategory_prod {K C : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hC : IsIndAccessible.{u} C) :
    letI : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory := by
      let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
      exact quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
    IsIndAccessible.{u} (((ihom K).obj C) ⊗ ((ihom K).obj C)) := by
  let : FunctorToTypes.Small.{u} (K ⨿ K) := small_coprod_self K
  let : ((ihom (K ⨿ K)).obj C).Quasicategory := functorSimplicialSet_quasicategory (K ⨿ K) C
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory :=
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
  have hCop : IsIndAccessible.{u} ((ihom (K ⨿ K)).obj C) := hC.functorQuasicategory
  exact isIndAccessible_iff.2
    ((isIndAccessible_iff.1 hCop).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (ihomCoprodIsoProd K C).hom))

/-! ### Section 3: `κ`-continuity and accessibility of the cospan legs -/

private theorem hasSmallKappaFilteredColimits_prod_functorSimplicialSet
    (K : SSet.{u + 1}) {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (((ihom K).obj C) ⊗ ((ihom K).obj C)) κ := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom (K ⨿ K)).obj C).Quasicategory := functorSimplicialSet_quasicategory (K ⨿ K) C
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory :=
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
  have hCop : HasSmallKappaFilteredColimits.{u + 1, u, u} ((ihom (K ⨿ K)).obj C) κ :=
    hasSmallKappaFilteredColimits_functorSimplicialSet (K ⨿ K) hC
  refine ⟨inferInstance, hC.isRegular, fun {I} _ hI d ↦ ?_⟩
  obtain ⟨c, hcd, hcol⟩ := hCop.exists_colimit hI (d ≫ (ihomCoprodIsoProd K C).inv)
  refine ⟨c ≫ (ihomCoprodIsoProd K C).hom, ?_, ?_⟩
  · rw [← Category.assoc, hcd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (ihomCoprodIsoProd K C).hom) c).2 hcol

private theorem isColimitDiagram_prod_functorSimplicialSet_iff
    {I K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) (hI : IsKappaFiltered I κ)
    (c : simplicialRightCone I ⟶ ((ihom K).obj C) ⊗ ((ihom K).obj C)) :
    IsColimitDiagram c ↔
      IsColimitDiagram (c ≫ fst ((ihom K).obj C) ((ihom K).obj C)) ∧
      IsColimitDiagram (c ≫ snd ((ihom K).obj C) ((ihom K).obj C)) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom (K ⨿ K)).obj C).Quasicategory := functorSimplicialSet_quasicategory (K ⨿ K) C
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory :=
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
  let e := ihomCoprodIsoProd K C
  have hInv : IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.inv) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).symm
  rw [hInv, isColimitDiagram_functorSimplicialSet_iff (c ≫ e.inv)
    (fun s ↦ hC.exists_colimit hI ((simplicialRightConeDiagram.app I ≫ (c ≫ e.inv)) ≫ evalAtVertex s C)),
    isColimitDiagram_functorSimplicialSet_iff (c ≫ fst _ _)
    (fun k ↦ hC.exists_colimit hI ((simplicialRightConeDiagram.app I ≫ (c ≫ fst _ _)) ≫ evalAtVertex k C)),
    isColimitDiagram_functorSimplicialSet_iff (c ≫ snd _ _)
    (fun k ↦ hC.exists_colimit hI ((simplicialRightConeDiagram.app I ≫ (c ≫ snd _ _)) ≫ evalAtVertex k C))]
  have hPreEval (i : K ⟶ K ⨿ K) (k : K _⦋0⦌) :
      (pre i).app C ≫ evalAtVertex k C = evalAtVertex (i.app (op ⦋0⦌) k) C := by
    rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app C),
      MonoidalClosed.uncurry_pre_app, ← Category.assoc]
    have hLift : lift (SSet.const k) (𝟙 ((ihom (K ⨿ K)).obj C)) ≫
        (i ▷ (ihom (K ⨿ K)).obj C) =
        lift (SSet.const (i.app (op ⦋0⦌) k)) (𝟙 ((ihom (K ⨿ K)).obj C)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    rw [hLift, ← comp_evalAtVertex, Category.id_comp]
  have hFst (k : K _⦋0⦌) :
      (c ≫ e.inv) ≫ evalAtVertex ((coprod.inl : K ⟶ K ⨿ K).app (op ⦋0⦌) k) C =
        (c ≫ fst ((ihom K).obj C) ((ihom K).obj C)) ≫ evalAtVertex k C := by
    rw [← hPreEval coprod.inl k, ← ihomCoprodIsoProd_hom_fst K C]
    simp only [Category.assoc, e, Iso.inv_hom_id_assoc]
  have hSnd (k : K _⦋0⦌) :
      (c ≫ e.inv) ≫ evalAtVertex ((coprod.inr : K ⟶ K ⨿ K).app (op ⦋0⦌) k) C =
        (c ≫ snd ((ihom K).obj C) ((ihom K).obj C)) ≫ evalAtVertex k C := by
    rw [← hPreEval coprod.inr k, ← ihomCoprodIsoProd_hom_snd K C]
    simp only [Category.assoc, e, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [← hFst k]; exact h _
    · rw [← hSnd k]; exact h _
  · rintro ⟨h1, h2⟩ s
    have hCopSurj : (∃ k, (coprod.inl : K ⟶ K ⨿ K).app (op ⦋0⦌) k = s) ∨
        (∃ k, (coprod.inr : K ⟶ K ⨿ K).app (op ⦋0⦌) k = s) := by
      let ev := (evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj (op ⦋0⦌)
      let eIso : (K ⨿ K) _⦋0⦌ ≅ K _⦋0⦌ ⊕ K _⦋0⦌ :=
        (PreservesColimitPair.iso ev K K).symm ≪≫ Types.binaryCoproductIso (K _⦋0⦌) (K _⦋0⦌)
      have hInl : ev.map (coprod.inl : K ⟶ K ⨿ K) ≫ eIso.hom = ↾Sum.inl := by
        dsimp only [eIso, Iso.trans_hom, Iso.symm_hom]
        rw [← Category.assoc]
        have hP : ev.map (coprod.inl : K ⟶ K ⨿ K) ≫ (PreservesColimitPair.iso ev K K).inv =
            coprod.inl := by
          rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom, coprodComparison, coprod.inl_desc]
        rw [hP]
        exact Types.binaryCoproductIso_inl_comp_hom (K _⦋0⦌) (K _⦋0⦌)
      have hInr : ev.map (coprod.inr : K ⟶ K ⨿ K) ≫ eIso.hom = ↾Sum.inr := by
        dsimp only [eIso, Iso.trans_hom, Iso.symm_hom]
        rw [← Category.assoc]
        have hP : ev.map (coprod.inr : K ⟶ K ⨿ K) ≫ (PreservesColimitPair.iso ev K K).inv =
            coprod.inr := by
          rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom, coprodComparison, coprod.inr_desc]
        rw [hP]
        exact Types.binaryCoproductIso_inr_comp_hom (K _⦋0⦌) (K _⦋0⦌)
      rcases hs : eIso.toEquiv s with k | k
      · left
        refine ⟨k, eIso.toEquiv.injective ?_⟩
        rw [hs]
        exact ConcreteCategory.congr_hom hInl k
      · right
        refine ⟨k, eIso.toEquiv.injective ?_⟩
        rw [hs]
        exact ConcreteCategory.congr_hom hInr k
    rcases hCopSurj with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hFst k]; exact h1 k
    · rw [hSnd k]; exact h2 k

private theorem isSmallKappaContinuous_pre_functorSimplicialSet
    {A B C : SSet.{u + 1}} (f : A ⟶ B) {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u}
      ((pre f).app C : functorSimplicialSet B C ⟶ functorSimplicialSet A C) κ := by
  let : C.Quasicategory := hC.quasicategory
  refine ⟨hasSmallKappaFilteredColimits_functorSimplicialSet B hC,
    functorSimplicialSet_quasicategory A C, fun {I} _ hI c hc ↦ ?_⟩
  rw [isColimitDiagram_functorSimplicialSet_iff (c ≫ (pre f).app C)
    (fun a ↦ hC.exists_colimit hI
      ((simplicialRightConeDiagram.app I ≫ (c ≫ (pre f).app C)) ≫ evalAtVertex a C))]
  intro a
  have hPre : (pre f).app C ≫ evalAtVertex a C = evalAtVertex (f.app (op ⦋0⦌) a) C := by
    rw [comp_evalAtVertex, ← Category.id_comp ((pre f).app C),
      MonoidalClosed.uncurry_pre_app, ← Category.assoc]
    have hLift : lift (SSet.const a) (𝟙 ((ihom B).obj C)) ≫ (f ▷ (ihom B).obj C) =
        lift (SSet.const (f.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj C)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    rw [hLift, ← comp_evalAtVertex, Category.id_comp]
  rw [Category.assoc, hPre]
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun b ↦ hC.exists_colimit hI
      ((simplicialRightConeDiagram.app I ≫ c) ≫ evalAtVertex b C))).1 hc (f.app (op ⦋0⦌) a)

private theorem isSmallKappaContinuous_constDiagramFunctor
    (K : SSet.{u + 1}) {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u} (curry (snd K C) : C ⟶ functorSimplicialSet K C) κ := by
  let : C.Quasicategory := hC.quasicategory
  refine ⟨hC, functorSimplicialSet_quasicategory K C, fun {I} _ hI c hc ↦ ?_⟩
  rw [isColimitDiagram_functorSimplicialSet_iff (c ≫ curry (snd K C))
    (fun k ↦ hC.exists_colimit hI
      ((simplicialRightConeDiagram.app I ≫ (c ≫ curry (snd K C))) ≫ evalAtVertex k C))]
  intro k
  have hEval : curry (snd K C) ≫ evalAtVertex k C = 𝟙 C := by
    rw [comp_evalAtVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
  rw [Category.assoc, hEval, Category.comp_id]
  exact hc

private theorem isSmallKappaContinuous_constPointFunctor
    {K C : SSet.{u + 1}} (p : K ⟶ C) {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u}
      (curry (fst K C ≫ p) : C ⟶ functorSimplicialSet K C) κ := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  refine ⟨hC, inferInstance, fun {I} _ hI c _ ↦ ?_⟩
  have hWC : IsWeaklyContractible I := hI.isWeaklyContractible
  let v : ((ihom K).obj C) _⦋0⦌ := functionSpaceVertexEquiv K C p
  have hConst : curry (fst K C ≫ p) = SSet.const v := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, _⟩
    rfl
  have hConstCone : c ≫ curry (fst K C ≫ p) = SSet.const v := by
    rw [hConst, SSet.comp_const]
  have hIsIsoEdge : ∀ {T : SSet.{u + 1}} (e : T _⦋1⦌),
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((SSet.const v : T ⟶ (ihom K).obj C).app (op ⦋1⦌) e))) := by
    intro T e
    have hIsoId : ∀ (x : ((ihom K).obj C) _⦋1⦌), x = (Edge.id v).edge →
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' x)) := by
      rintro x rfl
      have hId : SSet.Edge.mk' (Edge.id v).edge = Edge.id v := Edge.ext rfl
      change IsIso (SSet.HomotopyCategory.homMk (Edge.id v))
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact hIsoId _ rfl
  rw [hConstCone]
  refine (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hWC
    (SSet.const v) (fun e ↦ ?_)).2 (fun e ↦ hIsIsoEdge e)
  have hInl : simplicialJoinInl I (Δ[0] : SSet.{u + 1}) ≫ SSet.const v = SSet.const v :=
    SSet.comp_const _ _
  rw [hInl]
  exact hIsIsoEdge e

/-- The two-endpoint restriction `fatSliceEndpointRestrictions K C` is `κ`-continuous whenever `C`
admits small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_fatSliceEndpointRestrictions
    (K : SSet.{u + 1}) {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u} (fatSliceEndpointRestrictions K C) κ := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  refine ⟨hasSmallKappaFilteredColimits_functorSimplicialSet (K ⊗ Δ[1]) hC,
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C)), fun {I} _ hI c hc ↦ ?_⟩
  rw [isColimitDiagram_prod_functorSimplicialSet_iff hC hI]
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, fatSliceEndpointRestrictions, CartesianMonoidalCategory.lift_fst]
    exact (isSmallKappaContinuous_pre_functorSimplicialSet SSet.ι₀ hC).preserves_colimit hI c hc
  · rw [Category.assoc, fatSliceEndpointRestrictions, CartesianMonoidalCategory.lift_snd]
    exact (isSmallKappaContinuous_pre_functorSimplicialSet SSet.ι₁ hC).preserves_colimit hI c hc

/-- The overcategory endpoint map `fatOvercategoryEndpointValues p : C ⟶ Fun(K, C) ⊗ Fun(K, C)`
(`c ↦ (const_c, p)`) is `κ`-continuous whenever `C` admits small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_fatOvercategoryEndpointValues
    {K C : SSet.{u + 1}} (p : K ⟶ C) {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u} (fatOvercategoryEndpointValues p) κ := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  refine ⟨hC, quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C)),
    fun {I} _ hI c hc ↦ ?_⟩
  rw [isColimitDiagram_prod_functorSimplicialSet_iff hC hI]
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, fatOvercategoryEndpointValues, CartesianMonoidalCategory.lift_fst]
    exact (isSmallKappaContinuous_constDiagramFunctor K hC).preserves_colimit hI c hc
  · rw [Category.assoc, fatOvercategoryEndpointValues, CartesianMonoidalCategory.lift_snd]
    exact (isSmallKappaContinuous_constPointFunctor p hC).preserves_colimit hI c hc

/-- The undercategory endpoint map `fatUndercategoryEndpointValues p : C ⟶ Fun(K, C) ⊗ Fun(K, C)`
(`c ↦ (p, const_c)`) is `κ`-continuous whenever `C` admits small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_fatUndercategoryEndpointValues
    {K C : SSet.{u + 1}} (p : K ⟶ C) {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsSmallKappaContinuous.{u + 1, u, u} (fatUndercategoryEndpointValues p) κ := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  refine ⟨hC, quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C)),
    fun {I} _ hI c hc ↦ ?_⟩
  rw [isColimitDiagram_prod_functorSimplicialSet_iff hC hI]
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, fatUndercategoryEndpointValues, CartesianMonoidalCategory.lift_fst]
    exact (isSmallKappaContinuous_constPointFunctor p hC).preserves_colimit hI c hc
  · rw [Category.assoc, fatUndercategoryEndpointValues, CartesianMonoidalCategory.lift_snd]
    exact (isSmallKappaContinuous_constDiagramFunctor K hC).preserves_colimit hI c hc

/-- `fatSliceEndpointRestrictions K C` is an accessible functor (HTT Definition 5.4.2.5)
whenever `C` is accessible and `K` is `u`-small. -/
theorem isAccessibleFunctor_fatSliceEndpointRestrictions {K C : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hC : IsIndAccessible.{u} C) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fatSliceEndpointRestrictions K C) := by
  let : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have ⟨κ, hκ⟩ := hC
  exact (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular _).2
    ⟨(AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible).2
        (isIndAccessible_functorQuasicategory_cylinder hC),
      κ, hκ.1, isSmallKappaContinuous_fatSliceEndpointRestrictions K
        (isIndKappaAccessible_iff.1 hκ).1⟩

/-- `fatOvercategoryEndpointValues p` is an accessible functor (HTT Definition 5.4.2.5)
whenever `C` is accessible and `K` is `u`-small. -/
theorem isAccessibleFunctor_fatOvercategoryEndpointValues {K C : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fatOvercategoryEndpointValues p) := by
  have ⟨κ, hκ⟩ := hC
  exact (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular _).2
    ⟨(AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible).2 hC,
      κ, hκ.1, isSmallKappaContinuous_fatOvercategoryEndpointValues p
        (isIndKappaAccessible_iff.1 hκ).1⟩

/-- `fatUndercategoryEndpointValues p` is an accessible functor (HTT Definition 5.4.2.5)
whenever `C` is accessible and `K` is `u`-small. -/
theorem isAccessibleFunctor_fatUndercategoryEndpointValues {K C : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fatUndercategoryEndpointValues p) := by
  have ⟨κ, hκ⟩ := hC
  exact (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular _).2
    ⟨(AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible).2 hC,
      κ, hκ.1, isSmallKappaContinuous_fatUndercategoryEndpointValues p
        (isIndKappaAccessible_iff.1 hκ).1⟩

/-! ### Section 4: Symmetric §5.4.6 pullback proofs of Corollaries 5.4.6.7 and 5.4.5.16 -/

/-- Explicit statement of the accessibility-of-pullbacks clause of **HTT Proposition 5.4.6.6**
for strict pullbacks along a categorical fibration (hence Joyal homotopy Cartesian squares). -/
def AccessiblePullbackPrinciple : Prop :=
  ∀ {X₀ X Y₀ Y : SSet.{u + 1}} [X₀.Quasicategory] [X.Quasicategory]
    [Y₀.Quasicategory] [Y.Quasicategory]
    {q' : X₀ ⟶ X} {p' : X₀ ⟶ Y₀} {p : X ⟶ Y} {q : Y₀ ⟶ Y},
    IsPullback q' p' p q → categoricalFibrations q →
    IsIndAccessible.{u} X → IsIndAccessible.{u} Y₀ → IsIndAccessible.{u} Y →
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} p →
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} q →
    IsIndAccessible.{u} X₀

/-- **HTT Remark 5.4.5.1 / §5.4.6 pullback proof of Corollary 5.4.6.7**:
assuming Proposition 5.4.6.6 (`AccessiblePullbackPrinciple`), the two-endpoint pullback square for
`fatOvercategory p` gives `IsIndAccessible (fatOvercategory p)`. -/
theorem isIndAccessible_fatOvercategory_of_pullbackPrinciple
    (hPullback : AccessiblePullbackPrinciple.{u})
    {K C : SSet.{u + 1}} [C.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    letI : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
    IsIndAccessible.{u} (fatOvercategory p) := by
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  let : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory :=
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
  exact hPullback (isPullback_fatOvercategoryEndpoints p)
    (categoricalFibrations_fatSliceEndpointRestrictions K C)
    hC (isIndAccessible_functorQuasicategory_cylinder hC)
    (isIndAccessible_functorQuasicategory_prod hC)
    (isAccessibleFunctor_fatOvercategoryEndpointValues hC p)
    (isAccessibleFunctor_fatSliceEndpointRestrictions hC)

/-- **HTT Remark 5.4.5.1 / §5.4.6 pullback proof of Corollary 5.4.6.7 (for `C_{/p}`)**:
transporting along the categorical equivalence `C_{/p} ≃ C^{/p}` gives `IsIndAccessible C_{/p}`. -/
theorem isIndAccessible_simplicialOvercategory_of_pullbackPrinciple
    (hPullback : AccessiblePullbackPrinciple.{u})
    {K C : SSet.{u + 1}} [C.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    letI : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
    IsIndAccessible.{u} (simplicialOvercategory p) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  have hFat := isIndAccessible_fatOvercategory_of_pullbackPrinciple hPullback hC p
  obtain ⟨eInv, he1, he2⟩ :=
    (categoricalEquivalences_iff_exists_inverse (fatOvercategoryComparison p)).1
      (categoricalEquivalences_fatOvercategoryComparison p)
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨fatOvercategoryComparison p, he2, he1⟩
  exact isIndAccessible_iff.2
    ((isIndAccessible_iff.1 hFat).of_categoricalEquivalences heInv)

/-- **HTT Remark 5.4.5.1 (second proof of Corollary 5.4.5.16, fat form)**:
assuming Proposition 5.4.6.6 (`AccessiblePullbackPrinciple`), the *identical* two-endpoint pullback
argument applied to `fatUndercategory p` gives `IsIndAccessible (fatUndercategory p)` without
invoking Corollary 5.4.5.16. -/
theorem isIndAccessible_fatUndercategory_of_pullbackPrinciple
    (hPullback : AccessiblePullbackPrinciple.{u})
    {K C : SSet.{u + 1}} [C.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    letI : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
    IsIndAccessible.{u} (fatUndercategory p) := by
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  let : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (((ihom K).obj C) ⊗ ((ihom K).obj C)).Quasicategory :=
    quasicategory_of_innerFibration (snd ((ihom K).obj C) ((ihom K).obj C))
  exact hPullback (isPullback_fatUndercategoryEndpoints p)
    (categoricalFibrations_fatSliceEndpointRestrictions K C)
    hC (isIndAccessible_functorQuasicategory_cylinder hC)
    (isIndAccessible_functorQuasicategory_prod hC)
    (isAccessibleFunctor_fatUndercategoryEndpointValues hC p)
    (isAccessibleFunctor_fatSliceEndpointRestrictions hC)

/-- **HTT Remark 5.4.5.1 (second proof of Corollary 5.4.5.16, for `C_{p/}`)**:
transporting along the categorical equivalence `C_{p/} ≃ C^{p/}` gives a second proof of
`IsIndAccessible C_{p/}` from Propositions 5.4.4.3 and 5.4.6.6 alone. -/
theorem isIndAccessible_simplicialUndercategory_of_pullbackPrinciple
    (hPullback : AccessiblePullbackPrinciple.{u})
    {K C : SSet.{u + 1}} [C.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hC : IsIndAccessible.{u} C) (p : K ⟶ C) :
    letI : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
    IsIndAccessible.{u} (simplicialUndercategory p) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  have hFat := isIndAccessible_fatUndercategory_of_pullbackPrinciple hPullback hC p
  obtain ⟨eInv, he1, he2⟩ :=
    (categoricalEquivalences_iff_exists_inverse (fatUndercategoryComparison p)).1
      (categoricalEquivalences_fatUndercategoryComparison p)
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨fatUndercategoryComparison p, he2, he1⟩
  exact isIndAccessible_iff.2
    ((isIndAccessible_iff.1 hFat).of_categoricalEquivalences heInv)

end

end HigherToposTheory.SliceAccessibilityPullback
