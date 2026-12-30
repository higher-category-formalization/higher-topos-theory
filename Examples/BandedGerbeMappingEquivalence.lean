module

import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic
-- `import all` on sibling `Examples` modules exposes concrete `spaces.{0}` definitions
-- (`xB2`, `discOfType`, `discCommGrp`, `ptObj`, `spacesTopos`, `discCartesianMonoidal`,
-- `discBraided`), matching `Examples/BandedGerbeLemma.lean`.
import all Examples.BandedGerbeLemma
import all Examples.BandedGerbeMappingSpaces
import all Examples.CohomologyProductFunctoriality

/-!
# Moving witnesses and `#3662` separation for HTT Lemma 7.2.2.25

Concrete, hypothesis-free, genuinely moving (non-final, non-`0`-truncated) witnesses in
`spaces.{0}` exercising the complete HTT Lemma `7.2.2.25` stack
(`BandedGerbeMappingEquivalence`, `BandedGerbeBaseChange`, `BandedGerbeArrowInvariance`,
`BandedGerbeLemma72225`):

1. **`witness_spaces_moving_lemma_7_2_2_25 (m : ℕ)`**:
   For every `n = m + 1 ≥ 1`, sets the non-final, non-`0`-truncated base `S = xB2 = B(ℤ/2)` and
   non-final target `Y = K(ℤ/2, m + 1)`, pulls back `K(ℤ/2, m + 1)` and its canonical `ℤ/2`-banding
   to the slice `(spaces.{0})_{/Y}`, and invokes
   `exists_bandedGerbeMappingSummandEquivalence_lemma_7_2_2_25` with **zero** hypotheses to obtain
   the arrow-slice diagram `Z'' ⊆ Z' → Z ≃ Map_𝒮(xB2, Ỹ)` and both simplicial homotopy equivalences
   `Z'' ≃ Z` and `Z'' ≃ Map_𝒮(xB2, Ỹ)`.
2. **`witness_spaces_Z_prime_strictly_larger_than_Z_double_prime (m : ℕ)`**:
   For every `n = m + 1 ≥ 1`, over the non-final base `S = Y = K(ℤ/2, m + 1)`, proves the explicit
   Hub `#3662` strict separation `Z'' ⊊ Z'`:
   - `Z''` is nonempty (`∃ F, arrowIdentityBandPred ... F`, witnessed by the identity-band
     component), AND
   - `Z' \ Z''` is nonempty (`∃ F, ¬ arrowIdentityBandPred ... F`, witnessed explicitly by the
     nullhomotopic square `postcompCartSquare α g_slice b_id Ph φ_const` factoring through the
     terminal object `id_S` of `(spaces.{0})_{/S}`),
   - and instantiates the parallel-worker boundary interface
     `exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison`.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.BandedGerbeArrowInvariance
  HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility
  HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
  HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeSliceDescent HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.ToposCohomologyGroups HigherToposTheory.UndercategoryMappingFiber
  Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint boundaryLastVertex
    exists_edge_of_homotopyCategory_hom
    isIso_toKanHomotopyCategory_map_iff_of_kan leftMappingSpace)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.BandedGerbeLemma
open HigherToposTheory.Examples.CohomologyProductFunctoriality
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Obj SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BandedGerbeMappingEquivalence

noncomputable section

/-- Binary product cone in any ∞-topos (local helper for building slice products in examples). -/
private theorem exists_binaryProductCone_ex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (x y : X _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const y))
      (_ : IsLimitDiagram q)
      (π₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) x)
      (π₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) y),
      SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
      SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const y))
  have mkLeg (j : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : X _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const x) (SSet.const y) = SSet.const z) :
      ∃ p : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) z,
        SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q := by
    let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q
    refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [f]
      have hδ1 : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)))
      rw [← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) from by
          rw [Iso.comp_inv_eq, hδ1]; exact (simplicialJoinStdIso_inl 0 0).symm,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.id_comp]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [f]
      have hδ0 : stdSimplex.δ (0 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)))
      rw [← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) from by
          rw [Iso.comp_inv_eq, hδ0]; exact (simplicialJoinStdIso_inr 0 0).symm,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.assoc, hq, hj, SSet.yonedaEquiv_const]
  obtain ⟨π₁, h₁⟩ := mkLeg coprod.inl x (coprod.inl_desc _ _)
  obtain ⟨π₂, h₂⟩ := mkLeg coprod.inr y (coprod.inr_desc _ _)
  exact ⟨q, hq, hlim, π₁, π₂, h₁, h₂⟩

/-! ### 1. Hypothesis-free moving witness of HTT Lemma 7.2.2.25 in `spaces.{0}` -/

/-- **Hypothesis-free moving witness of HTT Lemma 7.2.2.25 in `spaces.{0}` for all `n = m + 1 ≥ 1`:**
Uses the non-final, non-`0`-truncated base `S = xB2 = B(ℤ/2)` and the non-final target
`Y = K(ℤ/2, m + 1)`, pulls back `K(ℤ/2, m + 1)` with its canonical `ℤ/2`-banding to
`(spaces.{0})_{/Y}` as the relative `(m + 1)`-gerbe `g_slice`, and produces the complete
arrow-slice diagram `Z'' ⊆ Z' → Z ≃ Map_𝒮(xB2, Ỹ)` together with the trivial Kan fibrations
`q`, `ev₀` and simplicial homotopy equivalences `Z'' ≃ Z` and `Z'' ≃ Map_𝒮(xB2, Ỹ)`. -/
theorem witness_spaces_moving_lemma_7_2_2_25 (m : ℕ) :
    ∃ (Y : spaces.{0} _⦋0⦌)
      (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (_πS : GeometricMorphism.{0, 1}
        (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) spaces.{0})
      (α : ArrowShape.{1} ⟶
        simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α =
        SSet.const (overcategoryVertex (Edge.id xB2)))
      (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
        HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) → Prop),
      let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
      ¬ IsFinal spaces.{0} xB2 ∧
      ¬ IsTruncatedObject 0 xB2 ∧
      ¬ IsFinal spaces.{0} Y ∧
      IsGerbe (m + 1) g_slice ∧
      trivialKanFibrations (arrowMappingAmbientToLeftMapping α g) ∧
      trivialKanFibrations (arrowMappingBaseToSourceMapping α hα₀ g) ∧
      HasSimplicialHomotopyInverse
        ((LeanFormalizations.Quasicategories.componentSubcomplex
            (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
          arrowPrecompositionMap α g) ∧
      HasSimplicialHomotopyInverse
        ((LeanFormalizations.Quasicategories.componentSubcomplex
            (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
          arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := discCartesianMonoidal
  let := discBraided
  let A_comm := discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  obtain ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinalK,
    _, _⟩ := witness_spaces_K_Z2_lemma_7_2_2_24 m
  let K := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
  let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
    hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
  -- Pull `K` and `bandK` back along `πY : (spaces.{0})_{/K} ⟶ spaces.{0}`.
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨πY, adjY, -⟩ := spacesTopos.exists_geometricMorphism_slice K
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory πY.sourceTopos
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  obtain ⟨qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂⟩ := exists_binaryProductCone_ex spacesTopos K A.val
  let A_Y := constantSliceTruncatedVertex πY adjY A hqY hlimY hY₁ hY₂
  have hAY : A_Y.val = overcategoryVertex πY₁ :=
    constantSliceTruncatedVertex_val πY adjY A hqY hlimY hY₁ hY₂
  let g_slice := πY.inverseImage.app (op ⦋0⦌) K
  have hg : IsGerbe (m + 1) g_slice := isGerbe_inverseImage πY hu
  obtain ⟨qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂⟩ :=
    exists_binaryProductCone_ex πY.sourceTopos g_slice A_Y.val
  let : (simplicialOvercategory (SSet.const g_slice : (Δ[0] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts (simplicialOvercategory (SSet.const g_slice : (Δ[0] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory πY.sourceTopos g_slice)
  let cartSliceGY : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const g_slice : (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  let eAY : (SSet.mapHomotopyCategory πY.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A_Y.val :=
    sliceInverseImageConstantIso πY adjY hqY hlimY hY₁ hY₂ ≪≫
      eqToIso (congrArg HomotopyCategory.mk hAY.symm)
  have heAY :
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory πY.inverseImage) :=
        preservesFiniteProducts_inverseImage πY
      letI : (SSet.mapHomotopyCategory πY.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory πY.inverseImage).monObjObj (HomotopyCategory.mk A.val)
      IsMonHom eAY.hom := by
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory πY.inverseImage) :=
      preservesFiniteProducts_inverseImage πY
    let : (SSet.mapHomotopyCategory πY.inverseImage).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    have key : ∀ (v : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
        (hv : v = overcategoryVertex πY₁),
        @IsMonHom _ _ _ _ _
          ((SSet.mapHomotopyCategory πY.inverseImage).monObjObj (HomotopyCategory.mk A.val))
          (hv.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂).toMonObj
          ((sliceInverseImageConstantIso πY adjY hqY hlimY hY₁ hY₂ ≪≫
            eqToIso (congrArg HomotopyCategory.mk hv.symm)).hom) := by
      rintro _ rfl
      simp only [eqToIso_refl, Iso.trans_refl]
      exact isMonHom_sliceInverseImageConstantIso πY adjY hqY hlimY hY₁ hY₂
    exact key A_Y.val hAY
  let bandg := gerbeBanding_inverseImage πY hqK hlimK hK₁ hK₂ bandK A_Y eAY heAY
    hqgY hlimgY hgY₁ hgY₂ (cartSliceX := cartSliceGY)
  obtain ⟨πS, α, hα₀, Q_arr, _, hqTriv, hEvTriv, hZ''Z, hZ''Map⟩ :=
    exists_bandedGerbeMappingSummandEquivalence_lemma_7_2_2_25 spacesTopos m xB2 K A A_comm U_A_iso
      u ht hu piK Pu iso_u hiso_u hqY hlimY hY₁ hY₂ A_Y hAY g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg
  exact ⟨K, g_slice, πS, α, hα₀, Q_arr, not_isFinal_xB2, not_isTruncatedObject_zero_xB2,
    hNotFinalK, hg, hqTriv, hEvTriv, hZ''Z, hZ''Map⟩

/-! ### 2. Explicit Hub `#3662` separation witness `Z'' ⊊ Z'` and boundary interface instantiation -/

/-- For any final object `t` in an `∞`-topos `X`, the total space of `π_{m+1}(t)` is final in `X`. -/
private theorem isFinal_sphereHomotopyGroup_of_isFinal {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {t : X _⦋0⦌} (ht : IsFinal X t)
    (piT : SphereHomotopyGroupData hX m t) :
    IsFinal X ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) piT.t) := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X :=
    SSet.const t
  have hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const t := SSet.comp_const _ _
  have hlim₀ : IsLimitDiagram q₀ :=
    isLimitDiagram_of_forall_isFinal q₀ (fun x ↦ by
      have hx : q₀.app (op ⦋0⦌) x = t := const_app_zero t x
      exact hx.symm ▸ ht)
  have hApexIso : HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
        (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1)))) ≅
      HomotopyCategory.mk t :=
    eqToIso (congrArg HomotopyCategory.mk (by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex])) ≪≫
    limitConeApexIso piT.hq piT.hlim hq₀ hlim₀ ≪≫
    eqToIso (congrArg HomotopyCategory.mk (by
      change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const t) = t
      rw [SSet.comp_const, SSet.yonedaEquiv_const]))
  have hCotFinal : IsFinal X
      ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
        (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1)))) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso hApexIso (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))
  have htrivT : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htrivT
  have hCotNegTwo : IsTruncatedObject (-2)
      (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1))) :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalence_of_rlp_monomorphisms htrivT) _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hCotFinal)
  obtain ⟨hb, hbij⟩ := (isLocalizationMorphism_zero_iff_bijective piT.τ).1 piT.hτ
  let r := (Equiv.ofBijective _ (hbij _ (hCotNegTwo.mono (by omega)))).symm (𝟙 _)
  have hr : homMk piT.τ ≫ r = 𝟙 _ :=
    (Equiv.ofBijective _ (hbij _ (hCotNegTwo.mono (by omega)))).apply_symm_apply _
  have hτIso : IsIso (homMk piT.τ) := ⟨⟨r, hr, (hbij piT.t hb).1 (by
    change homMk piT.τ ≫ r ≫ homMk piT.τ = homMk piT.τ ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])⟩⟩
  have hPiTNegTwo : IsTruncatedObject (-2) piT.t :=
    (isTruncatedObject_iff_of_iso (asIso (homMk piT.τ)).symm (-2)).2 hCotNegTwo
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalence_of_rlp_monomorphisms htrivT) _).2 hPiTNegTwo)

set_option maxHeartbeats 800000 in
/-- **Explicit Hub `#3662` strict separation `Z'' ⊊ Z'` and boundary-interface witness in
`spaces.{0}` for all `n = m + 1 ≥ 1`:**
Over the genuinely non-final base `S = Y = K(ℤ/2, m + 1)`, constructs the canonical section
`α : id_S ⟶ K_S`, relative gerbe `g_slice = K_S`, and bandings `(bandK_S, bandg)` such that:
1. `Z''` is nonempty (`∃ F, arrowIdentityBandPred ... F`),
2. `Z' \ Z''` is nonempty (`∃ F, ¬ arrowIdentityBandPred ... F`, witnessed explicitly by the
   nullhomotopic square factoring through the terminal object `id_S` of `(spaces.{0})_{/S}`), and
3. the parallel-worker boundary interface
   `exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison` applies to yield an explicit
   simplicial homotopy equivalence `e : M ⟶ Map_𝒮(S, Ỹ)`. -/
theorem witness_spaces_Z_prime_strictly_larger_than_Z_double_prime (m : ℕ) :
    ∃ (S : spaces.{0} _⦋0⦌)
      (g_slice : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (α : ArrowShape.{1} ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (_hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α =
        SSet.const (overcategoryVertex (Edge.id S)))
      (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
        HomotopyCategory.mk ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g_slice)) → Prop),
      let g := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g_slice
      ¬ IsFinal spaces.{0} S ∧
      (∃ F, Q_arr F) ∧
      (∃ F, ¬ Q_arr F) ∧
      (∃ e : (LeanFormalizations.Quasicategories.componentSubcomplex
          (compositionSummandOfHomPred (sectionArrow α) g Q_arr) : SSet.{1}) ⟶
          leftMappingSpace S ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g),
        HasSimplicialHomotopyInverse e) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := discCartesianMonoidal
  let := discBraided
  let A_comm := discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  obtain ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinalK,
    _, _⟩ := witness_spaces_K_Z2_lemma_7_2_2_24 m
  let S := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨πS, adjS, -⟩ := spacesTopos.exists_geometricMorphism_slice S
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) : (Δ[0] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) :
      (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory πS.sourceTopos _)
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) :
      (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone_ex spacesTopos S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS : A_S.val = overcategoryVertex πS₁ :=
    constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨α, ht_α, hu_α, piK_S, Pα, iso_α, hα₀, hα₁, hiso_α⟩ :=
    exists_canonicalSliceSection_and_pointIso spacesTopos πS adjS u ht hu A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ A_S hAS piK Pu iso_u hiso_u
  let K_S := SSet.yonedaEquiv (targetPoint ≫ α)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone_ex πS.sourceTopos K_S A_S.val
  have hgrp := grpObjOfDiscreteIso_constantSlice_eq spacesTopos πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ A_S hAS
  let bandK_S := gerbeBandingCastGrp πS.sourceTopos hgrp
    (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
      (commGrpInverseImage πS A_comm)
      (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
  let g := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S
  let Q_arr := arrowIdentityBandPred spacesTopos hqS hlimS hS₁ hS₂ hqS hlimS hS₁ hS₂
    A_S hAS A_S hAS α K_S hqKS hlimKS hKS₁ hKS₂ hqKS hlimKS hKS₁ hKS₂ bandK_S bandK_S
  -- Get the Lemma 7.2.2.25 summand equivalence and instantiate the boundary interface!
  have hMain := hasSimplicialHomotopyInverse_bandedGerbeMappingSummand spacesTopos m πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqS hlimS hS₁ hS₂ A_S hAS A_S hAS α hα₀ hu_α
    hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α hiso_α K_S hu_α hqKS hlimKS hKS₁ hKS₂ bandK_S
  have : (LeanFormalizations.Quasicategories.componentSubcomplex
      (compositionSummandOfHomPred (sectionArrow α) g Q_arr) : SSet.{1}).KanComplex := by
    have : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Quasicategory := inferInstance
    have : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g).KanComplex :=
      LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
    have hq_triv := trivialKanFibrations_arrowMappingAmbientToLeftMapping α g
    have hq_rlp : (monomorphisms SSet.{1}).rlp (arrowMappingAmbientToLeftMapping α g) := by
      rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hq_triv
    have : Fibration (arrowMappingAmbientToLeftMapping α g) :=
      (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
        hq_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
    have : (arrowMappingAmbient α g).KanComplex :=
      isFibrant_of_fibration (arrowMappingAmbientToLeftMapping α g)
    exact LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have hBdry := exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison α hα₀ g Q_arr
    hMain.1 (compositionSummandOfHomPred (sectionArrow α) g Q_arr) (fun _ ↦ Iff.rfl)
    (𝟙 _) ((isIso_toKanHomotopyCategory_map_iff_of_kan (𝟙 _)).1 inferInstance)
  let b_id : (Δ[0] : SSet.{1}) ⟶ baseMappingAmbient S S :=
    pullback.lift
      ((simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{1} ⟶ spaces.{0}) Δ[0]).symm
        ⟨SSet.const S, SSet.comp_const _ _⟩)
      (𝟙 (Δ[0] : SSet.{1}))
      (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, SSet.comp_const,
          Category.id_comp])
  obtain ⟨Ph, φ_gm, hφ⟩ := spacesTopos.exists_slicePullback_geometricMorphism
    (fiberTargetEdgeOfVertex b_id)
  obtain ⟨qgS, hqgS, hlimgS, πgS₁, πgS₂, hgS₁, hgS₂⟩ :=
    exists_binaryProductCone_ex πS.sourceTopos (Ph.functor.app (op ⦋0⦌) K_S) A_S.val
  let : (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) K_S) : (Δ[0] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) K_S) :
      (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory πS.sourceTopos _)
  let cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) K_S) : (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  -- 1. Show `∃ F, Q_arr F`: pull a vertex of `leftMappingSpace S Ỹ` back along `hBdry.2`!
  have hQ_pos : ∃ F, Q_arr F := by
    obtain ⟨e_map, hInv_e⟩ := hBdry.2
    obtain ⟨e_back, _, _⟩ := hInv_e
    let e_src : Edge
        ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌)
          ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
            (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α))))
        ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g) :=
      ((edgeOfArrowShape α).map (overcategoryArrow (SSet.const S))).map (arrowEndpoint spaces.{0} 0)
    let f_src : HomotopyCategory.mk S ⟶
        HomotopyCategory.mk ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g) :=
      eqToHom (congrArg HomotopyCategory.mk (by
        have h0 : SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α) =
            overcategoryVertex (Edge.id S) := by rw [hα₀, SSet.yonedaEquiv_const]
        rw [h0, overcategoryArrow_app_id,
          LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero])) ≫
      homMk e_src
    obtain ⟨v_pt, -⟩ := π₀.mk_surjective ((leftMappingSpaceComponentsEquiv S _).symm f_src)
    let v_Z'' := e_back.app (op ⦋0⦌) v_pt
    let c_Z'' : π₀ (CompositionSpace (sectionArrow α) (SSet.const g)) :=
      π₀.mk ((LeanFormalizations.Quasicategories.componentSubcomplex
        (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι.app (op ⦋0⦌) v_Z'')
    have hMem : compositionSummandOfHomPred (sectionArrow α) g Q_arr c_Z'' :=
      (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero _ _).1
        v_Z''.property
    exact ⟨leftMappingSpaceComponentsEquiv _ _
      (mapπ₀ (UndercategoryMappingFiber.terminalComparison (sectionArrow α) (SSet.const g)) c_Z'') ≫
      eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const g)), hMem⟩
  -- 2. Show `∃ F, ¬ Q_arr F`: take `φ_const : K_S ⟶ id_S ⟶ Ph.functor K_S` factoring through the
  -- terminal object `t_S = overcategoryVertex (Edge.id S)` of `(spaces.{0})_{/S}`!
  have hQ_neg : ∃ F, ¬ Q_arr F := by
    let t_S := overcategoryVertex (Edge.id S)
    have ht_S : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) t_S :=
      isFinal_overcategoryVertex_id S
    have hTermS : IsTerminal (HomotopyCategory.mk t_S) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ht_S).isTerminal_homotopyCategory.some
    let toTerm : HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk t_S := hTermS.from _
    have ht_PhS : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (Ph.functor.app (op ⦋0⦌) t_S) :=
      hφ ▸ isFinal_inverseImage φ_gm ht_S
    have hTermPhS : IsTerminal (HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) t_S)) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ht_PhS).isTerminal_homotopyCategory.some
    let fromTerm : HomotopyCategory.mk t_S ⟶ HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) K_S) :=
      hTermPhS.from (HomotopyCategory.mk t_S) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk Ph.functor t_S).symm ≫
      (SSet.mapHomotopyCategory Ph.functor).map
        (eqToHom (congrArg HomotopyCategory.mk (by
            change overcategoryVertex (Edge.id S) =
              SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)
            rw [hα₀, SSet.yonedaEquiv_const])) ≫
          homMk (edgeOfArrowShape α)) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk Ph.functor K_S)
    let φ_const : HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) K_S) :=
      toTerm ≫ fromTerm
    refine ⟨postcompCartSquare α K_S b_id Ph φ_const, fun hPos ↦ ?_⟩
    let : GrpObj (HomotopyCategory.mk A_S.val) :=
      hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    have hEndId :
        inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
          hqgS hlimgS hgS₁ hgS₂ bandK_S
          (gerbeBanding_slicePullback spacesTopos Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqS hlimS hS₁ hS₂
            A_S hAS A_S hAS K_S hqKS hlimKS hKS₁ hKS₂ bandK_S
            hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ_const = 𝟙 _ :=
      (arrowIdentityBandPred_postcompCartSquare_iff spacesTopos hqS hlimS hS₁ hS₂ hqS hlimS hS₁ hS₂
        A_S hAS A_S hAS α K_S hqKS hlimKS hKS₁ hKS₂ hqKS hlimKS hKS₁ hKS₂ bandK_S bandK_S
        b_id Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ_const).2 hPos
    -- Unpack `hEndId` via `sliceSourceHom_inducedSliceEndOfEdge_comp` + `canonicalSphereHomotopyGroupTotalMap_comp`
    -- factoring through the terminal object `t_S`: this forces `homMk πKS₂` to factor through a
    -- terminal object of `(spaces.{0})_{/S}`!
    let bandgS := gerbeBanding_slicePullback spacesTopos Ph φ_gm hφ hqS hlimS hS₁ hS₂
      hqS hlimS hS₁ hS₂ A_S hAS A_S hAS K_S hqKS hlimKS hKS₁ hKS₂ bandK_S
      hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)
    let e_c : Edge K_S (Ph.functor.app (op ⦋0⦌) K_S) :=
      (exists_edge_of_homotopyCategory_hom φ_const).choose
    have he_c : homMk e_c = φ_const := (exists_edge_of_homotopyCategory_hom φ_const).choose_spec
    obtain ⟨e_to, he_to⟩ := exists_edge_of_homotopyCategory_hom toTerm
    obtain ⟨e_from, he_from⟩ := exists_edge_of_homotopyCategory_hom fromTerm
    have hcomp_c : homMk e_to ≫ homMk e_from = homMk e_c := by
      rw [he_to, he_from, he_c]; rfl
    let P_c := (nonempty_slicePullback πS.sourceTopos.connectivityAmbient.isCartesianFibration e_c).some
    let hQ_c := (exists_sphereCotensorArrowCone πS.sourceTopos (m + 1) e_c).choose_spec
    let hQ_to := (exists_sphereCotensorArrowCone πS.sourceTopos (m + 1) e_to).choose_spec
    let hQ_from := (exists_sphereCotensorArrowCone πS.sourceTopos (m + 1) e_from).choose_spec
    let piT : SphereHomotopyGroupData πS.sourceTopos m t_S :=
      (nonempty_sphereHomotopyGroupData πS.sourceTopos m t_S).some
    have hEndEq0 := sliceSourceHom_inducedSliceEndOfEdge_comp πS.sourceTopos A_S
      hqKS hlimKS hKS₁ hKS₂ hqgS hlimgS hgS₁ hgS₂ bandK_S bandgS P_c
      hQ_c.1 hQ_c.2.2.1 hQ_c.2.2.2
    have hEndEq :
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πKS₁)) ≫ homMk πKS₂ =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K_S))).map
            bandK_S.iso.inv ≫
          canonicalSphereHomotopyGroupTotalMap πS.sourceTopos bandK_S.piData bandgS.piData
            hQ_c.1 hQ_c.2.2.1 hQ_c.2.2.2 ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
            (SSet.const (Ph.functor.app (op ⦋0⦌) K_S)))).map bandgS.iso.hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πgS₁)) ≫
          homMk πgS₂ := by
      have hIdMap :
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K_S))).map
            (inducedSliceEndOfEdge πS.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              hqgS hlimgS hgS₁ hgS₂ bandK_S bandgS P_c hQ_c.1 hQ_c.2.2.1 hQ_c.2.2.2) = 𝟙 _ := by
        change (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K_S))).map
          (inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
            hqgS hlimgS hgS₁ hgS₂ bandK_S bandgS φ_const) = 𝟙 _
        rw [hEndId, CategoryTheory.Functor.map_id]
      exact ((Category.id_comp _).symm.trans
        (congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πKS₁)) ≫ homMk πKS₂)
          hIdMap.symm)).trans hEndEq0
    -- Factor `canonicalSphereHomotopyGroupTotalMap ... e_c` through `piT.t`!
    have hFac := canonicalSphereHomotopyGroupTotalMap_comp πS.sourceTopos hcomp_c
      bandK_S.piData piT bandgS.piData
      hQ_to.1 hQ_to.2.2.1 hQ_to.2.2.2 hQ_from.1 hQ_from.2.2.1 hQ_from.2.2.2
      hQ_c.1 hQ_c.2.2.1 hQ_c.2.2.2
    -- `π_{t_S}(piT.t)` is terminal in `(spaces.{0})_{/S}`!
    have hPiT_final : IsFinal
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        ((simplicialOvercategoryProjection (SSet.const t_S)).app (op ⦋0⦌) piT.t) :=
      isFinal_sphereHomotopyGroup_of_isFinal πS.sourceTopos m ht_S piT
    have hTermPiT : IsTerminal (HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const t_S)).app (op ⦋0⦌) piT.t)) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hPiT_final).isTerminal_homotopyCategory.some
    -- Therefore `homMk πKS₂` factors through `t_S` (a terminal object of `X_{/S}`):
    -- any two morphisms `s₁, s₂ : t_S ⟶ A_S` are equal after composing with `lift (α_hom) sᵢ ≫ homMk πKS₂ = sᵢ`!
    -- Specifically, build two distinct morphisms `f₀, f₁ : HomotopyCategory.mk t_S ⟶ HomotopyCategory.mk A_S.val`
    -- from the two elements `0 ≠ 1 ∈ ZMod 2` via `πS.inverseImage`!
    let hTermU : IsTerminal (HomotopyCategory.mk
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
    let hTermPt : IsTerminal (HomotopyCategory.mk ptObj) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_ptObj).isTerminal_homotopyCategory.some
    let ptToZ2 (a : Multiplicative (ZMod 2)) :
        HomotopyCategory.mk (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)) ⟶
          HomotopyCategory.mk A.val :=
      let hPtEq : (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj PUnit) =
          HomotopyCategory.mk ptObj := by
        change HomotopyCategory.mk (discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm PUnit)) = _
        rw [discreteSpaces_vertex PUnit]
      (IsTerminal.uniqueUpToIso hTermU hTermPt).hom ≫
        eqToHom hPtEq.symm ≫
        (discreteObjectsInclusion spaces.{0}).map
          (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ a)) ≫ U_A_iso.hom)
    let fS (a : Multiplicative (ZMod 2)) : HomotopyCategory.mk t_S ⟶ HomotopyCategory.mk A_S.val :=
      have hTermFu : IsTerminal (HomotopyCategory.mk
          (πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))) :=
        ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_inverseImage πS ht)).isTerminal_homotopyCategory.some
      (IsTerminal.uniqueUpToIso hTermS hTermFu).hom ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk πS.inverseImage _).symm ≫
        (SSet.mapHomotopyCategory πS.inverseImage).map (ptToZ2 a) ≫
        (sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hAS.symm)
    -- Step A: `fS a = fS b` for all `a, b` because `homMk πKS₂` factors through `hTermPiT`!
    have hfS_eq : fS (1 : Multiplicative (ZMod 2)) = fS (Multiplicative.ofAdd (1 : ZMod 2)) := by
      have hLift (a : Multiplicative (ZMod 2)) :
          ∃ s : HomotopyCategory.mk t_S ⟶
              HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qKS)),
            s ≫ homMk πKS₂ = fS a := by
        have hα_edge : HomotopyCategory.mk t_S ⟶ HomotopyCategory.mk K_S :=
          eqToHom (congrArg HomotopyCategory.mk (by
            change overcategoryVertex (Edge.id S) =
              SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)
            rw [hα₀, SSet.yonedaEquiv_const])) ≫
            homMk (edgeOfArrowShape α)
        obtain ⟨eα', -⟩ : ∃ eα' : Edge t_S K_S, homMk eα' = hα_edge :=
          exists_edge_of_homotopyCategory_hom hα_edge
        obtain ⟨s_sl, hs_sl⟩ := hlimKS.exists_sliceSourceHom_comp_eq hqKS hKS₁ hKS₂ eα' (fS a)
        refine ⟨sliceSourceHom s_sl, hs_sl⟩
      obtain ⟨s₀, hs₀⟩ := hLift (1 : Multiplicative (ZMod 2))
      obtain ⟨s₁, hs₁⟩ := hLift (Multiplicative.ofAdd (1 : ZMod 2))
      rw [← hs₀, ← hs₁]
      let leftF : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qKS)) ⟶
          HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t_S)).app (op ⦋0⦌) piT.t) :=
        eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πKS₁)).symm ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K_S))).map
            bandK_S.iso.inv ≫
          canonicalSphereHomotopyGroupTotalMap πS.sourceTopos bandK_S.piData piT
            hQ_to.1 hQ_to.2.2.1 hQ_to.2.2.2
      let rightF : HomotopyCategory.mk
            ((simplicialOvercategoryProjection (SSet.const t_S)).app (op ⦋0⦌) piT.t) ⟶
          HomotopyCategory.mk A_S.val :=
        canonicalSphereHomotopyGroupTotalMap πS.sourceTopos piT bandgS.piData
            hQ_from.1 hQ_from.2.2.1 hQ_from.2.2.2 ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
            (SSet.const (Ph.functor.app (op ⦋0⦌) K_S)))).map bandgS.iso.hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πgS₁)) ≫
          homMk πgS₂
      have hPi₂ : homMk πKS₂ = leftF ≫ rightF := by
        have h1 := congrArg (eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πKS₁)).symm ≫ ·) hEndEq
        simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h1
        have h2 := congrArg (eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πKS₁)).symm ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K_S))).map
            bandK_S.iso.inv ≫ ·)
          (congrArg (· ≫ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
            (SSet.const (Ph.functor.app (op ⦋0⦌) K_S)))).map bandgS.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πgS₁)) ≫
            homMk πgS₂) hFac.symm)
        refine (h1.trans h2).trans ?_
        dsimp only [leftF, rightF]
        exact (congrArg (eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πKS₁)).symm ≫ ·)
          ((congrArg ((SSet.mapHomotopyCategory
              (simplicialOvercategoryProjection (SSet.const K_S))).map bandK_S.iso.inv ≫ ·)
            (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _).symm
      rw [hPi₂, ← Category.assoc s₀, ← Category.assoc s₁]
      exact congrArg (· ≫ rightF) (hTermPiT.hom_ext _ _)
    -- Step B: Contradict `hfS_eq` by projecting `fS` along `πS₂ : S × A ⟶ A` and evaluating on `u`!
    -- Look: `πS` has left adjoint `simplicialOvercategoryProjection (SSet.const S)`, and
    -- `sliceInverseImageConstantIso` followed by `overcategoryVertex πS₁ ↦ πS₂` gives
    -- `S ⟶ 1_spaces --ptToZ2 a--> A`, whose precomposition with `u : 1_spaces ⟶ S` IS `ptToZ2 a`!
    let eqProjAS :
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).obj
          (HomotopyCategory.mk A_S.val) =
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qS)) :=
      (SSet.mapHomotopyCategory_obj_mk (simplicialOvercategoryProjection (SSet.const S)) A_S.val).trans
        (congrArg HomotopyCategory.mk (by
          change ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) A_S.val = _
          rw [hAS, simplicialOvercategoryProjection_overcategoryVertex]))
    let eqProjTS :
        HomotopyCategory.mk S =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).obj
          (HomotopyCategory.mk t_S) :=
      (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S))).symm.trans
        (SSet.mapHomotopyCategory_obj_mk (simplicialOvercategoryProjection (SSet.const S)) t_S).symm
    have hProj_eq :
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (fS (1 : Multiplicative (ZMod 2))) ≫ eqToHom eqProjAS ≫ homMk πS₂ =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (fS (Multiplicative.ofAdd (1 : ZMod 2))) ≫ eqToHom eqProjAS ≫ homMk πS₂ :=
      congrArg (fun k ↦ (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const S))).map k ≫
        eqToHom eqProjAS ≫ homMk πS₂) hfS_eq
    have hEval (a : Multiplicative (ZMod 2)) :
        homMk (edgeOfArrowShape u) ≫ eqToHom eqProjTS ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map (fS a) ≫
        eqToHom eqProjAS ≫ homMk πS₂ = ptToZ2 a := by
      let adj := adjS.nonempty_adjunction.some
      have hTermU : IsTerminal (HomotopyCategory.mk
          (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))) :=
        ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
      have hIsoProj := sliceInverseImageConstantIso_hom_proj πS adjS hqS hlimS hS₁ hS₂
      have hKey : ∀ (v : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
          (hv : v = overcategoryVertex πS₁)
          (p : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).obj
              (HomotopyCategory.mk v) =
            HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qS))),
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
              (eqToHom (congrArg HomotopyCategory.mk hv.symm)) ≫ eqToHom p ≫ homMk πS₂ =
          eqToHom ((SSet.mapHomotopyCategory_obj_mk (simplicialOvercategoryProjection (SSet.const S))
              (overcategoryVertex πS₁)).trans
            (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πS₁))) ≫ homMk πS₂ := by
        rintro _ rfl p
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      dsimp only [fS]
      simp only [Functor.map_comp, Category.assoc]
      rw [hKey A_S.val hAS eqProjAS]
      have hStep :
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
              (sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
            eqToHom ((SSet.mapHomotopyCategory_obj_mk
                (simplicialOvercategoryProjection (SSet.const S)) (overcategoryVertex πS₁)).trans
              (congrArg HomotopyCategory.mk
                (simplicialOvercategoryProjection_overcategoryVertex πS₁))) ≫
            homMk πS₂ =
          adj.counit.app (HomotopyCategory.mk A.val) := by
        have h1 :
            eqToHom ((SSet.mapHomotopyCategory_obj_mk
                (simplicialOvercategoryProjection (SSet.const S)) (overcategoryVertex πS₁)).trans
              (congrArg HomotopyCategory.mk
                (simplicialOvercategoryProjection_overcategoryVertex πS₁))) =
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πS₁)) := by rfl
        exact h1 ▸ hIsoProj
      rw [hStep]
      have hComp1 :
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
              ((SSet.mapHomotopyCategory πS.inverseImage).map (ptToZ2 a)) ≫
            adj.counit.app (HomotopyCategory.mk A.val) =
          adj.counit.app (HomotopyCategory.mk
            (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))) ≫ ptToZ2 a :=
        adj.counit.naturality (ptToZ2 a)
      rw [hComp1]
      have hEndU :
          homMk (edgeOfArrowShape u) ≫ eqToHom eqProjTS ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
            (IsTerminal.uniqueUpToIso hTermS
              (((SimplicialMap.isHFinal_iff_isFinal _).2
                (isFinal_inverseImage πS ht)).isTerminal_homotopyCategory.some)).hom ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
            (eqToHom (SSet.mapHomotopyCategory_obj_mk πS.inverseImage _).symm) ≫
          adj.counit.app (HomotopyCategory.mk
            (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))) = 𝟙 _ :=
        hTermU.hom_ext _ _
      simp only [← Category.assoc] at hEndU ⊢
      rw [hEndU, Category.id_comp]
    have hPtEq : ptToZ2 (1 : Multiplicative (ZMod 2)) = ptToZ2 (Multiplicative.ofAdd (1 : ZMod 2)) := by
      rw [← hEval (1 : Multiplicative (ZMod 2)), ← hEval (Multiplicative.ofAdd (1 : ZMod 2))]
      exact congrArg (homMk (edgeOfArrowShape u) ≫ eqToHom eqProjTS ≫ ·) hProj_eq
    have hMapEq :
        (discreteObjectsInclusion spaces.{0}).map
          (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ (1 : Multiplicative (ZMod 2)))) ≫ U_A_iso.hom) =
        (discreteObjectsInclusion spaces.{0}).map
          (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ Multiplicative.ofAdd (1 : ZMod 2))) ≫ U_A_iso.hom) := by
      have hCancel : ∀ {D : Type 1} [Category.{1} D] {x y z : D} (i : x ≅ y) (f g : y ⟶ z),
          i.hom ≫ f = i.hom ≫ g → f = g := fun i f g h ↦ by
        simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
          congrArg (i.inv ≫ ·) h
      dsimp only [ptToZ2] at hPtEq
      exact hCancel ((IsTerminal.uniqueUpToIso hTermU hTermPt) ≪≫
        eqToIso (show (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj PUnit) =
            HomotopyCategory.mk ptObj from by
          change HomotopyCategory.mk (discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm PUnit)) = _
          rw [discreteSpaces_vertex PUnit]).symm) _ _
        (by
          rw [Iso.trans_hom, eqToIso.hom, Category.assoc, Category.assoc]
          exact hPtEq)
    have hEvalEq :
        evalπ₀.map (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ (1 : Multiplicative (ZMod 2))))) =
        evalπ₀.map (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ Multiplicative.ofAdd (1 : ZMod 2)))) := by
      have h1 :
          evalπ₀.map (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ (1 : Multiplicative (ZMod 2)))) ≫
            U_A_iso.hom) =
          evalπ₀.map (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ Multiplicative.ofAdd (1 : ZMod 2))) ≫
            U_A_iso.hom) :=
        congrArg spacesπ₀.map hMapEq
      have h2 := (CategoryTheory.Functor.map_comp evalπ₀
        (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ (1 : Multiplicative (ZMod 2)))))
        U_A_iso.hom).symm.trans
        (h1.trans (CategoryTheory.Functor.map_comp evalπ₀
          (discOfType.map (TypeCat.ofHom (fun _ : PUnit ↦ Multiplicative.ofAdd (1 : ZMod 2))))
          U_A_iso.hom))
      exact (Iso.cancel_iso_hom_right _ _ (evalπ₀.mapIso U_A_iso)).1 h2
    have hNat := congrArg (fun f ↦ f ((discOfTypeCompEvalπ₀Iso.app PUnit).inv PUnit.unit)) hEvalEq
    have hNat0 := congrArg (fun k ↦ k PUnit.unit)
      (discOfTypeCompEvalπ₀Iso.inv.naturality (TypeCat.ofHom (fun _ : PUnit ↦ (1 : Multiplicative (ZMod 2)))))
    have hNat1 := congrArg (fun k ↦ k PUnit.unit)
      (discOfTypeCompEvalπ₀Iso.inv.naturality (TypeCat.ofHom (fun _ : PUnit ↦ Multiplicative.ofAdd (1 : ZMod 2))))
    have hInvEq : (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).inv (1 : Multiplicative (ZMod 2)) =
        (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).inv (Multiplicative.ofAdd (1 : ZMod 2)) :=
      hNat0.trans (hNat.trans hNat1.symm)
    have hZ2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
      (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).toEquiv.symm.injective hInvEq
    exact absurd (congrArg Multiplicative.toAdd hZ2) (by decide)
  exact ⟨S, K_S, α, hα₀, Q_arr, hNotFinalK, hQ_pos, hQ_neg, hBdry.2⟩

end

end HigherToposTheory.Examples.BandedGerbeMappingEquivalence
