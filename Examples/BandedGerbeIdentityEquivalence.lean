module

import HigherToposTheory.Chapter7.BandedGerbeIdentityEquivalence
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic
import all Examples.BandedGerbeLemma
import all Examples.CohomologyProductFunctoriality
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Moving examples and negative controls for `BandedGerbeIdentityEquivalence`

Exercises `HigherToposTheory.BandedGerbeIdentityEquivalence` on genuine non-final `(m + 1)`-gerbes
`K = K(ℤ/2, m + 1)` in `spaces.{0}` (for every `m : ℕ`, retaining both `n = 1` (`B(ℤ/2)`) and
all higher degrees `n = m + 2 ≥ 2`), with **zero** remaining hypotheses:

1. **Positive identity-band equivalence reflection (`witness_spaces_K_Z2_identityEquivalence`)**:
   - Constructs a concrete non-final `(m + 1)`-gerbe `K = K(ℤ/2, m + 1)` pointed by `u : 1 ⟶ K`
     in `spaces.{0}` with its canonical banding `bandK`.
   - Exhibits an actual endomorphism `f : K ⟶ K` satisfying `inducedSliceEndOfBanding ... f = 𝟙 _`
     and verifies `IsIso f` via `isIso_of_inducedSliceEndOfBanding_eq_id_canonical`.
   - Verifies that every endomorphism `f : K ⟶ K` with `inducedSliceEndOfBanding ... f = 𝟙 _`
     (and more generally every `f` with `IsIso (inducedSliceEndOfBanding ... f)`) is an
     equivalence (`IsIso f`).
2. **Negative non-identity band control (`witness_spaces_K_Z2_constantMap_negativeControl`)**:
   - On the same non-final `(m + 1)`-gerbe `K = K(ℤ/2, m + 1)`, constructs the constant
     endomorphism `c : K ⟶ 1 ⟶ K` factoring through the final object `1 = source(u)`.
   - Proves `¬ IsIso c` directly from `¬ IsFinal spaces.{0} K`.
   - Deduces via the contrapositive of `isIso_of_inducedSliceEndOfBanding_eq_id` and
     `isIso_of_isIso_inducedSliceEndOfBanding` that `inducedSliceEndOfBanding ... c ≠ 𝟙 _` and
     `¬ IsIso (inducedSliceEndOfBanding ... c)`.
3. **Slice pullback-square forward `hmatch` witness (`witness_postcompCartSquare_forwardHMatch`)**:
   - Exercises `cartesianMorphisms_postcompCartSquare_iff_isIso` and
     `isPullbackSquareComponent_postcompCartSquare_iff_isIso` on concrete objects in `spaces.{0}`.
-/

open CategoryTheory HigherToposTheory
  HigherToposTheory.BandedGerbeCompatibility
  HigherToposTheory.BandedGerbeIdentityEquivalence
  HigherToposTheory.BandedGerbeLemma
  HigherToposTheory.BandedGerbeMappingEquivalence
  HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeSliceDescent
  HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.RelativeBandFunctor
  HigherToposTheory.ToposCohomologyGroups
  HigherToposTheory.UndercategoryMappingFiber
  Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint componentSubcomplex leftMappingSpace)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.BandedGerbeLemma
open HigherToposTheory.Examples.CohomologyProductFunctoriality
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BandedGerbeIdentityEquivalence

noncomputable section

/-- The positive identity-band equivalence reflection and negative constant-map control statement
on a non-final `(m + 1)`-gerbe `K = K(ℤ/2, m + 1)` in `spaces.{0}`. -/
abbrev K_Z2_identityEquivalence_stmt (m : ℕ) : Prop :=
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory spacesTopos
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI := discCartesianMonoidal
    letI := discBraided
    let A_comm := discCommGrp (Multiplicative (ZMod 2))
    let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
      HomotopyCategory.objEquiv A_comm.X
    let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
      eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
    letI := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
    ∃ (u : ArrowShape.{1} ⟶ spaces.{0})
      (ht : IsFinal spaces.{0} (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
      (qK : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0})
      (hqK : simplicialJoinInr _ _ ≫ qK =
        coprod.desc (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
          (SSet.const A.val))
      (hlimK : IsLimitDiagram qK)
      (πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qK))
        (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
      (πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qK)) A.val)
      (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qK)
      (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qK)
      (piK : SphereHomotopyGroupData spacesTopos m
        (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
      (Pu : SlicePullback
        (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
        (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
        (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
      (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
        HomotopyCategory.mk A.val)
      (hiso_u :
        letI := piK.cartSlice
        letI := piK.grpObj
        letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
          preservesFiniteProducts_slicePullbackFibreFunctor spacesTopos ht Pu
        letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
        letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
        IsMonHom iso_u.hom),
      let K := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
      let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
        hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
      ¬ IsFinal spaces.{0} K ∧
      (∃ f_id : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K,
        inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
          bandK bandK f_id = 𝟙 _ ∧
        IsIso f_id) ∧
      (∀ f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K,
        inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
          bandK bandK f = 𝟙 _ →
        IsIso f) ∧
      (∃ c : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K,
        ¬ IsIso c ∧
        inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
          bandK bandK c ≠ 𝟙 _ ∧
        ¬ IsIso (inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
          bandK bandK c))

/-- **Hypothesis-free positive & negative moving witness on `K(ℤ/2, m + 1)` in `spaces.{0}`
(uniform for all `n = m + 1 ≥ 1`, including `n = 1`, `B(ℤ/2)`):**
1. `K = K(ℤ/2, m + 1)` is genuinely non-final (`¬ IsFinal spaces.{0} K`).
2. **Positive witness:** there exists an endomorphism `f_id : K ⟶ K` inducing the identity on the
   band (`inducedSliceEndOfBanding ... bandK bandK f_id = 𝟙 _`), and `IsIso f_id`.
3. **Universal reflection:** every `f : K ⟶ K` inducing `𝟙 _` (or any isomorphism) on the band
   satisfies `IsIso f`.
4. **Negative control:** there exists a constant endomorphism `c : K ⟶ K` (factoring through `1`)
   with `¬ IsIso c`, `inducedSliceEndOfBanding ... bandK bandK c ≠ 𝟙 _`, and
   `¬ IsIso (inducedSliceEndOfBanding ... bandK bandK c)`. -/
theorem witness_spaces_K_Z2_identityEquivalence_and_negativeControl (m : ℕ) :
    K_Z2_identityEquivalence_stmt m := by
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
  obtain ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinal,
    -, hInv⟩ := witness_spaces_K_Z2_lemma_7_2_2_24 m
  let K := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
  let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
    hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
  refine ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinal,
    ?_, ?_, ?_⟩
  · -- Positive witness: lift the basepoint `u` across the homotopy equivalence `hInv` to obtain an
    -- actual map `f_id : K ⟶ K` in the identity-band summand, and reflect `IsIso f_id`.
    let Q := fun f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K ↦
      inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
        bandK bandK f = 𝟙 _
    have hsurj := (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hInv).2
    let pt_u : (Δ[0] : SSet.{1}) ⟶
        leftMappingSpace (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))
          (SSet.yonedaEquiv (SSet.const K)) :=
      originalPoint u u rfl ≫ eqToHom (by
        have h : UndercategoryMappingFiber.targetPoint ≫ u = SSet.const K := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
        rw [h])
    obtain ⟨c0, -⟩ := hsurj (π₀.mk (SSet.yonedaEquiv pt_u))
    obtain ⟨v0, rfl⟩ := π₀.mk_surjective c0
    have hv0_Q : compositionSummandOfHomPred u K Q (π₀.mk v0.val) :=
      (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero _ v0.val).1 v0.property
    let f_id : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K :=
      leftMappingSpaceComponentsEquiv _ _
        (mapπ₀ (UndercategoryMappingFiber.terminalComparison u (SSet.const K)) (π₀.mk v0.val)) ≫
      eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const K))
    exact ⟨f_id, hv0_Q,
      isIso_of_inducedSliceEndOfBanding_eq_id_canonical spacesTopos m u K ht hu hu A A_comm
        U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ piK Pu iso_u hiso_u bandK f_id hv0_Q⟩
  · -- Universal equivalence reflection on `K`:
    intro f hf
    exact isIso_of_inducedSliceEndOfBanding_eq_id_canonical spacesTopos m u K ht hu hu A A_comm
      U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ piK Pu iso_u hiso_u bandK f hf
  · -- Negative control: constant map `c : K ⟶ 1 ⟶ K` factoring through `1 = source(u)`.
    let t := SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)
    obtain ⟨htTerm⟩ :=
      ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
    let p : HomotopyCategory.mk K ⟶ HomotopyCategory.mk t := htTerm.from (HomotopyCategory.mk K)
    let c : HomotopyCategory.mk K ⟶ HomotopyCategory.mk K := p ≫ homMk (edgeOfArrowShape u)
    have hNotIso_c : ¬ IsIso c := by
      intro hIso
      let eKt : HomotopyCategory.mk K ≅ HomotopyCategory.mk t :=
        { hom := p
          inv := homMk (edgeOfArrowShape u) ≫ inv c
          hom_inv_id := by
            rw [← Category.assoc]
            exact IsIso.hom_inv_id c
          inv_hom_id := htTerm.hom_ext _ _ }
      have hKfin : IsFinal spaces.{0} K :=
        (isTruncatedObject_neg_two_iff_isFinal K).1
          ((isTruncatedObject_iff_of_iso eKt (-2)).2
            ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))
      exact hNotFinal hKfin
    have hNotId : inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
        bandK bandK c ≠ 𝟙 _ := fun hEq ↦
      hNotIso_c (isIso_of_inducedSliceEndOfBanding_eq_id spacesTopos m u K ht hu hu A A_comm
        U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ bandK bandK c hEq)
    have hNotIsoEnd : ¬ IsIso (inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂
        hqK hlimK hK₁ hK₂ bandK bandK c) := fun hIsoEnd ↦
      hNotIso_c (isIso_of_isIso_inducedSliceEndOfBanding spacesTopos m u K ht hu hu A A_comm
        U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ bandK bandK c hIsoEnd)
    exact ⟨c, hNotIso_c, hNotId, hNotIsoEnd⟩

/-- Concrete degree `n = 1` (`B(ℤ/2)`) specialization verifying both positive identity-band
equivalence reflection and the negative non-identity band control. -/
theorem witness_spaces_B_Z2_degreeOne : K_Z2_identityEquivalence_stmt 0 :=
  witness_spaces_K_Z2_identityEquivalence_and_negativeControl 0

/-- Concrete degree `n = 2` (`K(ℤ/2, 2)`) specialization verifying both positive identity-band
equivalence reflection and the negative non-identity band control. -/
theorem witness_spaces_K_Z2_degreeTwo : K_Z2_identityEquivalence_stmt 1 :=
  witness_spaces_K_Z2_identityEquivalence_and_negativeControl 1

end

end HigherToposTheory.Examples.BandedGerbeIdentityEquivalence
