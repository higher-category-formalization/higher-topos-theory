module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeLemma
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic
-- `import all` on sibling `Examples` modules exposes their concrete `spaces.{0}` definitions
-- (`xB2`, `basepointArrowB2`, `discOfType`, `discCommGrp`, `ptObj`), matching the convention
-- of `Examples/BandedGerbeMappingSpaces.lean` and `Examples/CohomologyProductFunctoriality.lean`.
import all Examples.BandedGerbeMappingSpaces
import all Examples.CohomologyProductFunctoriality

/-!
# Moving witnesses for HTT Lemma 7.2.2.24 (`BandedGerbeEMAdapter`, `BandedGerbeSliceDescent`, `BandedGerbeLemma`)

Concrete moving (non-final, non-`0`-truncated) witnesses in `spaces.{0}` exercising the complete
unconditional HTT Lemma 7.2.2.24 stack:

1. **Unconditional Proposition 7.2.2.12 adapter and slice-natural EM data on `spaces.{0}`**:
   `witness_spaces_unconditional_em_adapter` instantiates `nonempty_pureProp72212GrpInput`,
   `nonempty_pureProp72212CommGrpInput`, `nonempty_emSliceNaturalData_grp`, and
   `nonempty_emSliceNaturalData_commGrp` on `spaces.{0}` with no hypotheses.
2. **Direct moving `1`-gerbe `B(ℤ/2)` witness without `PureProp72212Input` or `bandK`**:
   `witness_B2_lemma_7_2_2_24` upgrades
   `Examples.BandedGerbeCompatibility.witness_lemma_7_2_2_24_B2_of_prop72212` on the concrete
   non-final, non-`0`-truncated `1`-gerbe `xB2 = B(ℤ/2)` in `spaces.{0}`, eliminating both
   `PureProp72212GrpInput` and `bandK` (preserving only the fixed banding `bandx` of `xB2` and the
   basepoint fibre group isomorphism `iso_u`).
3. **Hypothesis-free moving `K(ℤ/2, n)` witness of printed HTT Lemma 7.2.2.24 for all `n = m + 1 ≥ 1`**:
   `witness_spaces_K_Z2_lemma_7_2_2_24` constructs for every `m : ℕ` (including `m = 0`, `n = 1`,
   and `m = 1`, `n = 2`) a concrete Eilenberg–MacLane object `u : 1 ⟶ K` in `spaces.{0}`
   classified by the nontrivial abelian group object `discCommGrp (Multiplicative (ZMod 2))`,
   proves `¬ IsFinal spaces.{0} K` (and `IsGerbe (m + 1) K`), derives its unique canonical banding
   `canonicalGerbeBandingOfPointIso`, and witnesses both the trivial Kan fibration
   (`rlp_monomorphisms_bandedGerbePrecomposition_lemma_7_2_2_24`) and simplicial homotopy
   equivalence (`hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24`) of printed
   HTT Lemma 7.2.2.24 with **zero** remaining hypotheses.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
  HigherToposTheory.BandedGerbeSliceDescent HigherToposTheory.BandedGerbeLemma
  HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.ToposCohomologyGroups HigherToposTheory.UndercategoryMappingFiber
  Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_eq
    boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.CohomologyProductFunctoriality
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Obj

namespace HigherToposTheory.Examples.BandedGerbeLemma

noncomputable section

/-! ### 1. Unconditional Proposition 7.2.2.12 adapter and slice-natural EM data on `spaces.{0}` -/

/-- Unconditional discharge of `PureProp72212Input` and `EMSliceNaturalData` on `spaces.{0}` in
degree `1` (`Grp(Disc 𝒮)`) and every higher degree `m + 2 ≥ 2` (`CommGrp(Disc 𝒮)`). -/
theorem witness_spaces_unconditional_em_adapter (m : ℕ) :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
      ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
      BraidedCategory.ofCartesianMonoidalCategory
    Nonempty (PureProp72212GrpInput isInfinityTopos_spaces.{0}) ∧
      Nonempty (PureProp72212CommGrpInput isInfinityTopos_spaces.{0} m) ∧
      Nonempty (EMSliceNaturalData isInfinityTopos_spaces.{0} 0
        (Grp (discreteObjectsCategory spaces.{0}))
        (Grp.forget (discreteObjectsCategory spaces.{0})) (𝟭 _) rfl) ∧
      Nonempty (EMSliceNaturalData isInfinityTopos_spaces.{0} (m + 1)
        (CommGrp (discreteObjectsCategory spaces.{0}))
        (CommGrp.forget (discreteObjectsCategory spaces.{0}))
        (CommGrp.forget₂Grp (discreteObjectsCategory spaces.{0})) rfl) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  exact ⟨nonempty_pureProp72212GrpInput isInfinityTopos_spaces.{0},
    nonempty_pureProp72212CommGrpInput isInfinityTopos_spaces.{0} m,
    nonempty_emSliceNaturalData_grp isInfinityTopos_spaces.{0},
    nonempty_emSliceNaturalData_commGrp isInfinityTopos_spaces.{0} m⟩

/-! ### 2. Direct moving `1`-gerbe `B(ℤ/2)` witness without `PureProp72212Input` or `bandK` -/

/-- **Printed HTT Lemma 7.2.2.24 (`n = 1`) on the concrete moving `1`-gerbe `xB2 = B(ℤ/2)` in
`spaces.{0}` with NO `PureProp72212Input` and NO `bandK` hypothesis.**
Takes only an abelian group object `A_comm` on `discreteXBool`, a basepoint-fibre group isomorphism
`iso_u : u^*(π₁ B(ℤ/2)) ≅ xBool`, and a fixed banding `bandx` of `xB2`; derives the canonical
banding of `K = B(ℤ/2)` via `canonicalGerbeBandingOfPointIso` and produces the simplicial homotopy
equivalence of HTT Lemma 7.2.2.24. -/
theorem witness_B2_lemma_7_2_2_24
    {qK : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)))
        (SSet.const discreteXBool.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qK))
      discreteXBool.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const xB2) (SSet.const discreteXBool.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qx)) xB2}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qx))
      discreteXBool.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qx) :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
      ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
      BraidedCategory.ofCartesianMonoidalCategory
    ¬ IsFinal spaces.{0} xB2 ∧ ¬ IsTruncatedObject 0 xB2 ∧
      ∀ (A_comm : CommGrp (discreteObjectsCategory spaces.{0}))
        (U_A_iso : A_comm.X ≅ HomotopyCategory.mk discreteXBool)
        (piK : SphereHomotopyGroupData isInfinityTopos_spaces.{0} 0
          (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)))
        (Pu : SlicePullback (SSet.const (SSet.yonedaEquiv (sourcePoint ≫ basepointArrowB2)))
          (SSet.const (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)))
          (SSet.yonedaEquiv.symm (edgeOfArrowShape basepointArrowB2).edge))
        (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
          HomotopyCategory.mk discreteXBool.val)
        (hiso_u :
          letI := piK.cartSlice
          letI := piK.grpObj
          letI := grpObjOfDiscreteIso isInfinityTopos_spaces.{0} discreteXBool A_comm.toGrp U_A_iso
          letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
            preservesFiniteProducts_slicePullbackFibreFunctor isInfinityTopos_spaces.{0}
              isFinal_source_basepointArrowB2 Pu
          letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
          IsMonHom iso_u.hom)
        (bandx :
          letI := grpObjOfDiscreteIso isInfinityTopos_spaces.{0} discreteXBool A_comm.toGrp U_A_iso
          GerbeBanding isInfinityTopos_spaces.{0} 0 xB2 discreteXBool hqx hlimx hx₁ hx₂),
        letI := grpObjOfDiscreteIso isInfinityTopos_spaces.{0} discreteXBool A_comm.toGrp U_A_iso
        let bandK := canonicalGerbeBandingOfPointIso isInfinityTopos_spaces.{0} 0
          isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2 discreteXBool A_comm
          U_A_iso hqK hlimK hK₁ hK₂ (edgeOfArrowShape basepointArrowB2) piK Pu iso_u hiso_u
        HasSimplicialHomotopyInverse
          (summandPrecompositionMap basepointArrowB2 (SSet.const xB2)
            (compositionSummandOfHomPred basepointArrowB2 xB2
              (fun f ↦
                inducedSliceEndOfBanding isInfinityTopos_spaces.{0} discreteXBool
                  hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f = 𝟙 _))) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  refine ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2,
    fun A_comm U_A_iso piK Pu iso_u hiso_u bandx ↦ ?_⟩
  exact hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24
    isInfinityTopos_spaces.{0} 0 basepointArrowB2 xB2
    isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2 isGerbe_one_xB2
    discreteXBool A_comm U_A_iso hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ piK Pu iso_u hiso_u bandx

/-! ### 3. Hypothesis-free moving `K(ℤ/2, n)` witness for all `n = m + 1 ≥ 1` -/

/-- **Hypothesis-free moving witness of printed HTT Lemma 7.2.2.24 in `spaces.{0}` for every
`n = m + 1 ≥ 1` (including `n = 1` and `n = 2`) with concrete abelian coefficient group `ℤ/2`.**
Constructs a genuine non-final `(m + 1)`-gerbe `K = K(ℤ/2, m + 1)` pointed by `u : 1 ⟶ K`,
together with its product `K × A`, basepoint-fibre group isomorphism `iso_u : u^*(π_{m+1} K) ≅ A`,
unique canonical banding `bandK`, and BOTH the trivial Kan fibration and simplicial homotopy
equivalence of HTT Lemma 7.2.2.24 — with ZERO assumptions. -/
theorem witness_spaces_K_Z2_lemma_7_2_2_24 (m : ℕ) :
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
      let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
        hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
      ¬ IsFinal spaces.{0} (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)) ∧
      (monomorphisms SSet.{1}).rlp
        (summandPrecompositionMap u
          (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
          (compositionSummandOfHomPred u
            (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u))
            (fun f ↦
              inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
                bandK bandK f = 𝟙 _))) ∧
      HasSimplicialHomotopyInverse
        (summandPrecompositionMap u
          (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
          (compositionSummandOfHomPred u
            (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u))
            (fun f ↦
              inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
                bandK bandK f = 𝟙 _))) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := discCartesianMonoidal
  let := discBraided
  let : PreservesFiniteProducts (discreteObjectsInclusion spaces.{0}) :=
    preservesFiniteProducts_discreteObjectsInclusion
      spacesTopos.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion spaces.{0}).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let A_comm := discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  -- Helper: from any `PureProp72212Input` and embedding `embed`, build the moving witness.
  have buildFromEM :
      ∀ {𝒢 : Type 1} [Category.{1} 𝒢]
        {U : 𝒢 ⥤ discreteObjectsCategory spaces.{0}} [U.Faithful]
        {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory spaces.{0})} [toGrp.Full] [toGrp.Faithful]
        {htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory spaces.{0}) = U}
        (em : PureProp72212Input spacesTopos m 𝒢 U toGrp htogrp)
        (embed : CommGrp (discreteObjectsCategory spaces.{0}) ⥤ 𝒢)
        (hembed_toGrp : embed ⋙ toGrp = CommGrp.forget₂Grp (discreteObjectsCategory spaces.{0}))
        (hembed_U : embed ⋙ U = CommGrp.forget (discreteObjectsCategory spaces.{0})),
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
        let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
          hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
        ¬ IsFinal spaces.{0} (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)) ∧
        (monomorphisms SSet.{1}).rlp
          (summandPrecompositionMap u
            (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
            (compositionSummandOfHomPred u
              (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u))
              (fun f ↦
                inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
                  bandK bandK f = 𝟙 _))) ∧
        HasSimplicialHomotopyInverse
          (summandPrecompositionMap u
            (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
            (compositionSummandOfHomPred u
              (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u))
              (fun f ↦
                inducedSliceEndOfBanding spacesTopos A hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂
                  bandK bandK f = 𝟙 _))) := by
    intro 𝒢 _ U _ toGrp _ _ htogrp em embed hembed_toGrp hembed_U
    let H := SSet.mapHomotopyCategory em.F ⋙ (nerveHomotopyEquiv 𝒢).functor
    have hH_equiv : H.IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
        em.isEquiv.isEquivalence_mapHomotopyCategory (nerveHomotopyEquiv 𝒢).isEquivalence_functor
    have : H.EssSurj := hH_equiv.essSurj
    let p_obj := H.objPreimage (embed.obj A_comm)
    let p : (eilenbergMacLaneObjects spaces.{0} (m + 1) : SSet.{1}) _⦋0⦌ :=
      HomotopyCategory.objEquiv p_obj
    let class_p : H.obj (HomotopyCategory.mk p) ≅ embed.obj A_comm :=
      H.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply p_obj)) ≪≫
        H.objObjPreimageIso (embed.obj A_comm)
    let uEdge := arrowVertexEdge p.val
    let u : ArrowShape.{1} ⟶ spaces.{0} := arrowShapeIso.hom ≫ SSet.yonedaEquiv.symm uEdge.edge
    have huEdge_eq : (edgeOfArrowShape u).edge = uEdge.edge := by
      rw [edgeOfArrowShape_edge]
      dsimp only [u]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
    have hSrc : SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u) =
        (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p.val := by
      have h := (edgeOfArrowShape u).src_eq
      rw [huEdge_eq] at h
      exact h.symm.trans uEdge.src_eq
    have hTgt : SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u) =
        (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p.val := by
      have h := (edgeOfArrowShape u).tgt_eq
      rw [huEdge_eq] at h
      exact h.symm.trans uEdge.tgt_eq
    have hp_pair : IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p.val) ∧
        IsGerbe (m + 1) ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p.val) := by
      have hp : IsEilenbergMacLaneObject (m + 1) p.val := (mem_eilenbergMacLaneObjects_iff).1 p.property
      have hEq : LeanFormalizations.Quasicategories.arrowVertexOfEdge uEdge = p.val := by
        rw [arrowVertexOfEdge_eq, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
        dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
      exact (isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe uEdge).1 (hEq.symm ▸ hp)
    have ht_p : IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p.val) := hp_pair.1
    have hu_p : IsGerbe (m + 1) ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p.val) := hp_pair.2
    have ht : IsFinal spaces.{0} (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)) :=
      hSrc.symm ▸ ht_p
    have hu : IsGerbe (m + 1) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)) :=
      hTgt.symm ▸ hu_p
    -- Binary product `K × A` in `spaces.{0}`.
    let K := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
    obtain ⟨qK, hqK, hlimK⟩ :=
      spacesTopos.connectivityAmbient.exists_isLimitDiagram (twoPoints : SSet.{1})
        (coprod.desc (SSet.const K) (SSet.const A.val))
    have hLeg : ∀ (i : (Δ[0] : SSet.{1}) ⟶ twoPoints) (z : spaces.{0} _⦋0⦌),
        i ≫ coprod.desc (SSet.const K) (SSet.const A.val) = SSet.const z →
        ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qK)) z,
          SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ i) ≫ qK := by
      intro i z hi
      have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
        rw [← sourcePoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
      have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
        rw [← targetPoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
      refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ i) ≫ qK)) ?_ ?_,
          Equiv.symm_apply_apply _ _⟩
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₁, ← Category.assoc,
          simplicialJoinInl_naturality, Category.id_comp]
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₀, ← Category.assoc,
          simplicialJoinInr_naturality, Category.assoc, hqK, hi, SSet.yonedaEquiv_const]
    obtain ⟨πK₁, hK₁⟩ := hLeg coprod.inl K (coprod.inl_desc _ _)
    obtain ⟨πK₂, hK₂⟩ := hLeg coprod.inr A.val (coprod.inr_desc _ _)
    -- Build `piK`, `Pu`, and `iso_u` via `em.fiberIso`.
    obtain ⟨piK⟩ := nonempty_sphereHomotopyGroupData spacesTopos m K
    obtain ⟨Pu⟩ := nonempty_slicePullback spacesTopos.connectivityAmbient.isCartesianFibration
      (edgeOfArrowShape u)
    -- Cast `piK` and `Pu` to `p`'s exact endpoints to apply `em.fiberIso`.
    have hIsoFromFib :
        ∃ iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
            HomotopyCategory.mk A.val,
          letI := piK.cartSlice
          letI := piK.grpObj
          letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
            preservesFiniteProducts_slicePullbackFibreFunctor spacesTopos ht Pu
          letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
          IsMonHom iso_u.hom := by
      have key : ∀ {s0 g0 : spaces.{0} _⦋0⦌}
          (hs : s0 = (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p.val)
          (hg : g0 = (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p.val)
          (hts : IsFinal spaces.{0} s0)
          (e0 : Edge s0 g0) (he0 : e0.edge = uEdge.edge)
          (pi0 : SphereHomotopyGroupData spacesTopos m g0)
          (P0 : SlicePullback (SSet.const s0) (SSet.const g0) (SSet.yonedaEquiv.symm e0.edge)),
          ∃ iso0 : (slicePullbackFibreFunctor P0).obj (HomotopyCategory.mk pi0.t) ≅
              HomotopyCategory.mk A.val,
            letI := pi0.cartSlice
            letI := pi0.grpObj
            letI : PreservesFiniteProducts (slicePullbackFibreFunctor P0) :=
              preservesFiniteProducts_slicePullbackFibreFunctor spacesTopos hts P0
            letI : (slicePullbackFibreFunctor P0).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
            letI := (slicePullbackFibreFunctor P0).monObjObj (HomotopyCategory.mk pi0.t)
            IsMonHom iso0.hom := by
        intro s0 g0 hs hg hts e0 he0 pi0 P0
        subst hs hg
        cases Edge.ext he0
        let := pi0.cartSlice
        let := pi0.grpObj
        let : PreservesFiniteProducts (slicePullbackFibreFunctor P0) :=
          preservesFiniteProducts_slicePullbackFibreFunctor spacesTopos hts P0
        let : (slicePullbackFibreFunctor P0).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
        let I := discreteObjectsInclusion spaces.{0}
        let iso_p : (slicePullbackFibreFunctor P0).obj (HomotopyCategory.mk pi0.t) ≅
            HomotopyCategory.mk A.val :=
          (em.fiberIso p pi0 P0).symm ≪≫
            I.mapIso (U.mapIso class_p) ≪≫
            eqToIso (congrArg I.obj (Functor.congr_obj hembed_U A_comm)) ≪≫
            I.mapIso U_A_iso
        refine ⟨iso_p, ?_⟩
        let : GrpObj (I.obj A_comm.X) := I.grpObjObj
        let mGp := I.monObjObj (toGrp.obj (H.obj (HomotopyCategory.mk p))).X
        let mA := I.monObjObj A_comm.X
        let mFib := (slicePullbackFibreFunctor P0).monObjObj (HomotopyCategory.mk pi0.t)
        have h1 : @IsMonHom _ _ _ _ _ mFib mGp
            ((eqToIso (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))) ≪≫
              em.fiberIso p pi0 P0).inv) :=
          (@Mon.mkIso _ _ _ (Mon.mk (mon := mGp)) (Mon.mk (mon := mFib))
            (eqToIso (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))) ≪≫
              em.fiberIso p pi0 P0)
            (em.fiberIso_isMonHom p pi0 P0).one_hom
            (em.fiberIso_isMonHom p pi0 P0).mul_hom).inv.isMonHom_hom
        have h2 : @IsMonHom _ _ _ _ _ mGp mA
            (I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
              eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                (Functor.congr_obj hembed_toGrp A_comm))) := by
          have hCast : ∀ {G₁ G₂ : Grp (discreteObjectsCategory spaces.{0})} (hG : G₁ = G₂)
              (f : I.obj (toGrp.obj (H.obj (HomotopyCategory.mk p))).X ⟶ I.obj G₁.X)
              (hf : @IsMonHom _ _ _ _ _ mGp (I.monObjObj G₁.X) f),
              @IsMonHom _ _ _ _ _ mGp (I.monObjObj G₂.X)
                (f ≫ eqToHom (congrArg (fun G ↦ I.obj G.X) hG)) := by
            intro G₁ G₂ hG f hf; subst hG; simpa only [eqToHom_refl, Category.comp_id] using hf
          exact hCast (Functor.congr_obj hembed_toGrp A_comm) _
            (@Functor.map.instIsMonHom _ _ _ _ _ _ I _
              (toGrp.obj (H.obj (HomotopyCategory.mk p))).X
              (toGrp.obj (embed.obj A_comm)).X _ _
              ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom))
              (toGrp.map class_p.hom).hom.isMonHom_hom)
        have h3 : @IsMonHom _ _ _ _ _ mA
            (grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso).toMonObj
            (I.map U_A_iso.hom) :=
          isMonHom_grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
        have h12 := @instIsMonHomComp _ _ _ _ _ _ mFib mGp mA _ _ h1 h2
        have h123 := @instIsMonHomComp _ _ _ _ _ _ mFib mA _ _ _ h12 h3
        have hEq :
            ((eqToIso (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))) ≪≫
                em.fiberIso p pi0 P0).inv ≫
              I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
              eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                (Functor.congr_obj hembed_toGrp A_comm))) ≫ I.map U_A_iso.hom = iso_p.hom := by
          have hNat := congrArg I.map (Functor.congr_hom htogrp class_p.hom)
          simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hNat
          have hMid :
              eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))).symm ≫
              I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
              eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                (Functor.congr_obj hembed_toGrp A_comm)) =
              I.map (U.map class_p.hom) ≫
                eqToHom (congrArg I.obj (Functor.congr_obj hembed_U A_comm)) := by
            rw [hNat]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            congr 1
            exact eqToHom_trans _ _
          have hStep1 :
              ((eqToIso (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))) ≪≫
                  em.fiberIso p pi0 P0).inv ≫
                I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
                eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                  (Functor.congr_obj hembed_toGrp A_comm))) ≫ I.map U_A_iso.hom =
              (em.fiberIso p pi0 P0).inv ≫
                (eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))).symm ≫
                  I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
                  eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                    (Functor.congr_obj hembed_toGrp A_comm))) ≫
                I.map U_A_iso.hom :=
            (congrArg (· ≫ I.map U_A_iso.hom) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
          have hStep2 :
              (em.fiberIso p pi0 P0).inv ≫
                (eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p)))).symm ≫
                  I.map ((Grp.forget (discreteObjectsCategory spaces.{0})).map (toGrp.map class_p.hom)) ≫
                  eqToHom (congrArg (fun G : Grp (discreteObjectsCategory spaces.{0}) ↦ I.obj G.X)
                    (Functor.congr_obj hembed_toGrp A_comm))) ≫
                I.map U_A_iso.hom =
              (em.fiberIso p pi0 P0).inv ≫
                (I.map (U.map class_p.hom) ≫
                  eqToHom (congrArg I.obj (Functor.congr_obj hembed_U A_comm))) ≫
                I.map U_A_iso.hom :=
            congrArg (fun k ↦ (em.fiberIso p pi0 P0).inv ≫ k ≫ I.map U_A_iso.hom) hMid
          have hStep3 :
              (em.fiberIso p pi0 P0).inv ≫
                (I.map (U.map class_p.hom) ≫
                  eqToHom (congrArg I.obj (Functor.congr_obj hembed_U A_comm))) ≫
                I.map U_A_iso.hom = iso_p.hom :=
            congrArg (fun k ↦ (em.fiberIso p pi0 P0).inv ≫ k) (Category.assoc _ _ _)
          exact hStep1.trans (hStep2.trans hStep3)
        exact hEq ▸ h123
      exact key hSrc hTgt ht (edgeOfArrowShape u) huEdge_eq piK Pu
    obtain ⟨iso_u, hiso_u⟩ := hIsoFromFib
    let bandK := canonicalGerbeBandingOfPointIso spacesTopos m ht hu A A_comm U_A_iso
      hqK hlimK hK₁ hK₂ (edgeOfArrowShape u) piK Pu iso_u hiso_u
    -- Prove `K` is genuinely non-final: if `K` were final, `u^*(π_{m+1} K) ≅ A` would be terminal,
    -- contradicting `|evalπ₀(A_comm.X)| = |ℤ/2| = 2`.
    have hNotFinal : ¬ IsFinal spaces.{0} K := by
      intro hKfin
      let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
        quasicategory_simplicialOvercategory _
      let q₀ : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[m + 1 + 1] : SSet.{1}) ⟶ spaces.{0} :=
        SSet.const K
      have hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const K := SSet.comp_const _ _
      have hlim₀ : IsLimitDiagram q₀ :=
        isLimitDiagram_of_forall_isFinal q₀ (fun x ↦ by
          have hx : q₀.app (op ⦋0⦌) x = K := by
            change (SSet.const K).app (op ⦋0⦌) x = K
            rw [SSet.const_app]
            change spaces.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op K = K
            rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id,
              spaces.map_id, types_id_apply]
          exact hx.symm ▸ hKfin)
      have hApexIso : HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const K)).app (op ⦋0⦌)
            (cotensorEvaluation piK.q piK.hq (boundaryLastVertex (m + 1)))) ≅
          HomotopyCategory.mk K :=
        eqToIso (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex])) ≪≫
        limitConeApexIso piK.hq piK.hlim hq₀ hlim₀ ≪≫
        eqToIso (congrArg HomotopyCategory.mk (by
          change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const K) = K
          rw [SSet.comp_const, SSet.yonedaEquiv_const]))
      have hCotFinal : IsFinal spaces.{0}
          ((simplicialOvercategoryProjection (SSet.const K)).app (op ⦋0⦌)
            (cotensorEvaluation piK.q piK.hq (boundaryLastVertex (m + 1)))) :=
        (isTruncatedObject_neg_two_iff_isFinal _).1
          ((isTruncatedObject_iff_of_iso hApexIso (-2)).2
            ((isTruncatedObject_neg_two_iff_isFinal K).2 hKfin))
      have htrivK : trivialKanFibrations
          (simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) :=
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection K).1 hKfin
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htrivK
      have hCotNegTwo : IsTruncatedObject (-2)
          (cotensorEvaluation piK.q piK.hq (boundaryLastVertex (m + 1))) :=
        (isTruncatedObject_iff_of_categoricalEquivalence
          (categoricalEquivalence_of_rlp_monomorphisms htrivK) _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hCotFinal)
      obtain ⟨hb, hbij⟩ := (isLocalizationMorphism_zero_iff_bijective piK.τ).1 piK.hτ
      let r := (Equiv.ofBijective _ (hbij _ (hCotNegTwo.mono (by omega)))).symm (𝟙 _)
      have hr : homMk piK.τ ≫ r = 𝟙 _ :=
        (Equiv.ofBijective _ (hbij _ (hCotNegTwo.mono (by omega)))).apply_symm_apply _
      have hτIso : IsIso (homMk piK.τ) := ⟨⟨r, hr, (hbij piK.t hb).1 (by
        change homMk piK.τ ≫ r ≫ homMk piK.τ = homMk piK.τ ≫ 𝟙 _
        rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])⟩⟩
      have hPiKNegTwo : IsTruncatedObject (-2) piK.t :=
        (isTruncatedObject_iff_of_iso (asIso (homMk piK.τ)).symm (-2)).2 hCotNegTwo
      have htrivS : trivialKanFibrations
          (simplicialOvercategoryProjection
            (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)) :
              (Δ[0] : SSet.{1}) ⟶ spaces.{0})) :=
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htrivS
      let : (simplicialOvercategory
          (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)) :
            (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory := quasicategory_simplicialOvercategory _
      have hFibNegTwo : IsTruncatedObject (-2)
          ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (Pu.functor.app (op ⦋0⦌) piK.t)) :=
        (isTruncatedObject_iff_of_categoricalEquivalence
          (categoricalEquivalence_of_rlp_monomorphisms htrivS) _).2
          (isTruncatedObject_functor Pu hPiKNegTwo)
      have hTermA : IsTerminal (HomotopyCategory.mk A.val) :=
        IsTerminal.ofIso
          (((isTruncatedObject_neg_two_iff_isHFinal _).1 hFibNegTwo).isTerminal_homotopyCategory.some)
          iso_u
      have hTermA_comm : IsTerminal ((discreteObjectsInclusion spaces.{0}).obj A_comm.X) :=
        IsTerminal.ofIso hTermA ((discreteObjectsInclusion spaces.{0}).mapIso U_A_iso).symm
      -- `evalπ₀(A_comm.X) ≃ Multiplicative (ZMod 2)` has two distinct elements, contradicting `hTermA_comm`.
      have hEqPts : (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).inv (1 : Multiplicative (ZMod 2)) =
          (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).inv (Multiplicative.ofAdd (1 : ZMod 2)) := by
        have hSub : Subsingleton ((discOfType ⋙ evalπ₀).obj (Multiplicative (ZMod 2))) := by
          have hIsoPt : (discreteObjectsInclusion spaces.{0}).obj A_comm.X ≅ HomotopyCategory.mk ptObj :=
            IsTerminal.uniqueUpToIso hTermA_comm
              (((isTruncatedObject_neg_two_iff_isHFinal _).1
                ((isTruncatedObject_neg_two_iff_isFinal ptObj).2 isFinal_ptObj)).isTerminal_homotopyCategory.some)
          have hSubPt : Subsingleton (spacesπ₀.obj (HomotopyCategory.mk ptObj)) := by
            have e1 : spacesπ₀.obj ((discreteObjectsInclusion spaces.{0}).obj (discOfType.obj PUnit)) ≃
                PUnit := (discOfTypeCompEvalπ₀Iso.app PUnit).toEquiv
            have hSubUnit : Subsingleton (spacesπ₀.obj
                ((discreteObjectsInclusion spaces.{0}).obj (discOfType.obj PUnit))) :=
              e1.subsingleton
            have hPtEq : (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj PUnit) =
                HomotopyCategory.mk ptObj := by
              change HomotopyCategory.mk (discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm PUnit)) = _
              rw [discreteSpaces_vertex PUnit]
            exact hPtEq ▸ hSubUnit
          exact (spacesπ₀.mapIso hIsoPt).toEquiv.subsingleton
        exact @Subsingleton.elim _ hSub _ _
      have hZ2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
        (discOfTypeCompEvalπ₀Iso.app (Multiplicative (ZMod 2))).toEquiv.symm.injective hEqPts
      exact absurd (congrArg Multiplicative.toAdd hZ2) (by decide)
    exact ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinal,
      rlp_monomorphisms_bandedGerbePrecomposition_lemma_7_2_2_24 spacesTopos m u K ht hu hu A
        A_comm U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ piK Pu iso_u hiso_u bandK,
      hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24 spacesTopos m u K ht
        hu hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ hqK hlimK hK₁ hK₂ piK Pu iso_u hiso_u bandK⟩
  cases m with
  | zero =>
    obtain ⟨em⟩ := nonempty_pureProp72212GrpInput spacesTopos
    exact buildFromEM em (CommGrp.forget₂Grp (discreteObjectsCategory spaces.{0})) rfl rfl
  | succ k =>
    obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput spacesTopos k
    exact buildFromEM em (𝟭 (CommGrp (discreteObjectsCategory spaces.{0}))) rfl rfl

end

end HigherToposTheory.Examples.BandedGerbeLemma
