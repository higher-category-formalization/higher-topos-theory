module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import all Examples.BandedGerbeMappingSpaces

/-!
# Moving witnesses for `BandedGerbeCompatibility` (HTT Lemma 7.2.2.24, banding compatibility discharged)

Concrete moving (non-final, non-`0`-truncated) witnesses in `spaces.{0}` exercising
`HigherToposTheory.Chapter7.BandedGerbeCompatibility`:

1. **Unconditional sphere homotopy group presentation on `B(ℤ/2)`**:
   `nonempty_sphereHomotopyGroupData` unconditionally constructs a `SphereHomotopyGroupData`
   presenting `π₁(B(ℤ/2))` in `h(spaces.{0}_{/B(ℤ/2)})` for the genuine `1`-gerbe `xB2 = B(ℤ/2)`
   (which is neither final nor `0`-truncated).
2. **Unconditional constant-slice group object and basepoint pullback on `B(ℤ/2) × A`**:
   For `xB2 = B(ℤ/2)` and the nontrivial two-point discrete object `xBool` endowed with any group
   object structure in `h(spaces.{0})`, `constantSliceGrpObj` endows `B(ℤ/2) × xBool` with its
   canonical group object structure in `h(spaces.{0}_{/B(ℤ/2)})`, and along `basepoint : 1 ⟶ B(ℤ/2)`
   `pullbackConstantSliceAtFinalIso` and `isMonHom_pullbackConstantSliceAtFinalIso` prove
   unconditionally that `basepoint^*(B(ℤ/2) × xBool) ≅ xBool` as group objects in `h(spaces.{0})`.
3. **Concrete slice pullback, arrow cone, and homotopy invariance on `B(ℤ/2)`**:
   On `B(ℤ/2)`, `nonempty_slicePullback` and `exists_sphereCotensorArrowCone` unconditionally
   construct a slice pullback `P` and a pointwise-limit sphere-cotensor arrow cone `Q` over
   `Edge.id xB2`, and `inducedSliceEndOfEdge_eq_of_homMk_eq` proves unconditionally (without
   Proposition 7.2.2.12) that the induced endomorphism of `B(ℤ/2) × xBool` over `B(ℤ/2)` agrees
   with that of any other choice `(P', Q')` over any homotopic edge `e' : Edge xB2 xB2`.
4. **HTT Lemma 7.2.2.24 on `B(ℤ/2)` from Proposition 7.2.2.12 + `fiberIso` compatibility data**:
   `witness_lemma_7_2_2_24_B2_of_prop72212` instantiates
   `hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_of_prop72212` on the moving
   `1`-gerbe `B(ℤ/2)` with `A = xBool` in `spaces.{0}`, taking `PureProp72212GrpInput`
   (HTT Proposition 7.2.2.12(2) together with `fiberIso` / `fiberIso_isMonHom` /
   `fiberIso_naturality` compatibility data against this module's sphere-homotopy maps; an adapter
   from a standalone Proposition 7.2.2.12 formalization is still needed) and `GerbeBanding`, while
   discharging all banding-compatibility obligations (`classifyingIso_u`, `classifyingIso_g`,
   `inducedSliceEnd`, `pullback_compat`) unconditionally.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.ToposCohomologyGroups HigherToposTheory.UndercategoryMappingFiber
  Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.BandedGerbeMappingSpaces
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Obj

namespace HigherToposTheory.Examples.BandedGerbeCompatibility

noncomputable section

/-! ### 1. Unconditional `SphereHomotopyGroupData` on the moving `1`-gerbe `B(ℤ/2)` -/

/-- The genuine `1`-gerbe `xB2 = B(ℤ/2)` in `spaces.{0}` is neither final nor `0`-truncated and
unconditionally admits a sphere homotopy group presentation `SphereHomotopyGroupData` in degree `1`. -/
theorem witness_B2_sphereHomotopyGroupData :
    ¬ IsFinal spaces.{0} xB2 ∧
      ¬ IsTruncatedObject 0 xB2 ∧
      IsGerbe 1 xB2 ∧
      Nonempty (SphereHomotopyGroupData isInfinityTopos_spaces.{0} 0 xB2) :=
  ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2, isGerbe_one_xB2,
    nonempty_sphereHomotopyGroupData isInfinityTopos_spaces.{0} 0 xB2⟩

/-! ### 2. Unconditional constant-slice group pullback along `1 ⟶ B(ℤ/2)` -/

/-- For the moving `1`-gerbe `xB2 = B(ℤ/2)` and the two-point discrete object `xBool` endowed with
any group object structure in `h(spaces.{0})`, the binary product `xB2 × xBool` exists in
`spaces.{0}`, `constantSliceGrpObj` endows `xB2 × xBool` with a group object structure in
`h(spaces.{0}_{/xB2})`, and pullback along `basepoint : 1 ⟶ B(ℤ/2)` identifies
`basepoint^*(xB2 × xBool) ≅ xBool` as a group isomorphism in `h(spaces.{0})`. -/
theorem witness_B2_pullbackConstantSliceAtFinalIso :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    ∀ (hGrp : GrpObj (HomotopyCategory.mk xBool)),
      letI := hGrp
      ∃ (qA : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0})
        (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const xB2) (SSet.const xBool))
        (hlimA : IsLimitDiagram qA)
        (πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) xB2)
        (πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) xBool)
        (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qA)
        (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qA)
        (P : SlicePullback (SSet.const (spaces.ofKan (KanCat.of pt))) (SSet.const xB2)
          (SSet.yonedaEquiv.symm (spacesEdge basepoint).edge)),
        letI : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
          quasicategory_simplicialOvercategory _
        letI : HasFiniteProducts
            (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
          (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{0} xB2).hasFiniteProducts_homotopyCategory
        letI : CartesianMonoidalCategory
            (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
          CartesianMonoidalCategory.ofHasFiniteProducts
        letI : GrpObj (HomotopyCategory.mk (overcategoryVertex πA₁)) :=
          constantSliceGrpObj hqA hlimA hA₁ hA₂
        letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
          preservesFiniteProducts_slicePullbackFibreFunctor isInfinityTopos_spaces.{0} isFinal_pt P
        letI : (slicePullbackFibreFunctor P).Monoidal :=
          Functor.Monoidal.ofChosenFiniteProducts _
        IsMonHom (pullbackConstantSliceAtFinalIso isFinal_pt P hqA hlimA hA₁ hA₂).hom := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  intro hGrp
  let := hGrp
  obtain ⟨_, _, _, qA, hqA, hlimA, πA₁, πA₂, hA₁, hA₂, _⟩ := witness_spaces_B2_connectivityRigidity
  obtain ⟨P⟩ := nonempty_slicePullback
    isInfinityTopos_spaces.{0}.connectivityAmbient.isCartesianFibration (spacesEdge basepoint)
  let : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{0} xB2).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex πA₁)) :=
    constantSliceGrpObj hqA hlimA hA₁ hA₂
  let : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor isInfinityTopos_spaces.{0} isFinal_pt P
  let : (slicePullbackFibreFunctor P).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  exact ⟨qA, hqA, hlimA, πA₁, πA₂, hA₁, hA₂, P,
    isMonHom_pullbackConstantSliceAtFinalIso isInfinityTopos_spaces.{0} isFinal_pt P
      hqA hlimA hA₁ hA₂⟩

/-! ### 3. Concrete slice pullback and sphere-cotensor arrow cone on `B(ℤ/2)` -/

/-- On the moving `1`-gerbe `xB2 = B(ℤ/2)` in `spaces.{0}`, for the concrete identity edge
`Edge.id xB2`, a slice pullback `P` and a pointwise-limit sphere-cotensor arrow cone `Q` exist
unconditionally, and for any `GerbeBanding` by `discreteXBool` the resulting `inducedSliceEndOfEdge`
agrees with any other choice `(P', Q')` over any homotopic edge `e'` with `homMk e' = 𝟙 xB2`. -/
theorem witness_B2_inducedSliceEndOfEdge_id
    {qA : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const xB2) (SSet.const discreteXBool.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) xB2}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) discreteXBool.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qA) :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (P : SlicePullback (SSet.const xB2) (SSet.const xB2) (SSet.yonedaEquiv.symm (Edge.id xB2).edge))
      (Q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[0 + 1 + 1] : SSet.{1}) ⟶
        (ihom (Δ[1] : SSet.{1})).obj spaces.{0})
      (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge (Edge.id xB2)))
      (_ : IsLimitDiagram Q) (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 0))
      (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 1)),
      ∀ (hGrp : GrpObj (HomotopyCategory.mk discreteXBool.val)),
        letI := hGrp
        ∀ (band : GerbeBanding isInfinityTopos_spaces.{0} 0 xB2 discreteXBool hqA hlimA hA₁ hA₂)
          {e' : Edge xB2 xB2} (_ : homMk e' = 𝟙 (HomotopyCategory.mk xB2))
          (P' : SlicePullback (SSet.const xB2) (SSet.const xB2) (SSet.yonedaEquiv.symm e'.edge))
          {Q' : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[0 + 1 + 1] : SSet.{1}) ⟶
            (ihom (Δ[1] : SSet.{1})).obj spaces.{0}}
          (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (arrowVertexOfEdge e'))
          (_ : IsLimitDiagram Q') (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint spaces.{0} 0))
          (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint spaces.{0} 1)),
          inducedSliceEndOfEdge isInfinityTopos_spaces.{0} discreteXBool
              hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ band band P hQ hlim₀ hlim₁ =
            inducedSliceEndOfEdge isInfinityTopos_spaces.{0} discreteXBool
              hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ band band P' hQ' hlim₀' hlim₁' := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback
    isInfinityTopos_spaces.{0}.connectivityAmbient.isCartesianFibration (Edge.id xB2)
  obtain ⟨Q, hQ, hlimQ, hlim₀, hlim₁⟩ :=
    exists_sphereCotensorArrowCone isInfinityTopos_spaces.{0} 1 (Edge.id xB2)
  refine ⟨P, Q, hQ, hlimQ, hlim₀, hlim₁,
    fun hGrp band e' he' P' Q' hQ' hlimQ' hlim₀' hlim₁' ↦ ?_⟩
  let := hGrp
  exact inducedSliceEndOfEdge_eq_of_homMk_eq isInfinityTopos_spaces.{0}
    (isNConnectiveObject_one_of_isGerbe_succ isGerbe_one_xB2) discreteXBool
    hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ band band
    ((HomotopyCategory.homMk_id xB2).trans he'.symm)
    P P' hQ hlimQ hlim₀ hlim₁ hQ' hlimQ' hlim₀' hlim₁'

/-! ### 4. HTT Lemma 7.2.2.24 on `B(ℤ/2)` from Proposition 7.2.2.12 + `fiberIso` compatibility data -/

/-- **Instantiating HTT Lemma 7.2.2.24 (`n = 1`, `Grp(Disc(spaces.{0}))`) on `B(ℤ/2)` from
`PureProp72212GrpInput` (Proposition 7.2.2.12(2) together with `fiberIso` / `fiberIso_isMonHom` /
`fiberIso_naturality` compatibility data) and `GerbeBanding`.**
Compared with `Examples.BandedGerbeMappingSpaces.witness_lemma_7_2_2_24_B2`, all banding-compatibility
assumptions (`classifyingIso_u`, `classifyingIso_g`, `inducedSliceEnd`, `pullback_compat`) are
discharged unconditionally from first principles; connecting a standalone Proposition 7.2.2.12
formalization still requires an adapter supplying the `fiberIso` compatibility fields. -/
theorem witness_lemma_7_2_2_24_B2_of_prop72212
    {qA : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)))
        (SSet.const discreteXBool.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA))
      discreteXBool.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const xB2) (SSet.const discreteXBool.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qAx)) xB2}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qAx))
      discreteXBool.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qAx) :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
      ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    ∀ (em : PureProp72212GrpInput isInfinityTopos_spaces.{0})
      (A_obj : Grp (discreteObjectsCategory spaces.{0}))
      (U_A_iso : A_obj.X ≅ HomotopyCategory.mk discreteXBool)
      (bandK :
        letI := grpObjOfDiscreteIso isInfinityTopos_spaces.{0} discreteXBool A_obj U_A_iso
        GerbeBanding isInfinityTopos_spaces.{0} 0
          (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)) discreteXBool hqA hlimA hA₁ hA₂)
      (bandx :
        letI := grpObjOfDiscreteIso isInfinityTopos_spaces.{0} discreteXBool A_obj U_A_iso
        GerbeBanding isInfinityTopos_spaces.{0} 0 xB2 discreteXBool hqAx hlimAx hAx₁ hAx₂),
      HasSimplicialHomotopyInverse
        (summandPrecompositionMap basepointArrowB2 (SSet.const xB2)
          (compositionSummandOfHomPred basepointArrowB2 xB2
            (bandedGerbeEMInputOfPureProp72212 isInfinityTopos_spaces.{0} 0 basepointArrowB2 xB2
              isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2 isGerbe_one_xB2
              discreteXBool hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
              (Grp (discreteObjectsCategory spaces.{0}))
              (Grp.forget (discreteObjectsCategory spaces.{0}))
              (Functor.id _) rfl em A_obj U_A_iso
              (by
                letI : PreservesFiniteProducts (discreteObjectsInclusion spaces.{0}) :=
                  preservesFiniteProducts_discreteObjectsInclusion isInfinityTopos_spaces.{0}
                letI : (discreteObjectsInclusion spaces.{0}).Monoidal :=
                  Functor.Monoidal.ofChosenFiniteProducts _
                exact (grpObjOfDiscreteIso_eq_of_hom_eq isInfinityTopos_spaces.{0} discreteXBool
                  A_obj (eqToIso_refl_trans_hom _ U_A_iso)).symm ▸ bandK)
              (by
                letI : PreservesFiniteProducts (discreteObjectsInclusion spaces.{0}) :=
                  preservesFiniteProducts_discreteObjectsInclusion isInfinityTopos_spaces.{0}
                letI : (discreteObjectsInclusion spaces.{0}).Monoidal :=
                  Functor.Monoidal.ofChosenFiniteProducts _
                exact (grpObjOfDiscreteIso_eq_of_hom_eq isInfinityTopos_spaces.{0} discreteXBool
                  A_obj (eqToIso_refl_trans_hom _ U_A_iso)).symm ▸ bandx)).homPred)) := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  intro em A_obj U_A_iso bandK bandx
  exact hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_of_prop72212
    isInfinityTopos_spaces.{0} basepointArrowB2 xB2
    isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2 isGerbe_one_xB2
    discreteXBool hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ em A_obj U_A_iso bandK bandx

end

end HigherToposTheory.Examples.BandedGerbeCompatibility
