module

public import HigherToposTheory.Chapter7.BaseChangeRealization
public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter7.PresheafRectificationFullyFaithful
import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter7.BaseChangeRealization
import all HigherToposTheory.Chapter7.ClosedSubspaceSectionExtensionCorollary
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence

/-!
# Sections of sheaf pullback on paracompact spaces via HTT 7.1.4.4 and 7.1.5.1

Given any continuous map `p : C(X, Y)` between paracompact Hausdorff topological spaces, any sheaf
`F ∈ Shv(ULift Y)`, and any open `F_σ` subset `U ⊆ Y`, this module identifies the unit map on
sections `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` with precomposition on relative singular complexes
`Map_{Top_{/Y}}(U, |D|_Y) ⟶ Map_{Top_{/Y}}(p⁻¹ U, |D|_Y)` for a cellular ordered-simplex model
`D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V` presenting `F`.

This generalizes the closed-subspace universal-arrow identification of
`HigherToposTheory.Chapter7.ClosedSubspaceSectionExtensionCorollary` to arbitrary continuous maps
between paracompact Hausdorff spaces, using only the mounted HTT Corollary 7.1.4.4
(`isCategoricalEquivalence_singSheafFunctor_of_paracompact`) and HTT Proposition 7.1.5.1
(`BaseChangeRealization.isWeakEquivalence_baseChangeComparison`).

## Main results

- `pullbackSlicePrecomp`: the canonical simplicial precomposition map
  `sliceMappingSpace (Over.mk (Opens.inclusion' U)) q ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (preimageOpens p U) ≫ TopCat.ofHom p)) q`.
- `isSectionsEquivalence_iff_simplicialGeometricWeakEquivalences_pullbackSlicePrecomp`: for any
  cellular presentation `D` of `F`, `IsSectionsEquivalence p U F` holds if and only if
  `pullbackSlicePrecomp p U D.obj` is a weak homotopy equivalence of Kan complexes.
- `isSectionsEquivalence_of_forall_orderedSupportData`: if `pullbackSlicePrecomp p U D.obj` is a
  weak homotopy equivalence for every `OrderedSupportData` `D` on `Y`, then
  `IsSectionsEquivalence p U F` holds for every sheaf `F` on `Y`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.ParacompactPullbackSections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The canonical precomposition map on slice mapping spaces over `Y` induced by restricting
`p : C(X, Y)` to `p⁻¹ U → U`. -/
@[expose] def pullbackSlicePrecomp {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (U : Opens Y) (q : Over (TopCat.of Y)) :
    sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q ⟶
      sliceMappingSpace
        (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) q where
  app d := ↾fun s ↦
    ⟨s.1.comp ((p.restrictPreimage U).prodMap (ContinuousMap.id _)),
      fun z ↦ s.2 (p.restrictPreimage U z.1, z.2)⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    ext z
    rfl

theorem singPullbackNatTrans_comp_iso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (U : Opens Y) (hU : (U : Set Y) ∈ paracompactOpenBasis Y)
    (q : Over (TopCat.of Y)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
    letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of X)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens (TopCat.of Y))
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens (TopCat.of X))
    (singPullbackNatTrans (TopCat.ofHom p) q).app (op ⟨U, hU⟩) ≫
        (relativeSingularPullbackOverIso (TopCat.ofHom p) (preimageOpens p U) q).hom =
      pullbackSlicePrecomp p U q := by
  ext d s
  apply Subtype.ext
  ext z
  rfl

section GeneralUniversalPullback

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]

/-- `sheafToBasisPresheaf` intertwines `sheafDirectImage` along `p : C(X, Y)` with precomposition
along `openFσPreimageOp (TopCat.ofHom p)`. -/
private theorem sheafToBasisPresheaf_directImage_continuous (p : C(X, Y)) :
    sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u} ≫
        sheafToBasisPresheaf (TopCat.of Y) =
      sheafToBasisPresheaf (TopCat.of X) ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map
          (nerveMap (openFσPreimageOp (TopCat.ofHom p))))).app spaces.{u} := by
  dsimp only [sheafToBasisPresheaf, paracompactNerveReindexIso, paracompactNerveUnindex,
    paracompactSheafBasisRestriction, paracompactBasisSheaves]
  rw [Category.assoc, ← Category.assoc (sheafBasisRestriction _ _),
    sheafBasisRestriction_ι, ← Category.assoc, sheafDirectImage_ι_assoc,
    ← Category.assoc (sheafBasisRestriction _ _), ← Category.assoc (sheafBasisRestriction _ _),
    sheafBasisRestriction_ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  congr 1

private theorem sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous
    (p : C(X, Y)) (E : Over (TopCat.of X)) :
    (sheafToBasisPresheaf (TopCat.of Y)).app (op ⦋0⦌)
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) E)) =
      strictKanDiagramVertex ((pushforwardPresheaf (TopCat.ofHom p)).obj
          (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of X)) E))
        (fun _ ↦ relativeSingularBasisPresheaf_kan E _) := by
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sheafToBasisPresheaf_directImage_continuous p) (op ⦋0⦌))
    (relativeSingularSheaf (X := TopCat.of X) E)
  change (sheafToBasisPresheaf (TopCat.of Y)).app (op ⦋0⦌)
    ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌)
      (relativeSingularSheaf (X := TopCat.of X) E)) =
    ((pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp (TopCat.ofHom p))))).app
        spaces.{u}).app (op ⦋0⦌)
      ((sheafToBasisPresheaf (TopCat.of X)).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) E)) at hcomp
  refine hcomp.trans ?_
  rw [sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of X)]
  apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    strictKanDiagramNerve_restrict]
  exact strictKanDiagramNerve_eq_of_eq rfl _ _

/-- The canonical pullback restriction morphism in `Ho(Shv(ULift Y))` from `relativeSingularSheaf q`
to `p_* (relativeSingularSheaf ((pullbackOver (TopCat.ofHom p)).obj q))`. -/
private theorem exists_pullbackSheafEdge (p : C(X, Y)) (q : Over (TopCat.of Y)) :
    ∃ ρ : Edge (relativeSingularSheaf (X := TopCat.of Y) q)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q))),
      letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
          (nerve (paracompactOpens (TopCat.of Y))ᵒᵖ))).obj spaces.{u}).Quasicategory :=
        functorSimplicialSet_quasicategory _ _
      (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map (homMk ρ) =
        eqToHom (congrArg HomotopyCategory.mk
            (sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of Y) q)) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
            (fun _U ↦ relativeSingularBasisPresheaf_kan ((pullbackOver (TopCat.ofHom p)).obj q) _)
            (singPullbackNatTrans (TopCat.ofHom p) q)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous p
              ((pullbackOver (TopCat.ofHom p)).obj q))).symm := by
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (paracompactOpens (TopCat.of Y))ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hfull := (sheafToBasisPresheaf_fullyFaithful (TopCat.of Y)).1
  let tgt : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).obj
        (HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) q)) ⟶
      (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).obj
        (HomotopyCategory.mk ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app
          (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q)))) :=
    eqToHom (congrArg HomotopyCategory.mk
        (sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of Y) q)) ≫
      homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
        (fun _U ↦ relativeSingularBasisPresheaf_kan ((pullbackOver (TopCat.ofHom p)).obj q) _)
        (singPullbackNatTrans (TopCat.ofHom p) q)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous p
          ((pullbackOver (TopCat.ofHom p)).obj q))).symm
  obtain ⟨m, hm⟩ := hfull.map_surjective tgt
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge (relativeSingularSheaf (X := TopCat.of Y) q)
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q))),
      homMk ρ = m :=
    exists_edge_of_homotopyCategory_hom m
  exact ⟨ρ, hρ.symm ▸ hm⟩

private def pullbackSheafEdge (p : C(X, Y)) (q : Over (TopCat.of Y)) :
    Edge (relativeSingularSheaf (X := TopCat.of Y) q)
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q))) :=
  (exists_pullbackSheafEdge p q).choose

set_option maxHeartbeats 2400000 in
/-- Universal-arrow characterization of `pullbackSheafEdge` on bifibrant targets in
`Over (TopCat.of X)` (using HTT Proposition 7.1.5.1, HTT Corollary 7.1.4.4, and
`strictPresheafNerveComparison`). -/
private theorem isUniversal_pullbackSheafEdge_bifibrant (p : C(X, Y))
    (P : (paracompactOpens (TopCat.of Y))ᵒᵖ ⥤ SSet.{u})
    [hPcof : letI := projectiveKanQuillenModelCategory (paracompactOpens (TopCat.of Y))ᵒᵖ
             IsCofibrant P]
    (hPunit : letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
              letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens (TopCat.of Y))
              ∀ U : (paracompactOpens (TopCat.of Y))ᵒᵖ,
                simplicialGeometricWeakEquivalences
                  (((relativeRealizationAdjunction (TopCat.of Y)
                      (paracompactOpens (TopCat.of Y))).unit.app P).app U))
    (E : letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of X)
         letI := spacesOverBaseModelCategory (TopCat.of X) (paracompactOpens (TopCat.of X))
         letI := forgetEnrichmentModelCategory (Over (TopCat.of X))
         BifibrantCategory (Over (TopCat.of X))) :
    Function.Bijective (fun g : HomotopyCategory.mk
        (relativeSingularSheaf (X := TopCat.of X)
          ((pullbackOver (TopCat.ofHom p)).obj
            ((relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P))) ⟶
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) E.val) ↦
      homMk (pullbackSheafEdge p
          ((relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P)) ≫
        (mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})).map g) := by
  let p_top : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom p
  let p_ulift : C(ULift.{u + 1} X, ULift.{u + 1} Y) := uliftContinuousMap.{u, u + 1} p
  let q_Y := (relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P
  let q_X := (pullbackOver p_top).obj q_Y
  let B_Y := paracompactOpens (TopCat.of Y)
  let B_X := paracompactOpens (TopCat.of X)
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve B_Yᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve B_Xᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let := kanQuillenModelCategory.{u}
  let := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of X)
  let := spacesOverBaseModelCategory (TopCat.of X) B_X
  let := forgetEnrichmentModelCategory (Over (TopCat.of X))
  let := simplicialPresheafEnrichedOrdinaryCategory B_Y
  let := projectiveKanQuillenModelCategory B_Yᵒᵖ
  let := forgetEnrichmentModelCategory (B_Yᵒᵖ ⥤ SSet.{u})
  -- Step A: `|q^* P|_X` is bifibrant in `Over (TopCat.of X)`, and HTT Proposition 7.1.5.1 gives a
  -- weak equivalence `η : |q^* P|_X ⟶ q_X` in `Over (TopCat.of X)`.
  let qStarP := (pullbackPresheaf p_top).obj P
  let realQStarP : Over (TopCat.of X) := (relativeRealizationFunctor (TopCat.of X) B_X).obj qStarP
  have hQStarP_cof :
      letI := projectiveKanQuillenModelCategory B_Xᵒᵖ
      IsCofibrant qStarP := by
    let := projectiveKanQuillenModelCategory B_Xᵒᵖ
    exact (pullbackPresheaf_isQuillenAdjunction p_top).isCofibrant_obj P
  have hReal_cof : IsCofibrant realQStarP := by
    let : ModelCategory (B_Xᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory B_Xᵒᵖ
    exact (relativeRealization_isQuillenAdjunction (TopCat.of X) B_X).isCofibrant_obj qStarP
  have hReal_fib : IsFibrant realQStarP := isFibrant_spacesOverBaseModelCategory (TopCat.of X) B_X _
  let realQStarPBif : BifibrantCategory (Over (TopCat.of X)) :=
    ⟨realQStarP, (isCofibrant_forgetEnrichment_iff _ _).2 hReal_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hReal_fib⟩
  let η : realQStarP ⟶ q_X := baseChangeComparison p_top P
  have hη_weq : WeakEquivalence η := isWeakEquivalence_baseChangeComparison p_top P
  have hη_sing : ∀ U : B_Xᵒᵖ, simplicialGeometricWeakEquivalences
      (((relativeSingularPresheafFunctor (TopCat.of X)).map η).app (op U.unop.1)) := by
    have h := (weakEquivalence_iff η).1 hη_weq
    rw [spacesOverBaseModelCategory_weakEquivalences] at h
    exact fun U ↦ h U.unop
  -- Step B: Fibrant replacement `i_P : P ⟶ P_fib` and cofibrant replacement `p_E : Q_E ⟶ q_* Sing_X(E)`.
  let Sg_Y := relativeSingularBasisPresheaf B_Y q_Y
  let Sg_X_E := relativeSingularBasisPresheaf B_X E.val
  let qStarSgE := (pushforwardPresheaf p_top).obj Sg_X_E
  have hSgY_fib : IsFibrant Sg_Y :=
    (isProjectivelyFibrant_iff_kanValues' Sg_Y).2 (relativeSingularBasisPresheaf_kan q_Y)
  have hqStarSgE_fib : IsFibrant qStarSgE :=
    (isProjectivelyFibrant_iff_kanValues' qStarSgE).2
      (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
  let facP := factorizationData (trivialCofibrations (B_Yᵒᵖ ⥤ SSet.{u}))
    (fibrations (B_Yᵒᵖ ⥤ SSet.{u})) (terminal.from P)
  let P_fib : B_Yᵒᵖ ⥤ SSet.{u} := facP.Z
  let i_P : P ⟶ P_fib := facP.i
  have hiP_tc : trivialCofibrations (B_Yᵒᵖ ⥤ SSet.{u}) i_P := facP.hi
  have hiP_cof : Cofibration i_P := (cofibration_iff _).2 hiP_tc.1
  have hiP_weq : WeakEquivalence i_P := (weakEquivalence_iff _).2 hiP_tc.2
  have hPfib_cof : IsCofibrant P_fib := isCofibrant_of_cofibration i_P
  have hPfib_fib : IsFibrant P_fib := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from P_fib) facP.p, fibration_iff]
    exact facP.hp
  have hPfib_kan : ∀ U, (P_fib.obj U).KanComplex :=
    (isProjectivelyFibrant_iff_kanValues' P_fib).1 hPfib_fib
  let P_fibBif : BifibrantCategory (B_Yᵒᵖ ⥤ SSet.{u}) :=
    ⟨P_fib, (isCofibrant_forgetEnrichment_iff _ _).2 hPfib_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hPfib_fib⟩
  let unit_P : P ⟶ Sg_Y := (relativeRealizationAdjunction (TopCat.of Y) B_Y).unit.app P
  have hSgY_term : Fibration (terminal.from Sg_Y) := (isFibrant_iff Sg_Y).1 hSgY_fib
  have sq_wP : CommSq unit_P i_P (terminal.from Sg_Y) (terminal.from P_fib) :=
    ⟨Subsingleton.elim _ _⟩
  let w_P : P_fib ⟶ Sg_Y := sq_wP.lift
  have hiPwP : i_P ≫ w_P = unit_P := sq_wP.fac_left
  have hwP_weq : ∀ U, simplicialGeometricWeakEquivalences (w_P.app U) := by
    have hunit_weq : WeakEquivalence unit_P := by
      rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      exact hPunit
    have hw : WeakEquivalence w_P := weakEquivalence_of_precomp_of_fac hiPwP
    rwa [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
  let facE := factorizationData (cofibrations (B_Yᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (B_Yᵒᵖ ⥤ SSet.{u})) (initial.to qStarSgE)
  let Q_E : B_Yᵒᵖ ⥤ SSet.{u} := facE.Z
  let p_E : Q_E ⟶ qStarSgE := facE.p
  have hpE_tf : trivialFibrations (B_Yᵒᵖ ⥤ SSet.{u}) p_E := facE.hp
  have hpE_fib : Fibration p_E := (fibration_iff _).2 hpE_tf.1
  have hpE_weq : WeakEquivalence p_E := (weakEquivalence_iff _).2 hpE_tf.2
  have hQE_cof : IsCofibrant Q_E := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to Q_E) facE.i, cofibration_iff]
    exact facE.hi
  have hQE_fib : IsFibrant Q_E := isFibrant_of_fibration p_E
  have hQE_kan : ∀ U, (Q_E.obj U).KanComplex :=
    (isProjectivelyFibrant_iff_kanValues' Q_E).1 hQE_fib
  let Q_EBif : BifibrantCategory (B_Yᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q_E, (isCofibrant_forgetEnrichment_iff _ _).2 hQE_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hQE_fib⟩
  have hpE_geom : ∀ U, simplicialGeometricWeakEquivalences (p_E.app U) := by
    have h := (weakEquivalence_iff p_E).1 hpE_weq
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  -- Step C: Left and right parametrizations via HTT 7.1.4.4 and `strictPresheafNerveComparison`.
  let ηSing : relativeSingularBasisPresheaf B_X realQStarP ⟶
      relativeSingularBasisPresheaf B_X q_X :=
    Functor.whiskerLeft (RelativeRealization.inclusion B_X).op
      ((relativeSingularPresheafFunctor (TopCat.of X)).map η)
  have hηSing_iso : IsIso (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
      (relativeSingularBasisPresheaf_kan q_X) ηSing)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv _ _ ηSing hη_sing
  have hffX := sheafToBasisPresheaf_fullyFaithful (TopCat.of X)
  have hffY := sheafToBasisPresheaf_fullyFaithful (TopCat.of Y)
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).Full := hffX.1
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).Faithful := hffX.2
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Full := hffY.1
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Faithful := hffY.2
  let ηShvIso : HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) realQStarP) ≅
      HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) q_X) :=
    Functor.preimageIso (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X)))
      (eqToIso ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))) ≪≫
        asIso (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
          (relativeSingularBasisPresheaf_kan q_X) ηSing)) ≪≫
        eqToIso ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_X))).symm)
  obtain ⟨φLeft, hφLeft_surj, hφLeft_eq_iff, hφLeft_basis⟩ :=
    singSheaf_hom_param (TopCat.of X) realQStarPBif E
  let leftMap : (ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E) →
      (HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) q_X) ⟶
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) E.val)) :=
    fun f ↦ ηShvIso.inv ≫ φLeft f
  have hLeft_surj : Function.Surjective leftMap := by
    intro g
    obtain ⟨f, hf⟩ := hφLeft_surj (ηShvIso.hom ≫ g)
    exact ⟨f, by dsimp only [leftMap]; rw [hf, Iso.inv_hom_id_assoc]⟩
  have hLeft_eq_iff : ∀ f₁ f₂, leftMap f₁ = leftMap f₂ ↔
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₁).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₂).app (op ⦋0⦌) PUnit.unit) := by
    intro f₁ f₂
    rw [← hφLeft_eq_iff]
    constructor
    · intro h; simpa only [leftMap, Iso.hom_inv_id_assoc] using congrArg (ηShvIso.hom ≫ ·) h
    · intro h; simp only [leftMap, h]
  have hLeft_basis (f : ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E) :
      let f_over : realQStarP ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
      let fSing : relativeSingularBasisPresheaf B_X realQStarP ⟶ Sg_X_E :=
        Functor.whiskerLeft (RelativeRealization.inclusion B_X).op
          ((relativeSingularPresheafFunctor (TopCat.of X)).map f_over)
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))).symm ≫
        (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).map (ηShvIso.hom ≫ leftMap f) ≫
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf E.val))) =
      homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan E.val) fSing) := by
    intro f_over fSing
    dsimp only [leftMap]
    rw [Iso.hom_inv_id_assoc]
    exact hφLeft_basis f
  have hwP_iso : IsIso (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv hPfib_kan _ w_P hwP_weq
  have hpE_iso : IsIso (homMk (strictKanArrowEdge hQE_kan
      (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv hQE_kan _ p_E hpE_geom
  have : (mapHomotopyCategory (strictPresheafNerveComparison B_Y)).IsEquivalence :=
    (PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison
      B_Y).isEquivalence_mapHomotopyCategory
  have hRectFF : (mapHomotopyCategory (strictPresheafNerveComparison B_Y)).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  have hRectObj (Z : BifibrantCategory (B_Yᵒᵖ ⥤ SSet.{u})) (hZ : ∀ U, (Z.val.obj U).KanComplex) :
      (strictPresheafNerveComparison B_Y).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) =
      strictKanDiagramVertex Z.val hZ := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ((projectivePresheafBivariateData B_Y).toFunSpaces_vertex Z).trans
      (strictKanDiagramNerve_eq_of_eq rfl _ hZ)
  have hTgt_E := sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous p E.val
  let rightFromBif : (ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif) →
      (HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) q_Y) ⟶
        HomotopyCategory.mk ((sheafDirectImage p_ulift spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of X) E.val))) :=
    fun α ↦
      (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).preimage
        (eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_Y))) ≫
          inv (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_Y)).map (homMk (simplicialNerveEdge α)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) ≫
          homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)).symm)
  have hRight_surj : Function.Surjective rightFromBif := by
    intro h
    let target :=
      eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
        (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))) ≫
      homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P) ≫
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
        (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_Y))).symm ≫
      (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map h ≫
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
        (congrArg HomotopyCategory.mk hTgt_E)) ≫
      inv (homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) ≫
      eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
        (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))).symm
    obtain ⟨m, hm⟩ := hRectFF.full.map_surjective target
    obtain ⟨α, rfl⟩ := homMk_simplicialNerveEdge_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) m
    refine ⟨α, ?_⟩
    apply (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map_injective
    dsimp only [rightFromBif]
    rw [Functor.map_preimage, hm]
    dsimp only [target]
    simp [Category.assoc]
  have hRight_eq_iff : ∀ α₁ α₂, rightFromBif α₁ = rightFromBif α₂ ↔
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} α₁).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} α₂).app (op ⦋0⦌) PUnit.unit) := by
    intro α₁ α₂
    have hiff1 : rightFromBif α₁ = rightFromBif α₂ ↔
        homMk (simplicialNerveEdge α₁) = homMk (simplicialNerveEdge α₂) := by
      constructor
      · intro h
        apply hRectFF.faithful.map_injective
        have h' := congrArg (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map h
        dsimp only [rightFromBif] at h'
        rw [Functor.map_preimage, Functor.map_preimage] at h'
        have h'' := congrArg (fun φ ↦
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))) ≫
            homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P) ≫
            eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
              (congrArg HomotopyCategory.mk
                (sheafToBasisPresheaf_relativeSingularSheaf q_Y))).symm ≫
            φ ≫ eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
              (congrArg HomotopyCategory.mk hTgt_E)) ≫
            inv (homMk (strictKanArrowEdge hQE_kan
              (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) ≫
            eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
              (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))).symm) h'
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id,
          Category.comp_id] using h''
      · intro h; simp only [rightFromBif, h]
    rw [hiff1, homMk_simplicialNerveEdge_eq_iff]
    rfl
  let hAxY := forgetEnrichmentHomAxioms (B_Yᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory B_Y)
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P) :=
    (isCofibrant_forgetEnrichment_iff (B_Yᵒᵖ ⥤ SSet.{u}) P).2 hPcof
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P_fib) :=
    (isCofibrant_forgetEnrichment_iff (B_Yᵒᵖ ⥤ SSet.{u}) P_fib).2 hPfib_cof
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q_E) :=
    (isFibrant_forgetEnrichment_iff (B_Yᵒᵖ ⥤ SSet.{u}) Q_E).2 hQE_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj qStarSgE) :=
    (isFibrant_forgetEnrichment_iff (B_Yᵒᵖ ⥤ SSet.{u}) qStarSgE).2 hqStarSgE_fib
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P) :=
    ⟨(weakEquivalence_iff i_P).1 hiP_weq⟩
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map p_E) :=
    ⟨(weakEquivalence_iff p_E).1 hpE_weq⟩
  have hMap_pre : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp Q_E i_P) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight hAxY
        ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P)
        ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q_E))
  have hMap_post : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P p_E) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hAxY
        ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P)
        ((ForgetEnrichment.equiv SSet.{u}).inverse.map p_E))
  have hMap_comp_weq : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hMap_pre hMap_post
  have hKan_PfibQE : (simplicialPresheafMappingSpace P_fib Q_E).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B_Y).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B_Y) P_fib Q_E
  have hKan_PqSgE : (simplicialPresheafMappingSpace P qStarSgE).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B_Y).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B_Y) P qStarSgE
  have hMap_π₀_bij : Function.Bijective (mapπ₀
      (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)) :=
    bijective_mapπ₀_of_simplicialGeometricWeakEquivalences _ hMap_comp_weq
  have hAdj_π₀_bij : Function.Bijective (mapπ₀ (compAdjMappingSpaceIso p_top P E.val).hom) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨mapπ₀ (compAdjMappingSpaceIso p_top P E.val).inv, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := π₀.mk_surjective x
      rw [mapπ₀_mk, mapπ₀_mk]
      change π₀.mk (((compAdjMappingSpaceIso p_top P E.val).hom ≫
        (compAdjMappingSpaceIso p_top P E.val).inv).app (op ⦋0⦌) x) = π₀.mk x
      rw [Iso.hom_inv_id]; rfl
    · obtain ⟨y, rfl⟩ := π₀.mk_surjective y
      rw [mapπ₀_mk, mapπ₀_mk]
      change π₀.mk (((compAdjMappingSpaceIso p_top P E.val).inv ≫
        (compAdjMappingSpaceIso p_top P E.val).hom).app (op ⦋0⦌) y) = π₀.mk y
      rw [Iso.inv_hom_id]; rfl
  -- Step D: Commutativity of the comparison square via `baseChangeComparison_homEquiv`.
  have hComm : ∀ (f : ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E)
      (α : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif),
      mapπ₀ (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} α).app (op ⦋0⦌) PUnit.unit)) =
      mapπ₀ (compAdjMappingSpaceIso p_top P E.val).hom
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f).app (op ⦋0⦌) PUnit.unit)) →
      homMk (pullbackSheafEdge p q_Y) ≫
        (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map (leftMap f) =
      rightFromBif α := by
    intro f α hπ
    let f_over : realQStarP ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
    let f_adj : P ⟶ qStarSgE :=
      ((pullbackPresheafAdjunction p_top).comp (relativeRealizationAdjunction (TopCat.of X) B_X)).homEquiv
        P E.val f_over
    have hqStar_term : Fibration (terminal.from qStarSgE) := (isFibrant_iff qStarSgE).1 hqStarSgE_fib
    have sq1 : CommSq f_adj i_P (terminal.from qStarSgE) (terminal.from P_fib) :=
      ⟨Subsingleton.elim _ _⟩
    have hPfib_init : Cofibration (initial.to P_fib) := (isCofibrant_iff P_fib).1 hPfib_cof
    have sq2 : CommSq (initial.to Q_E) (initial.to P_fib) p_E sq1.lift := ⟨Subsingleton.elim _ _⟩
    let β_nat : P_fib ⟶ Q_E := sq2.lift
    have hβ_fac : i_P ≫ β_nat ≫ p_E = f_adj := by rw [sq2.fac_right, sq1.fac_left]
    let β : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif :=
      ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} β_nat)
    have hαβ : rightFromBif α = rightFromBif β := by
      rw [hRight_eq_iff]
      apply hMap_π₀_bij.1
      rw [hπ, show ForgetEnrichment.homTo SSet.{u} f = eHomEquiv SSet.{u} f_over from
        (Equiv.apply_symm_apply _ _).symm,
        show ForgetEnrichment.homTo SSet.{u} β = eHomEquiv SSet.{u} β_nat from rfl,
        mapπ₀_mk, mapπ₀_mk]
      congr 1
      have hL := compAdjMappingSpaceIso_zero p_top P E.val f_over
      have hR : (eHomEquiv SSet.{u} (C := B_Yᵒᵖ ⥤ SSet.{u})).symm
          ((SSet.unitHomEquiv (P ⟶[SSet.{u}] qStarSgE)).symm
            (((simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E).app
              (op ⦋0⦌)) ((eHomEquiv SSet.{u} β_nat).app (op ⦋0⦌) PUnit.unit))) = i_P ≫ β_nat ≫ p_E := by
        apply NatTrans.ext; funext U; ext d x; rfl
      have heq := hL.trans (hβ_fac.symm.trans hR.symm)
      have := congrArg (fun φ ↦ (SSet.unitHomEquiv (P ⟶[SSet.{u}] qStarSgE)) (eHomEquiv SSet.{u} φ)) heq
      dsimp only [qStarSgE, Sg_X_E, B_X, B_Y] at this ⊢
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this
    rw [hαβ]
    apply (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map_injective
    dsimp only [rightFromBif]
    rw [Functor.map_preimage, Functor.map_comp,
      show pullbackSheafEdge p q_Y = (exists_pullbackSheafEdge p q_Y).choose from rfl,
      (exists_pullbackSheafEdge p q_Y).choose_spec]
    suffices hCore :
        homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q_Y)
            (fun U ↦ relativeSingularBasisPresheaf_kan q_X _) (singPullbackNatTrans p_top q_Y)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk
              (sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous p q_X))).symm ≫
          (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map
            ((mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map (leftMap f)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)) =
        eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_Y)).map (homMk (simplicialNerveEdge β)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) ≫
          homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E) by
      have h' := congrArg (fun φ ↦
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_Y))) ≫
          inv (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_Y) w_P)) ≫
          φ ≫ eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)).symm) hCore
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id] using h'
    have hRHS : eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_Y)).map (homMk (simplicialNerveEdge β)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_Y) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) =
        homMk (strictKanArrowEdge hPfib_kan hQE_kan β_nat) := by
      have hedge := bivariate_toFunSpaces_simplicialNerveEdge (projectivePresheafBivariateData B_Y) β
      exact eqToHom_mapHomotopyCategory_homMk_eq (strictPresheafNerveComparison B_Y)
        (hRectObj P_fibBif hPfib_kan) (hRectObj Q_EBif hQE_kan) (simplicialNerveEdge β)
        (strictKanArrowEdge hPfib_kan hQE_kan β_nat) (hedge.trans (by congr 1))
    rw [reassoc_of% hRHS, homMk_strictKanArrowEdge_comp]
    let preP := (pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp p_top)))).app spaces.{u}
    have hDir : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map
        ((mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map (leftMap f)) =
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          ((congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sheafToBasisPresheaf_directImage_continuous p) (op ⦋0⦌)) _)).trans
            ((mapHomotopyCategory_obj_mk preP _).symm.trans
              (congrArg (mapHomotopyCategory preP).obj
                (mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).symm)))) ≫
        (mapHomotopyCategory preP).map
          ((mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).map (leftMap f)) ≫
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          ((congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sheafToBasisPresheaf_directImage_continuous p) (op ⦋0⦌)) _)).trans
            ((mapHomotopyCategory_obj_mk preP _).symm.trans
              (congrArg (mapHomotopyCategory preP).obj
                (mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).symm)))).symm := by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map]
      have h := CategoryTheory.Functor.congr_hom
        (congrArg mapHomotopyCategory (sheafToBasisPresheaf_directImage_continuous p)) (leftMap f)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
    rw [hDir]
    let fSing : relativeSingularBasisPresheaf B_X realQStarP ⟶ Sg_X_E :=
      Functor.whiskerLeft (RelativeRealization.inclusion B_X).op
        ((relativeSingularPresheafFunctor (TopCat.of X)).map f_over)
    have hPreEq := congrArg (mapHomotopyCategory preP).map (hLeft_basis f)
    have hvPre : ∀ {F : B_Xᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex),
        preP.app (op ⦋0⦌) (strictKanDiagramVertex F hF) =
          strictKanDiagramVertex ((pushforwardPresheaf p_top).obj F)
            (fun c ↦ hF ((openFσPreimageOp p_top).obj c)) := by
      intro F hF
      dsimp only [preP, strictKanDiagramVertex]
      rw [functionSpaceVertexEquiv_pre, strictKanDiagramNerve_restrict]
      congr 1
    have hPreArrow : ∀ {F₁ F₂ : B_Xᵒᵖ ⥤ SSet.{u}} (h₁ : ∀ c, (F₁.obj c).KanComplex)
        (h₂ : ∀ c, (F₂.obj c).KanComplex) (τ : F₁ ⟶ F₂),
        (mapHomotopyCategory preP).map (homMk (strictKanArrowEdge h₁ h₂ τ)) =
          eqToHom ((mapHomotopyCategory_obj_mk preP _).trans (congrArg HomotopyCategory.mk (hvPre h₁))) ≫
          homMk (strictKanArrowEdge (fun c ↦ h₁ ((openFσPreimageOp p_top).obj c))
            (fun c ↦ h₂ ((openFσPreimageOp p_top).obj c))
            ((pushforwardPresheaf p_top).map τ)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk preP _).trans (congrArg HomotopyCategory.mk (hvPre h₂))).symm := by
      intro F₁ F₂ h₁ h₂ τ
      have hedge := strictKanArrowEdge_precomp (openFσPreimageOp p_top) h₁ h₂ τ
      have h0 := eqToHom_mapHomotopyCategory_homMk_eq preP (hvPre h₁) (hvPre h₂)
        (strictKanArrowEdge h₁ h₂ τ)
        (strictKanArrowEdge (fun c ↦ h₁ ((openFσPreimageOp p_top).obj c))
          (fun c ↦ h₂ ((openFσPreimageOp p_top).obj c)) ((pushforwardPresheaf p_top).map τ)) hedge
      have h1 := congrArg (fun φ ↦
        eqToHom ((mapHomotopyCategory_obj_mk preP _).trans (congrArg HomotopyCategory.mk (hvPre h₁))) ≫
          φ ≫
        eqToHom ((mapHomotopyCategory_obj_mk preP _).trans (congrArg HomotopyCategory.mk (hvPre h₂))).symm) h0
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h1
    let unitComp : P ⟶ (pushforwardPresheaf p_top).obj
        (relativeSingularBasisPresheaf B_X realQStarP) :=
      ((pullbackPresheafAdjunction p_top).comp
        (relativeRealizationAdjunction (TopCat.of X) B_X)).unit.app P
    have hBaseChangeEq : unitComp ≫ (pushforwardPresheaf p_top).map ηSing =
        unit_P ≫ singPullbackNatTrans p_top q_Y := by
      have hbc := baseChangeComparison_homEquiv p_top P
      rw [((pullbackPresheafAdjunction p_top).comp
        (relativeRealizationAdjunction (TopCat.of X) B_X)).homEquiv_unit] at hbc
      exact hbc
    have hFAdjEq : unitComp ≫ (pushforwardPresheaf p_top).map fSing = f_adj :=
      (((pullbackPresheafAdjunction p_top).comp
        (relativeRealizationAdjunction (TopCat.of X) B_X)).homEquiv_unit P E.val f_over).symm
    have hRealSg_fib : IsFibrant ((pushforwardPresheaf p_top).obj
        (relativeSingularBasisPresheaf B_X realQStarP)) :=
      (isProjectivelyFibrant_iff_kanValues' _).2
        (fun U ↦ relativeSingularBasisPresheaf_kan realQStarP _)
    have hRealSg_term : Fibration (terminal.from ((pushforwardPresheaf p_top).obj
        (relativeSingularBasisPresheaf B_X realQStarP))) :=
      (isFibrant_iff _).1 hRealSg_fib
    have sq_uC : CommSq unitComp i_P (terminal.from _) (terminal.from P_fib) :=
      ⟨Subsingleton.elim _ _⟩
    let w_uC : P_fib ⟶ (pushforwardPresheaf p_top).obj
        (relativeSingularBasisPresheaf B_X realQStarP) := sq_uC.lift
    have hiP_wuC : i_P ≫ w_uC = unitComp := sq_uC.fac_left
    have hEqA : homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan q_X _)
          (w_P ≫ singPullbackNatTrans p_top q_Y)) =
        homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan q_X _)
          (w_uC ≫ (pushforwardPresheaf p_top).map ηSing)) :=
      homMk_strictKanArrowEdge_eq_of_precomp_trivialCofibration i_P hPfib_kan _ _ _ (by
        rw [← Category.assoc, hiPwP, ← Category.assoc, hiP_wuC, hBaseChangeEq])
    have hEqB : homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
          (w_uC ≫ (pushforwardPresheaf p_top).map fSing)) =
        homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
          (β_nat ≫ p_E)) :=
      homMk_strictKanArrowEdge_eq_of_precomp_trivialCofibration i_P hPfib_kan _ _ _ (by
        rw [← Category.assoc, hiP_wuC, hFAdjEq, hβ_fac])
    rw [← Category.assoc (homMk (strictKanArrowEdge hPfib_kan _ w_P)),
      homMk_strictKanArrowEdge_comp, hEqA, ← homMk_strictKanArrowEdge_comp,
      ← hEqB, ← homMk_strictKanArrowEdge_comp, Category.assoc]
    congr 1
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      hPreArrow (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan E.val) fSing] at hPreEq
    have hη_basis : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).map ηShvIso.hom =
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
            (relativeSingularBasisPresheaf_kan q_X) ηSing) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of X)) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_X))).symm :=
      Functor.map_preimage _ _
    rw [hη_basis, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      hPreArrow (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan q_X) ηSing] at hPreEq
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc] at hPreEq
    have hclean := congrArg (fun φ ↦
      eqToHom ((mapHomotopyCategory_obj_mk preP _).trans
        (congrArg HomotopyCategory.mk (hvPre (relativeSingularBasisPresheaf_kan realQStarP)))).symm ≫
      φ ≫
      eqToHom ((mapHomotopyCategory_obj_mk preP _).trans
        (congrArg HomotopyCategory.mk (hvPre (relativeSingularBasisPresheaf_kan E.val))))) hPreEq
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hclean
  constructor
  · intro g₁ g₂ hEq
    obtain ⟨f₁, rfl⟩ := hLeft_surj g₁
    obtain ⟨f₂, rfl⟩ := hLeft_surj g₂
    obtain ⟨c₁, hc₁⟩ := hMap_π₀_bij.2 (mapπ₀ (compAdjMappingSpaceIso p_top P E.val).hom
      (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₁).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨c₂, hc₂⟩ := hMap_π₀_bij.2 (mapπ₀ (compAdjMappingSpaceIso p_top P E.val).hom
      (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₂).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨a₁, ha₁⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) c₁
    obtain ⟨a₂, ha₂⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) c₂
    rw [← ha₁] at hc₁
    rw [← ha₂] at hc₂
    have heq₁ := hComm f₁ a₁ hc₁
    have heq₂ := hComm f₂ a₂ hc₂
    dsimp only at hEq
    rw [heq₁, heq₂] at hEq
    have ha_eq := (hRight_eq_iff a₁ a₂).1 hEq
    have hf_eq := hAdj_π₀_bij.1 (hc₁.symm.trans ((congrArg _ ha_eq).trans hc₂))
    exact (hLeft_eq_iff f₁ f₂).2 hf_eq
  · intro h
    obtain ⟨a, rfl⟩ := hRight_surj h
    obtain ⟨cf, hcf⟩ := hAdj_π₀_bij.2
      (mapπ₀ (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} a).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨f, hf⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} realQStarPBif) (ForgetEnrichment.of SSet.{u} E) cf
    rw [← hf] at hcf
    exact ⟨leftMap f, hComm f a hcf.symm⟩

/-- Universal-arrow characterization of `pullbackSheafEdge` for arbitrary `H ∈ Shv(ULift X)`. -/
private theorem isUniversal_pullbackSheafEdge (p : C(X, Y))
    (P : (paracompactOpens (TopCat.of Y))ᵒᵖ ⥤ SSet.{u})
    [hPcof : letI := projectiveKanQuillenModelCategory (paracompactOpens (TopCat.of Y))ᵒᵖ
             IsCofibrant P]
    (hPunit : letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
              letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens (TopCat.of Y))
              ∀ U : (paracompactOpens (TopCat.of Y))ᵒᵖ,
                simplicialGeometricWeakEquivalences
                  (((relativeRealizationAdjunction (TopCat.of Y)
                      (paracompactOpens (TopCat.of Y))).unit.app P).app U))
    (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk
        (relativeSingularSheaf (X := TopCat.of X)
          ((pullbackOver (TopCat.ofHom p)).obj
            ((relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P))) ⟶
        HomotopyCategory.mk H ↦
      homMk (pullbackSheafEdge p
          ((relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P)) ≫
        (mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})).map g) := by
  let p_ulift : C(ULift.{u + 1} X, ULift.{u + 1} Y) := uliftContinuousMap.{u, u + 1} p
  let q_Y := (relativeRealizationFunctor (TopCat.of Y) (paracompactOpens (TopCat.of Y))).obj P
  let B_X := paracompactOpens (TopCat.of X)
  let := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of X)
  let := spacesOverBaseModelCategory (TopCat.of X) B_X
  let := forgetEnrichmentModelCategory (Over (TopCat.of X))
  have hEqX := (isCategoricalEquivalence_singSheafFunctor_of_paracompact
    (TopCat.of X)).isEquivalence_mapHomotopyCategory
  obtain ⟨vE, ⟨eH⟩⟩ := hEqX.essSurj.mem_essImage (HomotopyCategory.mk H)
  induction vE using HomotopyCategory.rec with
  | mk vE =>
    let E : BifibrantCategory (Over (TopCat.of X)) :=
      ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ vE)
    have hSingEq : (sheafToBasisPresheaf (TopCat.of X)).app (op ⦋0⦌)
        ((singSheafFunctor (TopCat.of X)).app (op ⦋0⦌) vE) =
        (sheafToBasisPresheaf (TopCat.of X)).app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of X) E.val) := by
      rw [sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of X)]
      have hvE : vE = (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} E) :=
        (Equiv.symm_apply_apply _ vE).symm
      change ((paracompactNerveReindexIso (TopCat.of X)).inv.app (op ⦋0⦌)
        (((paracompactBasisSheaves (TopCat.of X)).ι.app (op ⦋0⦌)
          ((singSheafFunctor (TopCat.of X) ≫ paracompactSheafBasisRestriction (TopCat.of X)).app
            (op ⦋0⦌) vE)))) = _
      rw [singSheafFunctor_comp_restriction]
      have hcancel : ∀ x, (paracompactNerveReindexIso (TopCat.of X)).inv.app (op ⦋0⦌)
          ((paracompactNerveReindex (TopCat.of X)).app (op ⦋0⦌) x) = x := fun x ↦ by
        change ((paracompactNerveReindexIso (TopCat.of X)).hom ≫
          (paracompactNerveReindexIso (TopCat.of X)).inv).app (op ⦋0⦌) x = x
        rw [Iso.hom_inv_id]; rfl
      change (paracompactNerveReindexIso (TopCat.of X)).inv.app (op ⦋0⦌)
        ((paracompactNerveReindex (TopCat.of X)).app (op ⦋0⦌)
          ((singPresheafFunctor (TopCat.of X) B_X).app (op ⦋0⦌) vE)) = _
      rw [hcancel, hvE]
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply]
      exact (relativeSingularBivariateData (TopCat.of X) B_X).toFunSpaces_vertex E
    have hffX := sheafToBasisPresheaf_fullyFaithful (TopCat.of X)
    have : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).Full := hffX.1
    have : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X))).Faithful := hffX.2
    let eSing : HomotopyCategory.mk ((singSheafFunctor (TopCat.of X)).app (op ⦋0⦌) vE) ≅
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) E.val) :=
      Functor.preimageIso (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of X)))
        (eqToIso (congrArg HomotopyCategory.mk hSingEq))
    let e : HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) E.val) ≅
        HomotopyCategory.mk H := eSing.symm ≪≫ eH
    have hbij := isUniversal_pullbackSheafEdge_bifibrant p P hPunit E
    have hcomp_eq : (fun g : HomotopyCategory.mk
          (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q_Y)) ⟶
          HomotopyCategory.mk H ↦
        homMk (pullbackSheafEdge p q_Y) ≫
          (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map g) =
        (fun ψ ↦ ψ ≫ (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map e.hom) ∘
        (fun g : HomotopyCategory.mk
            (relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj q_Y)) ⟶
            HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of X) E.val) ↦
          homMk (pullbackSheafEdge p q_Y) ≫
            (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map g) ∘
        (fun g ↦ g ≫ e.inv) := by
      funext g
      dsimp only [Function.comp_apply]
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomp_eq]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp hbij ?_)
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ (mapHomotopyCategory _).map e.inv) h,
        fun b ↦ ⟨b ≫ (mapHomotopyCategory _).map e.inv, by
          dsimp only
          rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ e.hom) h,
        fun b ↦ ⟨b ≫ e.hom, by simp⟩⟩

/-- Evaluating `pullbackSheafEdge p q` at an open `F_σ` subset `U ⊆ Y` is an isomorphism in
`Ho(𝒮)` if and only if `pullbackSlicePrecomp p U q` is a weak homotopy equivalence. -/
private theorem isIso_pullbackSheafEdge_eval_iff (p : C(X, Y)) (q : Over (TopCat.of Y))
    (U : Opens Y) (hU : (U : Set Y) ∈ paracompactOpenBasis Y) :
    IsIso (homMk ((pullbackSheafEdge p q).map (sheafEvaluation spaces.{u} (uliftOpens U)))) ↔
      simplicialGeometricWeakEquivalences (pullbackSlicePrecomp p U q) := by
  let p_top : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom p
  let U₀ : paracompactOpens (TopCat.of Y) := ⟨U, hU⟩
  let ev := evalAtVertex (liftedNerveVertex (op U₀)) spaces.{u}
  have hUeq : ((liftedParacompactOpensIso (TopCat.of Y)).symm U₀).1 = uliftOpens U := rfl
  have hev_eq : sheafToBasisPresheaf (TopCat.of Y) ≫ ev =
      sheafEvaluation spaces.{u} (uliftOpens U) := by
    rw [sheafToBasisPresheaf_evalAtVertex U₀, hUeq]
  have hspec := (exists_pullbackSheafEdge p q).choose_spec
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (paracompactOpens (TopCat.of Y))ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hmap := congrArg (fun φ ↦ (mapHomotopyCategory ev).map φ) hspec
  rw [mapHomotopyCategory_comp_map, Functor.map_comp, Functor.map_comp] at hmap
  have hEv_obj (H : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      (sheafToBasisPresheaf (TopCat.of Y) ≫ ev).app (op ⦋0⦌) H =
        (sheafEvaluation spaces.{u} (uliftOpens U)).app (op ⦋0⦌) H := by
    rw [hev_eq]
  have hmap_lhs :
      (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y) ≫ ev)).map
          (homMk (pullbackSheafEdge p q)) =
        eqToHom (congrArg HomotopyCategory.mk (hEv_obj _)) ≫
          homMk ((pullbackSheafEdge p q).map (sheafEvaluation spaces.{u} (uliftOpens U))) ≫
          eqToHom (congrArg HomotopyCategory.mk (hEv_obj _)).symm := by
    have h1 : ((pullbackSheafEdge p q).map (sheafToBasisPresheaf (TopCat.of Y) ≫ ev)).edge =
        ((pullbackSheafEdge p q).map (sheafEvaluation spaces.{u} (uliftOpens U))).edge := by
      rw [Edge.map_edge, Edge.map_edge, hev_eq]
    have hkey : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
        (e' : Edge x' y'), e.edge = e'.edge →
        homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
          eqToHom (congrArg HomotopyCategory.mk hy).symm := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    exact hkey (hEv_obj _) (hEv_obj _) _ _ h1
  let fNat : (⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩ : KanCat.{u}) ⟶
      ⟨relativeSingularSet ((pullbackOver p_top).obj q) (openFσPreimage p_top U₀).1,
        relativeSingularSet_kanComplex _ _⟩ :=
    ObjectProperty.homMk ((singPullbackNatTrans p_top q).app (op U₀))
  have hSrc_ev : ev.app (op ⦋0⦌) (strictKanDiagramVertex
      (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of Y)) q)
      (relativeSingularBasisPresheaf_kan q)) =
      spaces.ofKan ⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩ := by
    change (strictKanDiagramNerve _ _).app (op ⦋0⦌) (liftedNerveVertex (op U₀)) = _
    exact strictKanDiagramNerve_vertex _ _ (op U₀)
  have hTgt_ev : ev.app (op ⦋0⦌) (strictKanDiagramVertex ((pushforwardPresheaf p_top).obj
        (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of X)) ((pullbackOver p_top).obj q)))
      (fun V ↦ relativeSingularBasisPresheaf_kan ((pullbackOver p_top).obj q) _)) =
      spaces.ofKan ⟨relativeSingularSet ((pullbackOver p_top).obj q) (openFσPreimage p_top U₀).1,
        relativeSingularSet_kanComplex _ _⟩ := by
    change (strictKanDiagramNerve _ _).app (op ⦋0⦌) (liftedNerveVertex (op U₀)) = _
    exact strictKanDiagramNerve_vertex _ _ (op U₀)
  have hmid_edge := strictKanArrowEdge_evalAtVertex (relativeSingularBasisPresheaf_kan q)
    (fun V ↦ relativeSingularBasisPresheaf_kan ((pullbackOver p_top).obj q) _)
    (singPullbackNatTrans p_top q) (op U₀)
  have hmid_hom : (mapHomotopyCategory ev).map
      (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
        (fun V ↦ relativeSingularBasisPresheaf_kan ((pullbackOver p_top).obj q) _)
        (singPullbackNatTrans p_top q))) =
      eqToHom (congrArg HomotopyCategory.mk hSrc_ev) ≫
        homMk (spacesEdgeOfHom fNat) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgt_ev).symm := by
    have hkey : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
        (e' : Edge x' y'), e.edge = e'.edge →
        homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
          eqToHom (congrArg HomotopyCategory.mk hy).symm := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    exact hkey hSrc_ev hTgt_ev _ _ hmid_edge
  have hIso_iff : IsIso (homMk ((pullbackSheafEdge p q).map
        (sheafEvaluation spaces.{u} (uliftOpens U)))) ↔
      IsIso (homMk (spacesEdgeOfHom fNat)) := by
    have hL : IsIso ((mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y) ≫ ev)).map
        (homMk (pullbackSheafEdge p q))) ↔
        IsIso (homMk ((pullbackSheafEdge p q).map (sheafEvaluation spaces.{u} (uliftOpens U)))) := by
      rw [hmap_lhs, isIso_comp_left_iff, isIso_comp_right_iff]
    have hR : IsIso ((mapHomotopyCategory ev).map (eqToHom (congrArg HomotopyCategory.mk
          (sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of Y) q))) ≫
        (mapHomotopyCategory ev).map (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
          (fun _U ↦ relativeSingularBasisPresheaf_kan ((pullbackOver p_top).obj q) _)
          (singPullbackNatTrans p_top q))) ≫
        (mapHomotopyCategory ev).map (eqToHom (congrArg HomotopyCategory.mk
          (sheafToBasisPresheaf_directImage_relativeSingularSheaf_continuous p
            ((pullbackOver p_top).obj q))).symm)) ↔
        IsIso (homMk (spacesEdgeOfHom fNat)) := by
      rw [isIso_comp_left_iff, isIso_comp_right_iff, hmid_hom,
        isIso_comp_left_iff, isIso_comp_right_iff]
    exact hL.symm.trans ((iff_of_eq (congrArg IsIso hmap)).trans hR)
  rw [hIso_iff, LocalModelStructure.isIso_homMk_spacesEdgeOfHom_iff]
  change simplicialGeometricWeakEquivalences ((singPullbackNatTrans p_top q).app (op U₀)) ↔ _
  rw [← singPullbackNatTrans_comp_iso p U hU q]
  let eIso := relativeSingularPullbackOverIso p_top (preimageOpens p U) q
  constructor
  · intro h
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h
      (simplicialGeometricWeakEquivalences.of_isIso eIso.hom)
  · intro h
    have h' := simplicialGeometricWeakEquivalences.comp_mem _ _ h
      (simplicialGeometricWeakEquivalences.of_isIso eIso.inv)
    simpa only [eIso, p_top, U₀, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'

/-- **Exact sections reduction via HTT 7.1.4.4 and 7.1.5.1.** Let `p : C(X, Y)` be a continuous
map between paracompact Hausdorff spaces, `U ⊆ Y` an open `F_σ` subset, and `F ∈ Shv(ULift Y)`.
For any cellular ordered-simplex model `D` presenting `F` (which always exists by
`exists_orderedSupportData_of_sheaf`), the adjunction unit `F ⟶ p_* p^* F` is an equivalence on
sections over `U` if and only if `pullbackSlicePrecomp p U D.obj` is a weak homotopy equivalence
of Kan complexes. -/
theorem isSectionsEquivalence_iff_simplicialGeometricWeakEquivalences_pullbackSlicePrecomp
    (p : C(X, Y)) (U : Opens Y) (hU : (U : Set Y) ∈ paracompactOpenBasis Y)
    (F : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    [hDcof : letI := projectiveKanQuillenModelCategory (paracompactOpens (TopCat.of Y))ᵒᵖ
             IsCofibrant D.presheaf]
    (hDunit : letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
              letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens (TopCat.of Y))
              ∀ W : (paracompactOpens (TopCat.of Y))ᵒᵖ,
                simplicialGeometricWeakEquivalences
                  (((relativeRealizationAdjunction (TopCat.of Y)
                      (paracompactOpens (TopCat.of Y))).unit.app D.presheaf).app W))
    (eF : HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) D.obj) ≅
      HomotopyCategory.mk F) :
    IsSectionsEquivalence p U F ↔
      simplicialGeometricWeakEquivalences (pullbackSlicePrecomp p U D.obj) := by
  let p_ulift := uliftContinuousMap.{u, u + 1} p
  let ev := sheafEvaluation spaces.{u} (uliftOpens U)
  have hForUnit : ∀ (η : AdjunctionUnitTransformation (sheafPullback p_ulift)
        (sheafDirectImage p_ulift spaces.{u})) (hη : η.IsUnit),
      IsIso (homMk ((η.component F).map ev)) ↔
        simplicialGeometricWeakEquivalences (pullbackSlicePrecomp p U D.obj) := by
    intro η hη
    let adj := ordinaryAdjunction η hη
    have hu : ∀ H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        Function.Bijective (fun g : HomotopyCategory.mk ((sheafPullback p_ulift).app (op ⦋0⦌) F) ⟶
            HomotopyCategory.mk H ↦
          homMk (η.component F) ≫
            (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map g) :=
      isUniversal_of_adjunctionUnit p_ulift adj F (η.component F)
        (ordinaryAdjunction_unit_app η hη F).symm
    let ρ := pullbackSheafEdge p D.obj
    have hρ_univ := isUniversal_pullbackSheafEdge p D.presheaf hDunit
    let G := (sheafPullback p_ulift).app (op ⦋0⦌) F
    let G' := relativeSingularSheaf (X := TopCat.of X) ((pullbackOver (TopCat.ofHom p)).obj D.obj)
    obtain ⟨g_hom, hg_hom⟩ := (hu G').2 (eF.inv ≫ homMk ρ)
    obtain ⟨g_inv, hg_inv⟩ := (hρ_univ G).2 (eF.hom ≫ homMk (η.component F))
    dsimp only at hg_hom hg_inv
    have hIsoG : IsIso g_hom := by
      refine ⟨g_inv, ?_, ?_⟩
      · apply (hu G).1
        dsimp only
        rw [Functor.map_comp, ← Category.assoc, hg_hom, Category.assoc]
        change eF.inv ≫ homMk (pullbackSheafEdge p
            ((relativeRealizationFunctor (TopCat.of Y)
              (paracompactOpens (TopCat.of Y))).obj D.presheaf)) ≫ _ = _
        rw [hg_inv, Iso.inv_hom_id_assoc]
        have hid : (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map
            (𝟙 (HomotopyCategory.mk G)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
        rw [hid]
        exact (Category.comp_id _).symm
      · apply (hρ_univ G').1
        dsimp only
        rw [Functor.map_comp, ← Category.assoc, hg_inv, Category.assoc, hg_hom,
          Iso.hom_inv_id_assoc]
        have hid : (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map
            (𝟙 (HomotopyCategory.mk G')) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
        rw [hid]
        exact (Category.comp_id _).symm
    have hTri : eF.hom ≫ homMk (η.component F) ≫
        (mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map g_hom = homMk ρ := by
      rw [hg_hom, Iso.hom_inv_id_assoc]
    have hMapTri := congrArg (mapHomotopyCategory ev).map hTri
    rw [Functor.map_comp, Functor.map_comp] at hMapTri
    have : IsIso ((mapHomotopyCategory ev).map eF.hom) := inferInstance
    have : IsIso ((mapHomotopyCategory ev).map
        ((mapHomotopyCategory (sheafDirectImage p_ulift spaces.{u})).map g_hom)) := inferInstance
    have hIsoEq : IsIso ((mapHomotopyCategory ev).map (homMk (η.component F))) ↔
        IsIso ((mapHomotopyCategory ev).map (homMk ρ)) := by
      rw [← hMapTri, isIso_comp_left_iff, isIso_comp_right_iff]
    rw [← isIso_pullbackSheafEdge_eval_iff p D.obj U hU]
    exact hIsoEq
  constructor
  · intro h
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
      (sheafPullback_isLeftAdjoint p_ulift)
    exact (hForUnit η hη).1 (h η hη)
  · intro h η hη
    exact (hForUnit η hη).2 h

/-- **Sufficient criterion for `IsSectionsEquivalence` on paracompact Hausdorff spaces.**
If `pullbackSlicePrecomp p U D.obj` is a weak homotopy equivalence for every cellular
ordered-simplex datum `D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V`, then
`IsSectionsEquivalence p U F` holds for every sheaf `F ∈ Shv(ULift Y)`. -/
theorem isSectionsEquivalence_of_forall_orderedSupportData (p : C(X, Y))
    (U : Opens Y) (hU : (U : Set Y) ∈ paracompactOpenBasis Y)
    (hAll : ∀ (V : Type u) [LinearOrder V]
      (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V),
      simplicialGeometricWeakEquivalences (pullbackSlicePrecomp p U D.obj))
    (F : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsSectionsEquivalence p U F := by
  obtain ⟨V, _, D, hDcof, hDunit, ⟨eF⟩⟩ := exists_orderedSupportData_of_sheaf (X := TopCat.of Y) F
  let _ := hDcof
  exact (isSectionsEquivalence_iff_simplicialGeometricWeakEquivalences_pullbackSlicePrecomp
    p U hU F D hDunit eF).2 (hAll V D)

end GeneralUniversalPullback

end

end HigherToposTheory.ParacompactPullbackSections
