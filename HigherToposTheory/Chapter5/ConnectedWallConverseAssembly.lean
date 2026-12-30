module

public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter5.ConnectedWallFiniteStageInduction
public import HigherToposTheory.Chapter5.CoveredHomologicalWhitehead
public import HigherToposTheory.Chapter5.KanClassifyingMap
public import HigherToposTheory.Chapter5.NullCellStabilization
public import HigherToposTheory.Chapter5.OriginalTargetClassifyingMap
public import HigherToposTheory.Chapter5.SimplicialCoverWeakEquivalenceDescent
public import HigherToposTheory.Chapter5.WallCoverRelativeTriple
public import HigherToposTheory.Chapter5.WallFiniteProjectedDisks
public import HigherToposTheory.Chapter5.WallNormalizedObstruction
public import HigherToposTheory.Chapter5.WallRetargetedStageTransition

import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid
import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter5.WallPiOneDomination

/-!
# Final connected Wall converse assembly

This module derives the named inputs of `ConnectedWallFiniteStageInduction` from
the Chapter 5 Wall-finiteness infrastructure for
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
(April 2017, printed pp. 422–423):

1. **Classifying maps (`KanClassifyingMap`, `OriginalTargetClassifyingMap`):** supplies
   `α = classifyingMap X x₀`, the singular-factored classifiers `singularClassifyingMap X x₀` /
   `originalClassifyingMap X x₀` and `singularClassifyingMapKan X x₀` / `originalClassifyingMapKan X x₀`,
   the path-connected fixed-classifier bundle `exists_fixedSingularClassifier_of_kan_pathConnected`,
   and the singular-unit cover chain quasi-isomorphism `quasiIso_coverChainComplexMap_singularUnit`
   matching `SimplicialUniversalCover` and `WallRetargetedStageTransition`.
2. **Realized-to-simplicial `π₁` bridge (`FiniteFundamentalGroup`, `FundamentalGroupHomotopy`,
   `WallPiOneAssembly`):** proves `RealizedToSimplicialPiOneBridge` unconditionally and
   constructs the initial `DominatedConnectedWallStage` at degree `1`.
3. **Homological comparisons and covering descent (`WallCoverRelativeHomology`,
   `CoveredHomologicalWhitehead`, `SimplicialCoverWeakEquivalenceDescent`,
   `WallCoverHomotopyEquivalence`, `WallRelativeConeTransport`, `SimplicialCoverShortExact`):**
   identifies `homotopyCofiber (coverNormalizedChainComplexMap f α)`,
   `coverNormalizedRelative (mappingCylinderPair f) (cylProj f ≫ α)`, and
   `mappingCylinderPair (simplicialCover.map f α)` on homology, and discharges
   covering-space weak-equivalence descent unconditionally.
4. **Retargeted finite-stage step, triple propagation, projected disk selection, and
   geometric null-cell stabilization (`WallRetargetedStageTransition`,
   `WallCoverRelativeTriple`, `WallFiniteProjectedDisks`, `NullCellStabilization`):**
   assembles the dominated step transition, acyclic top-degree closure, and the master
   connected and component-wise Wall converse drivers, leaving only the unmerged terminal
   projective/stably-free algebra boundary as explicit named hypotheses.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.ConnectedWallInduction HigherToposTheory.NullCellStabilization
open HigherToposTheory.RelativeDiskAttachment HigherToposTheory.WallBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.ConnectedWallConverseAssembly

noncomputable section

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-! ### Part 1: Classifying maps, realized-to-simplicial `π₁` bridge, and covering descent -/

/-- The canonical classifying map `classifyingMap X x₀ : X ⟶ BG (π₁(X, x₀))` satisfies the
based `HomotopyCategory` `End`-map bijection required by `ConnectedWallFiniteStageInduction`. -/
theorem bijective_mapHomotopyCategory_classifyingMap
    (X : SSet.{u}) [X.KanComplex] [X.IsConnected] (x₀ : X _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory (classifyingMap X x₀)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) := by
  have hFG : Function.Bijective ((SSet.mapFundamentalGroupoid (classifyingMap X x₀)).map
      (X := SSet.FundamentalGroupoid.mk x₀) (Y := SSet.FundamentalGroupoid.mk x₀)) :=
    (Functor.FullyFaithful.ofFullyFaithful
      (SSet.mapFundamentalGroupoid (classifyingMap X x₀))).map_bijective _ _
  exact bijective_mapHomotopyCategory_of_bijective_mapFundamentalGroupoid
    (classifyingMap X x₀) x₀ hFG

theorem isConnected_singularRealization (X : SSet.{u}) [X.IsConnected] :
    (TopCat.toSSet.obj (toTop.obj X)).IsConnected :=
  singularTarget_isConnected X

/-- The fundamental group of `Sing |X|` at the image of `x₀` under the adjunction unit. -/
abbrev singularClassifierGroup (X : SSet.{u}) (x₀ : X _⦋0⦌) : Type u :=
  SimplicialHomotopyGroup (TopCat.toSSet.obj (toTop.obj X)) 1
    ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀)

instance singularClassifierGroup_group (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    Group (singularClassifierGroup X x₀) :=
  letI : (TopCat.toSSet.obj (toTop.obj X)).KanComplex := singularSet_kanComplex (toTop.obj X)
  inferInstance

/-- The canonical classifying map on `Sing |X|` supplied by `OriginalTargetClassifyingMap`,
matching the `β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G` input of
`WallRetargetedStageTransition`. -/
@[expose] def singularClassifier (X : SSet.{u}) [X.IsConnected] (x₀ : X _⦋0⦌) :
    TopCat.toSSet.obj (toTop.obj X) ⟶ BG (singularClassifierGroup X x₀) :=
  singularClassifyingMap X x₀

/-- The classifier on `X` obtained by pulling back `singularClassifier X x₀` along the
adjunction unit `sSetTopAdj.unit.app X`, matching `η ≫ β` in `WallRetargetedStageTransition`. -/
abbrev pulledBackSingularClassifier (X : SSet.{u}) [X.IsConnected] (x₀ : X _⦋0⦌) :
    X ⟶ BG (singularClassifierGroup X x₀) :=
  sSetTopAdj.unit.app X ≫ singularClassifier X x₀

/-- Pulling back `singularClassifier X x₀` along the singular-realization unit induces a
based `HomotopyCategory` `End`-map bijection on any connected Kan complex `X`. -/
theorem bijective_mapHomotopyCategory_pulledBackSingularClassifier
    (X : SSet.{u}) [X.KanComplex] [X.IsConnected] (x₀ : X _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory (pulledBackSingularClassifier X x₀)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) :=
  bijective_mapHomotopyCategory_pullbackSingularClassifier (singularClassifyingMap X x₀) x₀

/-- The realization–singular unit induces a `ℤ[G]`-linear quasi-isomorphism on normalized cover
chain complexes, upgrading `OriginalTargetClassifyingMap.quasiIso_coverChainComplexMap_singularUnit`. -/
theorem quasiIso_coverNormalizedChainComplexMap_singularUnit
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) :
    QuasiIso (coverNormalizedChainComplexMap (sSetTopAdj.unit.app X) β) := by
  let : ((toTop ⋙ TopCat.toSSet).obj X).KanComplex := singularSet_kanComplex (toTop.obj X)
  have hUnit : simplicialGeometricWeakEquivalences (sSetTopAdj.unit.app X) :=
    simplicialGeometricWeakEquivalences_unit X
  obtain ⟨e, he⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hUnit β
  rw [← he]
  exact e.quasiIso_hom

/-- The realized-to-simplicial `π₁` bridge holds unconditionally from the checked
`FiniteFundamentalGroup`, `FundamentalGroupHomotopy`, and `WallPiOneDomination` providers. -/
theorem realizedToSimplicialPiOneBridge (X : SSet.{u}) :
    RealizedToSimplicialPiOneBridge X := by
  intro K _ _ f k hf
  obtain ⟨b, ⟨p⟩⟩ := WallPiOneDomination.exists_realizedVertex_path k
  refine ⟨b, ?_⟩
  have hEnd := (bijective_mapFundamentalGroupoid_mapEnd_iff_realized f b).2
    ((fundamentalGroup_map_bijective_iff_of_path (toTop.map f).hom p).2 hf)
  exact End.homEquiv.bijective.comp (hEnd.comp End.homEquiv.symm.bijective)

/-- Unconditional covering-space weak-equivalence descent from
`SimplicialCoverWeakEquivalenceDescent.geometricWeakEquivalence_map_iff`. -/
theorem simplicialCover_weakEquivalence_descent
    {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G)
    {K : SSet.{u}} (f : K ⟶ X)
    (hCov : simplicialGeometricWeakEquivalences (simplicialCover.map f α)) :
    simplicialGeometricWeakEquivalences f :=
  (simplicialCover.geometricWeakEquivalence_map_iff f α).1 hCov

/-- Unconditional concrete initial stage at degree `1` for any compact connected Kan complex
and fundamental-group classifying map `α : X.obj ⟶ BG G`. -/
theorem exists_initialConnectedWallStage_of_isCompactObject_unconditional
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀))) :
    HasConnectedWallStage α 1 :=
  exists_initialConnectedWallStage_of_isCompactObject X hCompact α x₀ hα
    (realizedToSimplicialPiOneBridge X.obj)

/-- Unconditional concrete initial stage at degree `1` using the canonical classifying map
`classifyingMap X.obj x₀`. -/
theorem exists_initialConnectedWallStage_classifyingMap
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) :
    let : X.obj.KanComplex := X.property
    HasConnectedWallStage (classifyingMap X.obj x₀) 1 := by
  let : X.obj.KanComplex := X.property
  exact exists_initialConnectedWallStage_of_isCompactObject_unconditional X hCompact
    (classifyingMap X.obj x₀) x₀ (bijective_mapHomotopyCategory_classifyingMap X.obj x₀)

/-! ### Part 2: Homological equivalence of mapping cylinder, relative cover, and relative cone -/

/-- Vanishing of normalized group-ring relative homology of the covered mapping cylinder
is equivalent to vanishing of integral relative homology of the lifted mapping cylinder. -/
theorem isZero_coverNormalizedRelative_iff_mappingCylinderPair
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X) (α : X ⟶ BG G) (k : ℕ) :
    IsZero ((coverNormalizedRelative (mappingCylinderPair f) (cylProj f ≫ α)).homology k) ↔
      IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
        (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
  let U := forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}
  let e1 := coverNormalizedRelativeIntegralHomologyIso (mappingCylinderPair f) (cylProj f ≫ α) k
  let e2 := (SSetPair.homologyFunctor integralCoefficients.{u} k).mapIso
    (coveredMappingCylinderPairIso f α)
  let e := e1 ≪≫ e2
  constructor
  · intro h
    exact e.isZero_iff.mp (U.map_isZero h)
  · intro h
    have hU : IsZero (U.obj ((coverNormalizedRelative (mappingCylinderPair f)
        (cylProj f ≫ α)).homology k)) := e.isZero_iff.mpr h
    rw [Limits.IsZero.iff_id_eq_zero] at hU ⊢
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom hU x

/-- For a Kan target `X`, the homology of the normalized relative cover cone
`homotopyCofiber (coverNormalizedChainComplexMap f α)` is isomorphic over `ℤ[G]` to the
normalized relative cover homology of `mappingCylinderPair f`. -/
def homotopyCofiber_homologyIso_coverNormalizedRelative
    {G : Type u} [Group G] {A X : SSet.{u}} [X.KanComplex]
    (f : A ⟶ X) (α : X ⟶ BG G) (k : ℕ) :
    (homotopyCofiber (coverNormalizedChainComplexMap f α)).homology k ≅
      (coverNormalizedRelative (mappingCylinderPair f) (cylProj f ≫ α)).homology k := by
  have hProjWeak : simplicialGeometricWeakEquivalences (cylProj f) :=
    RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f
  let eProj := (exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hProjWeak α).choose
  have heProj : eProj.hom = coverNormalizedChainComplexMap (cylProj f) α :=
    (exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hProjWeak α).choose_spec
  let eCone := wallRelativeConeHomotopyEquiv
    (coverNormalizedChainComplexMap (cylLeft f) (cylProj f ≫ α)) eProj
  have hmapEq : ∀ {g : A ⟶ X} (hg : f = g),
      coverNormalizedChainComplexMap f α =
        (eqToIso (congrArg (fun h : A ⟶ X ↦ coverNormalizedChainComplex (h ≫ α)) hg)).hom ≫
          coverNormalizedChainComplexMap g α := by
    rintro _ rfl
    simp
  have hcomp : f = cylLeft f ≫ cylProj f := (cylLeft_comp_proj f).symm
  let eDom : coverNormalizedChainComplex (f ≫ α) ≅
      coverNormalizedChainComplex ((cylLeft f ≫ cylProj f) ≫ α) :=
    eqToIso (congrArg (fun h : A ⟶ X ↦ coverNormalizedChainComplex (h ≫ α)) hcomp)
  have hsq : coverNormalizedChainComplexMap f α ≫ 𝟙 (coverNormalizedChainComplex α) =
      eDom.hom ≫ (coverNormalizedChainComplexMap (cylLeft f) (cylProj f ≫ α) ≫ eProj.hom) := by
    rw [Category.comp_id, heProj, ← coverNormalizedChainComplexMap_comp]
    exact hmapEq hcomp
  let qDom := wallRelativeConeMapOfHomotopy (Homotopy.ofEq hsq)
  haveI : QuasiIso qDom := quasiIso_wallRelativeConeMapOfHomotopy (Homotopy.ofEq hsq)
  haveI : IsIso (HomologicalComplex.homologyMap qDom k) :=
    (quasiIsoAt_iff_isIso_homologyMap qDom k).1 inferInstance
  haveI : QuasiIso eCone.hom := eCone.quasiIso_hom
  haveI : IsIso (HomologicalComplex.homologyMap eCone.hom k) :=
    (quasiIsoAt_iff_isIso_homologyMap eCone.hom k).1 inferInstance
  let S := ShortComplex.cokernelSequence (coverNormalizedChainComplexMap (cylLeft f) (cylProj f ≫ α))
  have hS : S.ShortExact := coverNormalizedChainComplex_shortExact (cylLeft f) (cylProj f ≫ α)
  haveI : QuasiIso (wallRelativeConeToCokernel S) := quasiIso_wallRelativeConeToCokernel S hS
  have hIsoS : IsIso (HomologicalComplex.homologyMap (wallRelativeConeToCokernel S) k) :=
    (quasiIsoAt_iff_isIso_homologyMap (wallRelativeConeToCokernel S) k).1 inferInstance
  exact asIso (HomologicalComplex.homologyMap qDom k) ≪≫
    (asIso (HomologicalComplex.homologyMap eCone.hom k)).symm ≪≫
    @asIso _ _ _ _ (HomologicalComplex.homologyMap (wallRelativeConeToCokernel S) k) hIsoS

/-- For a Kan target `X`, vanishing of `H_k(homotopyCofiber (coverNormalizedChainComplexMap f α))`
over `ℤ[G]` is equivalent to vanishing of integral relative homology of the lifted mapping
cylinder `mappingCylinderPair (simplicialCover.map f α)`. -/
theorem isZero_homotopyCofiber_iff_mappingCylinderPair
    {G : Type u} [Group G] {A X : SSet.{u}} [X.KanComplex]
    (f : A ⟶ X) (α : X ⟶ BG G) (k : ℕ) :
    IsZero ((homotopyCofiber (coverNormalizedChainComplexMap f α)).homology k) ↔
      IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
        (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) :=
  (homotopyCofiber_homologyIso_coverNormalizedRelative f α k).isZero_iff.trans
    (isZero_coverNormalizedRelative_iff_mappingCylinderPair f α k)

/-- Unconditional detection of a geometric weak equivalence `f : A ⟶ X` into a Kan target `X`
from acyclicity of the normalized relative cover cone `homotopyCofiber (coverNormalizedChainComplexMap f α)`
and simple connectivity of the two realized covers. -/
theorem simplicialGeometricWeakEquivalences_of_isZero_homotopyCofiber
    {G : Type u} [Group G] {A X : SSet.{u}} [X.KanComplex] (f : A ⟶ X) (α : X ⟶ BG G)
    (hCoverA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ k, IsZero ((homotopyCofiber (coverNormalizedChainComplexMap f α)).homology k)) :
    simplicialGeometricWeakEquivalences f := by
  refine simplicialCover_weakEquivalence_descent α f ?_
  refine coveredMap_geometricWeakEquivalence_of_isZero_groupRingHomology f α hCoverA hCoverX ?_
  intro k
  exact (homotopyCofiber_homologyIso_coverNormalizedRelative f α k).isZero_iff.mp (hZero k)

/-- Unconditional finite-model closure from any acyclic finite cover stage over `α : X ⟶ BG G`,
discharging the descent hypothesis of `ConnectedWallInduction.finiteOriginalKanModel_of_acyclicCoverStage`. -/
theorem finiteOriginalKanModel_of_acyclicCoverStage_unconditional
    {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    {K : SSet.{u}} (hK : K.Finite) (f : K ⟶ X)
    (hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hZero : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) :
    ∃ L : SSet.{u}, L.Finite ∧ ∃ g : L ⟶ X, simplicialGeometricWeakEquivalences g :=
  finiteOriginalKanModel_of_acyclicCoverStage α hCoverX
    (fun f ↦ simplicialCover_weakEquivalence_descent α f) hK f hCoverK hZero

/-! ### Part 3: Dominated stages, retargeted disk transitions, projected disks, and null cells -/

/-- A `ConnectedWallStage α d` enriched with the realized basepoint, path to `realizedVertex x₀`,
based fundamental-group bijection, and continuous homotopy section preserved by
`WallRetargetedStageTransition.exists_retargetedDiskAttachment_stage`. -/
structure DominatedConnectedWallStage {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌) (d : ℕ) extends ConnectedWallStage α d where
  basepoint : toTop.obj source
  basePath : Nonempty (Path (toTop.map map basepoint) (realizedVertex x₀))
  bijectivePiOne : Function.Bijective (FundamentalGroup.map (toTop.map map).hom basepoint)
  homotopySection : C(toTop.obj X, toTop.obj source)
  homotopySection_spec : ((toTop.map map).hom.comp homotopySection).Homotopic (ContinuousMap.id _)

/-- Existence of a dominated connected Wall finite stage of degree `d`. -/
@[expose] def HasDominatedConnectedWallStage {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌) (d : ℕ) : Prop :=
  Nonempty (DominatedConnectedWallStage α x₀ d)

/-- The actual normalized cover chains admit a finite free chain homotopy model
with zero terms in every degree at or above `N`. -/
@[expose] def HasBoundedFreeCoverModel {G : Type u} [Group G] {K : SSet.{u}}
    (γ : K ⟶ BG G) (N : ℕ) : Prop :=
  ∃ C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ,
    Nonempty (HomotopyEquiv (coverNormalizedChainComplex γ) C) ∧
    (∀ k, Module.Finite (MonoidAlgebra ℤ G) (C.X k)) ∧
    (∀ k, Module.Free (MonoidAlgebra ℤ G) (C.X k)) ∧
    ∀ k ≥ N, Subsingleton (C.X k)

/-- Increasing the cutoff preserves the given finite free model. -/
theorem HasBoundedFreeCoverModel.of_le {G : Type u} [Group G] {K : SSet.{u}}
    {γ : K ⟶ BG G} {N M : ℕ}
    (h : HasBoundedFreeCoverModel γ N) (hNM : N ≤ M) : HasBoundedFreeCoverModel γ M := by
  obtain ⟨C, e, hFinite, hFree, hBound⟩ := h
  exact ⟨C, e, hFinite, hFree, fun k hk ↦ hBound k (hNM.trans hk)⟩

/-- For the initial finite source, its actual normalized cover chains are
already a finite free model with a finite cutoff. -/
theorem exists_boundedFreeCoverModel_of_finite {G : Type u} [Group G] {K : SSet.{u}}
    [K.Finite] (γ : K ⟶ BG G) : ∃ N, HasBoundedFreeCoverModel γ N := by
  obtain ⟨N, hN⟩ := SSet.hasDimensionLT_of_finite (X := K)
  let := hN
  refine ⟨N, coverNormalizedChainComplex γ, ⟨HomotopyEquiv.refl _⟩, ?_, ?_, ?_⟩
  · intro k
    infer_instance
  · intro k
    infer_instance
  · exact coverNormalizedChainComplex_subsingleton_of_hasDimensionLT γ N

private theorem pathConnectedSpace_toTop_of_isConnected (X : SSet.{u}) [X.IsConnected] :
    PathConnectedSpace (toTop.obj X) := by
  let e := realizationComponentEquiv X
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨e (Classical.arbitrary _)⟩, e.symm.injective.subsingleton⟩

/-- **Unconditional initial dominated stage at degree `1`**: directly assembles
`WallPiOneAssembly.exists_finite_simplicialPiOneSource_of_isCompactObject`,
`FiniteFundamentalGroup.bijective_mapFundamentalGroupoid_mapEnd_iff_realized`, and
`ConnectedWallInduction.initialConnectedWallStage_of_piOneSource`. -/
theorem exists_initialDominatedConnectedWallStage_of_isCompactObject
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀))) :
    HasDominatedConnectedWallStage α x₀ 1 := by
  let : X.obj.KanComplex := X.property
  let : PathConnectedSpace (toTop.obj X.obj) := pathConnectedSpace_toTop_of_isConnected X.obj
  obtain ⟨K, hK, hKConn, f, b, hPath, hEnd, s, hs⟩ :=
    WallPiOneAssembly.exists_finite_simplicialPiOneSource_of_isCompactObject X hCompact
      (realizedVertex x₀)
  let := hK
  let := hKConn
  have hfFG : Function.Bijective ((SSet.mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk b) (Y := SSet.FundamentalGroupoid.mk b)) :=
    End.homEquiv.bijective.comp (hEnd.comp End.homEquiv.symm.bijective)
  have hfReal : Function.Bijective (FundamentalGroup.map (toTop.map f).hom (realizedVertex b)) :=
    (bijective_mapFundamentalGroupoid_mapEnd_iff_realized f b).1 hEnd
  exact ⟨{
    toConnectedWallStage := initialConnectedWallStage_of_piOneSource α x₀ hα f b hfFG
    basepoint := realizedVertex b
    basePath := hPath
    bijectivePiOne := hfReal
    homotopySection := s
    homotopySection_spec := hs }⟩

/-- **Projected disk selection on a dominated stage**: directly applies
`WallFiniteProjectedDisks.exists_projectedWallDisks` to any finite list of relative
group-ring homology classes in degree `m + 1`. -/
theorem projectedDiskClasses_of_dominatedStage
    {G : Type u} [Group G] {X : SSet.{u}} {α : X ⟶ BG G} {x₀ : X _⦋0⦌} {m : ℕ} (hm : 0 < m)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (S : DominatedConnectedWallStage α x₀ m)
    {r : ℕ} (classes : Fin r → (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G))
      AddCommGrpCat.{u}).obj ((liftedCylinderRelativeChains S.map α).homology (m + 1))) :
    ∃ lift : Fin r → RealizedRelativeDisk (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S.map α))
        (m + 1),
      ∃ disks : Fin r → RealizedRelativeDisk (Arrow.mk (toTop.map S.map)) (m + 1),
        ∀ j, (liftedCylinderRelativeHomologyIso S.map α (m + 1)).inv
              (liftedDiskClass S.map α (lift j)) = classes j ∧
          disks j = projectLiftedDisk S.map α (lift j) := by
  let : SimplyConnectedSpace (toTop.obj (simplicialCover (S.map ≫ α))) := S.simplyConnectedCover
  let : SimplyConnectedSpace (toTop.obj (simplicialCover α)) := hCoverX
  have hSource := RealizedMappingCylinder.simplyConnectedSpace_sourceSubspace (simplicialCover.map S.map α)
  have hCylSC := RealizedMappingCylinder.simplyConnectedSpace_cylinder (simplicialCover.map S.map α)
  exact exists_projectedWallDisks S.map α m hm hSource inferInstance
    (S.lowerRelativeHomotopy_cover hCoverX) classes

private theorem advanceDominatedStage_of_coneAcyclicThrough_with
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app X ≫ β)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {m : ℕ} (hm : 1 ≤ m)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ m)
    {J : Type u} [Finite J]
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (m + 1))
    (hConeZero : ∀ k ≤ m + 1,
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
        (TopCat.toSSet.map (extend disks))
        (TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k))
    (P : ∀ {K : SSet.{u}}, (K ⟶ X) → Prop)
    (hP : ∀ {K : SSet.{u}}, K.Finite →
      ∀ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ X),
        (toTop.map g).hom.Homotopic
          ((extend disks ≫ RealizedMappingCylinder.projection S.map).hom.comp e.toFun) → P g) :
    ∃ T : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ (m + 1), P T.map := by
  let : PathConnectedSpace (toTop.obj S.source) := S.pathConnected
  let : ((𝟭 SSet).obj X).KanComplex := inferInstanceAs X.KanComplex
  have : ((𝟭 SSet).obj X).IsConnected := inferInstanceAs X.IsConnected
  obtain ⟨p⟩ := S.basePath
  obtain ⟨K, hK, hKConn, e, g, hg, hPath', hPiOne', hSec', q, hq⟩ :=
    exists_retargetedDiskAttachment_stage (X := X) (by omega : 2 ≤ m + 1) disks S.model β
      S.basepoint p S.bijectivePiOne S.homotopySection S.homotopySection_spec
  let := hK
  let := hKConn
  obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge X g (e.symm (oldIn disks S.basepoint)) hPiOne'
  have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ sSetTopAdj.unit.app X ≫ β))) :=
    simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end
      (sSetTopAdj.unit.app X ≫ β) x₀ hα g k₀ hk₀
  have hRelZero : ∀ k ≤ m + 1,
      IsZero ((mappingCylinderPair (simplicialCover.map g (sSetTopAdj.unit.app X ≫ β))).homology
        (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
    intro k hk
    have hqIso : IsIso (HomologicalComplex.homologyMap q k) :=
      (quasiIsoAt_iff_isIso_homologyMap q k).1 inferInstance
    have hConeK : IsZero ((homotopyCofiber
        (coverNormalizedChainComplexMap g (sSetTopAdj.unit.app X ≫ β))).homology k) :=
      (hConeZero k hk).of_iso (@asIso _ _ _ _ (HomologicalComplex.homologyMap q k) hqIso)
    exact (isZero_homotopyCofiber_iff_mappingCylinderPair g (sSetTopAdj.unit.app X ≫ β) k).1 hConeK
  exact ⟨{
    source := K
    finite := hK
    model := finiteCellAssembly_model_of_finite K
    pathConnected := hKConn
    map := g
    simplyConnectedCover := hCoverK
    relCoverHomologyZero := hRelZero
    basepoint := e.symm (oldIn disks S.basepoint)
    basePath := hPath'
    bijectivePiOne := hPiOne'
    homotopySection := (e.invFun.comp (oldIn disks).hom).comp S.homotopySection
    homotopySection_spec := hSec' }, hP hK e g hg⟩

/-- **Retargeted dominated stage step**: given a dominated stage `S` at degree `m ≥ 1` and a
finite family of `(m + 1)`-disks whose realized attachment cone vanishes through degree `m + 1`,
`WallRetargetedStageTransition.exists_retargetedDiskAttachment_stage` produces a dominated
connected Wall stage at degree `m + 1`. -/
theorem advanceDominatedStage_of_coneAcyclicThrough
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app X ≫ β)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {m : ℕ} (hm : 1 ≤ m)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ m)
    {J : Type u} [Finite J]
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (m + 1))
    (hConeZero : ∀ k ≤ m + 1,
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
        (TopCat.toSSet.map (extend disks))
        (TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k)) :
    HasDominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ (m + 1) := by
  obtain ⟨T, _⟩ := advanceDominatedStage_of_coneAcyclicThrough_with β x₀ hα hm S
    disks hConeZero (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
  exact ⟨T⟩

/-- **Triple-propagated dominated stage step**: combines `WallCoverRelativeTriple`
(`isZero_coverNormalizedTriple_homology_of_span`) with `advanceDominatedStage_of_coneAcyclicThrough`
(`WallRetargetedStageTransition`). Given a dominated stage `S` at degree `m ≥ 1`, a finite family
of `(m + 1)`-disks whose inner classes span the full relative group in degree `m + 1` after a
monic comparison `p`, and lower-degree vanishing of the inner and full pairs of the normalized
cover triple, advances to a dominated stage at degree `m + 1`. -/
theorem advanceDominatedStage_of_tripleSpan
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app X ≫ β)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {m : ℕ} (hm : 1 ≤ m)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ m)
    {J : Type u} [Finite J]
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (m + 1))
    {H : ModuleCat.{u} (MonoidAlgebra ℤ G)}
    (p : (cokernel (coverNormalizedChainComplexMap
      (TopCat.toSSet.map (oldIn disks) ≫ cylLeft (TopCat.toSSet.map (extend disks)))
      (cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology (m + 1) ⟶ H)
    [Mono p]
    {I : Type u}
    (classes : I → (cokernel (coverNormalizedChainComplexMap
      (TopCat.toSSet.map (oldIn disks))
      (cylLeft (TopCat.toSSet.map (extend disks)) ≫
        cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology (m + 1))
    (hspan : Submodule.span (MonoidAlgebra ℤ G)
      (Set.range (fun a ↦ p (HomologicalComplex.homologyMap
        (coverNormalizedTriple (TopCat.toSSet.map (oldIn disks))
          (cylLeft (TopCat.toSSet.map (extend disks)))
          (cylProj (TopCat.toSSet.map (extend disks)) ≫
            TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β)).f
        (m + 1) (classes a)))) = ⊤)
    (hInner : ∀ k < m + 1, IsZero ((cokernel (coverNormalizedChainComplexMap
      (TopCat.toSSet.map (oldIn disks))
      (cylLeft (TopCat.toSSet.map (extend disks)) ≫
        cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k))
    (hFull : ∀ k < m + 1, IsZero ((cokernel (coverNormalizedChainComplexMap
      (TopCat.toSSet.map (oldIn disks) ≫ cylLeft (TopCat.toSSet.map (extend disks)))
      (cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k)) :
    HasDominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ (m + 1) := by
  let : (TopCat.toSSet.obj (toTop.obj ((𝟭 SSet).obj (mappingCylinderPair S.map).right))).KanComplex :=
    singularSet_kanComplex _
  refine advanceDominatedStage_of_coneAcyclicThrough β x₀ hα hm S disks fun k hk ↦ ?_
  have hOuter : IsZero ((coverNormalizedRelative (mappingCylinderPair (TopCat.toSSet.map (extend disks)))
      (cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β)).homology k) :=
    isZero_coverNormalizedTriple_homology_of_span
      (TopCat.toSSet.map (oldIn disks)) (cylLeft (TopCat.toSSet.map (extend disks)))
      (cylProj (TopCat.toSSet.map (extend disks)) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β)
      (m + 1) p classes hspan hInner hFull k hk
  exact (homotopyCofiber_homologyIso_coverNormalizedRelative
    (TopCat.toSSet.map (extend disks))
    (TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β) k).isZero_iff.mpr hOuter

/-- **Retargeted acyclic top-degree closure**: given a dominated stage `S` at top degree `n ≥ 1`
and a finite family of `(n + 1)`-disks whose realized attachment cone is acyclic in all degrees,
produces a finite simplicial model `K ⟶ X` of the original Kan complex `X` directly from
`WallRetargetedStageTransition`, `CoveredHomologicalWhitehead`, and
`SimplicialCoverWeakEquivalenceDescent`. -/
theorem finiteOriginalKanModel_of_retargetedAcyclicAttachment
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app X ≫ β)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {n : ℕ} (hn : 1 ≤ n)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ n)
    {J : Type u} [Finite J]
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (n + 1))
    (hConeZero : ∀ k,
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
        (TopCat.toSSet.map (extend disks))
        (TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k)) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X, simplicialGeometricWeakEquivalences g := by
  let : PathConnectedSpace (toTop.obj S.source) := S.pathConnected
  let : ((𝟭 SSet).obj X).KanComplex := inferInstanceAs X.KanComplex
  have : ((𝟭 SSet).obj X).IsConnected := inferInstanceAs X.IsConnected
  obtain ⟨p⟩ := S.basePath
  obtain ⟨K, hK, hKConn, e, g, _, _, hPiOne', _, q, hq⟩ :=
    exists_retargetedDiskAttachment_stage (X := X) (by omega : 2 ≤ n + 1) disks S.model β
      S.basepoint p S.bijectivePiOne S.homotopySection S.homotopySection_spec
  let := hK
  let := hKConn
  obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge X g (e.symm (oldIn disks S.basepoint)) hPiOne'
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover (sSetTopAdj.unit.app X ≫ β))) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end
      (sSetTopAdj.unit.app X ≫ β) x₀ hα
  have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ sSetTopAdj.unit.app X ≫ β))) :=
    simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end
      (sSetTopAdj.unit.app X ≫ β) x₀ hα g k₀ hk₀
  refine ⟨K, hK, g, simplicialGeometricWeakEquivalences_of_isZero_homotopyCofiber
    g (sSetTopAdj.unit.app X ≫ β) hCoverK hCoverX fun k ↦ ?_⟩
  have hqIso : IsIso (HomologicalComplex.homologyMap q k) :=
    (quasiIsoAt_iff_isIso_homologyMap q k).1 inferInstance
  exact (hConeZero k).of_iso (@asIso _ _ _ _ (HomologicalComplex.homologyMap q k) hqIso)

/-- **Geometric null-cell stabilization of a dominated stage**: attaches a finite `J`-indexed
family of null `n`-cells at a vertex `k₀` of `S.source` via `NullCellStabilization`, yielding
a finite complex whose normalized cover chain complex splits as the direct sum of
`coverNormalizedChainComplex (S.map ≫ α)` and `freeStalk G J n` while preserving cover homology
in every degree `k ≠ n`. -/
theorem stabilizeDominatedStage_nullCells
    {G : Type u} [Group G] {X : SSet.{u}} {α : X ⟶ BG G} {x₀ : X _⦋0⦌} {n : ℕ}
    (S : DominatedConnectedWallStage α x₀ n) (k₀ : S.source _⦋0⦌) (J : Type u) [Finite J] :
    let K' := nullCellStabilization S.source k₀ n J
    let ρ : K' ⟶ S.source := retraction S.source k₀ n J
    K'.Finite ∧
      Nonempty (coverNormalizedChainComplex ((ρ ≫ S.map) ≫ α) ≅
        coverNormalizedChainComplex (S.map ≫ α) ⊞ freeStalk G J n) ∧
      (∀ k, k ≠ n → IsIso (HomologicalComplex.homologyMap
        (coverNormalizedInclusion S.source k₀ n J (S.map ≫ α)) k)) := by
  let : S.source.Finite := S.finite
  refine ⟨inferInstance, ?_, fun k hk ↦
    isIso_homologyMap_coverNormalizedInclusion S.source k₀ n J (S.map ≫ α) k hk⟩
  have heq : (retraction S.source k₀ n J ≫ S.map) ≫ α =
      retraction S.source k₀ n J ≫ (S.map ≫ α) := Category.assoc _ _ _
  exact ⟨eqToIso (congrArg coverNormalizedChainComplex heq) ≪≫
    coverNormalizedChainComplexIsoBiprod S.source k₀ n J (S.map ≫ α)⟩

/-! ### Part 4: Master connected and component-wise Wall converse assembly -/

private theorem dominatedConnectedWallStage_induction_with
    {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (P : ∀ {m}, DominatedConnectedWallStage α x₀ m → Prop)
    {d₀ d : ℕ} (hBase : ∃ S : DominatedConnectedWallStage α x₀ d₀, P S) (hd : d₀ ≤ d)
    (hStep : ∀ m, d₀ ≤ m → m < d →
      ∀ S : DominatedConnectedWallStage α x₀ m, P S →
        ∃ T : DominatedConnectedWallStage α x₀ (m + 1), P T) :
    ∃ S : DominatedConnectedWallStage α x₀ d, P S := by
  induction d, hd using Nat.le_induction with
  | base => exact hBase
  | succ m hm ih =>
    obtain ⟨S, hS⟩ := ih (fun k hkd hkm ↦ hStep k hkd (Nat.lt_succ_of_lt hkm))
    exact hStep m hm (Nat.lt_succ_self m) S hS

/-- Induction driver on `DominatedConnectedWallStage` from `d₀` to any `d ≥ d₀`. -/
theorem dominatedConnectedWallStage_induction
    {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    {d₀ d : ℕ} (hBase : HasDominatedConnectedWallStage α x₀ d₀) (hd : d₀ ≤ d)
    (hStep : ∀ m, d₀ ≤ m → m < d →
      DominatedConnectedWallStage α x₀ m → HasDominatedConnectedWallStage α x₀ (m + 1)) :
    HasDominatedConnectedWallStage α x₀ d := by
  obtain ⟨B⟩ := hBase
  obtain ⟨S, _⟩ := dominatedConnectedWallStage_induction_with α x₀ (fun _ ↦ True)
    ⟨B, trivial⟩ hd fun m hm hmd T _ ↦ by
      obtain ⟨T'⟩ := hStep m hm hmd T
      exact ⟨T', trivial⟩
  exact ⟨S⟩

/-- **Master connected Wall converse driver (provider-instantiated)**: plugs `KanClassifyingMap`
(`pulledBackSingularClassifier`), `realizedToSimplicialPiOneBridge`, and
`simplicialCover_weakEquivalence_descent` directly into
`ConnectedWallInduction.connectedWallConverse_driver`. -/
theorem connectedWallConverse_of_providers
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (n : ℕ) (hn : 0 < n)
    (hStep : ∀ m, 1 ≤ m → m < n →
      ConnectedWallStepTransition (pulledBackSingularClassifier X.obj x₀) m)
    (hFinal : ConnectedWallFinalBasisClosure (pulledBackSingularClassifier X.obj x₀) n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  exact connectedWallConverse_driver X hCompact (pulledBackSingularClassifier X.obj x₀) x₀
    (bijective_mapHomotopyCategory_pulledBackSingularClassifier X.obj x₀)
    (realizedToSimplicialPiOneBridge X.obj) n hn hStep hFinal
    (fun f ↦ simplicialCover_weakEquivalence_descent (pulledBackSingularClassifier X.obj x₀) f)

/-- Named step-attachment provider interface for the terminal assembly: at each inductive
degree `1 ≤ m < n`, supplies a finite batch of `(m + 1)`-disks killing the relative cover
cone homology through degree `m + 1`. -/
@[expose] def DominatedWallStepAttachmentProvider
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌) (m : ℕ) : Prop :=
  ∀ S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ m,
    ∃ (J : Type u) (_ : Finite J)
      (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (m + 1)),
      ∀ k ≤ m + 1,
        IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
          (TopCat.toSSet.map (extend disks))
          (TopCat.toSSet.map (RealizedMappingCylinder.projection S.map) ≫ β))).homology k)

/-- A finite terminal disk attachment over the original target whose relative
cover cone is acyclic. The stage may already include the null-cell stabilization. -/
@[expose] def AcyclicDominatedWallAttachment
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌) (n : ℕ) : Prop :=
    ∃ (S' : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ n)
      (J : Type u) (_ : Finite J)
      (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S'.map)) (n + 1)),
      ∀ k,
        IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
          (TopCat.toSSet.map (extend disks))
          (TopCat.toSSet.map (RealizedMappingCylinder.projection S'.map) ≫ β))).homology k)

/-- A terminal closure supplied for every dominated stage of a given degree. -/
@[expose] def DominatedWallTerminalClosureProvider
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌) (n : ℕ) : Prop :=
  DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ n →
    AcyclicDominatedWallAttachment β x₀ n

/-- A disk step preserves the cutoff on the actual retargeted source. This
form refers to the same finite source, map, and homotopy as the geometric
stage comparison. -/
@[expose] def DominatedWallStepSupportProvider
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌) (m N : ℕ) : Prop :=
  ∀ (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X ≫ β) x₀ m),
    HasBoundedFreeCoverModel (S.map ≫ sSetTopAdj.unit.app X ≫ β) N →
    ∀ {J : Type u} [Finite J]
      (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S.map)) (m + 1))
      {K : SSet.{u}}, K.Finite →
      ∀ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ X),
        (toTop.map g).hom.Homotopic
          ((extend disks ≫ RealizedMappingCylinder.projection S.map).hom.comp e.toFun) →
        HasBoundedFreeCoverModel (g ≫ sSetTopAdj.unit.app X ≫ β) N

/-- The connected Wall converse with the upper support carried by the
constructed stages. Choose the terminal degree after choosing the initial
finite source and the compact target's bounded projective model. The same
cutoff works throughout the finite induction, and the closing provider is
applied only to a stage with its finite free model. -/
theorem connectedWallConverse_of_boundedStages_of_fixedClassifier
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    (hWall : normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0)
    (hStep : ∀ m, 1 ≤ m → DominatedWallStepAttachmentProvider β x₀ m)
    (hSupport : ∀ m n, 1 ≤ m → m < n → DominatedWallStepSupportProvider β x₀ m (n + 1))
    (hFinal : ∀ n, 2 ≤ n →
      ∀ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ),
        HomotopyEquiv (coverNormalizedChainComplex (sSetTopAdj.unit.app X.obj ≫ β)) P →
        (∀ k, Module.Finite (MonoidAlgebra ℤ G) (P.X k)) →
        (∀ k, Module.Projective (MonoidAlgebra ℤ G) (P.X k)) →
        (∀ k ≥ n + 2, Subsingleton (P.X k)) →
        normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0 →
        ∀ (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X.obj ≫ β) x₀ n),
          HasBoundedFreeCoverModel (S.map ≫ sSetTopAdj.unit.app X.obj ≫ β) (n + 1) →
          AcyclicDominatedWallAttachment β x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  let α := sSetTopAdj.unit.app X.obj ≫ β
  have hα := bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀
  obtain ⟨S₁⟩ := exists_initialDominatedConnectedWallStage_of_isCompactObject
    X hCompact α x₀ hα
  let : S₁.source.Finite := S₁.finite
  obtain ⟨N, h₁⟩ := exists_boundedFreeCoverModel_of_finite (S₁.map ≫ α)
  obtain ⟨P, M, ⟨eP⟩, hFin, hProj, hBound⟩ :=
    exists_projective_normalizedCover_model_of_isCompactObject X hCompact α
  let n := max N (max M 2)
  have hn : 2 ≤ n := (le_max_right M 2).trans (le_max_right N (max M 2))
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  have hN : N ≤ n + 1 := (le_max_left N (max M 2)).trans (Nat.le_succ n)
  have hM : M ≤ n + 2 :=
    (le_max_left M 2).trans ((le_max_right N (max M 2)).trans (by omega))
  obtain ⟨Sn, hSn⟩ := dominatedConnectedWallStage_induction_with α x₀
    (fun S ↦ HasBoundedFreeCoverModel (S.map ≫ α) (n + 1)) ⟨S₁, h₁.of_le hN⟩ hn₁
    fun m hm hmn S hS ↦ by
      obtain ⟨J, hJ, disks, hZero⟩ := hStep m hm S
      let := hJ
      exact advanceDominatedStage_of_coneAcyclicThrough_with β x₀ hα hm S disks hZero
        (fun g ↦ HasBoundedFreeCoverModel (g ≫ α) (n + 1))
        (hSupport m n hm hmn S hS disks)
  obtain ⟨S', J, hJ, disks, hAcyclic⟩ := hFinal n hn P eP.symm hFin hProj
    (fun k hk ↦ hBound k (hM.trans hk)) hWall Sn hSn
  let := hJ
  exact finiteOriginalKanModel_of_retargetedAcyclicAttachment β x₀ hα hn₁ S' disks hAcyclic

/-- **Master connected Wall converse from dominated disk attachments for an arbitrary fixed
singular classifier**: works uniformly for any fixed singular classifying map
`β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G` inducing a fundamental-groupoid equivalence. -/
theorem connectedWallConverse_of_fixedClassifier
    {G : Type u} [Group G]
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    (n : ℕ) (hn : 0 < n)
    (hStep : ∀ m, 1 ≤ m → m < n → DominatedWallStepAttachmentProvider β x₀ m)
    (hFinal : DominatedWallTerminalClosureProvider β x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  let α := pullbackSingularClassifier β
  have hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app X.obj ≫ β)).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) :=
    bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀
  have hBase : HasDominatedConnectedWallStage α x₀ 1 :=
    exists_initialDominatedConnectedWallStage_of_isCompactObject X hCompact α x₀ hα
  obtain ⟨Sn⟩ := dominatedConnectedWallStage_induction α x₀ hBase hn fun m hm hmn S ↦ by
    obtain ⟨J, hJ, disks, hZero⟩ := hStep m hm hmn S
    let := hJ
    exact advanceDominatedStage_of_coneAcyclicThrough β x₀ hα hm S disks hZero
  obtain ⟨Sn', J, hJ, disks, hZeroAll⟩ := hFinal Sn
  let := hJ
  exact finiteOriginalKanModel_of_retargetedAcyclicAttachment β x₀ hα hn Sn' disks hZeroAll

/-- **Master connected Wall converse from dominated disk attachments**: assembles
`OriginalTargetClassifyingMap`, `KanClassifyingMap`, `WallPiOneAssembly`,
`WallRetargetedStageTransition`, `CoveredHomologicalWhitehead`, and
`SimplicialCoverWeakEquivalenceDescent` into a single connected Wall converse theorem
parameterized strictly by the remaining step-attachment and terminal-closure algebraic
providers over `singularClassifier X.obj x₀ = singularClassifyingMap X.obj x₀`. -/
theorem connectedWallConverse_of_dominatedAttachments
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (n : ℕ) (hn : 0 < n)
    (hStep : ∀ m, 1 ≤ m → m < n →
      DominatedWallStepAttachmentProvider (singularClassifier X.obj x₀) x₀ m)
    (hFinal : DominatedWallTerminalClosureProvider (singularClassifier X.obj x₀) x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g :=
  connectedWallConverse_of_fixedClassifier X hCompact x₀ (singularClassifyingMap X.obj x₀)
    n hn hStep hFinal

/-- **Master connected Wall converse over original `π₁(X, x₀)`**: specializes
`connectedWallConverse_of_fixedClassifier` to `OriginalTargetClassifyingMap.singularClassifyingMapKan`,
whose classifying group is literally `SimplicialHomotopyGroup X.obj 1 x₀`. -/
theorem connectedWallConverse_of_dominatedAttachments_kanPiOne
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (n : ℕ) (hn : 0 < n)
    (hStep : ∀ m, 1 ≤ m → m < n →
      let : X.obj.KanComplex := X.property
      DominatedWallStepAttachmentProvider (singularClassifyingMapKan X.obj x₀) x₀ m)
    (hFinal :
      let : X.obj.KanComplex := X.property
      DominatedWallTerminalClosureProvider (singularClassifyingMapKan X.obj x₀) x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  exact connectedWallConverse_of_fixedClassifier X hCompact x₀ (singularClassifyingMapKan X.obj x₀)
    n hn hStep hFinal

/-- **Path-connected Kan Wall converse via `exists_fixedSingularClassifier_of_kan_pathConnected`**:
extracts the fixed singular classifier `β : Sing |X| ⟶ BG (π₁(X, x₀))` directly from
`PathConnectedSpace |X|` without assuming `X.obj.IsConnected` separately. -/
theorem connectedWallConverse_of_kanPathConnected
    (X : KanCat.{u}) [PathConnectedSpace (toTop.obj X.obj)]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (n : ℕ) (hn : 0 < n)
    (hProviders :
      let : X.obj.KanComplex := X.property
      ∀ (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG (SimplicialHomotopyGroup X.obj 1 x₀)),
        (SSet.mapFundamentalGroupoid β).IsEquivalence →
        (∀ m, 1 ≤ m → m < n → DominatedWallStepAttachmentProvider β x₀ m) ∧
          DominatedWallTerminalClosureProvider β x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  let : X.obj.IsConnected := isConnected_of_pathConnectedSpace_realization X.obj
  obtain ⟨β, hβEq, _, _, _, _, _, _⟩ :=
    exists_fixedSingularClassifier_of_kan_pathConnected X.obj x₀
  obtain ⟨hStep, hFinal⟩ := hProviders β hβEq
  exact connectedWallConverse_of_fixedClassifier X hCompact x₀ β n hn hStep hFinal

theorem isConnected_kanComponent (X : KanCat.{u}) (c : π₀ X.obj) :
    (kanComponent X c).obj.IsConnected := by
  let : PathConnectedSpace (toTop.obj (kanComponent X c).obj) :=
    pathConnectedSpace_toTop_componentSubcomplex X.obj c
  let e := realizationComponentEquiv (kanComponent X c).obj
  exact (SSet.isConnected_iff_nonempty_unique _).2
    ⟨⟨⟨e.symm (ZerothHomotopy.mk (Classical.arbitrary _))⟩,
      fun _ ↦ e.injective.subsingleton.elim _ _⟩⟩

/-- **Component-wise Wall converse from dominated attachments**: reduces an arbitrary
(possibly disconnected or empty) compact Kan complex `X` to
`connectedWallConverse_of_dominatedAttachments` on each connected component via
`WallComponentGluing`. -/
theorem connectedWallConverse_components_of_dominatedAttachments
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hComp : ∀ c : π₀ X.obj,
      let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
      ∃ (x₀ : (kanComponent X c).obj _⦋0⦌) (n : ℕ), 0 < n ∧
        (∀ m, 1 ≤ m → m < n →
          DominatedWallStepAttachmentProvider
            (singularClassifier (kanComponent X c).obj x₀) x₀ m) ∧
        DominatedWallTerminalClosureProvider
          (singularClassifier (kanComponent X c).obj x₀) x₀ n) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  refine exists_finite_originalKan_model_of_component_models X hCompact fun c ↦ ?_
  let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
  obtain ⟨x₀, n, hn, hStep, hFinal⟩ := hComp c
  exact connectedWallConverse_of_dominatedAttachments (kanComponent X c)
    (isCompactObject_spaces_ofKan_component X hCompact c) x₀ n hn hStep hFinal

end

end HigherToposTheory.ConnectedWallConverseAssembly
