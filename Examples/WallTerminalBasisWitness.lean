module

import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.OriginalTargetClassifyingMap
import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter5.WallMappingCylinderCoverCone
import HigherToposTheory.Chapter5.WallRelativeCoverCokernelEuler
import HigherToposTheory.Chapter5.WallTerminalActualClosure
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Moving nonzero terminal basis witness on `circleKan`

Start from the infinite compact Kan replacement of the circle `circleKan.{0}` with its
infinite cyclic classifying map `α : circleKan.{0}.obj ⟶ BG (Multiplicative ℤ)` and the
exact finite circle stage `simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj`, then attach one
null `2`-cell (`J = Fin 1`) via `NullCellStabilization` / `nullStabilizedDominatedStage`.

This produces a genuinely moving, non-equivalence dominated stage `S₁` at degree `n = 2`:
1. Its relative normalized covering chains and stabilized chain complex split off the
   rank-`1` free `ℤ[ℤ]`-stalk (`coverRelativeIsoFreeStalk`,
   `coverNormalizedChainComplexIsoBiprod`).
2. Its degree-`3` relative cone homology, mapping-cylinder cokernel homology, and lifted
   cylinder relative homology are each isomorphic over `ℤ[ℤ]` to `(ModuleCat.free ℤ[ℤ]).obj (Fin 1)`,
   giving an explicit nonzero basis class moved nontrivially by the deck generator `1 ∈ ℤ`,
   and certifying `¬ simplicialGeometricWeakEquivalences S₁.map`.
3. It exercises `WallRelativeCoverCokernelEuler`, `WallMappingCylinderCoverCone`,
   `terminalCone_of_boundedModels_of_obstructionZero`,
   `exists_nullStabilizedTerminalStage_of_stablyFree`,
   `projectedDiskClasses_of_dominatedStage`, and
   `exists_terminalBasisLifts_of_boundedModels` on bounded finite-free/finite-projective models
   with an explicitly nonempty finite `ℤ[ℤ]`-basis and genuinely nonzero lifted relative
   `3`-disks.
-/

open CategoryTheory Limits Opposite SSet HomologicalComplex
open HigherToposTheory HigherToposTheory.ConnectedWallInduction
open HigherToposTheory.ConnectedWallConverseAssembly
open HigherToposTheory.NullCellStabilization
open HigherToposTheory.RelativeDiskAttachment
open HigherToposTheory.WallBoundary
open HigherToposTheory.FiniteCellAssembly
open scoped Simplicial Topology

namespace HigherToposTheory.Examples.WallTerminalBasisWitness

noncomputable section

private abbrev Deck := Multiplicative ℤ
private abbrev Ringℤ := MonoidAlgebra ℤ Deck

private def deckGen : Deck := Multiplicative.ofAdd (1 : ℤ)

private theorem deckGen_ne_one : deckGen ≠ (1 : Deck) := by
  intro h
  exact Int.one_ne_zero (congrArg Multiplicative.toAdd h)

private theorem single_deckGen_ne_one :
    (MonoidAlgebra.single deckGen (1 : ℤ) : Ringℤ) ≠ 1 := by
  intro h
  have hval := congrArg (fun x : Ringℤ ↦ x.coeff deckGen) h
  change Finsupp.single deckGen (1 : ℤ) deckGen = Finsupp.single (1 : Deck) (1 : ℤ) deckGen at hval
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne deckGen_ne_one] at hval
  exact one_ne_zero hval

private theorem circleLoop_finite : simplicialLoopCircle.{0}.Finite := by
  let p : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} :=
    coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))
  let : Epi p := epi_of_isColimit_cofork (colimit.isColimit _)
  exact SSet.finite_of_epi p

private theorem circleLoop_hasDimensionLT : simplicialLoopCircle.{0}.HasDimensionLT 2 := by
  have : (Δ[0] : SSet.{0}).HasDimensionLT 2 :=
    SSet.hasDimensionLT_of_le (Δ[0] : SSet.{0}) 1 2 (by decide)
  have : (Δ[1] : SSet.{0}).HasDimensionLT 2 := inferInstance
  refine SSet.hasDimensionLT_of_isColimit
    (colimit.isColimit (parallelPair (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))) ?_
  rintro (_ | _) <;> dsimp <;> infer_instance

private theorem circleLoop_pathConnected : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := by
  let d₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let d₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let f : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} := coequalizer.π d₀ d₁
  have hf : Epi (toTop.map f) :=
    epi_of_isColimit_cofork (isColimitOfHasCoequalizerOfPreservesColimit toTop d₀ d₁)
  let : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  exact ((TopCat.epi_iff_surjective _).1 hf).pathConnectedSpace (toTop.map f).hom.continuous

private theorem circleKan_pathConnected : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := by
  let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
  obtain ⟨g, hg⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  change IsWeakHomotopyEquivalence (toTop.map g).hom at hg
  let e := Equiv.ofBijective _ hg.1
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨Nonempty.map e inferInstance, e.symm.injective.subsingleton⟩

private theorem circleKan_isConnected : circleKan.{0}.obj.IsConnected := by
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  let e := realizationComponentEquiv circleKan.{0}.obj
  exact (SSet.isConnected_iff_nonempty_unique _).2
    ⟨⟨⟨e.symm (ZerothHomotopy.mk (Classical.arbitrary _))⟩,
      fun _ ↦ e.injective.subsingleton.elim _ _⟩⟩

private theorem circleKan_not_finite : ¬ circleKan.{0}.obj.Finite := by
  intro h
  let := circleKan.{0}.property
  exact (isEmpty_retract_circleKan_of_finite_kanComplex circleKan.{0}.obj).false (Retract.refl _)

private def circleWeakEquiv : simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj :=
  (exists_geometricWeakEquivalence_circleKan.{0}).choose

private theorem circleWeakEquiv_spec : simplicialGeometricWeakEquivalences circleWeakEquiv :=
  (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec

private def circleLoopVertex : simplicialLoopCircle.{0} _⦋0⦌ :=
  (coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private def circleKanVertex : circleKan.{0}.obj _⦋0⦌ :=
  circleWeakEquiv.app (op ⦋0⦌) circleLoopVertex

private def circleKanPiOneIso (x : toTop.obj circleKan.{0}.obj) :
    FundamentalGroup (toTop.obj circleKan.{0}.obj) x ≃* Deck := by
  have hg : IsWeakHomotopyEquivalence (toTop.map circleWeakEquiv).hom := circleWeakEquiv_spec
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
  have hCircle := isWeakHomotopyEquivalence_of_isIso realizedCircleIso.hom
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  exact
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (toTop.map circleWeakEquiv a) x).symm.trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
        ((hg.groupIso a 0).symm.trans
          ((hCircle.groupIso a 0).trans
            (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
              (AddCircle.windingNumberIso (realizedCircleIso.hom a))))))

private def circleKanEndIso :
    End (SSet.FundamentalGroupoid.mk circleKanVertex) ≃* Deck :=
  (realizedFundamentalGroupMulEquiv circleKan.{0}.obj circleKanVertex).trans
    (circleKanPiOneIso (realizedVertex circleKanVertex))

private def circleClassifier : circleKan.{0}.obj ⟶ BG Deck :=
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  originalClassifyingMapOfEndIso circleKan.{0}.obj circleKanVertex circleKanEndIso

private theorem circleClassifier_bijective :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    Function.Bijective ((mapHomotopyCategory circleClassifier).map
      (X := HomotopyCategory.mk circleKanVertex) (Y := HomotopyCategory.mk circleKanVertex)) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  exact bijective_mapHomotopyCategory_pullbackSingularClassifier
    (singularClassifyingMapOfEndIso circleKan.{0}.obj circleKanVertex circleKanEndIso)
    circleKanVertex

private theorem isZero_homotopyCofiber_of_geometric
    {A X : SSet.{0}} [X.KanComplex]
    {f : A ⟶ X} (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG Deck) (k : ℕ) :
    IsZero ((homotopyCofiber (coverNormalizedChainComplexMap f α)).homology k) := by
  refine (isZero_homotopyCofiber_iff_mappingCylinderPair f α k).2 ?_
  let R : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)
  have hQ : QuasiIso (SSet.chainComplexMap (simplicialCover.map f α) R) :=
    simplicialCover.quasiIso_chainComplexMap_of_geometric R hf α
  exact ((isZero_mappingCylinderPair_homology_iff (simplicialCover.map f α) R).2 fun m ↦
    (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap (simplicialCover.map f α) R) m).1
      inferInstance) k

private def circleExactStage :
    DominatedConnectedWallStage circleClassifier circleKanVertex 2 := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
  let e : ContinuousMap.HomotopyEquiv (toTop.obj simplicialLoopCircle.{0})
      (toTop.obj circleKan.{0}.obj) :=
    realizedWhitehead (toTop.map circleWeakEquiv) circleWeakEquiv_spec
  have heTo : e.toFun = (toTop.map circleWeakEquiv).hom :=
    realizedWhitehead_toFun (toTop.map circleWeakEquiv) circleWeakEquiv_spec
  have hPiOne : Function.Bijective (FundamentalGroup.map (toTop.map circleWeakEquiv).hom a) := by
    rw [← heTo]
    exact fundamentalGroup_map_bijective_of_homotopyEquiv e a
  have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (circleWeakEquiv ≫ circleClassifier))) := by
    obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge circleKan.{0}.obj circleWeakEquiv a hPiOne
    exact simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end circleClassifier
      circleKanVertex circleClassifier_bijective circleWeakEquiv k₀ hk₀
  have hRelZero : ∀ k ≤ 2,
      IsZero ((mappingCylinderPair (simplicialCover.map circleWeakEquiv circleClassifier)).homology
        (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k) := fun k _ ↦
    (isZero_homotopyCofiber_iff_mappingCylinderPair circleWeakEquiv circleClassifier k).1
      (isZero_homotopyCofiber_of_geometric circleWeakEquiv_spec circleClassifier k)
  exact {
    source := simplicialLoopCircle.{0}
    finite := circleLoop_finite
    model := finiteCellAssembly_model_of_finite simplicialLoopCircle.{0}
    pathConnected := circleLoop_pathConnected
    map := circleWeakEquiv
    simplyConnectedCover := hCoverK
    relCoverHomologyZero := hRelZero
    basepoint := a
    basePath := PathConnectedSpace.joined _ _
    bijectivePiOne := hPiOne
    homotopySection := e.invFun
    homotopySection_spec := by rw [← heTo]; exact e.right_inv
  }

/-- Attach one null `2`-cell (`J = Fin 1`) to the exact circle stage over `BG (Multiplicative ℤ)`
using `nullStabilizedDominatedStage`. -/
private def stabilizedStage :
    DominatedConnectedWallStage circleClassifier circleKanVertex 2 :=
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  nullStabilizedDominatedStage circleClassifier circleKanVertex circleClassifier_bijective
    (le_refl 2) circleExactStage circleLoopVertex (Fin 1)

private theorem stabilizedStage_hasDimensionLT : stabilizedStage.source.HasDimensionLT 3 := by
  let : simplicialLoopCircle.{0}.HasDimensionLT 2 := circleLoop_hasDimensionLT
  simpa [stabilizedStage, nullStabilizedDominatedStage, circleExactStage] using
    NullCellStabilization.hasDimensionLT simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1) 2

private def biprodSndIsoOfIsZero {V : Type*} [Category* V] [Preadditive V] [HasZeroObject V]
    [HasBinaryBiproducts V] {A B : V} (hA : IsZero A) : A ⊞ B ≅ B where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext'
    · exact hA.eq_of_src _ _
    · simp
  inv_hom_id := biprod.inr_snd

private def stabilizedConeDegreeThreeIso :
    (homotopyCofiber (coverNormalizedChainComplexMap stabilizedStage.map circleClassifier)).homology 3 ≅
      (ModuleCat.free Ringℤ).obj (Fin 1) :=
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  nullCellRelativeConeHomologyIso circleWeakEquiv circleClassifier circleLoopVertex 2 (Fin 1) 3 ≪≫
    wallStabilizedConeTerminalHomologyIso
      (coverNormalizedChainComplexMap circleWeakEquiv circleClassifier)
      2 ((ModuleCat.free Ringℤ).obj (Fin 1)) ≪≫
    biprodSndIsoOfIsZero
      (isZero_homotopyCofiber_of_geometric circleWeakEquiv_spec circleClassifier 3)

private def stabilizedLiftedRelativeDegreeThreeIso :
    (liftedCylinderRelativeChains stabilizedStage.map circleClassifier).homology 3 ≅
      (ModuleCat.free Ringℤ).obj (Fin 1) :=
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  (homotopyCofiber_homologyIso_coverNormalizedRelative stabilizedStage.map circleClassifier 3).symm ≪≫
    stabilizedConeDegreeThreeIso

private def stabilizedTerminalBasis :
    Module.Basis (Fin 1) Ringℤ
      ((liftedCylinderRelativeChains stabilizedStage.map circleClassifier).homology 3) :=
  (Finsupp.basisSingleOne (R := Ringℤ) (ι := Fin 1)).map
    stabilizedLiftedRelativeDegreeThreeIso.symm.toLinearEquiv

private theorem basis_apply_ne_zero {J : Type 0} {M : Type 0} [AddCommGroup M] [Module Ringℤ M]
    (b : Module.Basis J Ringℤ M) (j : J) : b j ≠ 0 := by
  intro h
  have h1 := congrArg (fun m ↦ b.repr m j) h
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h1
  exact one_ne_zero h1

private theorem basis_deckGen_smul_ne {J : Type 0} {M : Type 0} [AddCommGroup M] [Module Ringℤ M]
    (b : Module.Basis J Ringℤ M) (j : J) :
    (MonoidAlgebra.single deckGen (1 : ℤ) : Ringℤ) • b j ≠ b j := by
  intro h
  have h1 := congrArg (fun m ↦ b.repr m j) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
  exact single_deckGen_ne_one h1

private theorem stabilizedStage_not_weakEquivalence :
    ¬ simplicialGeometricWeakEquivalences stabilizedStage.map := by
  intro hEq
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  have hZero : IsZero
      ((liftedCylinderRelativeChains stabilizedStage.map circleClassifier).homology 3) :=
    (homotopyCofiber_homologyIso_coverNormalizedRelative stabilizedStage.map circleClassifier 3).isZero_iff.mp
      (isZero_homotopyCofiber_of_geometric hEq circleClassifier 3)
  have hSub := ModuleCat.subsingleton_of_isZero hZero
  exact basis_apply_ne_zero stabilizedTerminalBasis 0 (Subsingleton.elim _ _)

private theorem circleTargetModel :
    ∃ (P : ChainComplex (ModuleCat.{0} Ringℤ) ℕ)
      (_ : HomotopyEquiv (coverNormalizedChainComplex circleClassifier) P),
      (∀ i, Module.Finite Ringℤ (P.X i)) ∧
      (∀ i, Module.Projective Ringℤ (P.X i)) ∧
      (∀ i ≥ 4, Subsingleton (P.X i)) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  let : simplicialLoopCircle.{0}.HasDimensionLT 2 := circleLoop_hasDimensionLT
  obtain ⟨e, _⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric
    circleWeakEquiv_spec circleClassifier
  refine ⟨coverNormalizedChainComplex (circleWeakEquiv ≫ circleClassifier), e.symm,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i hi ↦
      coverNormalizedChainComplex_subsingleton_of_hasDimensionLT
        (circleWeakEquiv ≫ circleClassifier) 2 i (by omega)⟩

private theorem circleWallObstruction_zero :
    normalizedCoverWallObstruction circleKan.{0} isCompactObject_circleKan circleClassifier = 0 := by
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  exact normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence
    circleKan.{0} isCompactObject_circleKan circleClassifier circleWeakEquiv circleWeakEquiv_spec

/-- **Witness 1 (explicit rank-1 moving terminal basis on `circleKan.{0}` over `BG (Multiplicative ℤ)`)**:
attaching one null `2`-cell to `simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj` yields a
non-equivalence dominated stage `stabilizedStage` whose normalized covering chains split off
`freeStalk Deck (Fin 1) 2`, whose degree-`3` mapping-cylinder cover cokernel and cone homology
are stably free via `WallRelativeCoverCokernelEuler` and `terminalCone_of_boundedModels_of_obstructionZero`,
and whose explicit rank-`1` `ℤ[ℤ]`-basis lifts via `projectedDiskClasses_of_dominatedStage` to an
actual relative `3`-disk with nonzero, deck-moving homology class. -/
theorem circleKan_nullCellStabilized_terminalBasis_witness :
    ¬ circleKan.{0}.obj.Finite ∧
    ¬ simplicialGeometricWeakEquivalences stabilizedStage.map ∧
    Nonempty (coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier) ≅
      coverNormalizedChainComplex (circleWeakEquiv ≫ circleClassifier) ⊞
        freeStalk Deck (Fin 1) 2) ∧
    Nonempty (coverRelative simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1)
        (stabilizedStage.map ≫ circleClassifier) ≅ freeStalk Deck (Fin 1) 2) ∧
    Module.IsStablyFree Ringℤ
      ((cokernel (coverNormalizedChainComplexMap (mappingCylinderPair stabilizedStage.map).hom
        (cylProj stabilizedStage.map ≫ circleClassifier))).homology 3) ∧
    ((∀ k, k ≠ 3 →
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap stabilizedStage.map circleClassifier)).homology k)) ∧
      Module.Finite Ringℤ
        ((homotopyCofiber (coverNormalizedChainComplexMap stabilizedStage.map circleClassifier)).homology 3) ∧
      Module.IsStablyFree Ringℤ
        ((homotopyCofiber (coverNormalizedChainComplexMap stabilizedStage.map circleClassifier)).homology 3)) ∧
    ∃ (lift : Fin 1 → RealizedRelativeDisk
        (realizedPairArrow (simplicialCover.liftedMappingCylinderPair stabilizedStage.map circleClassifier)) 3)
      (disks : Fin 1 → RealizedRelativeDisk (Arrow.mk (toTop.map stabilizedStage.map)) 3),
      let cls : ((liftedCylinderRelativeChains stabilizedStage.map circleClassifier).homology 3) :=
        (liftedCylinderRelativeHomologyIso stabilizedStage.map circleClassifier 3).inv
          (liftedDiskClass stabilizedStage.map circleClassifier (lift 0))
      cls = stabilizedTerminalBasis 0 ∧
      cls ≠ 0 ∧
      (MonoidAlgebra.single deckGen (1 : ℤ) : Ringℤ) • cls ≠ cls ∧
      disks 0 = projectLiftedDisk stabilizedStage.map circleClassifier (lift 0) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let : stabilizedStage.source.Finite := stabilizedStage.finite
  let : stabilizedStage.source.HasDimensionLT 3 := stabilizedStage_hasDimensionLT
  obtain ⟨P, e, hPFin, hPProj, hPBound⟩ := circleTargetModel
  let := hPFin
  let := hPProj
  have hBiprod : Nonempty (coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier) ≅
      coverNormalizedChainComplex (circleWeakEquiv ≫ circleClassifier) ⊞
        freeStalk Deck (Fin 1) 2) :=
    ⟨coverNormalizedCast (extend_comp_classifyingMap simplicialLoopCircle.{0} circleLoopVertex 2
      (Fin 1) circleWeakEquiv circleClassifier) ≪≫
      coverNormalizedChainComplexIsoBiprod simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1)
        (circleWeakEquiv ≫ circleClassifier)⟩
  have hRelStalk : Nonempty (coverRelative simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1)
      (stabilizedStage.map ≫ circleClassifier) ≅ freeStalk Deck (Fin 1) 2) :=
    ⟨coverRelativeIsoFreeStalk simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1)
      (stabilizedStage.map ≫ circleClassifier)⟩
  have hExactCok (j : ℕ) (hj : j < 3) :
      (cokernel (coverNormalizedChainComplexMap (mappingCylinderPair stabilizedStage.map).hom
        (cylProj stabilizedStage.map ≫ circleClassifier))).ExactAt j := by
    rw [exactAt_iff_isZero_homology]
    apply (mappingCylinderCoverCokernelHomologyIso stabilizedStage.map circleClassifier j).isZero_iff.mpr
    exact (isZero_homotopyCofiber_iff_mappingCylinderPair stabilizedStage.map circleClassifier j).2
      (stabilizedStage.relCoverHomologyZero j (Nat.lt_succ_iff.mp hj))
  have hCokStable : Module.IsStablyFree Ringℤ
      ((cokernel (coverNormalizedChainComplexMap (mappingCylinderPair stabilizedStage.map).hom
        (cylProj stabilizedStage.map ≫ circleClassifier))).homology 3) :=
    (normalizedCoverWallObstruction_eq_zero_iff_stablyFree_mappingCylinderCoverCokernel_homology
      circleKan.{0} isCompactObject_circleKan stabilizedStage.map circleClassifier e 3
      hPBound hExactCok).mp circleWallObstruction_zero
  have hSourceBound : ∀ i ≥ 3, Subsingleton
      ((coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier)).X i) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT
      (stabilizedStage.map ≫ circleClassifier) 3
  have hConeTerminal := terminalCone_of_boundedModels_of_obstructionZero
    circleKan.{0} isCompactObject_circleKan circleClassifier circleKanVertex 2 stabilizedStage
    (𝟙 (coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier))) e
    hSourceBound hPBound circleWallObstruction_zero
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover circleClassifier)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end
      circleClassifier circleKanVertex circleClassifier_bijective
  obtain ⟨lift, disks, hLift⟩ := projectedDiskClasses_of_dominatedStage (by decide : 0 < 2)
    hCoverX stabilizedStage (fun j : Fin 1 ↦ stabilizedTerminalBasis j)
  refine ⟨circleKan_not_finite, stabilizedStage_not_weakEquivalence, hBiprod, hRelStalk,
    hCokStable, hConeTerminal, lift, disks, (hLift 0).1, ?_, ?_, (hLift 0).2⟩
  · rw [(hLift 0).1]
    exact basis_apply_ne_zero stabilizedTerminalBasis 0
  · rw [(hLift 0).1]
    exact basis_deckGen_smul_ne stabilizedTerminalBasis 0

/-- **Witness 2 (actual bounded-model terminal pipeline with provably nonempty finite basis)**:
feeds `stabilizedStage` and its bounded models into `terminalCone_of_boundedModels_of_obstructionZero`
and `exists_nullStabilizedTerminalStage_of_stablyFree` (and also exercises
`exists_terminalBasisLifts_of_boundedModels`). Because the further-stabilized stage `S'` preserves
the degree-`3` `ℤ[ℤ]`-summand of `stabilizedStage`, its finite `ℤ[ℤ]`-basis index `J` is provably
`Nonempty`, and every chosen lifted relative `3`-disk class is nonzero and moved nontrivially by
the deck generator `1 ∈ ℤ`. -/
theorem circleKan_boundedModels_nonemptyTerminalBasis_witness :
    (∃ (S' : DominatedConnectedWallStage circleClassifier circleKanVertex 2)
      (J : Type 0) (_ : Finite J) (_ : Nonempty J)
      (b : Module.Basis J Ringℤ
        ((liftedCylinderRelativeChains S'.map circleClassifier).homology 3))
      (lift : J → RealizedRelativeDisk
        (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S'.map circleClassifier)) 3),
      (∀ k, k ≠ 3 → IsZero ((liftedCylinderRelativeChains S'.map circleClassifier).homology k)) ∧
      (∀ j, (liftedCylinderRelativeHomologyIso S'.map circleClassifier 3).inv
          (liftedDiskClass S'.map circleClassifier (lift j)) = b j) ∧
      (∀ j, (liftedCylinderRelativeHomologyIso S'.map circleClassifier 3).inv
          (liftedDiskClass S'.map circleClassifier (lift j)) ≠ 0) ∧
      (∀ j, (MonoidAlgebra.single deckGen (1 : ℤ) : Ringℤ) • b j ≠ b j)) ∧
    (∃ (S'' : DominatedConnectedWallStage circleClassifier circleKanVertex 2)
      (J'' : Type 0) (_ : Finite J'')
      (b'' : Module.Basis J'' Ringℤ
        ((liftedCylinderRelativeChains S''.map circleClassifier).homology 3))
      (lift'' : J'' → RealizedRelativeDisk
        (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S''.map circleClassifier)) 3),
      (∀ k, k ≠ 3 → IsZero ((liftedCylinderRelativeChains S''.map circleClassifier).homology k)) ∧
      ∀ j, (liftedCylinderRelativeHomologyIso S''.map circleClassifier 3).inv
        (liftedDiskClass S''.map circleClassifier (lift'' j)) = b'' j) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let : stabilizedStage.source.Finite := stabilizedStage.finite
  let : stabilizedStage.source.HasDimensionLT 3 := stabilizedStage_hasDimensionLT
  obtain ⟨P, e, hPFin, hPProj, hPBound⟩ := circleTargetModel
  let := hPFin
  let := hPProj
  have hSourceBound : ∀ i ≥ 3, Subsingleton
      ((coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier)).X i) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT
      (stabilizedStage.map ≫ circleClassifier) 3
  have hReceiver := exists_terminalBasisLifts_of_boundedModels
    circleKan.{0} isCompactObject_circleKan circleClassifier circleKanVertex
    circleClassifier_bijective (le_refl 2) stabilizedStage
    (𝟙 (coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier))) e
    hSourceBound hPBound circleWallObstruction_zero
  obtain ⟨hOther, hFin, hStable⟩ := terminalCone_of_boundedModels_of_obstructionZero
    circleKan.{0} isCompactObject_circleKan circleClassifier circleKanVertex 2 stabilizedStage
    (𝟙 (coverNormalizedChainComplex (stabilizedStage.map ≫ circleClassifier))) e
    hSourceBound hPBound circleWallObstruction_zero
  let k₁ : stabilizedStage.source _⦋0⦌ :=
    (NullCellStabilization.inclusion simplicialLoopCircle.{0} circleLoopVertex 2 (Fin 1)).app
      (op ⦋0⦌) circleLoopVertex
  obtain ⟨L, hL, hOther', hFin', hFree'⟩ :=
    exists_nullStabilizedTerminalStage_of_stablyFree circleClassifier circleKanVertex
      circleClassifier_bijective (le_refl 2) stabilizedStage k₁ hOther hFin hStable
  let := hL
  let S' := nullStabilizedDominatedStage circleClassifier circleKanVertex
    circleClassifier_bijective (le_refl 2) stabilizedStage k₁ L
  let H' := (liftedCylinderRelativeChains S'.map circleClassifier).homology 3
  let : Module.Finite Ringℤ H' := hFin'
  let : Module.Free Ringℤ H' := hFree'
  let J := Module.Free.ChooseBasisIndex Ringℤ H'
  let b := Module.Free.chooseBasis Ringℤ H'
  let : Fintype J := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let index : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hNonemptyJ : Nonempty J := by
    by_contra hEmpty
    have : IsEmpty J := not_nonempty_iff.mp hEmpty
    have hSubH' : Subsingleton H' := b.repr.toEquiv.subsingleton
    let eSplit : H' ≅
        (ModuleCat.free Ringℤ).obj (Fin 1) ⊞ (ModuleCat.free Ringℤ).obj L :=
      (homotopyCofiber_homologyIso_coverNormalizedRelative S'.map circleClassifier 3).symm ≪≫
        nullCellRelativeConeHomologyIso stabilizedStage.map circleClassifier k₁ 2 L 3 ≪≫
        wallStabilizedConeTerminalHomologyIso
          (coverNormalizedChainComplexMap stabilizedStage.map circleClassifier)
          2 ((ModuleCat.free Ringℤ).obj L) ≪≫
        biprod.mapIso stabilizedConeDegreeThreeIso (Iso.refl _)
    let proj : H' ⟶ (ModuleCat.free Ringℤ).obj (Fin 1) := eSplit.hom ≫ biprod.fst
    let incl : (ModuleCat.free Ringℤ).obj (Fin 1) ⟶ H' := biprod.inl ≫ eSplit.inv
    have hRetr : incl ≫ proj = 𝟙 ((ModuleCat.free Ringℤ).obj (Fin 1)) := by
      dsimp only [incl, proj]
      rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
    let x₀ : (ModuleCat.free Ringℤ).obj (Fin 1) := Finsupp.single 0 (1 : Ringℤ)
    have hEq : proj (incl x₀) = proj 0 := congrArg proj (Subsingleton.elim (incl x₀) 0)
    rw [← ModuleCat.comp_apply, hRetr, ModuleCat.id_apply, map_zero] at hEq
    have hEval := congrArg (fun f : Fin 1 →₀ Ringℤ ↦ f 0) hEq
    simp only [x₀, Finsupp.single_eq_same] at hEval
    exact one_ne_zero hEval
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover circleClassifier)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end
      circleClassifier circleKanVertex circleClassifier_bijective
  obtain ⟨lift, _, hLift⟩ := projectedDiskClasses_of_dominatedStage (by decide : 0 < 2)
    hCoverX S' (fun j ↦ b (index j))
  refine ⟨⟨S', J, inferInstance, hNonemptyJ, b, fun j ↦ lift (index.symm j), hOther',
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ basis_deckGen_smul_ne b j⟩, hReceiver⟩
  · simpa only [Equiv.apply_symm_apply] using (hLift (index.symm j)).1
  · have hEq : (liftedCylinderRelativeHomologyIso S'.map circleClassifier 3).inv
        (liftedDiskClass S'.map circleClassifier (lift (index.symm j))) = b j := by
      simpa only [Equiv.apply_symm_apply] using (hLift (index.symm j)).1
    rw [hEq]
    exact basis_apply_ne_zero b j

end

end HigherToposTheory.Examples.WallTerminalBasisWitness
