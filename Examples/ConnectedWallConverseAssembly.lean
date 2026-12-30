module

import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter5.ConnectedWallConverseAssembly
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.OriginalTargetClassifyingMap
import HigherToposTheory.Chapter5.RealizedMappingCylinder
import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter5.WallTerminalActualClosure
import HigherToposTheory.Chapter5.WallTerminalBasisClosure
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Moving witnesses for `ConnectedWallConverseAssembly`

These witnesses use `circleKan.{0}`, the infinite compact Kan replacement of the circle
(`¬ circleKan.{0}.obj.Finite`, `π₁ ≅ ℤ`):

1. `circleKan_initialStages_witness`: exercises `exists_initialConnectedWallStage_classifyingMap`,
   `exists_initialDominatedConnectedWallStage_of_isCompactObject`,
   `projectedDiskClasses_of_dominatedStage` (in degree `2`), and
   `stabilizeDominatedStage_nullCells` (attaching `Fin 2` null `1`-cells with explicit
   `freeStalk` direct-sum splitting).
2. `circleKan_endToEnd_dominatedAttachments_witness`: exercises
   `connectedWallConverse_of_dominatedAttachments`, `connectedWallConverse_of_providers`,
   `connectedWallConverse_components_of_dominatedAttachments`,
   `isZero_homotopyCofiber_iff_mappingCylinderPair`, and
   `simplicialGeometricWeakEquivalences_of_isZero_homotopyCofiber` end-to-end on `circleKan.{0}`.
-/

open CategoryTheory Limits Opposite SSet HomologicalComplex
open HigherToposTheory HigherToposTheory.ConnectedWallInduction
open HigherToposTheory.ConnectedWallConverseAssembly
open HigherToposTheory.RelativeDiskAttachment HigherToposTheory.WallBoundary
open HigherToposTheory.FiniteCellAssembly HigherToposTheory.NullCellStabilization
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

namespace HigherToposTheory.Examples.ConnectedWallConverseAssembly

noncomputable section

private theorem circleLoop_finite : simplicialLoopCircle.{0}.Finite := by
  let p : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} :=
    coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))
  let : Epi p := epi_of_isColimit_cofork (colimit.isColimit _)
  exact SSet.finite_of_epi p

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

private theorem circleKan_piOne_nontrivial (x : toTop.obj circleKan.{0}.obj) :
    Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) x) := by
  obtain ⟨g, hg⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  change IsWeakHomotopyEquivalence (toTop.map g).hom at hg
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
  have hCircle := isWeakHomotopyEquivalence_of_isIso realizedCircleIso.hom
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  let e :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (toTop.map g a) x).symm.trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
        ((hg.groupIso a 0).symm.trans
          ((hCircle.groupIso a 0).trans
            (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
              (AddCircle.windingNumberIso (realizedCircleIso.hom a))))))
  exact e.symm.injective.nontrivial

private def circleKanVertex : circleKan.{0}.obj _⦋0⦌ :=
  let g := (exists_geometricWeakEquivalence_circleKan.{0}).choose
  let v : simplicialLoopCircle.{0} _⦋0⦌ :=
    (coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  g.app (op ⦋0⦌) v

/-- **Witness 1 (infinite compact Kan complex with nontrivial `π₁ ≅ ℤ`)**:
on `circleKan.{0}`, the assembled providers unconditionally produce both the `classifyingMap`
initial `ConnectedWallStage` and the singular-factored `DominatedConnectedWallStage` at
degree `1`, along with degree-`2` finite projected disk selection and a nontrivial `Fin 2`
geometric null-cell stabilization splitting off `freeStalk _ (Fin 2) 1`. -/
theorem circleKan_initialStages_witness :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    let x₀ := circleKanVertex
    let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
    ¬ circleKan.{0}.obj.Finite ∧
      Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) (realizedVertex x₀)) ∧
      HasConnectedWallStage (classifyingMap circleKan.{0}.obj x₀) 1 ∧
      ∃ S : DominatedConnectedWallStage α x₀ 1,
        (∀ (r : ℕ) (classes : Fin r → (forget₂ (ModuleCat.{0}
              (MonoidAlgebra ℤ (singularClassifierGroup circleKan.{0}.obj x₀)))
              AddCommGrpCat.{0}).obj ((liftedCylinderRelativeChains S.map α).homology 2)),
          ∃ lift : Fin r → RealizedRelativeDisk
              (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S.map α)) 2,
            ∃ disks : Fin r → RealizedRelativeDisk (Arrow.mk (toTop.map S.map)) 2,
              ∀ j, (liftedCylinderRelativeHomologyIso S.map α 2).inv
                    (liftedDiskClass S.map α (lift j)) = classes j ∧
                disks j = projectLiftedDisk S.map α (lift j)) ∧
        ∃ k₀ : S.source _⦋0⦌,
          let K' := nullCellStabilization S.source k₀ 1 (Fin 2)
          let ρ : K' ⟶ S.source := retraction S.source k₀ 1 (Fin 2)
          K'.Finite ∧
            Nonempty (coverNormalizedChainComplex ((ρ ≫ S.map) ≫ α) ≅
              coverNormalizedChainComplex (S.map ≫ α) ⊞
                freeStalk (singularClassifierGroup circleKan.{0}.obj x₀) (Fin 2) 1) ∧
            (∀ k, k ≠ 1 → IsIso (HomologicalComplex.homologyMap
              (coverNormalizedInclusion S.source k₀ 1 (Fin 2) (S.map ≫ α)) k)) := by
  dsimp only
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  have hα := bijective_mapHomotopyCategory_pulledBackSingularClassifier circleKan.{0}.obj x₀
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  have hStageClass : HasConnectedWallStage (classifyingMap circleKan.{0}.obj x₀) 1 :=
    exists_initialConnectedWallStage_classifyingMap circleKan.{0} isCompactObject_circleKan x₀
  obtain ⟨S⟩ := exists_initialDominatedConnectedWallStage_of_isCompactObject
    circleKan.{0} isCompactObject_circleKan α x₀ hα
  let : PathConnectedSpace (toTop.obj S.source) := S.pathConnected
  obtain ⟨k₀⟩ : Nonempty (S.source _⦋0⦌) := by
    let e := realizationComponentEquiv S.source
    obtain ⟨v, _⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk S.basepoint))
    exact ⟨v⟩
  refine ⟨circleKan_not_finite, circleKan_piOne_nontrivial (realizedVertex x₀), hStageClass, S,
    fun r classes ↦ projectedDiskClasses_of_dominatedStage Nat.zero_lt_one hCoverX S classes,
    k₀, stabilizeDominatedStage_nullCells S k₀ (Fin 2)⟩

private theorem isIso_oldIn_pempty {X Y : TopCat.{0}} {f : X ⟶ Y} {n : ℕ}
    (disks : PEmpty.{1} → RealizedRelativeDisk (Arrow.mk f) n) :
    IsIso (oldIn disks) := by
  let inv : attachment disks ⟶ X :=
    TopCat.ofHom (FiniteFamily.desc (inclusion n) (fun j ↦ (disks j).left.hom)
      (ContinuousMap.id _) PEmpty.elim (fun j _ ↦ PEmpty.elim j))
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact FiniteFamily.desc_base (inclusion n) (fun j ↦ (disks j).left.hom)
      (ContinuousMap.id _) PEmpty.elim (fun j _ ↦ PEmpty.elim j) x
  · apply pushout.hom_ext
    · rw [← Category.assoc]
      have h1 : oldIn disks ≫ inv = 𝟙 X := by
        apply ConcreteCategory.hom_ext
        intro x
        exact FiniteFamily.desc_base (inclusion n) (fun j ↦ (disks j).left.hom)
          (ContinuousMap.id _) PEmpty.elim (fun j _ ↦ PEmpty.elim j) x
      change (oldIn disks ≫ inv) ≫ oldIn disks = oldIn disks ≫ 𝟙 (attachment disks)
      rw [h1, Category.id_comp, Category.comp_id]
    · apply ConcreteCategory.hom_ext
      intro ⟨j, _⟩
      exact PEmpty.elim j

private theorem simplicialGeometricWeakEquivalences_of_postcomp {A B C : SSet.{0}}
    (f : A ⟶ B) (g : B ⟶ C)
    (hg : simplicialGeometricWeakEquivalences g)
    (hfg : simplicialGeometricWeakEquivalences (f ≫ g)) :
    simplicialGeometricWeakEquivalences f := by
  have hg' : IsWeakHomotopyEquivalence (toTop.map g).hom := hg
  have hfg' : IsWeakHomotopyEquivalence ((toTop.map g).hom.comp (toTop.map f).hom) := by
    have hcomp : toTop.map (f ≫ g) = toTop.map f ≫ toTop.map g := toTop.map_comp f g
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom at hfg
    rwa [hcomp] at hfg
  exact (hg'.comp_left_iff (toTop.map f).hom).1 hfg'

private theorem isZero_homotopyCofiber_of_geometric
    {G : Type 0} [Group G] {A X : SSet.{0}} [X.KanComplex]
    {f : A ⟶ X} (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG G) (k : ℕ) :
    IsZero ((homotopyCofiber (coverNormalizedChainComplexMap f α)).homology k) := by
  refine (isZero_homotopyCofiber_iff_mappingCylinderPair f α k).2 ?_
  let R : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)
  have hQ : QuasiIso (SSet.chainComplexMap (simplicialCover.map f α) R) :=
    simplicialCover.quasiIso_chainComplexMap_of_geometric R hf α
  exact ((isZero_mappingCylinderPair_homology_iff (simplicialCover.map f α) R).2 fun m ↦
    (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap (simplicialCover.map f α) R) m).1
      inferInstance) k

private def circleKanExactDominatedStage :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    DominatedConnectedWallStage
      (pulledBackSingularClassifier circleKan.{0}.obj circleKanVertex) circleKanVertex 1 := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  have hα := bijective_mapHomotopyCategory_pulledBackSingularClassifier circleKan.{0}.obj x₀
  let g : simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj :=
    (exists_geometricWeakEquivalence_circleKan.{0}).choose
  have hg : simplicialGeometricWeakEquivalences g :=
    (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
  let e : ContinuousMap.HomotopyEquiv (toTop.obj simplicialLoopCircle.{0})
      (toTop.obj circleKan.{0}.obj) :=
    realizedWhitehead (toTop.map g) hg
  have heTo : e.toFun = (toTop.map g).hom := realizedWhitehead_toFun (toTop.map g) hg
  have hPiOne : Function.Bijective (FundamentalGroup.map (toTop.map g).hom a) := by
    rw [← heTo]
    exact fundamentalGroup_map_bijective_of_homotopyEquiv e a
  have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) := by
    obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge circleKan.{0}.obj g a hPiOne
    exact simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x₀ hα g k₀ hk₀
  have hRelZero : ∀ k ≤ 1,
      IsZero ((mappingCylinderPair (simplicialCover.map g α)).homology
        (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k) := fun k _ ↦
    (isZero_homotopyCofiber_iff_mappingCylinderPair g α k).1
      (isZero_homotopyCofiber_of_geometric hg α k)
  exact {
    source := simplicialLoopCircle.{0}
    finite := circleLoop_finite
    model := finiteCellAssembly_model_of_finite simplicialLoopCircle.{0}
    pathConnected := circleLoop_pathConnected
    map := g
    simplyConnectedCover := hCoverK
    relCoverHomologyZero := hRelZero
    basepoint := a
    basePath := PathConnectedSpace.joined _ _
    bijectivePiOne := hPiOne
    homotopySection := e.invFun
    homotopySection_spec := by rw [← heTo]; exact e.right_inv
  }

/-- **Witness 2 (end-to-end connected & component-wise Wall converse on `circleKan.{0}`)**:
runs `connectedWallConverse_of_dominatedAttachments`, `connectedWallConverse_of_providers`,
`connectedWallConverse_components_of_dominatedAttachments`, and
`simplicialGeometricWeakEquivalences_of_isZero_homotopyCofiber` end-to-end on the infinite,
non-simply-connected compact Kan complex `circleKan.{0}` (`π₁ ≅ ℤ`). -/
theorem circleKan_endToEnd_dominatedAttachments_witness :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    (∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g) ∧
    (∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g) ∧
    (∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g) := by
  dsimp only
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let β := singularClassifier circleKan.{0}.obj x₀
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  let S₀ : DominatedConnectedWallStage α x₀ 1 := circleKanExactDominatedStage
  have hFinalDom : DominatedWallTerminalClosureProvider β x₀ 1 := by
    intro _
    let disks : PEmpty.{1} → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S₀.map)) 2 :=
      PEmpty.elim
    refine ⟨S₀, PEmpty.{1}, inferInstance, disks, fun k ↦ ?_⟩
    let : IsIso (oldIn disks) := isIso_oldIn_pempty disks
    have hCyl : IsWeakHomotopyEquivalence (realizedPairArrow (mappingCylinderPair S₀.map)).hom.hom := by
      have hg : simplicialGeometricWeakEquivalences S₀.map :=
        (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
      have hProj : simplicialGeometricWeakEquivalences (cylProj S₀.map) :=
        RealizedMappingCylinder.projection_isWeakHomotopyEquivalence S₀.map
      exact simplicialGeometricWeakEquivalences_of_postcomp
        (cylLeft S₀.map) (cylProj S₀.map) hProj (by rwa [cylLeft_comp_proj])
    have hExtTop : IsWeakHomotopyEquivalence (extend disks).hom := by
      have hExtEq : extend disks =
          inv (oldIn disks) ≫ (realizedPairArrow (mappingCylinderPair S₀.map)).hom := by
        rw [IsIso.eq_inv_comp]
        exact oldIn_comp_extend disks
      rw [hExtEq]
      exact hCyl.comp (isWeakHomotopyEquivalence_of_isIso (inv (oldIn disks)))
    have hExtSSet : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (extend disks)) :=
      (singular_map_weakEquivalence_iff (extend disks)).2 hExtTop
    let : (TopCat.toSSet.obj (toTop.obj ((𝟭 SSet).obj (mappingCylinderPair S₀.map).right))).KanComplex :=
      singularSet_kanComplex _
    exact isZero_homotopyCofiber_of_geometric hExtSSet
      (TopCat.toSSet.map (RealizedMappingCylinder.projection S₀.map) ≫ β) k
  have h1 : ∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g :=
    connectedWallConverse_of_dominatedAttachments circleKan.{0} isCompactObject_circleKan x₀ 1
      Nat.zero_lt_one (fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim) hFinalDom
  have h2 : ∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g := by
    refine connectedWallConverse_of_providers circleKan.{0} isCompactObject_circleKan x₀ 1
      Nat.zero_lt_one (fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim) ?_
    intro _ _
    refine ⟨S₀.source, S₀.finite, S₀.map, S₀.simplyConnectedCover, fun k ↦ ?_⟩
    have hg : simplicialGeometricWeakEquivalences S₀.map :=
      (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
    exact (isZero_homotopyCofiber_iff_mappingCylinderPair S₀.map α k).1
      (isZero_homotopyCofiber_of_geometric hg α k)
  have h3 : ∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g := by
    refine connectedWallConverse_components_of_dominatedAttachments circleKan.{0}
      isCompactObject_circleKan fun c ↦ ?_
    let : (kanComponent circleKan.{0} c).obj.KanComplex := (kanComponent circleKan.{0} c).property
    let : (kanComponent circleKan.{0} c).obj.IsConnected := isConnected_kanComponent circleKan.{0} c
    let d : (∐ fun i : π₀ circleKan.{0}.obj ↦
        (componentSubcomplex (X := circleKan.{0}.obj) (· = i) : SSet.{0})) ⟶
        (componentSubcomplex (X := circleKan.{0}.obj) (· = c) : SSet.{0}) :=
      Sigma.desc fun i ↦ eqToHom (by rw [Subsingleton.elim i c])
    let rComp : circleKan.{0}.obj ⟶
        (componentSubcomplex (X := circleKan.{0}.obj) (· = c) : SSet.{0}) :=
      (componentSubcomplexCoproductIso circleKan.{0}.obj).inv ≫ d
    let eCompSub : (componentSubcomplex (X := circleKan.{0}.obj) (· = c) : SSet.{0}) ≅
        circleKan.{0}.obj :=
      { hom := (componentSubcomplex (X := circleKan.{0}.obj) (· = c)).ι
        inv := rComp
        hom_inv_id := by
          dsimp [rComp, d]
          rw [← sigma_ι_componentSubcomplexCoproductIso_hom circleKan.{0}.obj c,
            Category.assoc, Iso.hom_inv_id_assoc, colimit.ι_desc]
          simp
        inv_hom_id := by
          dsimp [rComp, d]
          rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]
          apply colimit.hom_ext
          intro ⟨i⟩
          have hic : i = c := Subsingleton.elim i c
          subst hic
          simp only [Discrete.functor_obj_eq_as, colimit.ι_desc_assoc, Cofan.mk_pt,
            Cofan.mk_ι_app, eqToHom_refl, Category.id_comp]
          exact (sigma_ι_componentSubcomplexCoproductIso_hom circleKan.{0}.obj i).symm }
    let eComp : (kanComponent circleKan.{0} c).obj ≅ circleKan.{0}.obj := eCompSub
    let y₀ : (kanComponent circleKan.{0} c).obj _⦋0⦌ := eComp.inv.app (op ⦋0⦌) x₀
    let βc := singularClassifier (kanComponent circleKan.{0} c).obj y₀
    let αc := pulledBackSingularClassifier (kanComponent circleKan.{0} c).obj y₀
    have hαc := bijective_mapHomotopyCategory_pulledBackSingularClassifier
      (kanComponent circleKan.{0} c).obj y₀
    refine ⟨y₀, 1, Nat.zero_lt_one, fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim, ?_⟩
    intro _
    let gc : simplicialLoopCircle.{0} ⟶ (kanComponent circleKan.{0} c).obj := S₀.map ≫ eComp.inv
    have hgc : simplicialGeometricWeakEquivalences gc := by
      have hg : simplicialGeometricWeakEquivalences S₀.map :=
        (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
      have hInv : simplicialGeometricWeakEquivalences eComp.inv :=
        isWeakHomotopyEquivalence_of_isIso (toTop.mapIso eComp).inv
      change IsWeakHomotopyEquivalence (toTop.map (S₀.map ≫ eComp.inv)).hom
      rw [Functor.map_comp]
      exact hInv.comp hg
    let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
    let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
    let : PathConnectedSpace (toTop.obj (kanComponent circleKan.{0} c).obj) :=
      pathConnectedSpace_toTop_componentSubcomplex circleKan.{0}.obj c
    let ec : ContinuousMap.HomotopyEquiv (toTop.obj simplicialLoopCircle.{0})
        (toTop.obj (kanComponent circleKan.{0} c).obj) :=
      realizedWhitehead (toTop.map gc) hgc
    have hecTo : ec.toFun = (toTop.map gc).hom := realizedWhitehead_toFun (toTop.map gc) hgc
    have hPiOneC : Function.Bijective (FundamentalGroup.map (toTop.map gc).hom S₀.basepoint) := by
      rw [← hecTo]
      exact fundamentalGroup_map_bijective_of_homotopyEquiv ec S₀.basepoint
    obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge (kanComponent circleKan.{0} c).obj
      gc S₀.basepoint hPiOneC
    have hCoverKc : SimplyConnectedSpace (toTop.obj (simplicialCover (gc ≫ αc))) :=
      simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end αc y₀ hαc gc k₀ hk₀
    have hRelZeroC : ∀ k ≤ 1,
        IsZero ((mappingCylinderPair (simplicialCover.map gc αc)).homology
          (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k) := fun k _ ↦
      (isZero_homotopyCofiber_iff_mappingCylinderPair gc αc k).1
        (isZero_homotopyCofiber_of_geometric hgc αc k)
    let Sc : DominatedConnectedWallStage αc y₀ 1 := {
      source := simplicialLoopCircle.{0}
      finite := circleLoop_finite
      model := finiteCellAssembly_model_of_finite simplicialLoopCircle.{0}
      pathConnected := circleLoop_pathConnected
      map := gc
      simplyConnectedCover := hCoverKc
      relCoverHomologyZero := hRelZeroC
      basepoint := S₀.basepoint
      basePath := PathConnectedSpace.joined _ _
      bijectivePiOne := hPiOneC
      homotopySection := ec.invFun
      homotopySection_spec := by rw [← hecTo]; exact ec.right_inv
    }
    let disks : PEmpty.{1} → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair Sc.map)) 2 :=
      PEmpty.elim
    refine ⟨Sc, PEmpty.{1}, inferInstance, disks, fun k ↦ ?_⟩
    let : IsIso (oldIn disks) := isIso_oldIn_pempty disks
    have hCyl : IsWeakHomotopyEquivalence (realizedPairArrow (mappingCylinderPair Sc.map)).hom.hom := by
      have hProj : simplicialGeometricWeakEquivalences (cylProj Sc.map) :=
        RealizedMappingCylinder.projection_isWeakHomotopyEquivalence Sc.map
      exact simplicialGeometricWeakEquivalences_of_postcomp
        (cylLeft Sc.map) (cylProj Sc.map) hProj (by rwa [cylLeft_comp_proj])
    have hExtTop : IsWeakHomotopyEquivalence (extend disks).hom := by
      have hExtEq : extend disks =
          inv (oldIn disks) ≫ (realizedPairArrow (mappingCylinderPair Sc.map)).hom := by
        rw [IsIso.eq_inv_comp]
        exact oldIn_comp_extend disks
      rw [hExtEq]
      exact hCyl.comp (isWeakHomotopyEquivalence_of_isIso (inv (oldIn disks)))
    have hExtSSet : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (extend disks)) :=
      (singular_map_weakEquivalence_iff (extend disks)).2 hExtTop
    let : (TopCat.toSSet.obj (toTop.obj ((𝟭 SSet).obj (mappingCylinderPair Sc.map).right))).KanComplex :=
      singularSet_kanComplex _
    exact isZero_homotopyCofiber_of_geometric hExtSSet
      (TopCat.toSSet.map (RealizedMappingCylinder.projection Sc.map) ≫ βc) k
  exact ⟨h1, h2, h3⟩

/-- **Witness 3 (original `π₁(X, x₀)` & path-connected fixed-classifier assembly on `circleKan.{0}`)**:
exercises `connectedWallConverse_of_dominatedAttachments_kanPiOne`,
`connectedWallConverse_of_kanPathConnected`, and
`quasiIso_coverNormalizedChainComplexMap_singularUnit` directly on `circleKan.{0}` over
`BG (SimplicialHomotopyGroup circleKan.{0}.obj 1 circleKanVertex)`. -/
theorem circleKan_kanPiOne_and_pathConnected_witness :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    let x₀ := circleKanVertex
    QuasiIso (coverNormalizedChainComplexMap (sSetTopAdj.unit.app circleKan.{0}.obj)
        (singularClassifyingMapKan circleKan.{0}.obj x₀)) ∧
      (∃ K : SSet.{0}, K.Finite ∧
        ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g) ∧
      (∃ K : SSet.{0}, K.Finite ∧
        ∃ g : K ⟶ circleKan.{0}.obj, simplicialGeometricWeakEquivalences g) := by
  dsimp only
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  let x₀ := circleKanVertex
  have mkFinal : ∀ {G : Type 0} [Group G]
      (β : TopCat.toSSet.obj (toTop.obj circleKan.{0}.obj) ⟶ BG G)
      [(SSet.mapFundamentalGroupoid β).IsEquivalence],
      DominatedWallTerminalClosureProvider β x₀ 1 := by
    intro G _ β _ _
    let α := pullbackSingularClassifier β
    have hα : Function.Bijective ((mapHomotopyCategory (sSetTopAdj.unit.app circleKan.{0}.obj ≫ β)).map
        (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) :=
      bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀
    let g : simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj :=
      (exists_geometricWeakEquivalence_circleKan.{0}).choose
    have hg : simplicialGeometricWeakEquivalences g :=
      (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
    let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
    let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
    let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
    let e : ContinuousMap.HomotopyEquiv (toTop.obj simplicialLoopCircle.{0})
        (toTop.obj circleKan.{0}.obj) :=
      realizedWhitehead (toTop.map g) hg
    have heTo : e.toFun = (toTop.map g).hom := realizedWhitehead_toFun (toTop.map g) hg
    have hPiOne : Function.Bijective (FundamentalGroup.map (toTop.map g).hom a) := by
      rw [← heTo]
      exact fundamentalGroup_map_bijective_of_homotopyEquiv e a
    obtain ⟨k₀, hk₀⟩ := realizedToSimplicialPiOneBridge circleKan.{0}.obj g a hPiOne
    have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) :=
      simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x₀ hα g k₀ hk₀
    have hRelZero : ∀ k ≤ 1,
        IsZero ((mappingCylinderPair (simplicialCover.map g α)).homology
          (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k) := fun k _ ↦
      (isZero_homotopyCofiber_iff_mappingCylinderPair g α k).1
        (isZero_homotopyCofiber_of_geometric hg α k)
    let S₀ : DominatedConnectedWallStage α x₀ 1 := {
      source := simplicialLoopCircle.{0}
      finite := circleLoop_finite
      model := finiteCellAssembly_model_of_finite simplicialLoopCircle.{0}
      pathConnected := circleLoop_pathConnected
      map := g
      simplyConnectedCover := hCoverK
      relCoverHomologyZero := hRelZero
      basepoint := a
      basePath := PathConnectedSpace.joined _ _
      bijectivePiOne := hPiOne
      homotopySection := e.invFun
      homotopySection_spec := by rw [← heTo]; exact e.right_inv
    }
    let disks : PEmpty.{1} → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S₀.map)) 2 :=
      PEmpty.elim
    refine ⟨S₀, PEmpty.{1}, inferInstance, disks, fun k ↦ ?_⟩
    let : IsIso (oldIn disks) := isIso_oldIn_pempty disks
    have hCyl : IsWeakHomotopyEquivalence (realizedPairArrow (mappingCylinderPair S₀.map)).hom.hom := by
      have hProj : simplicialGeometricWeakEquivalences (cylProj S₀.map) :=
        RealizedMappingCylinder.projection_isWeakHomotopyEquivalence S₀.map
      exact simplicialGeometricWeakEquivalences_of_postcomp
        (cylLeft S₀.map) (cylProj S₀.map) hProj (by rwa [cylLeft_comp_proj])
    have hExtTop : IsWeakHomotopyEquivalence (extend disks).hom := by
      have hExtEq : extend disks =
          inv (oldIn disks) ≫ (realizedPairArrow (mappingCylinderPair S₀.map)).hom := by
        rw [IsIso.eq_inv_comp]
        exact oldIn_comp_extend disks
      rw [hExtEq]
      exact hCyl.comp (isWeakHomotopyEquivalence_of_isIso (inv (oldIn disks)))
    have hExtSSet : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (extend disks)) :=
      (singular_map_weakEquivalence_iff (extend disks)).2 hExtTop
    let : (TopCat.toSSet.obj (toTop.obj ((𝟭 SSet).obj (mappingCylinderPair S₀.map).right))).KanComplex :=
      singularSet_kanComplex _
    exact isZero_homotopyCofiber_of_geometric hExtSSet
      (TopCat.toSSet.map (RealizedMappingCylinder.projection S₀.map) ≫ β) k
  refine ⟨quasiIso_coverNormalizedChainComplexMap_singularUnit
      (singularClassifyingMapKan circleKan.{0}.obj x₀), ?_, ?_⟩
  · exact connectedWallConverse_of_dominatedAttachments_kanPiOne circleKan.{0}
      isCompactObject_circleKan x₀ 1 Nat.zero_lt_one
      (fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim)
      (mkFinal (singularClassifyingMapKan circleKan.{0}.obj x₀))
  · exact connectedWallConverse_of_kanPathConnected circleKan.{0}
      isCompactObject_circleKan x₀ 1 Nat.zero_lt_one
      fun β hβ ↦ ⟨fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim, @mkFinal _ _ β hβ⟩

/-- The infinite compact Kan circle admits the bounded terminal basis construction
from finite free and finite projective cover models of the actual circle map. -/
theorem circleKan_terminalBasis_witness :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    let α := pulledBackSingularClassifier circleKan.{0}.obj circleKanVertex
    ∃ n, 2 ≤ n ∧ ∃ S' : DominatedConnectedWallStage α circleKanVertex n,
      ∃ J : Type, Finite J ∧ Nonempty (Module.Basis J
        (MonoidAlgebra ℤ (singularClassifierGroup circleKan.{0}.obj circleKanVertex))
        ((liftedCylinderRelativeChains S'.map α).homology (n + 1))) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  let S₀ := circleKanExactDominatedStage
  have hg : simplicialGeometricWeakEquivalences S₀.map :=
    (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
  have hα := bijective_mapHomotopyCategory_pulledBackSingularClassifier circleKan.{0}.obj x₀
  let : S₀.source.Finite := S₀.finite
  have hWall := normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence circleKan.{0}
    isCompactObject_circleKan α S₀.map hg
  obtain ⟨N, hN⟩ := SSet.hasDimensionLT_of_finite (X := S₀.source)
  let : S₀.source.HasDimensionLT N := hN
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  let S : DominatedConnectedWallStage α x₀ n :=
    { source := S₀.source
      finite := S₀.finite
      model := S₀.model
      pathConnected := S₀.pathConnected
      map := S₀.map
      simplyConnectedCover := S₀.simplyConnectedCover
      relCoverHomologyZero := fun k _ ↦ (isZero_homotopyCofiber_iff_mappingCylinderPair S₀.map α k).1
        (isZero_homotopyCofiber_of_geometric hg α k)
      basepoint := S₀.basepoint
      basePath := S₀.basePath
      bijectivePiOne := S₀.bijectivePiOne
      homotopySection := S₀.homotopySection
      homotopySection_spec := S₀.homotopySection_spec }
  obtain ⟨e, _⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hg α
  have hBound k (hk : N ≤ k) : Subsingleton ((coverNormalizedChainComplex (S₀.map ≫ α)).X k) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (S₀.map ≫ α) N k hk
  let _ := coverNormalizedChainComplex_moduleFinite (S₀.map ≫ α)
  let _ := coverNormalizedChainComplex_moduleFree (S₀.map ≫ α)
  obtain ⟨S', J, hJ, b, _, _, _⟩ := exists_terminalBasisLifts_of_boundedModels circleKan.{0}
    isCompactObject_circleKan α x₀ hα hn S (𝟙 (coverNormalizedChainComplex (S₀.map ≫ α))) e.symm
    (fun i hi ↦ hBound i ((le_max_left N 2).trans (by omega)))
    (fun i hi ↦ hBound i ((le_max_left N 2).trans (by omega))) hWall
  exact ⟨n, hn, S', J, hJ, ⟨b⟩⟩

/-- The moving circle stage has a finite free normalized cover model. Its
cutoff can be enlarged independently of the stage's lower vanishing degree. -/
theorem circleKan_boundedFreeCoverModel_witness :
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    let x₀ := circleKanVertex
    let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
    ¬ circleKan.{0}.obj.Finite ∧
      Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) (realizedVertex x₀)) ∧
      ∃ S : DominatedConnectedWallStage α x₀ 1,
        ∃ N, 1 < N ∧ HasBoundedFreeCoverModel (S.map ≫ α) N := by
  dsimp only
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  let S : DominatedConnectedWallStage α x₀ 1 := circleKanExactDominatedStage
  let : S.source.Finite := S.finite
  obtain ⟨N, hN⟩ := exists_boundedFreeCoverModel_of_finite (S.map ≫ α)
  exact ⟨circleKan_not_finite, circleKan_piOne_nontrivial (realizedVertex x₀), S,
    N + 2, by omega, hN.of_le (by omega)⟩

/-- After adding a null cell to a bounded source for the compact Kan circle,
the terminal basis attachment makes the relative covering cone acyclic. -/
theorem circleKan_acyclicTerminal_after_oneNullCell_witness :
    let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
    let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
    let β := singularClassifier circleKan.{0}.obj circleKanVertex
    ∃ n, 2 ≤ n ∧ AcyclicDominatedWallAttachment β circleKanVertex n := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let x₀ := circleKanVertex
  let β := singularClassifier circleKan.{0}.obj x₀
  let : (SSet.mapFundamentalGroupoid β).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularClassifyingMap circleKan.{0}.obj x₀
  let α := pulledBackSingularClassifier circleKan.{0}.obj x₀
  let S₀ := circleKanExactDominatedStage
  have hg : simplicialGeometricWeakEquivalences S₀.map :=
    (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec
  let : S₀.source.Finite := S₀.finite
  have hWall := normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence circleKan.{0}
    isCompactObject_circleKan α S₀.map hg
  obtain ⟨N, hN⟩ := SSet.hasDimensionLT_of_finite (X := S₀.source)
  let : S₀.source.HasDimensionLT N := hN
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  let S : DominatedConnectedWallStage α x₀ n :=
    { source := S₀.source
      finite := S₀.finite
      model := S₀.model
      pathConnected := S₀.pathConnected
      map := S₀.map
      simplyConnectedCover := S₀.simplyConnectedCover
      relCoverHomologyZero := fun k _ ↦ (isZero_homotopyCofiber_iff_mappingCylinderPair S₀.map α k).1
        (isZero_homotopyCofiber_of_geometric hg α k)
      basepoint := S₀.basepoint
      basePath := S₀.basePath
      bijectivePiOne := S₀.bijectivePiOne
      homotopySection := S₀.homotopySection
      homotopySection_spec := S₀.homotopySection_spec }
  obtain ⟨e, _⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hg α
  have hBound k (hk : N ≤ k) : Subsingleton ((coverNormalizedChainComplex (S₀.map ≫ α)).X k) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (S₀.map ≫ α) N k hk
  let P := coverNormalizedChainComplex (S₀.map ≫ α)
  have hFinite := coverNormalizedChainComplex_moduleFinite (S₀.map ≫ α)
  have hFree := coverNormalizedChainComplex_moduleFree (S₀.map ≫ α)
  let _ := hFree
  have hα := bijective_mapHomotopyCategory_pulledBackSingularClassifier circleKan.{0}.obj x₀
  let : PathConnectedSpace (toTop.obj S.source) := S.pathConnected
  obtain ⟨k₀, _⟩ := realizedToSimplicialPiOneBridge circleKan.{0}.obj S.map S.basepoint S.bijectivePiOne
  let T := nullStabilizedDominatedStage α x₀ hα hn S k₀ PUnit.{1}
  let : T.source.HasDimensionLT (n + 1) := by
    change (NullCellStabilization.nullCellStabilization S.source k₀ n PUnit.{1}).HasDimensionLT (n + 1)
    have h := NullCellStabilization.hasDimensionLT S.source k₀ n PUnit.{1} N
    rwa [max_eq_right ((le_max_left N 2).trans (Nat.le_succ n))] at h
  let : T.source.Finite := T.finite
  let C := coverNormalizedChainComplex (T.map ≫ α)
  have hSrc : HasBoundedFreeCoverModel (T.map ≫ α) (n + 1) :=
    ⟨C, ⟨HomotopyEquiv.refl C⟩, coverNormalizedChainComplex_moduleFinite (T.map ≫ α),
      coverNormalizedChainComplex_moduleFree (T.map ≫ α),
      coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (T.map ≫ α) (n + 1)⟩
  refine ⟨n, hn, terminalClosure_of_boundedFreeCoverModel_of_obstructionZero circleKan.{0}
    isCompactObject_circleKan x₀ β n hn P e.symm hFinite (fun i ↦ by infer_instance)
    (fun i hi ↦ hBound i ((le_max_left N 2).trans (by omega))) hWall T hSrc⟩

end

end HigherToposTheory.Examples.ConnectedWallConverseAssembly
