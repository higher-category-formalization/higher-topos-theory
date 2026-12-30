module

public import HigherToposTheory.Chapter5.WallTerminalActualClosure
public import HigherToposTheory.Chapter5.WallCoverDiskKilling

/-!
# Acyclic terminal attachment of a connected Wall stage

The bounded chain models and the vanishing obstruction give the actual
stabilized basis. Its projected lifted disks kill the remaining relative
cover homology of the same stage in every degree.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.RelativeDiskAttachment HigherToposTheory.WallCoverDiskKilling
open scoped Simplicial

universe u

namespace HigherToposTheory.ConnectedWallConverseAssembly

/-- Close a chosen dominated stage whose source cover admits a bounded
finite-free model and whose target cover has vanishing intrinsic obstruction.
The finite disk family is the actual projection of the basis lifts after
geometric null-cell stabilization. -/
theorem terminalClosure_of_boundedModels_of_obstructionZero
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    {n : ℕ} (hn : 2 ≤ n)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X.obj ≫ β) x₀ n)
    {C P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (s : C ⟶ coverNormalizedChainComplex (S.map ≫ sSetTopAdj.unit.app X.obj ≫ β)) [QuasiIso s]
    (e : HomotopyEquiv (coverNormalizedChainComplex (sSetTopAdj.unit.app X.obj ≫ β)) P)
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Free (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i)]
    [∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i)]
    (hSourceBound : ∀ i ≥ n + 1, Subsingleton (C.X i))
    (hTargetBound : ∀ i ≥ n + 2, Subsingleton (P.X i))
    (hWall : normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0) :
    ∃ (S' : DominatedConnectedWallStage (sSetTopAdj.unit.app X.obj ≫ β) x₀ n)
      (J : Type u) (_ : Finite J)
      (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair S'.map)) (n + 1)),
      ∀ k,
        IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
          (TopCat.toSSet.map (extend disks))
          (TopCat.toSSet.map (RealizedMappingCylinder.projection S'.map) ≫ β))).homology k) := by
  let : X.obj.KanComplex := X.property
  let α := sSetTopAdj.unit.app X.obj ≫ β
  have hα := bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀
  have hCoverX := simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier β x₀
  obtain ⟨S', J, hJ, b, lift, hOther, hBasis⟩ :=
    exists_terminalBasisLifts_of_boundedModels X hCompact α x₀ hα hn S s e hSourceBound hTargetBound hWall
  exact ⟨S', J, hJ, fun j ↦ projectLiftedCylinderDisk S'.map α (lift j),
    isZero_attachmentCoverCone_of_basisLifts S'.map β S'.model S'.simplyConnectedCover hCoverX
      hOther b lift hBasis⟩

/-- Supply the terminal callback of the bounded Wall converse using its actual
source model and the target's finite projective model. -/
theorem terminalClosure_of_boundedFreeCoverModel_of_obstructionZero
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    (n : ℕ) (hn : 2 ≤ n)
    (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
    (e : HomotopyEquiv (coverNormalizedChainComplex (sSetTopAdj.unit.app X.obj ≫ β)) P)
    (hFinite : ∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i))
    (hProjective : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i))
    (hTargetBound : ∀ i ≥ n + 2, Subsingleton (P.X i))
    (hWall : normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0)
    (S : DominatedConnectedWallStage (sSetTopAdj.unit.app X.obj ≫ β) x₀ n)
    (hSource : HasBoundedFreeCoverModel (S.map ≫ sSetTopAdj.unit.app X.obj ≫ β) (n + 1)) :
    AcyclicDominatedWallAttachment β x₀ n := by
  obtain ⟨C, ⟨eSource⟩, hFiniteSource, hFreeSource, hSourceBound⟩ := hSource
  let _ := hFiniteSource
  let _ := hFreeSource
  let _ := hFinite
  let _ := hProjective
  let _ := eSource.quasiIso_inv
  exact terminalClosure_of_boundedModels_of_obstructionZero X hCompact x₀ β hn S eSource.inv e
    hSourceBound hTargetBound hWall

end HigherToposTheory.ConnectedWallConverseAssembly
