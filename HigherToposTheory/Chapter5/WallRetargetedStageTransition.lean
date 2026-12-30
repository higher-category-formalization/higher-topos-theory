module

public import HigherToposTheory.Chapter5.WallCoveredRetargeting
public import HigherToposTheory.Chapter5.WallStagePiOneRetargeting

/-!
# A retargeted stage in the connected Wall construction

The finite retargeting of a disk batch defines one map into the original Kan
target. The based fundamental-group and continuous-section comparisons and the
relative covering-cone comparison refer to that same map.
-/

public section

open CategoryTheory HomologicalComplex SSet

universe u

namespace HigherToposTheory.WallBoundary

open RelativeDiskAttachment

/-- Retarget an actual finite batch of disks of dimension at least two. The
retargeted stage retains the old based fundamental-group bijection and
homotopy section. Its relative normalized covering cone is quasi-isomorphic
to the cone of the actual realized attachment over the old cylinder. -/
theorem exists_retargetedDiskAttachment_stage
    {G : Type u} [Group G] {A X : SSet.{u}} [X.KanComplex]
    [PathConnectedSpace (toTop.obj A)] {f : A ⟶ X}
    {J : Type u} [Finite J] {d : ℕ} (hd : 2 ≤ d)
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    (a : toTop.obj A) {x : toTop.obj X} (p : Path (toTop.map f a) x)
    (hf : Function.Bijective (FundamentalGroup.map (toTop.map f).hom a))
    (s : C(toTop.obj X, toTop.obj A))
    (hs : ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    let attach := TopCat.toSSet.map extendToCyl
    let project := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    let η := sSetTopAdj.unit.app X
    ∃ K : SSet.{u}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
      ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ X),
        (toTop.map g).hom.Homotopic
          ((extendToCyl ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun) ∧
        Nonempty (Path (toTop.map g (e.symm (oldIn disks a))) x) ∧
        Function.Bijective (FundamentalGroup.map (toTop.map g).hom (e.symm (oldIn disks a))) ∧
        ((toTop.map g).hom.comp ((e.invFun.comp (oldIn disks).hom).comp s)).Homotopic
          (ContinuousMap.id _) ∧
        ∃ q : homotopyCofiber (coverNormalizedChainComplexMap g (η ≫ β)) ⟶
            homotopyCofiber (coverNormalizedChainComplexMap attach (project ≫ β)),
          QuasiIso q := by
  obtain ⟨K, hK, e, g, hg, q, hq⟩ :=
    exists_finiteAttachmentCoveredConeQuasiIso disks hModel β
  obtain ⟨hConnected, hPath, hPiOne, hSection⟩ :=
    retargetedDiskAttachment_fundamentalGroup_and_section hd disks e g hg a p hf s hs
  exact ⟨K, hK, hConnected, e, g, hg, hPath, hPiOne, hSection, q, hq⟩

end HigherToposTheory.WallBoundary
