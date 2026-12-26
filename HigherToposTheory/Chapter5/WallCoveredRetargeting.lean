module

public import HigherToposTheory.Chapter5.SimplicialCoverHomotopyLift
public import HigherToposTheory.Chapter5.WallCoverAttachmentComparison
public import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
public import HigherToposTheory.Chapter5.WallRelativeConeTransport

import all HigherToposTheory.Chapter5.SimplyConnectedWallConverse
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.WallCoverAttachmentComparison

/-!
# Covering chains of a finite retargeting

A finite simplicial model of a realized attachment maps into the original Kan
target. Its normalized cover maps form a homotopy-commuting square with the
singular attachment maps. The source comparison includes the change of cover
along the prism.
-/

public section

open CategoryTheory SSet HomologicalComplex
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

private theorem retargeting_coverMap_comp {L M N : SSet.{u}}
    (i : L ⟶ M) (j : M ⟶ N) (β : N ⟶ BG G) :
    coverNormalizedChainComplexMap (i ≫ j) β =
      coverNormalizedChainComplexMap i (j ≫ β) ≫ coverNormalizedChainComplexMap j β := by
  ext n x
  have h := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp
    (simplicialCover.map i (j ≫ β)) (simplicialCover.map j β)
  rw [← simplicialCover.map_comp i j β] at h
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x

private theorem exists_normalizedCoverHomotopySquare {L M L' M' : SSet.{u}}
    [L'.KanComplex] [M'.KanComplex] (f : L ⟶ M) (g : L' ⟶ M')
    (i : L ⟶ L') (j : M ⟶ M')
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j)
    (H : SSet.Homotopy (f ≫ j) (i ≫ g)) (β : M' ⟶ BG G) :
    ∃ (l : HomotopyEquiv (coverNormalizedChainComplex (f ≫ j ≫ β))
          (coverNormalizedChainComplex (g ≫ β)))
      (r : HomotopyEquiv (coverNormalizedChainComplex (j ≫ β)) (coverNormalizedChainComplex β)),
      l.hom = (coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H β)).hom ≫
          coverNormalizedChainComplexMap i (g ≫ β) ∧
        r.hom = coverNormalizedChainComplexMap j β ∧
        Nonempty (_root_.Homotopy
          (coverNormalizedChainComplexMap f (j ≫ β) ≫ r.hom)
          (l.hom ≫ coverNormalizedChainComplexMap g β)) := by
  obtain ⟨ei, hei⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hi (g ≫ β)
  obtain ⟨ej, hej⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hj β
  let E : coverNormalizedChainComplex ((f ≫ j) ≫ β) ≅
      coverNormalizedChainComplex ((i ≫ g) ≫ β) :=
    coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H β)
  refine ⟨(HomotopyEquiv.ofIso E).trans ei, ej, ?_, hej, ⟨?_⟩⟩
  · change E.hom ≫ ei.hom = _
    rw [hei]
  · change _root_.Homotopy (coverNormalizedChainComplexMap f (j ≫ β) ≫ ej.hom)
      ((E.hom ≫ ei.hom) ≫ coverNormalizedChainComplexMap g β)
    rw [hej, hei, Category.assoc, ← retargeting_coverMap_comp, ← retargeting_coverMap_comp]
    exact coverNormalizedChainComplexMap_liftHomotopy β H

namespace RelativeDiskAttachment

variable {A B : SSet.{u}} {f : A ⟶ B} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n)

/-- Projecting the realized cylinder preserves the homotopy type of the cone of
the actual normalized cover map of the attachment. -/
theorem exists_realizedAttachmentCoverConeProjection (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    let a := TopCat.toSSet.map extendToCyl
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    Nonempty (HomotopyEquiv
      (homotopyCofiber (coverNormalizedChainComplexMap a (v ≫ β)))
      (homotopyCofiber (coverNormalizedChainComplexMap (a ≫ v) β))) := by
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let a := TopCat.toSSet.map extendToCyl
  let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
  change Nonempty (HomotopyEquiv (homotopyCofiber (coverNormalizedChainComplexMap a (v ≫ β)))
    (homotopyCofiber (coverNormalizedChainComplexMap (a ≫ v) β)))
  have : (TopCat.toSSet.obj (toTop.obj B)).KanComplex := singularSet_kanComplex _
  have hv : simplicialGeometricWeakEquivalences
      (TopCat.toSSet.map (RealizedMappingCylinder.projection f)) :=
    (singular_map_weakEquivalence_iff (RealizedMappingCylinder.projection f)).2
      (RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f)
  obtain ⟨e, he⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hv β
  change e.hom = coverNormalizedChainComplexMap v β at he
  rw [retargeting_coverMap_comp a v β, ← he]
  exact ⟨wallRelativeConeHomotopyEquiv (coverNormalizedChainComplexMap a (v ≫ β)) e⟩

/-- The classifier on the actual attached pushout is the pullback along its
singular extension followed by the projection to the original target. -/
theorem realizedClassifyingMap_projectedAttachment (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    realizedClassifyingMap disks (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β) =
      TopCat.toSSet.map extendToCyl ≫ TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β := by
  rw [realizedClassifyingMap]
  rfl

private theorem exists_projectedAttachmentRetargetingHomotopy {K : SSet.{u}}
    (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B)
    (hg : (toTop.map g).hom.Homotopic
      ((extend disks ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun)) :
    let i := sSetTopAdj.homEquiv K (attachment disks) (TopCat.ofHom e.toFun)
    Nonempty (SSet.Homotopy (g ≫ sSetTopAdj.unit.app B)
      (i ≫ (TopCat.toSSet.map (extend disks) ≫
        TopCat.toSSet.map (RealizedMappingCylinder.projection f)))) := by
  let φ : toTop.obj K ⟶ attachment disks := TopCat.ofHom e.toFun
  let cap := φ ≫ WallBoundary.projectedAttachmentMap disks
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let project := RealizedMappingCylinder.projection f
  let i := sSetTopAdj.homEquiv K (attachment disks) φ
  have hAdj : sSetTopAdj.homEquiv K (toTop.obj B) cap =
      i ≫ (TopCat.toSSet.map extendToCyl ≫ TopCat.toSSet.map project) := by
    change sSetTopAdj.homEquiv K (toTop.obj B) (φ ≫ (extendToCyl ≫ project)) = _
    rw [Adjunction.homEquiv_naturality_right, Functor.map_comp]
  have hUnit : sSetTopAdj.homEquiv K (toTop.obj B) (toTop.map g) = g ≫ sSetTopAdj.unit.app B := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality g).symm
  have h := (homotopic_iff_singularAdjoint (toTop.map g) cap).1 hg
  rw [hUnit, hAdj] at h
  exact h

/-- The normalized cover of a given geometric retargeting is chain homotopy
equivalent to the normalized cover of the actual simplicial disk pushout.
Both classifiers come from the same map on the singular set of the target. -/
theorem exists_retargetedAttachmentCoverChainHomotopyEquiv
    {K : SSet.{u}} (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G)
    (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B)
    (hg : (toTop.map g).hom.Homotopic
      ((extend disks ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun)) :
    Nonempty (HomotopyEquiv
      (coverNormalizedChainComplex (g ≫ sSetTopAdj.unit.app B ≫ β))
      (coverNormalizedChainComplex (classifyingMapOfTarget disks
        (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β)))) := by
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let a := TopCat.toSSet.map extendToCyl
  let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
  let η := sSetTopAdj.unit.app B
  let i := sSetTopAdj.homEquiv K (attachment disks) (TopCat.ofHom e.toFun)
  have : (TopCat.toSSet.obj (attachment disks)).KanComplex := singularSet_kanComplex _
  have : (TopCat.toSSet.obj (toTop.obj B)).KanComplex := singularSet_kanComplex _
  obtain ⟨H⟩ := exists_projectedAttachmentRetargetingHomotopy disks e g hg
  obtain ⟨l, _, _, _, _⟩ := exists_normalizedCoverHomotopySquare g (a ≫ v) i η
    (FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e)
    (simplicialGeometricWeakEquivalences_unit B) H β
  have : (singularSubsetPair (Set.range (oldIn disks))).right.KanComplex :=
    singularSet_kanComplex (attachment disks)
  obtain ⟨r, _⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric
    (geometricWeakEquivalence_singularComparison_right disks hModel) ((a ≫ v) ≫ β)
  have hα : classifyingMapOfTarget disks (v ≫ β) =
      (singularComparison disks).right ≫ ((a ≫ v) ≫ β) :=
    congrArg ((singularComparison disks).right ≫ ·) (Category.assoc a v β).symm
  exact hα.symm ▸ ⟨l.trans r.symm⟩

/-- The finite model of the actual attachment maps into the original Kan target.
For the classifier pulled back along the singular unit, the two comparison
maps on normalized covering chains are homotopy equivalences. The source
map is the change of cover along the prism followed by the map of the finite
model into the singular attachment. -/
theorem exists_finiteAttachmentCoveredRetargeting [B.KanComplex] [Finite J]
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    let a := TopCat.toSSet.map extendToCyl
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    let η := sSetTopAdj.unit.app B
    ∃ K : SSet.{u}, K.Finite ∧
      ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B),
        let i := sSetTopAdj.homEquiv K (attachment disks) (TopCat.ofHom e.toFun)
        ∃ H : SSet.Homotopy (g ≫ η) (i ≫ (a ≫ v)),
          ∃ (l : HomotopyEquiv (coverNormalizedChainComplex (g ≫ η ≫ β))
                (coverNormalizedChainComplex ((a ≫ v) ≫ β)))
            (r : HomotopyEquiv (coverNormalizedChainComplex (η ≫ β)) (coverNormalizedChainComplex β)),
            l.hom = (coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H β)).hom ≫
                coverNormalizedChainComplexMap i ((a ≫ v) ≫ β) ∧
              r.hom = coverNormalizedChainComplexMap η β ∧
              Nonempty (_root_.Homotopy
                (coverNormalizedChainComplexMap g (η ≫ β) ≫ r.hom)
                (l.hom ≫ coverNormalizedChainComplexMap (a ≫ v) β)) := by
  dsimp only
  have hNextModel := model disks hModel
  obtain ⟨K, hK, ⟨e⟩⟩ := FiniteCellAssembly.finite_simplicialModel_of_model hNextModel
  let φ : toTop.obj K ⟶ attachment disks := TopCat.ofHom e.toFun
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let a := TopCat.toSSet.map extendToCyl
  let p := RealizedMappingCylinder.projection f
  let v := TopCat.toSSet.map p
  let i := sSetTopAdj.homEquiv K (attachment disks) φ
  let η := sSetTopAdj.unit.app B
  let cap := φ ≫ WallBoundary.projectedAttachmentMap disks
  obtain ⟨g, hg, _⟩ := exists_originalKan_map_realizationClass cap
  have hi : simplicialGeometricWeakEquivalences i :=
    FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e
  have hη : simplicialGeometricWeakEquivalences η := simplicialGeometricWeakEquivalences_unit B
  obtain ⟨H⟩ := exists_projectedAttachmentRetargetingHomotopy disks e g hg
  have : (TopCat.toSSet.obj (attachment disks)).KanComplex := singularSet_kanComplex _
  have : (TopCat.toSSet.obj (toTop.obj B)).KanComplex := singularSet_kanComplex _
  exact ⟨K, hK, e, g, H, exists_normalizedCoverHomotopySquare g (a ≫ v) i η hi hη H β⟩

/-- The actual relative normalized cover cone of the finite model maps by a
quasi-isomorphism to that of the realized attachment. The finite-model map
is the same one whose adjoint comparison supplies the prism. -/
theorem exists_finiteAttachmentCoveredConeQuasiIso [B.KanComplex] [Finite J]
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    let a := TopCat.toSSet.map extendToCyl
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    let η := sSetTopAdj.unit.app B
    ∃ K : SSet.{u}, K.Finite ∧
      ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B),
        (toTop.map g).hom.Homotopic
          ((extendToCyl ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun) ∧
          ∃ q : homotopyCofiber (coverNormalizedChainComplexMap g (η ≫ β)) ⟶
              homotopyCofiber (coverNormalizedChainComplexMap a (v ≫ β)),
            QuasiIso q := by
  dsimp only
  obtain ⟨K, hK, e, g, H, l, r, _, _, ⟨h⟩⟩ :=
    exists_finiteAttachmentCoveredRetargeting disks hModel β
  obtain ⟨p⟩ := exists_realizedAttachmentCoverConeProjection disks β
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let φ : toTop.obj K ⟶ attachment disks := TopCat.ofHom e.toFun
  let projection := RealizedMappingCylinder.projection f
  let cap := φ ≫ (extendToCyl ≫ projection)
  have hUnit : sSetTopAdj.homEquiv K (toTop.obj B) (toTop.map g) = g ≫ sSetTopAdj.unit.app B := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality g).symm
  have hAdj : sSetTopAdj.homEquiv K (toTop.obj B) cap =
      sSetTopAdj.homEquiv K (attachment disks) φ ≫
        TopCat.toSSet.map extendToCyl ≫ TopCat.toSSet.map projection := by
    dsimp only [cap]
    rw [Adjunction.homEquiv_naturality_right, Functor.map_comp]
  have hg : (toTop.map g).hom.Homotopic cap.hom := by
    apply (homotopic_iff_singularAdjoint (toTop.map g) cap).2
    rw [hUnit, hAdj]
    exact ⟨H⟩
  let _ := l.quasiIso_hom
  let _ := r.quasiIso_hom
  let _ := p.quasiIso_inv
  let _ := quasiIso_wallRelativeConeMapOfHomotopy h
  exact ⟨K, hK, e, g, hg, wallRelativeConeMapOfHomotopy h ≫ p.inv, inferInstance⟩

end RelativeDiskAttachment

end HigherToposTheory
