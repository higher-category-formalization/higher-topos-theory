module

public import HigherToposTheory.Chapter5.WallActualLiftedAttachmentModel
public import HigherToposTheory.Chapter5.WallCoveredRetargeting

import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite free support after a retargeted Wall attachment

The actual lifted disk generators give a chain cone for the simplicial pushout.
After replacing the old stage by its bounded finite free model, the cone adds
free generators only in the attachment degree. The comparison to the
retargeted stage transfers this same model.
-/

public section

open CategoryTheory HomologicalComplex SSet

universe u

namespace HigherToposTheory.RelativeDiskAttachment

open WallStalkAttachment

variable {G : Type u} [Group G] {A B : SSet.{u}} {f : A ⟶ B}

local notation "R" => MonoidAlgebra ℤ G

/-- The actual retargeted stage has a bounded finite free normalized cover model.
If the old model is zero from degree `N` and the disks have degree `m + 1`,
the new model is zero from degree `max (m + 2) N`. The inputs `e, g, hg` may
be taken from the based Wall stage transition for this same attachment. -/
theorem retargetedAttachment_finiteFreeModel
    {J : Type u} [Finite J] {m N : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (m + 1))
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (β : TopCat.toSSet.obj (toTop.obj B) ⟶ BG G)
    {K : SSet.{u}} (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B)
    (hg : (toTop.map g).hom.Homotopic
      ((extend disks ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun))
    {P : ChainComplex (ModuleCat.{u} R) ℕ}
    (E : HomotopyEquiv (coverNormalizedChainComplex (f ≫ sSetTopAdj.unit.app B ≫ β)) P)
    (hFin : ∀ k, Module.Finite R (P.X k))
    (hFree : ∀ k, Module.Free R (P.X k))
    (hBound : ∀ k ≥ N, Subsingleton (P.X k)) :
    ∃ Q : ChainComplex (ModuleCat.{u} R) ℕ,
      Nonempty (HomotopyEquiv (coverNormalizedChainComplex (g ≫ sSetTopAdj.unit.app B ≫ β)) Q) ∧
      (∀ k, Module.Finite R (Q.X k)) ∧
      (∀ k, Module.Free R (Q.X k)) ∧
      (∀ k ≥ max (m + 2) N, Subsingleton (Q.X k)) := by
  let source : toTop.obj A ⟶ toTop.obj (mappingCylinder f) := RealizedMappingCylinder.source f
  let project := RealizedMappingCylinder.projection f
  let v := TopCat.toSSet.map project
  let α := classifyingMapOfTarget disks (v ≫ β)
  let i : TopCat.toSSet.obj (toTop.obj A) ⟶ simplicialAttachment disks := simplicialOldIn disks
  have hOldClassifier : i ≫ α = TopCat.toSSet.map (toTop.map f) ≫ β := by
    calc
      i ≫ α = TopCat.toSSet.map source ≫ v ≫ β :=
        simplicialOldIn_classifyingMapOfTarget disks (v ≫ β)
      _ = TopCat.toSSet.map (toTop.map f) ≫ β := by
        rw [← TopCat.toSSet.map_comp_assoc]
        exact congrArg (fun t : toTop.obj A ⟶ toTop.obj B ↦ TopCat.toSSet.map t ≫ β)
          (RealizedMappingCylinder.source_comp_projection f)
  let η : A ⟶ TopCat.toSSet.obj (toTop.obj A) := sSetTopAdj.unit.app A
  have hNaturality : η ≫ TopCat.toSSet.map (toTop.map f) = f ≫ sSetTopAdj.unit.app B :=
    (sSetTopAdj.unit.naturality f).symm
  have hUnit : η ≫ i ≫ α = f ≫ sSetTopAdj.unit.app B ≫ β := by
    rw [hOldClassifier, ← Category.assoc, hNaturality, Category.assoc]
  have : (TopCat.toSSet.obj (toTop.obj A)).KanComplex := singularSet_kanComplex _
  obtain ⟨oldComparison, _⟩ :=
    exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric (f := η)
    (simplicialGeometricWeakEquivalences_unit A) (i ≫ α)
  have oldComparison' : HomotopyEquiv (coverNormalizedChainComplex (f ≫ sSetTopAdj.unit.app B ≫ β))
      (coverNormalizedChainComplex (i ≫ α)) := hUnit ▸ oldComparison
  let oldModel : HomotopyEquiv (coverNormalizedChainComplex (i ≫ α)) P :=
    oldComparison'.symm.trans E
  let S := ShortComplex.cokernelSequence (coverNormalizedChainComplexMap i α)
  have : Mono i := inferInstanceAs (Mono (simplicialOldIn disks))
  have hS : S.ShortExact := coverNormalizedChainComplex_shortExact i α
  let F := (ModuleCat.free R).obj J
  have : Module.Finite R F := inferInstanceAs (Module.Finite R (J →₀ R))
  have : Module.Free R F := inferInstanceAs (Module.Free R (J →₀ R))
  let q : S.X₃ ≅ stalk F (m + 1) := liftedAttachmentStalkIso disks α
  let s := liftedAttachmentCellLift disks α
  let a := boundary hS q s
  let p := coneIso hS q s (liftedAttachmentCellLift_comp_projection disks α)
  obtain ⟨newComparison⟩ :=
    exists_retargetedAttachmentCoverChainHomotopyEquiv disks hModel β e g hg
  exact ⟨homotopyCofiber (a ≫ oldModel.hom),
    ⟨(newComparison.trans (HomotopyEquiv.ofIso p.symm)).trans
      (wallRelativeConeHomotopyEquiv a oldModel)⟩,
    homotopyCofiber_single_finiteFreeTerms_of_bound (a ≫ oldModel.hom) hFin hFree hBound⟩

end HigherToposTheory.RelativeDiskAttachment
