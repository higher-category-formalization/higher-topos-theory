module

public import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
public import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import HigherToposTheory.Chapter1.SingularCoveringLifts
import all HigherToposTheory.Chapter5.RelativeDiskAttachment
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter5.SimplicialDiskAttachment
import HigherToposTheory.Chapter5.WallDiskClasses
import LeanFormalizations.Topology.DiskAttachmentConnectivity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Finite models of compact simply connected spaces

The simply connected clause of [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
starts with a vertex and repeatedly attaches a finite family of disks. The last
attachment uses a basis in the top remaining degree. Homological Whitehead then
gives a weak equivalence from the finite simplicial source to the original Kan target.
-/

public section

open CategoryTheory Limits HomologicalComplex SSet
open HigherToposTheory.RelativeDiskAttachment
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- The relative homology of the actual cylinder of a map vanishes through degree `d`
exactly when the original map induces isomorphisms below `d` and an epimorphism in degree
`d`. At `d = 0` the criterion is just epimorphy in degree zero. -/
private theorem cylinderHomology_vanishingThrough_iff {A B : SSet.{u}} (f : A ⟶ B)
    (R : AddCommGrpCat.{u}) (d : ℕ) :
    (∀ k ≤ d, IsZero ((mappingCylinderPair f).homology R k)) ↔
      (∀ k < d, IsIso (SSet.homologyMap f R k)) ∧ Epi (SSet.homologyMap f R d) := by
  let P := mappingCylinderPair f
  have hWeak : simplicialGeometricWeakEquivalences (cylProj f) :=
    RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f
  have hQ := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hWeak
  have hProj (k : ℕ) : IsIso (SSet.homologyMap (cylProj f) R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hComp (k : ℕ) : SSet.homologyMap (cylLeft f) R k ≫ SSet.homologyMap (cylProj f) R k =
      SSet.homologyMap f R k := by rw [← SSet.homologyMap_comp, cylLeft_comp_proj]
  have hLift (k : ℕ) : SSet.homologyMap (cylLeft f) R k =
      SSet.homologyMap f R k ≫ inv (SSet.homologyMap (cylProj f) R k) := by
    rw [← hComp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  constructor
  · intro h
    constructor
    · intro k hk
      have : IsIso (SSet.homologyMap (cylLeft f) R k) :=
        isIso_homologyMap_of_isZero_pairHomology P R k (h k (Nat.le_of_lt hk)) (h (k + 1) hk)
      rw [← hComp]
      infer_instance
    · have : Epi (SSet.homologyMap (cylLeft f) R d) :=
        (P.homology_exact₂ R d).epi_f ((h d le_rfl).eq_of_tgt _ _)
      rw [← hComp]
      infer_instance
  · rintro ⟨hIso, hEpi⟩ k hk
    have hEpiLeft : Epi (SSet.homologyMap (cylLeft f) R k) := by
      have : Epi (SSet.homologyMap f R k) := by
        rcases lt_or_eq_of_le hk with h | rfl
        · have := hIso k h
          infer_instance
        · exact hEpi
      rw [hLift]
      infer_instance
    have hπ : P.homologyπ R k = 0 :=
      zero_of_epi_comp (SSet.homologyMap (cylLeft f) R k) (P.homologyMap_hom_homologyπ R k)
    cases k with
    | zero => exact IsZero.of_epi_eq_zero _ hπ
    | succ k =>
      have : IsIso (SSet.homologyMap f R k) := hIso k (by omega)
      have : Mono (SSet.homologyMap (cylLeft f) R k) := by
        rw [hLift]
        infer_instance
      have hδ : P.homologyδ R (k + 1) k rfl = 0 :=
        zero_of_comp_mono (SSet.homologyMap (cylLeft f) R k) (P.homologyδ_comp R (k + 1) k rfl)
      exact (P.homology_exact₃ R (k + 1) k rfl).isZero_of_both_zeros hπ hδ

/-- Truncated cylinder acyclicity transports along a homotopy-commutative square
whose source and target comparisons are geometric weak equivalences. -/
private theorem cylinderHomology_vanishingThrough_iff_of_homotopySquare
    {A B A' B' : SSet.{u}} (f : A ⟶ B) (g : A' ⟶ B') (i : A ⟶ A') (j : B ⟶ B')
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j)
    (H : SSet.Homotopy (i ≫ g) (f ≫ j)) (R : AddCommGrpCat.{u}) (d : ℕ) :
    (∀ k ≤ d, IsZero ((mappingCylinderPair f).homology R k)) ↔
      ∀ k ≤ d, IsZero ((mappingCylinderPair g).homology R k) := by
  have qi := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hi
  have qj := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hj
  have hiIso (k : ℕ) : IsIso (SSet.homologyMap i R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hjIso (k : ℕ) : IsIso (SSet.homologyMap j R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hSquare (k : ℕ) : SSet.homologyMap i R k ≫ SSet.homologyMap g R k =
      SSet.homologyMap f R k ≫ SSet.homologyMap j R k := by
    simpa only [SSet.homologyMap_comp] using H.congr_homologyMap R k
  have hg (k : ℕ) : SSet.homologyMap g R k =
      inv (SSet.homologyMap i R k) ≫ SSet.homologyMap f R k ≫ SSet.homologyMap j R k := by
    rw [← hSquare k, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hf (k : ℕ) : SSet.homologyMap f R k =
      SSet.homologyMap i R k ≫ SSet.homologyMap g R k ≫ inv (SSet.homologyMap j R k) := by
    rw [← Category.assoc, hSquare k, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [cylinderHomology_vanishingThrough_iff f R d, cylinderHomology_vanishingThrough_iff g R d]
  constructor
  · rintro ⟨hIso, hEpi⟩
    constructor
    · intro k hk
      have := hIso k hk
      rw [hg k]
      infer_instance
    · rw [hg d]
      infer_instance
  · rintro ⟨hIso, hEpi⟩
    constructor
    · intro k hk
      have := hIso k hk
      rw [hf k]
      infer_instance
    · rw [hf d]
      infer_instance

section

open HomotopicalAlgebra
open scoped TopCat

set_option backward.isDefEq.respectTransparency false

/-- The next Wall source is the singular complex of the actual attachment. -/
private theorem simplyConnected_nextWallSource {P : SSetPair.{u}} {J : Type u} [Finite J] {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow P) n)
    (hX : FiniteCellAssembly.Model (toTop.obj P.left))
    [hSource : SimplyConnectedSpace (toTop.obj P.left)] (hn : 2 ≤ n) :
    SimplyConnectedSpace (toTop.obj (mappingCylinderPair (TopCat.toSSet.map (extend disks))).left) := by
  let c : AttachCells.{u} (fun _ : Unit => toTop.map (simplexDiskPair.{u} n).hom) (oldIn disks) :=
    { ι := J
      π := fun _ => ()
      cofan₁ := TopCat.sigmaCofan _
      cofan₂ := TopCat.sigmaCofan _
      isColimit₁ := TopCat.sigmaCofanIsColimit _
      isColimit₂ := TopCat.sigmaCofanIsColimit _
      m := TopCat.ofHom (FiniteCellAssembly.FiniteFamily.sigInc (J := J) (inclusion n))
      hm := fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      g₁ := TopCat.ofHom (FiniteCellAssembly.FiniteFamily.sigMap (fun j => (disks j).left.hom))
      g₂ := pushout.inr _ _
      isPushout := (stage disks).square.flip }
  let actual := c.reindexCellTypes (TopCat.RelativeCWComplex.basicCell n) id
    (fun _ => RealizedSimplex.boundaryArrowIso n)
  have hAttachment : SimplyConnectedSpace (attachment disks) :=
    @DiskAttachment.simplyConnectedSpace _ _ _ _ actual hn hSource
  obtain ⟨e, _⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1
    (counit_he_of_model (model disks hX))
  exact e.simplyConnectedSpace (hY := hAttachment)

end

private noncomputable abbrev newAttachmentPair {P : SSetPair.{u}} {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow P) n) :=
  mappingCylinderPair (TopCat.toSSet.map (extend disks))

set_option backward.isDefEq.respectTransparency false in
/-- Disk-class surjectivity is the interface to the relative Hurewicz provider.
Under finite generation, it supplies a finite stage with the next relative
degree zero and preserves the lower vanishing hypotheses. -/
private theorem stageOfSurjectiveDiskClasses (P : SSetPair.{u}) (m : ℕ)
    (hX : FiniteCellAssembly.Model (toTop.obj P.left))
    (z : (simplexDiskPair.{u} (m + 1)).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1))
    (hFin : Module.Finite ℤ
      ((realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u})
        (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1)))
    (hRep : Function.Surjective (fun q : RealizedRelativeDisk (realizedPairArrow P) (m + 1) ↦
      SSetPair.homologyMap q.adjoint (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1) z)) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ (b : ℕ) (disks : ULift.{u} (Fin b) → RealizedRelativeDisk (realizedPairArrow P) (m + 1)),
      FiniteCellAssembly.Model (toTop.obj (newAttachmentPair (P := P) (J := ULift.{u} (Fin b)) (n := m + 1) disks).left) ∧
      IsZero ((realizationSingularPair.obj (newAttachmentPair (P := P) (J := ULift.{u} (Fin b)) (n := m + 1) disks)).homology R (m + 1)) ∧
      ∀ k < m + 1, IsZero ((realizationSingularPair.obj P).homology R k) →
        IsZero ((realizationSingularPair.obj (newAttachmentPair (P := P) (J := ULift.{u} (Fin b)) (n := m + 1) disks)).homology R k) := by
  let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  have : Mono (toTop.map P.hom) :=
    (TopCat.mono_iff_injective _).2 (isClosedEmbedding_realization P.hom).injective
  have hAdj (q : RealizedRelativeDisk (realizedPairArrow P) (m + 1)) :
      singularDiskMap q = q.adjoint := by
    have hr : (singularDiskMap q).right = q.adjoint.right :=
      (singularDiskMap_right q).trans q.adjoint_right.symm
    apply MorphismProperty.Arrow.Hom.ext
    · apply (cancel_mono (realizationSingularPair.obj P).hom).1
      calc
        _ = (simplexDiskPair (m + 1)).hom ≫ (singularDiskMap q).right :=
          MorphismProperty.Arrow.w (singularDiskMap q)
        _ = (simplexDiskPair (m + 1)).hom ≫ q.adjoint.right := by rw [hr]
        _ = _ := (MorphismProperty.Arrow.w q.adjoint).symm
    · exact hr
  obtain ⟨b, ds, hspan⟩ := exists_generating_family (m + 1) R z hRep
  let disks : ULift.{u} (Fin b) → RealizedRelativeDisk (realizedPairArrow P) (m + 1) :=
    fun j ↦ ds j.down
  have hAt (j : ULift.{u} (Fin b)) :
      SSetPair.homologyMap (singularDiskMap (disks j)) R (m + 1) z =
        SSetPair.homologyMap (ds j.down).adjoint R (m + 1) z :=
    congrArg (fun (g : simplexDiskPair (m + 1) ⟶ realizationSingularPair.obj P) ↦
      SSetPair.homologyMap g R (m + 1) z) (hAdj (disks j))
  have hRange :
      Set.range (fun j ↦ SSetPair.homologyMap (C := AddCommGrpCat.{u})
        (singularDiskMap (disks j)) R (m + 1) z) =
      Set.range (fun j ↦ SSetPair.homologyMap (ds j).adjoint R (m + 1) z) := by
    ext x
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.down, (hAt j).symm.trans hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨ULift.up j, (hAt (ULift.up j)).trans hj⟩
  have hz := isZero_integralMappingCylinderHomology_of_attachment disks hX z (by
    rw [hRange]
    exact hspan)
  let Q := newAttachmentPair (P := P) (J := ULift.{u} (Fin b)) (n := m + 1) disks
  have hModel : FiniteCellAssembly.Model (toTop.obj Q.left) := by
    have hB := model disks hX
    obtain ⟨e, _⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1 (counit_he_of_model hB)
    obtain ⟨K, o, t, p, hp⟩ := hB
    exact ⟨K, o, t, e.invFun.comp p, AttachmentHomotopy.he_comp hp
      ⟨e.toFun, e.right_inv, e.left_inv⟩⟩
  refine ⟨b, disks, hModel, hz.of_iso ((relativeSimplicialHomologyIsoSingularHomology R (m + 1)).app Q).symm, ?_⟩
  intro k hk hOld
  exact (isZero_mappingCylinderHomology_of_attachment_of_lt disks hX R k hk hOld).of_iso
    ((relativeSimplicialHomologyIsoSingularHomology R k).app Q).symm

/-- The extension across the actual finite attachment, followed by projection to the
realization of the original target. -/
private def projectedAttachmentMap {A B : SSet.{u}} {f : A ⟶ B} {J : Type u} {d : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d) :
    attachment disks ⟶ toTop.obj B :=
  extend disks ≫ RealizedMappingCylinder.projection f

private theorem oldIn_comp_projectedAttachmentMap
    {A B : SSet.{u}} {f : A ⟶ B} {J : Type u} {d : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d) :
    oldIn disks ≫ projectedAttachmentMap disks = toTop.map f := by
  exact (oldIn_comp_extend_assoc disks (RealizedMappingCylinder.projection f)).trans
    (RealizedMappingCylinder.source_comp_projection f)

set_option backward.isDefEq.respectTransparency false in
/-- The next finite attachment has a model and extends the actual original-target map.
The previous absolute bound gives the new bound and top torsion-freeness. In the
cylinder of the extended map, the lower relative vanishing persists and the attachment
degree vanishes. -/
private theorem advanceFiniteStage
    {A B : SSet.{u}} (f : A ⟶ B) (m : ℕ) (hDegree : 2 ≤ m + 1)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hA : SimplyConnectedSpace (toTop.obj A))
    (preserve : ∀ (b : ℕ)
      (disks : ULift.{u} (Fin b) → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (m + 1)),
      2 ≤ m + 1 → SimplyConnectedSpace (toTop.obj A) →
        SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left))
    (hOldAbs : ∀ k, m < k →
      IsZero ((TopCat.toSSet.obj (toTop.obj A)).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hOldRel : ∀ k, k < m + 1 →
      IsZero ((realizationSingularPair.obj (mappingCylinderPair f)).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hFin : Module.Finite ℤ
      ((realizationSingularPair.obj (mappingCylinderPair f)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} (m + 1)))
    (hRep : Function.Surjective (fun q : RealizedRelativeDisk
        (realizedPairArrow (mappingCylinderPair f)) (m + 1) ↦
      SSetPair.homologyMap q.adjoint integralCoefficients.{u} (m + 1)
        ((diskTopHomologyIso (m + 1) integralCoefficients.{u}).hom (ULift.up 1)))) :
    ∃ (b : ℕ)
      (disks : ULift.{u} (Fin b) → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (m + 1)),
      oldIn disks ≫ projectedAttachmentMap disks = toTop.map f ∧
      FiniteCellAssembly.Model (attachment disks) ∧
      FiniteCellAssembly.Model (toTop.obj (newAttachmentPair disks).left) ∧
      SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left) ∧
      (∀ k, k ≤ m + 1 →
        IsZero ((realizationSingularPair.obj (newAttachmentPair disks)).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      (∀ k, m + 1 < k →
        IsZero ((TopCat.toSSet.obj (attachment disks)).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (attachment disks)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} (m + 1)) := by
  obtain ⟨b, disks, hNextModel, hd, hLower⟩ := stageOfSurjectiveDiskClasses
    (mappingCylinderPair f) m hModel
    ((diskTopHomologyIso (m + 1) integralCoefficients.{u}).hom (ULift.up 1)) hFin hRep
  refine ⟨b, disks, oldIn_comp_projectedAttachmentMap disks, model disks hModel, hNextModel,
    preserve b disks hDegree hA, ?_, ?_, ?_⟩
  · intro k hk
    rcases lt_or_eq_of_le hk with h | rfl
    · exact hLower k h (hOldRel k h)
    · exact hd
  · intro k hk
    exact isZero_singularHomology_attachment disks hModel integralCoefficients.{u} k
      (Nat.ne_of_gt hk) (hOldAbs k (by omega))
  · exact integralSingularHomology_attachment_isTorsionFree_top disks hModel
      (hOldAbs (m + 1) (Nat.lt_succ_self m))

set_option backward.isDefEq.respectTransparency false in
private theorem singularDiskMap_eq_adjoint {P : SSetPair.{u}} {n : ℕ}
    [Mono (toTop.map P.hom)] (q : RealizedRelativeDisk (realizedPairArrow P) n) :
    singularDiskMap q = q.adjoint := by
  have hr : (singularDiskMap q).right = q.adjoint.right :=
    (singularDiskMap_right q).trans q.adjoint_right.symm
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (realizationSingularPair.obj P).hom).1
    calc
      _ = (simplexDiskPair n).hom ≫ (singularDiskMap q).right :=
        MorphismProperty.Arrow.w (singularDiskMap q)
      _ = (simplexDiskPair n).hom ≫ q.adjoint.right :=
        congrArg ((simplexDiskPair n).hom ≫ ·) hr
      _ = _ := (MorphismProperty.Arrow.w q.adjoint).symm
  · exact hr

/-- An acyclic actual attachment cylinder with simply connected source and target produces
a geometric weak equivalence from a finite simplicial set to the original Kan complex. -/
private theorem finiteOriginalKanModel_of_acyclicAttachment
    {A B : SSet.{u}} [B.KanComplex] (f : A ⟶ B) {J : Type u} [Finite J] {d : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d)
    (hA : FiniteCellAssembly.Model (toTop.obj A))
    (hB : SimplyConnectedSpace (toTop.obj B))
    (hSource : SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left))
    (hZero : ∀ k, IsZero ((newAttachmentPair disks).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ B, simplicialGeometricWeakEquivalences g := by
  let g := TopCat.toSSet.map (extend disks)
  have hModel := model disks hA
  obtain ⟨K, hK, ⟨eK⟩⟩ := FiniteCellAssembly.finite_simplicialModel_of_model hModel
  obtain ⟨eCounit, _⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1
    (counit_he_of_model hModel)
  let eCylCounit := realizedSingularCounitHomotopyEquiv (mappingCylinder f)
  let := hB
  have hCyl := RealizedMappingCylinder.simplyConnectedSpace_cylinder f
  have hWs : simplicialGeometricWeakEquivalences g :=
    simplyConnectedHomologicalWhitehead g
      hSource
      (eCylCounit.simplyConnectedSpace_iff.mpr hCyl)
      ((isZero_mappingCylinderPair_homology_iff g integralCoefficients.{u}).1 hZero)
  let eS := realizedWhitehead (toTop.map g) hWs
  let p := RealizedMappingCylinder.projection f
  let eP := realizedWhitehead p (RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f)
  let e := (((eK.trans eCounit.symm).trans eS).trans eCylCounit).trans eP
  obtain ⟨q, hq, _⟩ := exists_originalKan_weakEquivalence_of_realization e
  exact ⟨K, hK, q, hq⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the current stage has the lower relative vanishing and the absolute upper and
top torsion-free bounds, a final basis attachment gives a finite model of the original
compact Kan target. The disk-class and connectivity inputs are applied only to this stage. -/
private theorem finiteOriginalKanModel_of_lastStage
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    {A : SSet.{u}} [A.Finite] (f : A ⟶ X.obj) (m : ℕ) (hDegree : 2 ≤ m + 1)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hA : SimplyConnectedSpace (toTop.obj A))
    (hX : SimplyConnectedSpace (toTop.obj X.obj))
    (preserve : ∀ (b : ℕ) (disks : ULift.{u} (Fin b) →
        RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (m + 1)),
      2 ≤ m + 1 → SimplyConnectedSpace (toTop.obj A) →
        SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left))
    (hUpperX : ∀ k, m < k → IsZero (X.obj.homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hUpperA : ∀ k, m < k →
      IsZero ((TopCat.toSSet.obj (toTop.obj A)).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hTopA : Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (toTop.obj A)).homology
      (C := AddCommGrpCat.{u}) integralCoefficients.{u} m))
    (hLower : ∀ k, k < m + 1 → IsZero ((mappingCylinderPair f).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hRep : Function.Surjective (fun q : RealizedRelativeDisk
        (realizedPairArrow (mappingCylinderPair f)) (m + 1) ↦
      SSetPair.homologyMap q.adjoint integralCoefficients.{u} (m + 1)
        ((diskTopHomologyIso (m + 1) integralCoefficients.{u}).hom (ULift.up 1)))) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let R : AddCommGrpCat.{u} := integralCoefficients.{u}
  let P := mappingCylinderPair f
  have hCyl (k : ℕ) (hk : m < k) : IsZero (P.right.homology R k) := by
    have : QuasiIso (SSet.chainComplexMap (cylInr f) R) :=
      quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_cylInr f)
    have : IsIso (SSet.homologyMap (cylInr f) R k) :=
      (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
    exact (hUpperX k hk).of_iso (asIso (SSet.homologyMap (cylInr f) R k)).symm
  have hAbove (k : ℕ) (hk : m + 1 < k) : IsZero (P.homology R k) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    apply (P.homology_exact₃ R (l + 1) l rfl).isZero_of_both_isZero
      (hCyl (l + 1) (by omega))
    exact (hUpperA l (by omega)).of_iso ((simplicialHomologyIsoSingularHomology R l).app A)
  let eA : A.homology (C := AddCommGrpCat.{u}) R m ≅
      (TopCat.toSSet.obj (toTop.obj A)).homology (C := AddCommGrpCat.{u}) R m :=
    (simplicialHomologyIsoSingularHomology R m).app A
  let e := eA.addCommGroupIsoToAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := inferInstance)
  let := hTopA
  have hFree : Module.IsTorsionFree ℤ (A.homology (C := AddCommGrpCat.{u}) R m) :=
    Function.Injective.moduleIsTorsionFree e.toLinearMap e.injective (map_smul e.toLinearMap)
  obtain ⟨_, hf, _⟩ := exists_finite_bound_integralMappingCylinderHomology X hCompact f
  obtain ⟨b, ⟨basis⟩⟩ := exists_basis_integralPairHomology_of_isZero P m
    (hCyl (m + 1) (Nat.lt_succ_self m)) (hf (m + 1)) hFree
  let iso : P.homology (C := AddCommGrpCat.{u}) R (m + 1) ≅
      (realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u}) R (m + 1) :=
    (relativeSimplicialHomologyIsoSingularHomology R (m + 1)).app P
  let ePair := iso.addCommGroupIsoToAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := inferInstance)
  let basis' := (basis.map ePair).reindex (Equiv.ulift.{u}).symm
  let disks (j : ULift.{u} (Fin b)) := (hRep (basis' j)).choose
  have : Mono (toTop.map P.hom) :=
    (TopCat.mono_iff_injective _).2 (isClosedEmbedding_realization P.hom).injective
  let orientation := (diskTopHomologyIso (m + 1) R).addCommGroupIsoToAddEquiv
  have hBasis (j : ULift.{u} (Fin b)) : basis' j =
      SSetPair.homologyMap (singularDiskMap (disks j)) R (m + 1) (orientation (ULift.up 1)) := by
    rw [singularDiskMap_eq_adjoint (P := P)]
    exact (hRep (basis' j)).choose_spec.symm
  have hOld (k : ℕ) (hk : k ≠ m + 1) :
      IsZero ((realizationSingularPair.obj P).homology R k) := by
    have hz : IsZero (P.homology R k) := by
      rcases lt_or_gt_of_ne hk with h | h
      · exact hLower k h
      · exact hAbove k h
    exact hz.of_iso ((relativeSimplicialHomologyIsoSingularHomology R k).app P).symm
  have hZero := isZero_integralMappingCylinderHomology_of_basis_attachment disks
    hModel orientation basis' hBasis hOld
  let : X.obj.KanComplex := X.property
  exact finiteOriginalKanModel_of_acyclicAttachment f disks hModel hX
    (preserve b disks hDegree hA) hZero

/-- A finite simplicial model of the actual attachment can be mapped into the original
Kan target in the realization class of the projected extension. Truncated relative
vanishing is preserved under this replacement. -/
private theorem finiteStageOverOriginalKanTarget
    {A B : SSet.{u}} [B.KanComplex] (f : A ⟶ B) {J : Type u} [Finite J] {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hSource : SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left))
    (R : AddCommGrpCat.{u}) (d : ℕ) (hRel : ∀ k ≤ d,
      IsZero ((realizationSingularPair.obj (newAttachmentPair disks)).homology R k)) :
    ∃ K : SSet.{u}, K.Finite ∧ SimplyConnectedSpace (toTop.obj K) ∧
      ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ B),
        (toTop.map g).hom.Homotopic ((projectedAttachmentMap disks).hom.comp e.toFun) ∧
        ∀ k ≤ d, IsZero ((mappingCylinderPair g).homology R k) := by
  have hNextModel := model disks hModel
  obtain ⟨K, hK, ⟨e⟩⟩ := FiniteCellAssembly.finite_simplicialModel_of_model hNextModel
  obtain ⟨eCounit, _⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1
    (counit_he_of_model hNextModel)
  have hConn := e.simplyConnectedSpace_iff.mpr (eCounit.simplyConnectedSpace_iff.mp hSource)
  let φ : toTop.obj K ⟶ attachment disks := TopCat.ofHom e.toFun
  let p := RealizedMappingCylinder.projection f
  let v := TopCat.toSSet.map p
  let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
  let a := TopCat.toSSet.map extendToCyl
  let i := sSetTopAdj.homEquiv K (attachment disks) φ
  let η := sSetTopAdj.unit.app B
  let cap := φ ≫ projectedAttachmentMap disks
  obtain ⟨g, hH, _⟩ := exists_originalKan_map_realizationClass cap
  have hi : simplicialGeometricWeakEquivalences i :=
    FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e
  have hv : simplicialGeometricWeakEquivalences v :=
    (singular_map_weakEquivalence_iff p).2
      (RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f)
  have hη : simplicialGeometricWeakEquivalences η := simplicialGeometricWeakEquivalences_unit B
  have hStrict : SSet.Homotopy (𝟙 _ ≫ (a ≫ v)) (a ≫ v) := by
    rw [Category.id_comp]
    exact SSet.RelativeMorphism.Homotopy.refl (SSet.RelativeMorphism.botEquiv.symm (a ≫ v))
  have ha : ∀ k ≤ d, IsZero ((mappingCylinderPair a).homology R k) := by
    intro k hk
    exact (hRel k hk).of_iso ((relativeSimplicialHomologyIsoSingularHomology R k).app _)
  have hProj : ∀ k ≤ d, IsZero ((mappingCylinderPair (a ≫ v)).homology R k) :=
    (cylinderHomology_vanishingThrough_iff_of_homotopySquare a (a ≫ v) (𝟙 _) v
      (simplicialGeometricWeakEquivalences.of_isIso _) hv hStrict R d).1 ha
  have hAdj : sSetTopAdj.homEquiv K (toTop.obj B) cap = i ≫ (a ≫ v) := by
    change sSetTopAdj.homEquiv K (toTop.obj B) (φ ≫ (extendToCyl ≫ p)) = _
    rw [Adjunction.homEquiv_naturality_right, Functor.map_comp]
  have hUnit : sSetTopAdj.homEquiv K (toTop.obj B) (toTop.map g) = g ≫ η := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality g).symm
  have hSquare := (homotopic_iff_singularAdjoint cap (toTop.map g)).1 hH.symm
  rw [hAdj, hUnit] at hSquare
  obtain ⟨H⟩ := hSquare
  exact ⟨K, hK, hConn, e, g, hH, (cylinderHomology_vanishingThrough_iff_of_homotopySquare
    g (a ≫ v) i η hi hη H R d).2 hProj⟩

set_option backward.isDefEq.respectTransparency false in
/-- Advance a finite simply connected simplicial source over the original compact Kan target.
After adjoining a finite family of relative disks, return another finite simply connected
simplicial source over that same target. Relative vanishing advances by one degree, and the
new source satisfies the corresponding upper and torsion-free top absolute bounds. -/
private theorem advanceFiniteOriginalKanStage
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    {A : SSet.{u}} [A.Finite] (f : A ⟶ X.obj) (m : ℕ) (hDegree : 2 ≤ m + 1)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hA : SimplyConnectedSpace (toTop.obj A))
    (preserve : ∀ (b : ℕ) (disks : ULift.{u} (Fin b) →
        RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (m + 1)),
      2 ≤ m + 1 → SimplyConnectedSpace (toTop.obj A) →
        SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left))
    (hOldAbs : ∀ k, m < k → IsZero ((TopCat.toSSet.obj (toTop.obj A)).homology
      (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hOldRel : ∀ k, k ≤ m →
      IsZero ((mappingCylinderPair f).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k))
    (hRep : Function.Surjective (fun q : RealizedRelativeDisk
        (realizedPairArrow (mappingCylinderPair f)) (m + 1) ↦
      SSetPair.homologyMap q.adjoint integralCoefficients.{u} (m + 1)
        ((diskTopHomologyIso (m + 1) integralCoefficients.{u}).hom (ULift.up 1)))) :
    ∃ K : SSet.{u}, K.Finite ∧ FiniteCellAssembly.Model (toTop.obj K) ∧
      SimplyConnectedSpace (toTop.obj K) ∧
      ∃ g : K ⟶ X.obj,
        (∀ k, k ≤ m + 1 →
          IsZero ((mappingCylinderPair g).homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
        (∀ k, m + 1 < k → IsZero ((TopCat.toSSet.obj (toTop.obj K)).homology
          (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
        Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (toTop.obj K)).homology
          (C := AddCommGrpCat.{u}) integralCoefficients.{u} (m + 1)) := by
  let R : AddCommGrpCat.{u} := integralCoefficients.{u}
  let P := mappingCylinderPair f
  obtain ⟨_, hFinite, _⟩ := exists_finite_bound_integralMappingCylinderHomology X hCompact f
  let : Module.Finite ℤ (P.homology (C := AddCommGrpCat.{u}) R (m + 1)) := hFinite (m + 1)
  let e : P.homology (C := AddCommGrpCat.{u}) R (m + 1) ≅
      (realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u}) R (m + 1) :=
    (relativeSimplicialHomologyIsoSingularHomology R (m + 1)).app P
  have hFiniteSing : Module.Finite ℤ
      ((realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u}) R (m + 1)) :=
    Module.Finite.of_surjective e.hom.hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective e.hom).1 inferInstance)
  have hRelSing (k : ℕ) (hk : k < m + 1) :
      IsZero ((realizationSingularPair.obj P).homology R k) :=
    (hOldRel k (by omega)).of_iso ((relativeSimplicialHomologyIsoSingularHomology R k).app P).symm
  obtain ⟨b, disks, _, _, _, hSource, hRel, hUpper, hFree⟩ :=
    advanceFiniteStage f m hDegree hModel hA preserve hOldAbs hRelSing hFiniteSing hRep
  let : X.obj.KanComplex := X.property
  obtain ⟨K, hK, hConn, E, g, _, hRel'⟩ :=
    finiteStageOverOriginalKanTarget f disks hModel hSource R (m + 1) hRel
  let u := TopCat.toSSet.map (TopCat.ofHom E.toFun)
  have hu : simplicialGeometricWeakEquivalences u :=
    (singular_map_weakEquivalence_iff _).2
      (isWeakHomotopyEquivalence_of_homotopyInverse E.toFun E.invFun
        E.left_inv.some E.right_inv.some)
  have hQuasi := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hu
  have hIso (k : ℕ) : IsIso (SSet.homologyMap u R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  let := hK
  let := finite_realizationCWCells K
  have hKModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex (realizationCW K)
  refine ⟨K, hK, hKModel, hConn, g, hRel', ?_, ?_⟩
  · intro k hk
    exact (hUpper k hk).of_iso (asIso (SSet.homologyMap u R k))
  · let := hFree
    let L := (SSet.homologyMap u R (m + 1)).hom.toIntLinearMap
    exact Function.Injective.moduleIsTorsionFree L
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance) (map_smul L)

/-- Attaching the relative disks in degree at least two preserves simple connectivity. -/
private theorem wallStageConnectivityProvider
    {A B : SSet.{u}} (f : A ⟶ B) (m : ℕ)
    (hModel : FiniteCellAssembly.Model (toTop.obj A)) (b : ℕ)
    (disks : ULift.{u} (Fin b) → RealizedRelativeDisk
      (realizedPairArrow (mappingCylinderPair f)) (m + 1))
    (hDegree : 2 ≤ m + 1) (hSource : SimplyConnectedSpace (toTop.obj A)) :
    SimplyConnectedSpace (toTop.obj (newAttachmentPair disks).left) := by
  exact simplyConnected_nextWallSource (P := mappingCylinderPair f) disks hModel
    (hSource := hSource) hDegree

/-- The invariants of a finite simply connected stage over the original simplicial target. -/
private def HasFiniteWallStage (B : SSet.{u}) (m : ℕ) : Prop :=
  ∃ K : SSet.{u}, K.Finite ∧ FiniteCellAssembly.Model (toTop.obj K) ∧
    SimplyConnectedSpace (toTop.obj K) ∧
    ∃ f : K ⟶ B,
      (∀ k ≤ m, IsZero ((mappingCylinderPair f).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      (∀ k, m < k → IsZero ((TopCat.toSSet.obj (toTop.obj K)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (toTop.obj K)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} m)

open RealizedMappingCylinder in
/-- The detector gives vanishing of the lower based relative homotopy sets from the
truncated relative homology bound of the same actual cylinder. -/
private theorem cylinderRange_lowerRelativeHomotopy
    {A B : SSet.{u}} (f : A ⟶ B)
    [SimplyConnectedSpace (toTop.obj A)] [SimplyConnectedSpace (toTop.obj B)]
    (m : ℕ) (h : ∀ k ≤ m, IsZero ((mappingCylinderPair f).homology
      (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) :
    ∀ k < m, ∀ a : sourceSubspace f, Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange f a)) := by
  have hSource := simplyConnectedSpace_sourceSubspace f
  have hCyl := simplyConnectedSpace_cylinder f
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      let := hSource
      let := hCyl
      exact cylinderRange_relativeDegreeOne f
    | succ k =>
      apply firstNonzeroRelativeVanishing_cylinderRange f hCyl hSource (k + 1) (Nat.succ_pos k)
      · intro j hj
        exact ih j hj (lt_trans hj hk)
      · let e := (relativeSimplicialHomologyIsoSingularHomology
          integralCoefficients.{u} (k + 2)).app (mappingCylinderPair f)
        let e' := (SSetPair.homologyFunctor integralCoefficients.{u} (k + 2)).mapIso
          (singularPairIsoSubspace f)
        exact (h (k + 2) (by omega)).of_iso (e ≪≫ e').symm

/-- A vertex gives the actual point stage. Relative Hurewicz in degree two supplies its
relative homology bound using degree-one pointed exactness. -/
private theorem finiteWallPointStage (B : SSet.{u}) (hB : SimplyConnectedSpace (toTop.obj B)) (v : B _⦋0⦌) :
    let K : SSet.{u} := Δ[0]
    let f : K ⟶ B := SSet.yonedaEquiv.symm v
    K.Finite ∧ FiniteCellAssembly.Model (toTop.obj K) ∧ SimplyConnectedSpace (toTop.obj K) ∧
      (∀ k ≤ 1, IsZero ((mappingCylinderPair f).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      (∀ k, 1 < k → IsZero ((TopCat.toSSet.obj (toTop.obj K)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) ∧
      Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (toTop.obj K)).homology
        (C := AddCommGrpCat.{u}) integralCoefficients.{u} 1) := by
  let K : SSet.{u} := Δ[0]
  let f : K ⟶ B := SSet.yonedaEquiv.symm v
  let := standardSimplex_simplyConnected 0
  have hK : SimplyConnectedSpace (toTop.obj K) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace (toTop.obj K) := hK
  let := hB
  let := finite_realizationCWCells K
  have hModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex (realizationCW K)
  have hLow : ∀ k < 1, ∀ a : RealizedMappingCylinder.sourceSubspace f,
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange f a)) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    let := RealizedMappingCylinder.simplyConnectedSpace_sourceSubspace f
    let := RealizedMappingCylinder.simplyConnectedSpace_cylinder f
    exact cylinderRange_relativeDegreeOne f
  let := RealizedMappingCylinder.simplyConnectedSpace_cylinder f
  obtain ⟨hRel, _⟩ := firstNonzeroWallGeneration f (RealizedMappingCylinder.simplyConnectedSpace_sourceSubspace f)
    inferInstance 1 Nat.zero_lt_one hLow
  let R : AddCommGrpCat.{u} := integralCoefficients.{u}
  have hAbs (k : ℕ) (hk : 0 < k) :
      IsZero ((TopCat.toSSet.obj (toTop.obj K)).homology (C := AddCommGrpCat.{u}) R k) :=
    (K.isZero_homology_of_hasDimensionLT R k 1 hk).of_iso
      ((simplicialHomologyIsoSingularHomology R k).app K).symm
  refine ⟨inferInstance, hModel, hK, ?_, fun k hk ↦ hAbs k (by omega), ?_⟩
  · intro k hk
    exact (hRel k hk).of_iso ((relativeSimplicialHomologyIsoSingularHomology R k).app (mappingCylinderPair f))
  · let := AddCommGrpCat.subsingleton_of_isZero (hAbs 1 Nat.zero_lt_one)
    exact Subsingleton.to_moduleIsTorsionFree

/-- A simply connected realization supplies a vertex and hence a finite point stage. -/
private theorem initialFiniteWallStage (B : SSet.{u}) (hB : SimplyConnectedSpace (toTop.obj B)) : HasFiniteWallStage B 1 := by
  let := hB
  let x : toTop.obj B := Classical.arbitrary _
  obtain ⟨v, _⟩ := π₀.mk_surjective ((realizationComponentEquiv B).symm (ZerothHomotopy.mk x))
  obtain ⟨hK, hModel, hConn, hRel, hAbs, hTop⟩ := finiteWallPointStage B hB v
  exact ⟨Δ[0], hK, hModel, hConn, SSet.yonedaEquiv.symm v, hRel, hAbs, hTop⟩

open RealizedMappingCylinder in
/-- The two relative Hurewicz inputs provide the oriented disk classes at the next stage. -/
private theorem wallDiskClasses_of_stage
    {A B : SSet.{u}} (f : A ⟶ B) (hA : SimplyConnectedSpace (toTop.obj A))
    (hB : SimplyConnectedSpace (toTop.obj B)) (m : ℕ) (hm : 0 < m)
    (hRel : ∀ k ≤ m, IsZero ((mappingCylinderPair f).homology
      (C := AddCommGrpCat.{u}) integralCoefficients.{u} k)) :
    WallDiskClassesSurjective f (m + 1) := by
  let := hA
  let := hB
  let := simplyConnectedSpace_cylinder f
  exact (firstNonzeroWallGeneration f (simplyConnectedSpace_sourceSubspace f) inferInstance m hm
    (cylinderRange_lowerRelativeHomotopy f m hRel)).2

/-- Repeating the checked attachment transition constructs a finite approximation through
any positive degree over the same original compact Kan target. -/
private theorem finiteWallStage_in_every_positive_degree
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hX : SimplyConnectedSpace (toTop.obj X.obj)) (m : ℕ) (hm : 0 < m) :
    HasFiniteWallStage X.obj m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  clear hm
  induction n with
  | zero => exact initialFiniteWallStage X.obj hX
  | succ n ih =>
    obtain ⟨K, hK, hModel, hA, f, hRel, hAbs, _⟩ := ih
    let := hK
    have hRep := wallDiskClasses_of_stage f hA hX (n + 1) (Nat.succ_pos n) hRel
    exact advanceFiniteOriginalKanStage X hCompact f (n + 1) (by omega) hModel hA
      (wallStageConnectivityProvider f (n + 1) hModel) hAbs hRel hRep

/-- A compact simply connected Kan complex has a finite simplicial model over the original
Kan target. This is the simply connected clause of HTT Remark 5.4.1.6. -/
theorem simplyConnectedWallConverse (X : KanCat.{u})
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hX : SimplyConnectedSpace (toTop.obj X.obj)) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f := by
  obtain ⟨bound, _, hBound⟩ :=
    exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces X hCompact
  let m := max 1 (bound - 1)
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hUpper (k : ℕ) (hk : m < k) :
      IsZero (X.obj.homology (C := AddCommGrpCat.{u}) integralCoefficients.{u} k) := by
    apply hBound
    have hle : bound - 1 ≤ m := le_max_right _ _
    omega
  obtain ⟨K, hK, hModel, hA, f, hRel, hAbs, hTop⟩ :=
    finiteWallStage_in_every_positive_degree X hCompact hX m hm
  let := hK
  have hRep := wallDiskClasses_of_stage f hA hX m hm hRel
  exact finiteOriginalKanModel_of_lastStage X hCompact f m (by omega) hModel hA hX
    (wallStageConnectivityProvider f m hModel) hUpper hAbs hTop
    (fun k hk ↦ hRel k (by omega)) hRep

end

end HigherToposTheory.WallBoundary
