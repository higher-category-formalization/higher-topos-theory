module

public import HigherToposTheory.Chapter5.RealizedDiskAttachment

import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The singular pair of the disk attachment

The old skeleton is identified with its image with the subspace topology.
The adjoint realization comparison gives a map into this actual singular pair,
under which each simplicial cell pair maps to the given characteristic disk.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.RelativeDiskAttachment

open FiniteCellAssembly

noncomputable section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

private theorem closedEmbedding_sheets :
    Topology.IsClosedEmbedding (FiniteFamily.sigInc (J := J) (inclusion.{u} n)) := by
  have hi := isClosedEmbedding_realization (simplexDiskPair.{u} n).hom
  refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _) ?_ ?_
  · rintro ⟨j, x⟩ ⟨k, y⟩ h
    change (⟨j, inclusion n x⟩ : Σ _ : J, toTop.obj (simplexDiskPair n).right) =
      ⟨k, inclusion n y⟩ at h
    have hjk : j = k := congrArg Sigma.fst h
    subst k
    exact congrArg (Sigma.mk (β := fun _ : J ↦ toTop.obj (simplexDiskPair n).left) j)
      (hi.injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  · intro S hS
    refine isClosed_sigma_iff.mpr fun j ↦ ?_
    have hj : (Sigma.mk (β := fun _ : J ↦ toTop.obj (simplexDiskPair n).right) j) ⁻¹'
        (FiniteFamily.sigInc (J := J) (inclusion n) '' S) =
        inclusion n '' ((Sigma.mk (β := fun _ : J ↦ toTop.obj (simplexDiskPair n).left) j) ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨⟨k, x⟩, hx, hxz⟩
        change (⟨k, inclusion n x⟩ : Σ _ : J, toTop.obj (simplexDiskPair n).right) =
          ⟨j, z⟩ at hxz
        have hkj : k = j := congrArg Sigma.fst hxz
        subst k
        exact ⟨x, hx, eq_of_heq (Sigma.mk.inj_iff.1 hxz).2⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨j, x⟩, hx, rfl⟩
    rw [hj]
    exact hi.isClosedMap _ (hS.preimage continuous_sigmaMk)

/-- The old stage embeds as a closed subspace of the attachment.
The characterization of the inverse images follows the closed-embedding
pushout argument in `SpacesOverBaseModel`. -/
theorem oldIn_isClosedEmbedding : Topology.IsClosedEmbedding (oldIn disks) := by
  let k := TopCat.ofHom (FiniteFamily.sigInc (J := J) (inclusion.{u} n))
  let a := TopCat.ofHom (FiniteFamily.sigMap (fun j ↦ (disks j).left.hom))
  let r := pushout.inr a k
  let sq := (IsPushout.of_hasPushout a k).flip
  let sqType := sq.map (forget TopCat)
  have hk : Topology.IsClosedEmbedding k := closedEmbedding_sheets
  have hinj : Function.Injective (oldIn disks) :=
    Types.pushoutCocone_inr_injective_of_isColimit sqType.isColimit hk.injective
  have hp := Types.isPullback_of_isPushout sqType hk.injective
  refine .of_continuous_injective_isClosedMap (oldIn disks).hom.continuous hinj ?_
  intro S hS
  have hOld : oldIn disks ⁻¹' (oldIn disks '' S) = S := Set.preimage_image_eq S hinj
  have hNew : r ⁻¹' (oldIn disks '' S) = k '' (a ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨w, hw₁, hw₂⟩ := Types.exists_of_isPullback hp y x hxy.symm
      exact ⟨w, show a w ∈ S by rwa [show a w = x from hw₂], hw₁⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨a w, hw, (ConcreteCategory.congr_hom sq.w w).symm⟩
  refine (TopCat.isClosed_iff_of_isColimit sq.cocone sq.isColimit _).2 ?_
  rintro (_ | _ | _)
  · change IsClosed ((r ∘ k) ⁻¹' (oldIn disks '' S))
    rw [Set.preimage_comp, hNew]
    exact (hk.isClosedMap _ (hS.preimage a.hom.continuous)).preimage k.hom.continuous
  · exact hNew.symm ▸ hk.isClosedMap _ (hS.preimage a.hom.continuous)
  · exact hOld.symm ▸ hS

/-- The old-stage homeomorphism onto its image uses the actual attaching pushout. -/
def oldInRangeIso : X ≅ TopCat.of (Set.range (oldIn disks)) :=
  TopCat.isoOfHomeo (oldIn_isClosedEmbedding disks).isEmbedding.toHomeomorph

/-- The inclusion of the old-stage image with its subspace topology. -/
abbrev rangeIn : TopCat.of (Set.range (oldIn disks)) ⟶ attachment disks :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

@[reassoc (attr := simp)]
theorem oldInRangeIso_hom_rangeIn :
    (oldInRangeIso disks).hom ≫ rangeIn disks = oldIn disks := by
  ext x
  rfl

/-- The comparison into the singular pair of the actual old-stage image. -/
def singularComparison :
    simplicialAttachmentPair disks ⟶ singularSubsetPair (Set.range (oldIn disks)) := by
  let b := (oldInRangeIso disks).hom
  let q := realizeComparison disks
  refine SSetPair.homMk (TopCat.toSSet.map b) (sSetTopAdj.homEquiv _ _ q) ?_
  change TopCat.toSSet.map b ≫ TopCat.toSSet.map (rangeIn disks) =
    simplicialOldIn disks ≫ sSetTopAdj.homEquiv _ _ q
  rw [← Functor.map_comp, oldInRangeIso_hom_rangeIn, ← Adjunction.homEquiv_naturality_left,
    realizeComparison_old, Adjunction.homEquiv_naturality_right]
  have h : sSetTopAdj.homEquiv _ X (sSetTopAdj.counit.app X) = 𝟙 _ := by
    apply (sSetTopAdj.homEquiv _ X).symm.injective
    rw [Equiv.symm_apply_apply]
    simp [Adjunction.homEquiv_counit]
  change _ = sSetTopAdj.homEquiv _ X (sSetTopAdj.counit.app X) ≫ TopCat.toSSet.map (oldIn disks)
  rw [h, Category.id_comp]

@[reassoc]
theorem simplicialCellPair_singularComparison (j : J) :
    simplicialCellPair disks j ≫ singularComparison disks = characteristicSingularPairMap disks j := by
  have hr : (simplicialCellPair disks j ≫ singularComparison disks).right =
      (characteristicSingularPairMap disks j).right := by
    rw [characteristicSingularPairMap_right]
    change simplicialCell disks j ≫ sSetTopAdj.homEquiv _ _ (realizeComparison disks) = _
    rw [← Adjunction.homEquiv_naturality_left, realizeComparison_cell]
    rfl
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (singularSubsetPair (Set.range (oldIn disks))).hom).1
    rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w, hr]
  · exact hr

/-- The simplicial attachment maps to the singular set of the realized attachment
by a geometric weak equivalence. -/
theorem geometricWeakEquivalence_singularComparison_right (hX : Model X) :
    simplicialGeometricWeakEquivalences (singularComparison disks).right := by
  obtain ⟨e, he⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1
    (realizeComparison_he disks hX)
  change simplicialGeometricWeakEquivalences (sSetTopAdj.homEquiv _ _ (realizeComparison disks))
  have heq : TopCat.ofHom e.toFun = realizeComparison disks := by
    apply ConcreteCategory.hom_ext
    exact DFunLike.congr_fun he
  rw [← heq]
  exact FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e

/-- For stages with a finite model, the comparison induces an isomorphism on relative
simplicial homology with coefficients in any abelian group in the same universe. -/
theorem isIso_homologyMap_singularComparison (hX : Model X) (R : AddCommGrpCat.{u}) (k : ℕ) :
    IsIso (SSetPair.homologyMap (singularComparison disks) R k) := by
  have hl : simplicialGeometricWeakEquivalences (singularComparison disks).left := by
    change simplicialGeometricWeakEquivalences (TopCat.toSSet.map (oldInRangeIso disks).hom)
    exact MorphismProperty.of_isIso _ _
  have := quasiIso_pairChainComplexMap_of_geometricWeakEquivalences R _ hl
    (geometricWeakEquivalence_singularComparison_right disks hX)
  exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance

end

end HigherToposTheory.RelativeDiskAttachment
