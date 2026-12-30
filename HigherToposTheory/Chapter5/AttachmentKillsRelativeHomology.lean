module

public import HigherToposTheory.Chapter5.DiskAttachmentHomology
public import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
public import HigherToposTheory.Chapter5.RelativeSimplicialTriple

import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Killing relative homology by the specified disk attachments

For a monomorphic old-stage map, the cylinder of the extended map contains
both the old stage and the attachment. Its projection compares the full
pair to the old target pair. The map of relative homology in the attachment
degree sends the characteristic classes to the prescribed disk classes.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

instance : Mono (oldIn disks) :=
  (TopCat.mono_iff_injective _).2 (oldIn_isClosedEmbedding disks).injective

/-- The literal singular pair of a monomorphic continuous map. -/
abbrev singularPairOfMono {A B : TopCat.{u}} (v : A ⟶ B) [Mono v] : SSetPair.{u} :=
  .of (TopCat.toSSet.map v)

/-- The disk and boundary adjoints for a monomorphic continuous target map. -/
def singularDiskMap [Mono f] (q : RealizedRelativeDisk (Arrow.mk f) n) :
    simplexDiskPair n ⟶ singularPairOfMono f :=
  SSetPair.homMk (sSetTopAdj.homEquiv _ _ q.left) (sSetTopAdj.homEquiv _ _ q.right) (by
    exact (sSetTopAdj.homEquiv_naturality_left_square (simplexDiskPair n).hom q.right q.left f
      (Arrow.w q).symm).symm)

@[simp]
theorem singularDiskMap_right [Mono f] (q : RealizedRelativeDisk (Arrow.mk f) n) :
    (singularDiskMap q).right = sSetTopAdj.homEquiv _ _ q.right := by
  unfold singularDiskMap
  rfl

/-- The identification of the singular old stage with the actual old-stage image. -/
def oldImagePairComparison :
    singularPairOfMono (oldIn disks) ⟶ singularSubsetPair (Set.range (oldIn disks)) :=
  SSetPair.homMk (TopCat.toSSet.map (oldInRangeIso disks).hom) (𝟙 _) (by
    change TopCat.toSSet.map (oldInRangeIso disks).hom ≫ TopCat.toSSet.map (rangeIn disks) =
      TopCat.toSSet.map (oldIn disks) ≫ 𝟙 _
    rw [← Functor.map_comp, oldInRangeIso_hom_rangeIn, Category.comp_id])

theorem isIso_homologyMap_oldImagePairComparison (R : AddCommGrpCat.{u}) (k : ℕ) :
    IsIso (SSetPair.homologyMap (oldImagePairComparison disks) R k) := by
  have hl : simplicialGeometricWeakEquivalences (oldImagePairComparison disks).left := by
    change simplicialGeometricWeakEquivalences (TopCat.toSSet.map (oldInRangeIso disks).hom)
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hr : simplicialGeometricWeakEquivalences (oldImagePairComparison disks).right := by
    change simplicialGeometricWeakEquivalences (𝟙 (TopCat.toSSet.obj (attachment disks)))
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have := quasiIso_pairChainComplexMap_of_geometricWeakEquivalences R _ hl hr
  exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance

@[reassoc]
theorem singularDiskMap_characteristic_oldImage (j : J) :
    singularDiskMap (characteristicDisk disks j) ≫ oldImagePairComparison disks =
      characteristicSingularPairMap disks j := by
  have hr : (singularDiskMap (characteristicDisk disks j) ≫ oldImagePairComparison disks).right =
      (characteristicSingularPairMap disks j).right := by
    change (singularDiskMap (characteristicDisk disks j)).right ≫ 𝟙 _ = _
    rw [Category.comp_id, singularDiskMap_right, characteristicDisk_right,
      characteristicSingularPairMap_right]
    rfl
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (singularSubsetPair (Set.range (oldIn disks))).hom).1
    rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w, hr]
  · exact hr

private abbrev oldLeg := TopCat.toSSet.map (oldIn disks)
private abbrev extendedMap := TopCat.toSSet.map (extend disks)
private abbrev newLeg := cylLeft (extendedMap disks)

private abbrev innerToFull := SSetPair.tripleIn (oldLeg disks) (newLeg disks)

/-- The projection from the cylinder of the extension compares its pair
with the old target pair. -/
def fullToOld [Mono f] :
    SSetPair.of (TopCat.toSSet.map (oldIn disks) ≫ cylLeft (TopCat.toSSet.map (extend disks))) ⟶
      singularPairOfMono f :=
  SSetPair.homMk (𝟙 _) (cylProj (extendedMap disks)) (by
    change 𝟙 _ ≫ TopCat.toSSet.map f = (oldLeg disks ≫ newLeg disks) ≫ cylProj (extendedMap disks)
    rw [Category.id_comp, Category.assoc, cylLeft_comp_proj, ← Functor.map_comp, oldIn_comp_extend])

theorem isIso_homologyMap_fullToOld [Mono f] (R : AddCommGrpCat.{u}) (k : ℕ) :
    IsIso (SSetPair.homologyMap (fullToOld disks) R k) := by
  have hl : simplicialGeometricWeakEquivalences (fullToOld disks).left := by
    change simplicialGeometricWeakEquivalences (𝟙 (TopCat.toSSet.obj X))
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hr : simplicialGeometricWeakEquivalences (fullToOld disks).right := by
    change simplicialGeometricWeakEquivalences (cylProj (extendedMap disks))
    exact RealizedMappingCylinder.projection_isWeakHomotopyEquivalence (extendedMap disks)
  have := quasiIso_pairChainComplexMap_of_geometricWeakEquivalences R _ hl hr
  exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem characteristic_to_old [Mono f] (j : J) :
    singularDiskMap (characteristicDisk disks j) ≫ innerToFull disks ≫ fullToOld disks =
      singularDiskMap (disks j) := by
  have hr : (singularDiskMap (characteristicDisk disks j) ≫ innerToFull disks ≫
        fullToOld disks).right = (singularDiskMap (disks j)).right := by
    change (singularDiskMap (characteristicDisk disks j)).right ≫
      newLeg disks ≫ cylProj (extendedMap disks) = _
    have hp : newLeg disks ≫ cylProj (extendedMap disks) = extendedMap disks :=
      cylLeft_comp_proj (extendedMap disks)
    rw [hp, singularDiskMap_right, characteristicDisk_right, singularDiskMap_right]
    change sSetTopAdj.homEquiv (simplexDiskPair n).right (attachment disks)
        (TopCat.ofHom (cell disks j)) ≫ TopCat.toSSet.map (extend disks) =
      sSetTopAdj.homEquiv (simplexDiskPair n).right Y (disks j).right
    rw [← Adjunction.homEquiv_naturality_right]
    apply congrArg (sSetTopAdj.homEquiv (simplexDiskPair n).right Y)
    apply ConcreteCategory.hom_ext
    exact extend_cell disks j
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (singularPairOfMono f).hom).1
    rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w, hr]
  · exact hr

/-- Attaching a family of disks whose classes generate relative homology in
degree `m + 1` kills that group in the cylinder pair of the extended map. -/
theorem isZero_integralMappingCylinderHomology_of_attachment
    {m : ℕ} [Mono f] (disks : J → RealizedRelativeDisk (Arrow.mk f) (m + 1))
    (hX : FiniteCellAssembly.Model X)
    (z : (simplexDiskPair.{u} (m + 1)).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1))
    (hspan : Submodule.span ℤ (Set.range (fun j ↦
      SSetPair.homologyMap (C := AddCommGrpCat.{u}) (singularDiskMap (disks j))
        (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1) z)) = ⊤) :
    IsZero ((mappingCylinderPair (TopCat.toSSet.map (extend disks))).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1)) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let i := SSetPair.homologyMap (innerToFull disks) R (m + 1)
  let p := SSetPair.homologyMap (fullToOld disks) R (m + 1)
  let L := (i ≫ p).hom.toIntLinearMap
  have hp : IsIso p := isIso_homologyMap_fullToOld disks R (m + 1)
  have hle : Submodule.span ℤ (Set.range (fun j ↦
      SSetPair.homologyMap (singularDiskMap (disks j)) R (m + 1) z)) ≤ LinearMap.range L := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    refine ⟨SSetPair.homologyMap (singularDiskMap (characteristicDisk disks j)) R (m + 1) z, ?_⟩
    have h : SSetPair.homologyMap (singularDiskMap (characteristicDisk disks j)) R (m + 1) ≫
        i ≫ p = SSetPair.homologyMap (singularDiskMap (disks j)) R (m + 1) := by
      dsimp only [i, p]
      rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, characteristic_to_old]
    exact ConcreteCategory.congr_hom h z
  have hs : Function.Surjective L := LinearMap.range_eq_top.1
    (top_unique (hspan ▸ hle))
  have hi : Epi i := (AddCommGrpCat.epi_iff_surjective i).2 fun x ↦ by
    obtain ⟨y, hy⟩ := hs (p x)
    exact ⟨y, (AddCommGrpCat.mono_iff_injective p).1 inferInstance hy⟩
  have hq := isIso_homologyMap_oldImagePairComparison disks R m
  have hz : IsZero ((singularPairOfMono (oldIn disks)).homology R m) :=
    (isZero_singularAttachmentHomology disks hX R m (by omega)).of_iso
      (asIso (SSetPair.homologyMap (oldImagePairComparison disks) R m))
  exact SSetPair.isZero_outerHomology_of_epi_tripleIn (oldLeg disks) (newLeg disks) R m hi hz

/-- Attaching disks preserves vanishing of the old relative homology
in all degrees below the attachment degree, including degree zero. -/
theorem isZero_mappingCylinderHomology_of_attachment_of_lt [Mono f]
    (hX : FiniteCellAssembly.Model X) (R : AddCommGrpCat.{u}) (k : ℕ) (hk : k < n)
    (hOld : IsZero ((singularPairOfMono f).homology R k)) :
    IsZero ((mappingCylinderPair (TopCat.toSSet.map (extend disks))).homology R k) := by
  have := isIso_homologyMap_fullToOld disks R k
  refine SSetPair.isZero_outerHomology_of_isZero (oldLeg disks) (newLeg disks) R k
    (hOld.of_iso (asIso (SSetPair.homologyMap (fullToOld disks) R k))) ?_
  intro l hl
  have := isIso_homologyMap_oldImagePairComparison disks R l
  exact (isZero_singularAttachmentHomology disks hX R l (by omega)).of_iso
    (asIso (SSetPair.homologyMap (oldImagePairComparison disks) R l))

set_option backward.isDefEq.respectTransparency false in
/-- Attaching disks representing a basis of the last relative homology group makes the extended
map acyclic. In the next degree, injectivity of the characteristic-class map prevents the
attachment from creating new relative homology. -/
theorem isZero_integralMappingCylinderHomology_of_basis_attachment
    [Mono f] {m : ℕ} (disks : J → RealizedRelativeDisk (Arrow.mk f) (m + 1))
    (hX : FiniteCellAssembly.Model X)
    (orientation : ULift.{u} ℤ ≃+ (simplexDiskPair.{u} (m + 1)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1))
    (basis : Module.Basis J ℤ ((singularPairOfMono f).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1)))
    (hBasis : ∀ j, basis j = SSetPair.homologyMap (singularDiskMap (disks j))
      (AddCommGrpCat.of (ULift.{u} ℤ)) (m + 1) (orientation (ULift.up 1)))
    (hOld : ∀ k, k ≠ m + 1 → IsZero ((singularPairOfMono f).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) k)) (k : ℕ) :
    IsZero ((mappingCylinderPair (TopCat.toSSet.map (extend disks))).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let i := SSetPair.homologyMap (innerToFull disks) R (m + 1)
  let p := SSetPair.homologyMap (fullToOld disks) R (m + 1)
  let q := SSetPair.homologyMap (oldImagePairComparison disks) R (m + 1)
  have : IsIso p := isIso_homologyMap_fullToOld disks R (m + 1)
  have : IsIso q := isIso_homologyMap_oldImagePairComparison disks R (m + 1)
  obtain ⟨b, hb⟩ := exists_basis_integralSingularAttachmentHomology disks hX orientation
  let bInner := b.map (asIso q).addCommGroupIsoToAddEquiv.toIntLinearEquiv.symm
  have hInner (j : J) : bInner j =
      SSetPair.homologyMap (singularDiskMap (characteristicDisk disks j)) R (m + 1)
        (orientation (ULift.up 1)) := by
    apply (AddCommGrpCat.mono_iff_injective q).1 inferInstance
    have h : SSetPair.homologyMap (singularDiskMap (characteristicDisk disks j)) R (m + 1) ≫ q =
        SSetPair.homologyMap (characteristicSingularPairMap disks j) R (m + 1) := by
      dsimp only [q]
      rw [← SSetPair.homologyMap_comp, singularDiskMap_characteristic_oldImage]
    calc
      q (bInner j) = b j := by
        change (asIso q).addCommGroupIsoToAddEquiv
          ((asIso q).addCommGroupIsoToAddEquiv.symm (b j)) = b j
        exact (asIso q).addCommGroupIsoToAddEquiv.apply_symm_apply _
      _ = SSetPair.homologyMap (characteristicSingularPairMap disks j) R (m + 1)
          (orientation (ULift.up 1)) := hb j
      _ = _ := (ConcreteCategory.congr_hom h (orientation (ULift.up 1))).symm
  have hLinear : (i ≫ p).hom.toIntLinearMap =
      (bInner.equiv basis (Equiv.refl J)).toLinearMap := by
    apply bInner.ext
    intro j
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hInner, hBasis]
    have h : SSetPair.homologyMap (singularDiskMap (characteristicDisk disks j)) R (m + 1) ≫
        i ≫ p = SSetPair.homologyMap (singularDiskMap (disks j)) R (m + 1) := by
      dsimp only [i, p]
      rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, characteristic_to_old]
    exact ConcreteCategory.congr_hom h (orientation (ULift.up 1))
  have : IsIso (i ≫ p) := (ConcreteCategory.isIso_iff_bijective (i ≫ p)).2 (by
    change Function.Bijective (i ≫ p).hom.toIntLinearMap
    rw [hLinear]
    exact (bInner.equiv basis (Equiv.refl J)).bijective)
  have : IsIso i := IsIso.of_isIso_comp_right i p
  have hInnerZero (l : ℕ) (hl : l ≠ m + 1) :
      IsZero ((singularPairOfMono (oldIn disks)).homology R l) := by
    have := isIso_homologyMap_oldImagePairComparison disks R l
    exact (isZero_singularAttachmentHomology disks hX R l hl).of_iso
      (asIso (SSetPair.homologyMap (oldImagePairComparison disks) R l))
  by_cases hk : k = m + 1
  · subst k
    exact SSetPair.isZero_outerHomology_of_epi_tripleIn (oldLeg disks) (newLeg disks) R m
      (show Epi i from inferInstance) (hInnerZero m (by omega))
  have := isIso_homologyMap_fullToOld disks R k
  have hFull := (hOld k hk).of_iso (asIso (SSetPair.homologyMap (fullToOld disks) R k))
  by_cases hNext : k = m + 2
  · subst k
    exact SSetPair.isZero_outerHomology_succ_of_mono_tripleIn (oldLeg disks) (newLeg disks) R
      (m + 1) (show Mono i from inferInstance) hFull
  exact SSetPair.isZero_outerHomology_of_isZero (oldLeg disks) (newLeg disks) R k hFull
    (fun l hl ↦ hInnerZero l (by omega))

end

end HigherToposTheory.RelativeDiskAttachment
