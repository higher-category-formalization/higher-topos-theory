module

public import HigherToposTheory.Chapter5.HomologicalWhitehead
public import HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology

import all HigherToposTheory.Chapter5.CubeSimplexOrientation
import all HigherToposTheory.Chapter5.RealizedMappingCylinder
import all HigherToposTheory.Chapter5.RealizedRelativeDisk
import all HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology
import LeanFormalizations.Topology.RelativeHurewiczTheorem

/-!
# Oriented disk representatives in a realized mapping cylinder

Transport the integral orientation of the Book simplex to the Shared full-boundary cube
pair. Relative Hurewicz in the source subspace of a realized cylinder then gives
representatives by actual realized disks for the prescribed relative classes.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.CubeSimplexOrientation HigherToposTheory.RelativeDiskAttachment
open scoped Topology unitInterval

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

open RealizedMappingCylinder

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- The realized source inclusion of the Book's cylinder, based at a point of the realized
source. -/
private def basedCylinder {A B : SSet.{u}} (f : A ⟶ B) (a : SSet.toTop.obj A) : BasedTopPair.{u} :=
  ⟨TopPair.of (RealizedMappingCylinder.source f)
    (isClosedEmbedding_realization (cylLeft f)).isEmbedding, a⟩

/-- A specified comparison of the domains lets the Book's actual realized-disk API
consume the relative cube, including its strict boundary map. -/
private def asRealizedDisk {A B : SSet.{u}} (f : A ⟶ B) (a : SSet.toTop.obj A)
    {n : ℕ} (p : RelGenLoop (Fin n) (basedCylinder f a))
    (e : realizedPairArrow (simplexDiskPair.{u} (n + 1)) ⟶
      Arrow.mk (Cube.boundaryPair.{u} (n + 1)).map) :
    RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (n + 1) :=
  e ≫ Arrow.homMk (TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom p))
    (TopCat.ofHom (RelGenLoop.cubeMap p))
    (RelGenLoop.toCubeBoundaryPairHom_comm p)

section

private def boundaryLiftHomeo (d : ℕ) :
    ULift.{u} (Cube.boundary (Fin d)) ≃ₜ (Cube.boundaryPair.{u} d).snd where
  toFun x := ⟨ULift.up x.down.val, x.down.property⟩
  invFun x := ULift.up ⟨x.val.down, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_uliftUp.comp continuous_subtype_val).comp continuous_uliftDown).subtype_mk _
  continuous_invFun :=
    continuous_uliftUp.comp
      ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)

/-- The two presentations of the full boundary commute with the same ambient inclusion. -/
private def bookToSharedCubePairIso (d : ℕ) :
    cubePair.{u} d ≅ Arrow.mk (Cube.boundaryPair.{u} d).map :=
  Arrow.isoMk (TopCat.isoOfHomeo (boundaryLiftHomeo d)) (Iso.refl _)
    (TopCat.ext fun _ ↦ rfl)

/-- The domain comparison required by the forwarded realized disk construction. -/
private def simplexToSharedCube (d : ℕ) :
    realizedPairArrow (simplexDiskPair.{u} d) ⟶ Arrow.mk (Cube.boundaryPair.{u} d).map :=
  (cubeToSimplexPairIso d).inv ≫ (bookToSharedCubePairIso d).hom

/-- The actual relative cube, with its full boundary, read as a realized simplex disk. -/
private def realizedDisk {A B : SSet.{u}} (f : A ⟶ B) (a : SSet.toTop.obj A)
    {n : ℕ} (p : RelGenLoop (Fin n) (basedCylinder f a)) :
    RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) (n + 1) :=
  asRealizedDisk f a p (simplexToSharedCube (n + 1))

/-- The actual map of the cube into the realized cylinder before projection. -/
private def cylinderCubePairMap {A B : SSet.{u}} (f : A ⟶ B)
    (a : SSet.toTop.obj A) {n : ℕ} (p : RelGenLoop (Fin n) (basedCylinder f a)) :
    cubePair (n + 1) ⟶ Arrow.mk (RealizedMappingCylinder.source f) :=
  (bookToSharedCubePairIso (n + 1)).hom ≫ (RelGenLoop.toCubeBoundaryPairHom p).hom

end

section

/-- Singularize the strict comparison of the two full-boundary cube pairs. -/
private def bookToSharedSingularCubeIso (d : ℕ) :
    singularCubePair.{u} d ≅ TopPair.toSSetPair.obj (Cube.boundaryPair.{u} d) :=
  let e := TopCat.toSSet.mapArrow.mapIso (bookToSharedCubePairIso d)
  MorphismProperty.Arrow.isoMk (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    (Arrow.w e.hom)

/-- Use the realized Book simplex to orient the Shared cube pair. -/
private def sharedOrientation (d : ℕ) : integralCoefficients.{u} ≅
    (TopPair.toSSetPair.obj (Cube.boundaryPair.{u} d)).homology (C := AddCommGrpCat.{u})
      integralCoefficients d :=
  cubeTopHomologyIso d integralCoefficients ≪≫
    (SSetPair.homologyFunctor (C := AddCommGrpCat.{u}) integralCoefficients d).mapIso (bookToSharedSingularCubeIso.{u} d)

variable {A B : SSet.{u}} (f : A ⟶ B) (a : SSet.toTop.obj A)

/-- On each actual representative the Shared class at the Book orientation is the Book
disk class in the original cylinder pair. -/
private theorem integralHomologyClass_mk_eq_disk {n : ℕ}
    (p : RelGenLoop (Fin n) (basedCylinder f a)) :
    RelHomotopySet.integralHomologyClass ((sharedOrientation.{u} (n + 1)).hom (ULift.up 1))
      (RelHomotopySet.mk p) =
      SSetPair.homologyMap (C := AddCommGrpCat.{u}) (realizedDisk f a p).adjoint integralCoefficients (n + 1)
        ((diskTopHomologyIso (n + 1) integralCoefficients).hom (ULift.up 1)) := by
  let _ : Mono (RealizedMappingCylinder.source f) :=
    (TopCat.mono_iff_injective _).2 (isClosedEmbedding_realization (cylLeft f)).injective
  have hmap :
      (bookToSharedSingularCubeIso.{u} (n + 1)).hom ≫
        TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p) =
      singularCubePairMap (cylinderCubePairMap f a p) := by
    apply MorphismProperty.Arrow.Hom.ext
    · change TopCat.toSSet.map (bookToSharedCubePairIso (n + 1)).hom.left ≫
        TopCat.toSSet.map (TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom p)) = _
      exact (TopCat.toSSet.map_comp _ _).symm
    · change TopCat.toSSet.map (bookToSharedCubePairIso (n + 1)).hom.right ≫
        TopCat.toSSet.map (TopPair.Hom.fst (RelGenLoop.toCubeBoundaryPairHom p)) = _
      exact (TopCat.toSSet.map_comp _ _).symm
  rw [RelHomotopySet.integralHomologyClass_mk]
  change _ =
    SSetPair.homologyMap (C := AddCommGrpCat.{u}) (realizedDisk f a p).adjoint integralCoefficients (n + 1)
      ((diskTopHomologyIso (n + 1) integralCoefficients).hom (ULift.up 1))
  have h := SSetPair.homologyMap_comp (C := AddCommGrpCat.{u})
    (bookToSharedSingularCubeIso.{u} (n + 1)).hom
    (TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p)) integralCoefficients (n + 1)
  have h' := ConcreteCategory.congr_hom h (cubeGenerator.{u} (n + 1))
  rw [hmap, CategoryTheory.comp_apply] at h'
  change _ = SSetPair.homologyMap (C := AddCommGrpCat.{u})
    (TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p)) integralCoefficients (n + 1)
    ((sharedOrientation.{u} (n + 1)).hom (ULift.up 1)) at h'
  have hDisk : realizedDisk f a p =
      (cubeToSimplexPairIso (n + 1)).inv ≫ cylinderCubePairMap f a p :=
    Category.assoc _ _ _
  refine h'.symm.trans ?_
  rw [hDisk]
  exact homologyMap_cubeGenerator (cylinderCubePairMap f a p)

end

section

variable {A B : SSet.{u}} (f : A ⟶ B)

/-- Regard a range-based cube as a cube based in the original realized source. -/
private def cubeFromSourceRange (a : sourceSubspace f) {n : ℕ}
    (p : RelGenLoop (Fin n) (basedCylinderRange f a)) :
    RelGenLoop (Fin n) (basedCylinder f ((realizationSourceIsoRange (mappingCylinderPair f)).inv a)) := by
  let e := realizationSourceIsoRange (mappingCylinderPair f)
  refine RelGenLoop.mk p.val ?_ ?_
  · intro t
    obtain ⟨b, hb⟩ := RelGenLoop.apply_zero_mem_range p t
    obtain ⟨c, hc⟩ := b.property
    exact ⟨c, hc.trans hb⟩
  · intro s t h
    have he : (e.hom (e.inv a)).val = a.val := by
      exact congrArg Subtype.val (ConcreteCategory.congr_hom e.inv_hom_id a)
    exact (p.property.2 s t h).trans
      (he.symm.trans (realizationSourceIsoRange_hom_val (mappingCylinderPair f) (e.inv a)))

private def sourceToRange (a : sourceSubspace f) :
    (basedCylinder f ((realizationSourceIsoRange (mappingCylinderPair f)).inv a)).pair ⟶
      (basedCylinderRange f a).pair :=
  TopPair.ofHom (𝟙 _) (realizationSourceIsoRange (mappingCylinderPair f)).hom (by
    change (realizationSourceIsoRange (mappingCylinderPair f)).hom ≫
      (TopPair.ofSubset (sourceSubspace f)).map = source f ≫ 𝟙 _
    rw [Category.comp_id]
    apply ConcreteCategory.hom_ext
    exact realizationSourceIsoRange_hom_val (mappingCylinderPair f))

private theorem singular_sourceToRange (a : sourceSubspace f) :
    TopPair.toSSetPair.map (sourceToRange f a) = (singularPairIsoSubspace f).hom := by
  apply MorphismProperty.Arrow.Hom.ext
  · rfl
  · exact TopCat.toSSet.map_id _

private theorem cubeFromSourceRange_comp (a : sourceSubspace f) {n : ℕ}
    (p : RelGenLoop (Fin n) (basedCylinderRange f a)) :
    RelGenLoop.toCubeBoundaryPairHom (cubeFromSourceRange f a p) ≫ sourceToRange f a =
      RelGenLoop.toCubeBoundaryPairHom p := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.val_injective
    exact (realizationSourceIsoRange_hom_val (mappingCylinderPair f) _).trans
      ((TopPair.Hom.w_apply (RelGenLoop.toCubeBoundaryPairHom (cubeFromSourceRange f a p)) x).trans
        (TopPair.Hom.w_apply (RelGenLoop.toCubeBoundaryPairHom p) x).symm)
  · change TopCat.ofHom (RelGenLoop.cubeMap (cubeFromSourceRange f a p)) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl

/-- The range isomorphism sends the Book disk class to the class of the original range cube
with the canonical simplex orientation. -/
private theorem diskClass_toSourceRange (a : sourceSubspace f) {n : ℕ}
    (p : RelGenLoop (Fin n) (basedCylinderRange f a)) :
    let q := realizedDisk f ((realizationSourceIsoRange (mappingCylinderPair f)).inv a)
      (cubeFromSourceRange f a p)
    let R := integralCoefficients.{u}
    ((SSetPair.homologyFunctor R (n + 1)).mapIso (singularPairIsoSubspace f)).hom
        (SSetPair.homologyMap q.adjoint R (n + 1)
          ((diskTopHomologyIso (n + 1) R).hom (ULift.up 1))) =
      RelHomotopySet.integralHomologyClass ((sharedOrientation.{u} (n + 1)).hom (ULift.up 1))
        (RelHomotopySet.mk p) := by
  let R := integralCoefficients.{u}
  let b := (realizationSourceIsoRange (mappingCylinderPair f)).inv a
  let p' := cubeFromSourceRange f a p
  let z := (sharedOrientation.{u} (n + 1)).hom (ULift.up 1)
  change ((SSetPair.homologyFunctor R (n + 1)).mapIso (singularPairIsoSubspace f)).hom
    (SSetPair.homologyMap (realizedDisk f b p').adjoint R (n + 1)
      ((diskTopHomologyIso (n + 1) R).hom (ULift.up 1))) = _
  rw [← integralHomologyClass_mk_eq_disk f b p', RelHomotopySet.integralHomologyClass_mk,
    RelHomotopySet.integralHomologyClass_mk]
  have hm := congrArg (TopPair.toSSetPair.map) (cubeFromSourceRange_comp f a p)
  rw [Functor.map_comp, singular_sourceToRange] at hm
  change TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p') ≫
    (singularPairIsoSubspace f).hom = TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p) at hm
  have h := ConcreteCategory.congr_hom
    (SSetPair.homologyMap_comp (TopPair.toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p'))
      (singularPairIsoSubspace f).hom R (n + 1)) z
  rw [hm, CategoryTheory.comp_apply] at h
  exact h.symm

end

/-- The oriented disk classes used by the attachment consumer for the original mapping
cylinder pair. -/
abbrev WallDiskClassesSurjective {A B : SSet.{u}} (f : A ⟶ B) (d : ℕ) : Prop :=
  Function.Surjective (fun q : RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d ↦
    SSetPair.homologyMap q.adjoint (AddCommGrpCat.of (ULift.{u} ℤ)) d
      ((diskTopHomologyIso d (AddCommGrpCat.of (ULift.{u} ℤ))).hom (ULift.up 1)))

/-- Shared relative Hurewicz supplies the lower vanishing and actual oriented disk
representatives required by the finite Wall stage. -/
theorem firstNonzeroWallGeneration :
    ∀ {A B : SSet.{u}} (f : A ⟶ B),
    SimplyConnectedSpace (RealizedMappingCylinder.sourceSubspace f) →
    PathConnectedSpace (toTop.obj (mappingCylinder f)) →
    ∀ m : ℕ, 0 < m →
      (∀ k < m, ∀ a : RealizedMappingCylinder.sourceSubspace f,
        Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange f a))) →
      (∀ k ≤ m, IsZero ((realizationSingularPair.obj (mappingCylinderPair f)).homology
        (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) ∧
      WallDiskClassesSurjective f (m + 1) := by
  intro A B f hSource hCylinder m hm hLower
  let := hSource
  let := hCylinder
  let a : sourceSubspace f := Classical.arbitrary _
  let X := basedCylinderRange f a
  let : PathConnectedSpace X.pair.snd :=
    inferInstanceAs (PathConnectedSpace (sourceSubspace f))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hComponents (x : X.pair.fst) : ∃ b : X.pair.snd, Joined (X.pair.map b) x :=
    ⟨a, PathConnectedSpace.joined a.val x⟩
  have hLow (k : ℕ) (hk : k + 1 < n + 2) : Subsingleton (RelHomotopySet (Fin k) X) :=
    hLower k (by omega) a
  obtain ⟨hZero, hClasses⟩ :=
    X.relativeHurewicz n hComponents hLow (sharedOrientation.{u} (n + 2))
  constructor
  · intro k hk
    let e := (SSetPair.homologyFunctor integralCoefficients.{u} k).mapIso (singularPairIsoSubspace f)
    exact (hZero k (by omega)).of_iso e
  · intro y
    let e := (SSetPair.homologyFunctor integralCoefficients.{u} (n + 2)).mapIso
      (singularPairIsoSubspace f)
    obtain ⟨c, hc⟩ := hClasses (e.hom y)
    obtain ⟨p, rfl⟩ := RelHomotopySet.mk_surjective c
    let q := realizedDisk f ((realizationSourceIsoRange (mappingCylinderPair f)).inv a)
      (cubeFromSourceRange f a p)
    refine ⟨q, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
    exact (diskClass_toSourceRange f a p).trans hc

end

end HigherToposTheory.WallBoundary
