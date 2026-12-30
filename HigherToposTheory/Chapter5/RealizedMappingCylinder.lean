module

public import HigherToposTheory.Chapter1.RealizedSimplicialCylinder
public import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
public import HigherToposTheory.Chapter5.RealizationHomology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import HigherToposTheory.Chapter1.RealizedWhitehead

/-!
# Realized mapping cylinders and their source subspaces

Realizing the simplicial mapping cylinder gives the topological pushout of the
time-one inclusion along the realized map. The other endpoint realizes to the
source inclusion. Its image, with the subspace topology, supplies the source of
the topological pair used for relative disks in the finite-cell argument for
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
The realized cylinder inherits simple connectivity from the target, and the
source subspace inherits it from the source realization.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial MonoidalCategory unitInterval

universe u

namespace HigherToposTheory

noncomputable section

/-- Singular simplicial sets of a space and an actual subspace, with the singular inclusion. -/
@[expose] def singularSubsetPair {T : TopCat.{u}} (B : Set T) : SSetPair.{u} := by
  let i : TopCat.of B ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have : Mono i := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  exact SSetPair.of (TopCat.toSSet.map i)

/-- The source realization of a simplicial pair is homeomorphic to its image. -/
def realizationSourceIsoRange (P : SSetPair.{u}) :
    SSet.toTop.obj P.left ≅ TopCat.of (Set.range (SSet.toTop.map P.hom)) :=
  TopCat.isoOfHomeo (isClosedEmbedding_realization P.hom).isEmbedding.toHomeomorph

@[simp]
theorem realizationSourceIsoRange_hom_val (P : SSetPair.{u}) (x : SSet.toTop.obj P.left) :
    ((realizationSourceIsoRange P).hom x).val = SSet.toTop.map P.hom x := by
  unfold realizationSourceIsoRange
  rfl

/-- The realized singular pair agrees with the singular pair of the actual image subspace. -/
def realizationSingularPairIsoRange (P : SSetPair.{u}) :
    realizationSingularPair.obj P ≅ singularSubsetPair (Set.range (SSet.toTop.map P.hom)) := by
  let f := SSet.toTop.map P.hom
  let i : TopCat.of (Set.range f) ⟶ SSet.toTop.obj P.right :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have he : (realizationSourceIsoRange P).hom ≫ i = f := by
    apply ConcreteCategory.hom_ext
    exact realizationSourceIsoRange_hom_val P
  refine MorphismProperty.Arrow.isoMk (TopCat.toSSet.mapIso (realizationSourceIsoRange P))
    (Iso.refl _) ?_
  change TopCat.toSSet.map (realizationSourceIsoRange P).hom ≫ TopCat.toSSet.map i =
    TopCat.toSSet.map f ≫ 𝟙 _
  rw [← Functor.map_comp, he, Category.comp_id]

namespace RealizedMappingCylinder

/-- The map into the topological prism at time `t`. -/
def timeFace (A : SSet.{u}) (t : I) :
    SSet.toTop.obj A ⟶ TopCat.of (I × SSet.toTop.obj A) :=
  TopCat.ofHom ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩

/-- The prism map into the realization of the simplicial mapping cylinder. -/
def prism {A B : SSet.{u}} (f : A ⟶ B) :
    TopCat.of (I × SSet.toTop.obj A) ⟶ SSet.toTop.obj (mappingCylinder f) :=
  (TopCat.isoOfHomeo (X := SSet.toTop.obj (A ⊗ Δ[1]))
    (Y := TopCat.of (I × SSet.toTop.obj A)) (RealizedPrism.cylinderHomeo A)).inv ≫
      SSet.toTop.map (cylInl f)

/-- The source inclusion of the realized mapping-cylinder pair. -/
abbrev source {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.toTop.obj A ⟶ SSet.toTop.obj (mappingCylinder f) :=
  SSet.toTop.map (cylLeft f)

/-- The projection from the realized mapping cylinder to the realized target. -/
abbrev projection {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.toTop.obj (mappingCylinder f) ⟶ SSet.toTop.obj B :=
  SSet.toTop.map (cylProj f)

/-- The realized cylinder projection is a weak homotopy equivalence, since its section
is the realization of an anodyne extension. -/
theorem projection_isWeakHomotopyEquivalence {A B : SSet.{u}} (f : A ⟶ B) :
    IsWeakHomotopyEquivalence (projection f).hom := by
  change simplicialGeometricWeakEquivalences (cylProj f)
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_precomp
    (W' := simplicialGeometricWeakEquivalences) (cylInr f)
  · exact simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_cylInr f)
  · rw [cylInr_comp_proj]
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The cylinder realization is simply connected when the target realization is. -/
theorem simplyConnectedSpace_cylinder {A B : SSet.{u}} (f : A ⟶ B)
    [SimplyConnectedSpace (SSet.toTop.obj B)] :
    SimplyConnectedSpace (SSet.toTop.obj (mappingCylinder f)) :=
  (realizedWhitehead (projection f) (projection_isWeakHomotopyEquivalence f)).simplyConnectedSpace

/-- The topological pushout square glues the time-one face along the original realized map. -/
theorem isPushout {A B : SSet.{u}} (f : A ⟶ B) :
    IsPushout (timeFace A 1) (SSet.toTop.map f) (prism f) (SSet.toTop.map (cylInr f)) := by
  let e : SSet.toTop.obj (A ⊗ Δ[1]) ≅ TopCat.of (I × SSet.toTop.obj A) :=
    TopCat.isoOfHomeo (RealizedPrism.cylinderHomeo A)
  refine ((mappingCylinder_isPushout f).map SSet.toTop).of_iso
    (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_ ?_
  · apply ConcreteCategory.hom_ext
    intro x
    exact RealizedPrism.cylinderHomeo_endpoint true x
  · change SSet.toTop.map (cylInl f) ≫ 𝟙 _ = e.hom ≫ e.inv ≫ SSet.toTop.map (cylInl f)
    simp
  · change SSet.toTop.map (cylInr f) ≫ 𝟙 _ = 𝟙 _ ≫ SSet.toTop.map (cylInr f)
    simp

@[reassoc (attr := simp)]
theorem timeFace_zero_comp_prism {A B : SSet.{u}} (f : A ⟶ B) :
    timeFace A 0 ≫ prism f = source f := by
  let e : SSet.toTop.obj (A ⊗ Δ[1]) ≅ TopCat.of (I × SSet.toTop.obj A) :=
    TopCat.isoOfHomeo (RealizedPrism.cylinderHomeo A)
  have h : SSet.toTop.map (SSet.ι₀ (X := A)) ≫ e.hom = timeFace A 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    exact RealizedPrism.cylinderHomeo_endpoint false x
  change timeFace A 0 ≫ e.inv ≫ SSet.toTop.map (cylInl f) =
    SSet.toTop.map (cylLeft f)
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ι₀_comp_cylInl]

@[reassoc (attr := simp)]
theorem source_comp_projection {A B : SSet.{u}} (f : A ⟶ B) :
    source f ≫ projection f = SSet.toTop.map f := by
  rw [← SSet.toTop.map_comp, cylLeft_comp_proj]

/-- The source of the realized mapping cylinder with its subspace topology. -/
abbrev sourceSubspace {A B : SSet.{u}} (f : A ⟶ B) :
    Set (SSet.toTop.obj (mappingCylinder f)) :=
  Set.range (source f)

/-- The actual source subspace is simply connected when the source realization is. -/
theorem simplyConnectedSpace_sourceSubspace {A B : SSet.{u}} (f : A ⟶ B)
    [SimplyConnectedSpace (SSet.toTop.obj A)] :
    SimplyConnectedSpace (sourceSubspace f) := by
  let e : SSet.toTop.obj A ≃ₜ sourceSubspace f :=
    TopCat.homeoOfIso (realizationSourceIsoRange (mappingCylinderPair f))
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The realized mapping-cylinder pair in the singular model with an actual subspace. -/
def singularPairIsoSubspace {A B : SSet.{u}} (f : A ⟶ B) :
    realizationSingularPair.obj (mappingCylinderPair f) ≅ singularSubsetPair (sourceSubspace f) :=
  realizationSingularPairIsoRange (mappingCylinderPair f)

private theorem isZero_singularSubsetPair_homology_iff_mappingCylinderPair
    {A B : SSet.{u}} (f : A ⟶ B) (R : AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((singularSubsetPair (sourceSubspace f)).homology R n) ↔
      IsZero ((mappingCylinderPair f).homology R n) := by
  let e₁ := (relativeSimplicialHomologyIsoSingularHomology R n).app (mappingCylinderPair f)
  let e₂ := (SSetPair.homologyFunctor R n).mapIso (singularPairIsoSubspace f)
  exact (e₁ ≪≫ e₂).symm.isZero_iff

/-- If the original map induces homology isomorphisms, the realization of its mapping cylinder
relative to its actual source subspace has zero singular homology with the same coefficients. -/
theorem isZero_singularSubsetPair_homology {A B : SSet.{u}} (f : A ⟶ B) (R : AddCommGrpCat.{u})
    (hf : ∀ n, IsIso (SSet.homologyMap f R n)) (n : ℕ) :
    IsZero ((singularSubsetPair (sourceSubspace f)).homology R n) :=
  (isZero_singularSubsetPair_homology_iff_mappingCylinderPair f R n).2
    (isZero_mappingCylinderPair_homology f R hf n)

/-- The relative singular homology of the realized mapping cylinder and its actual source
subspace vanishes exactly when the original map induces simplicial homology isomorphisms. -/
theorem isZero_singularSubsetPair_homology_iff {A B : SSet.{u}} (f : A ⟶ B) (R : AddCommGrpCat.{u}) :
    (∀ n, IsZero ((singularSubsetPair (sourceSubspace f)).homology R n)) ↔
      ∀ n, IsIso (SSet.homologyMap f R n) :=
  (forall_congr' (isZero_singularSubsetPair_homology_iff_mappingCylinderPair f R)).trans
    (isZero_mappingCylinderPair_homology_iff f R)

end RealizedMappingCylinder

end

end HigherToposTheory
