module

public import HigherToposTheory.Chapter4.PointedMappingFibration
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
public import HigherToposTheory.Chapter4.FatUndercategoryFibres

/-!
# Mapping fibrations and the internal hom of spaces

For the pointed-spaces construction used with
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237),
the strict target fibre at a Kan complex is a simplicial set of maps between
pointed fibres. The left and right mapping-space inclusions of HTT Corollary
4.2.1.8 compare each pointed fibre with the corresponding Kan complex in the
universe of the nerve. Precomposition and postcomposition then compare the
target fibre with the lifted internal hom. This gives an evaluation criterion
for the actual Yoneda map on fibres.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

/-- The internal hom comparison of simplicial universe lift, induced by
evaluation and the monoidal comparison across the two Hom universes. -/
def simplicialULiftExpComparison (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj ((ihom X).obj Y) ⟶
      (ihom ((SSet.uliftFunctor.{v, u}).obj X)).obj ((SSet.uliftFunctor.{v, u}).obj Y) :=
  let F := SSet.uliftFunctor.{v, u}
  curry (Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y))

private theorem uncurry_map_simplicialULiftExpComparison {X Y T : SSet.{u}}
    (a : T ⟶ (ihom X).obj Y) :
    uncurry ((SSet.uliftFunctor.{v, u}).map a ≫ simplicialULiftExpComparison.{u, v} X Y) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} X T ≫
        (SSet.uliftFunctor.{v, u}).map (uncurry a) := by
  rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]

/-- The exponential comparison of simplicial universe lift is an
isomorphism, obtained by descending each standard-simplex probe. -/
theorem isIso_simplicialULiftExpComparison (X Y : SSet.{u}) :
    IsIso (simplicialULiftExpComparison.{u, v} X Y) := by
  let F := SSet.uliftFunctor.{v, u}
  let ff : F.FullyFaithful := fullyFaithfulSSetULift
  let f := simplicialULiftExpComparison.{u, v} X Y
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  let A := SSet.stdSimplex.{u}.obj d.unop
  let B := SSet.stdSimplex.{max u v}.obj d.unop
  let e : F.obj A ≅ B := uliftStdIso d.unop
  let e' : F.obj (X ⊗ A) ≅ F.obj X ⊗ B :=
    (asIso (Functor.LaxMonoidal.μ F X A)).symm ≪≫ (Iso.refl (F.obj X) ⊗ᵢ e)
  let L : (A ⟶ (ihom X).obj Y) ≃ (B ⟶ F.obj ((ihom X).obj Y)) :=
    ff.homEquiv.trans (Iso.homCongr e (Iso.refl _))
  let R : (A ⟶ (ihom X).obj Y) ≃ (B ⟶ (ihom (F.obj X)).obj (F.obj Y)) :=
    (((ihom.adjunction X).homEquiv A Y).symm.trans ff.homEquiv).trans
      ((Iso.homCongr e' (Iso.refl _)).trans ((ihom.adjunction (F.obj X)).homEquiv B (F.obj Y)))
  have h (a : A ⟶ (ihom X).obj Y) : L a ≫ f = R a := by
    apply uncurry_injective
    change uncurry (((e.inv ≫ F.map a) ≫ 𝟙 _) ≫ f) =
      uncurry (curry ((e'.inv ≫ F.map (uncurry a)) ≫ 𝟙 _))
    rw [Category.comp_id, Category.comp_id, uncurry_curry]
    rw [Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison]
    simp only [e', Iso.trans_inv, Iso.symm_inv, asIso_hom, tensorIso_inv,
      Iso.refl_inv, id_tensorHom, Category.assoc]
    rfl
  let E := (SSet.yonedaEquiv.symm.trans (L.symm.trans R)).trans SSet.yonedaEquiv
  have ha (a : (F.obj ((ihom X).obj Y)).obj d) : E a = f.app d a := by
    change SSet.yonedaEquiv (R (L.symm (SSet.yonedaEquiv.symm a))) = f.app d a
    rw [← h, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun a ↦ f.app d a)
  rw [← funext ha]
  exact E.bijective

/-- The exponential comparison commutes with restriction along a map of
small simplicial sets. -/
theorem simplicialULiftExpComparison_pre {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map ((pre f).app Q) ≫ simplicialULiftExpComparison.{u, v} A Q =
      simplicialULiftExpComparison.{u, v} B Q ≫
        (pre ((SSet.uliftFunctor.{v, u}).map f)).app ((SSet.uliftFunctor.{v, u}).obj Q) := by
  have hp : uncurry ((pre f).app Q) = f ▷ ((ihom B).obj Q) ≫ (ihom.ev B).app Q := by
    simpa only [Category.id_comp, uncurry_id_eq_ev] using
      uncurry_pre_app (X := Q) (𝟙 ((ihom B).obj Q)) f
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_pre_app, hp,
    simplicialULiftExpComparison, uncurry_curry, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_left_assoc]

private abbrev liftedSpace (X : KanCat.{u}) := (SSet.uliftFunctor.{u + 1, u}).obj X.obj

private abbrev pointedFiber (X : KanCat.{u}) := pointedSpaceFiber (spaces.ofKan X)

private theorem pointedFiber_kan (X : KanCat.{u}) : (pointedFiber X).KanComplex :=
  pointedSpaceFiber_kan (spaces.ofKan X)

private def pointedFiberLeftMappingIso (X : KanCat.{u}) :
    pointedFiber X ≅ leftMappingSpace (spaces.ofKan onePointSpace) (spaces.ofKan X) := by
  have h : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace) :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  exact pullbackSymmetry _ _ ≪≫
    eqToIso (congrArg (fun a ↦ simplicialUndercategoryFiber a (SSet.const (spaces.ofKan X))) h) ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _

/-- The actual pointed fibre maps into the cylinder mapping space. -/
def pointedFiberToCylinder (X : KanCat.{u}) :
    pointedSpaceFiber (spaces.ofKan X) ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan X) :=
  (pointedFiberLeftMappingIso X).hom ≫ leftMappingSpaceToCylinderFiber _ _

private def undercategoryToFixedSource {S : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ S}
    {a : S _⦋0⦌} (h : p = SSet.const a) : simplicialUndercategory p ⟶ fixedSourceArrows a := by
  subst p
  exact (simplicialUndercategoryIsoShared _).hom ≫ pointUndercategoryToFixedSourceArrows a

private theorem undercategoryToFixedSource_projection {S : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ S}
    {a : S _⦋0⦌} (h : p = SSet.const a) :
    undercategoryToFixedSource h ≫ fixedSourceArrowsTarget a = simplicialUndercategoryProjection p := by
  subst p
  rw [undercategoryToFixedSource, Category.assoc, pointUndercategoryToFixedSourceArrows_target,
    simplicialUndercategoryIsoShared_projection]

/-- Pointed spaces give cylinders starting at the one-point space. -/
def pointedSpacesToFixedSourceArrows :
    simplicialUndercategory onePointSpaceVertex.{u} ⟶ fixedSourceArrows (spaces.ofKan onePointSpace) :=
  undercategoryToFixedSource (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm

/-- Target evaluation is the original pointed-spaces projection. -/
@[reassoc]
theorem pointedSpacesToFixedSourceArrows_target :
    pointedSpacesToFixedSourceArrows.{u} ≫ fixedSourceArrowsTarget (spaces.ofKan onePointSpace) =
      pointedSpacesProjection :=
  undercategoryToFixedSource_projection _

set_option backward.isDefEq.respectTransparency false in
private theorem undercategoryToFixedSource_fiber {S : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ S}
    {a : S _⦋0⦌} (h : p = SSet.const a) (x : S _⦋0⦌) :
    (eqToIso (congrArg (fun k ↦ simplicialUndercategoryFiber k (SSet.const x)) h)).hom ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace a x).hom ≫
        leftMappingSpaceToCylinderFiber a x ≫ (fixedSourceTargetFiberIso a x).inv ≫
          pullback.fst (fixedSourceArrowsTarget a) (SSet.const x : Δ[0] ⟶ S) =
      pullback.fst (simplicialUndercategoryProjection p) (SSet.const x : Δ[0] ⟶ S) ≫
        undercategoryToFixedSource h := by
  subst p
  rw [eqToIso.hom, eqToHom_refl, Category.id_comp, ← pointUndercategoryToFixedSourceArrowsFiber_comp_iso]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  unfold pointUndercategoryToFixedSourceArrowsFiber
  dsimp only [_root_.id]
  rw [pullback.lift_fst, ← Category.assoc]
  rw [simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst, Category.assoc]
  rfl

/-- The strict pointed fibre comparison uses the total-space arrow
comparison and keeps the actual target fixed. -/
theorem pointedFiberToCylinder_fixedSource (X : KanCat.{u}) :
    pointedFiberToCylinder X ≫
        (fixedSourceTargetFiberIso (spaces.ofKan onePointSpace) (spaces.ofKan X)).inv ≫
        pullback.fst (fixedSourceArrowsTarget (spaces.ofKan onePointSpace))
          (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces) =
      pullback.snd (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces) pointedSpacesProjection ≫
        pointedSpacesToFixedSourceArrows := by
  rw [pointedFiberToCylinder, pointedFiberLeftMappingIso, Iso.trans_hom, Iso.trans_hom]
  simp only [Category.assoc]
  rw [undercategoryToFixedSource_fiber, ← Category.assoc, pullbackSymmetry_hom_comp_fst]
  rfl

/-- The lifted Kan complex maps into the same cylinder via the right mapping space. -/
@[expose] def liftedSpaceToCylinder (X : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.obj ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan X) :=
  (SSet.uliftFunctor.{u + 1, u}).map (MonoidalClosed.unitNatIso.app X.obj).hom ≫
    spacesInternalHomToRightMapping onePointSpace X ≫ rightMappingSpaceCylinderInclusion _ _

/-- The comparison of the pointed fibre with the cylinder mapping space
has a simplicial homotopy inverse. -/
theorem pointedFiberToCylinder_inverse (X : KanCat.{u}) :
    HasSimplicialHomotopyInverse (pointedFiberToCylinder X) := by
  let := pointedFiber_kan X
  let := leftMappingSpace_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  let := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan (leftMappingSpaceToCylinderFiber
    (spaces.ofKan onePointSpace) (spaces.ofKan X))).2 ((hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions (spaces.ofKan onePointSpace) (spaces.ofKan X)).2)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [pointedFiberToCylinder, Functor.map_comp]
  infer_instance

private theorem liftedSpaceCylinder_inverse (X : KanCat.{u}) :
    HasSimplicialHomotopyInverse (liftedSpaceToCylinder X) := by
  let : X.obj.KanComplex := X.property
  let := KanCat.kanComplex_sHom onePointSpace X
  let := rightMappingSpace_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  let := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (spacesInternalHomToRightMapping_homotopyInverse onePointSpace X)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion (spaces.ofKan onePointSpace) (spaces.ofKan X))
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [liftedSpaceToCylinder, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- From the lifted Kan complex to its actual pointed fibre, via the right
mapping space into the cylinder and an inverse to the left inclusion. -/
def liftedSpaceToPointedFiber (X : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.obj ⟶ pointedSpaceFiber (spaces.ofKan X) :=
  liftedSpaceToCylinder X ≫ (pointedFiberToCylinder_inverse X).choose

/-- The comparison from the lifted Kan complex to the actual pointed fibre
has a simplicial homotopy inverse. -/
theorem liftedSpaceToPointedFiber_inverse (X : KanCat.{u}) :
    HasSimplicialHomotopyInverse (liftedSpaceToPointedFiber X) := by
  let : X.obj.KanComplex := X.property
  let := pointedFiber_kan X
  let := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  let h := pointedFiberToCylinder_inverse X
  have hg : HasSimplicialHomotopyInverse h.choose :=
    ⟨pointedFiberToCylinder X, h.choose_spec.2, h.choose_spec.1⟩
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hg
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (liftedSpaceCylinder_inverse X)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  change IsIso (toKanHomotopyCategory.map (liftedSpaceToCylinder X ≫ h.choose))
  rw [Functor.map_comp]
  infer_instance

/-- In the cylinder mapping space the chosen comparison agrees up to
homotopy with the map from the lifted Kan complex through the right model. -/
theorem liftedSpaceToPointedFiber_cylinder (X : KanCat.{u}) :
    Nonempty (SSet.Homotopy (liftedSpaceToPointedFiber X ≫ pointedFiberToCylinder X)
      (liftedSpaceToCylinder X)) := by
  obtain ⟨H⟩ := (pointedFiberToCylinder_inverse X).choose_spec.2
  simpa only [liftedSpaceToPointedFiber, Category.assoc, Category.comp_id] using
    KanHomotopyCategory.homotopy_precomp (liftedSpaceToCylinder X) H

/-- The strict target fibre at `X` of the right fibration associated to `Y`. -/
abbrev pointedMappingTargetFiber (X Y : KanCat.{u}) :=
  pullback (mappingRightFibration pointedSpacesProjection (pointedSpaceFiber (spaces.ofKan Y))).hom
    (SSet.const (X := Δ[0]) (spaces.ofKan X))

/-- The actual fibre map of the point-overcategory Yoneda comparison. -/
@[expose] def pointedMappingYonedaFiberMap (X Y : KanCat.{u}) :
    rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y) ⟶ pointedMappingTargetFiber X Y :=
  vertexFiberMap _ _ (pointedMappingYoneda (spaces.ofKan Y)).left
    (pointedMappingYoneda (spaces.ofKan Y)).w (SSet.const (spaces.ofKan X))

private abbrev targetFiberIso (X Y : KanCat.{u}) :=
  mappingRightFibrationFiberIso pointedSpacesProjection (pointedFiber Y) (SSet.const (spaces.ofKan X))

private theorem targetFiber_kan (X Y : KanCat.{u}) : (pointedMappingTargetFiber X Y).KanComplex := by
  let := pointedFiber_kan Y
  let : ((ihom (pointedFiber X)).obj (pointedFiber Y)).KanComplex := inferInstance
  let f := (targetFiberIso X Y).hom
  have : Fibration f := (fibration_iff _).2 ((fibrations SSet.{u + 1}).of_isIso f)
  exact isFibrant_of_fibration f

/-- Restriction of the actual target fibre along the comparison of the
source pointed fibre with the lifted Kan complex. -/
def pointedMappingFiberRestrict (X Y : KanCat.{u}) :
    pointedMappingTargetFiber X Y ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj X.obj)).obj (pointedSpaceFiber (spaces.ofKan Y)) :=
  (targetFiberIso X Y).hom ≫ (pre (liftedSpaceToPointedFiber X)).app (pointedFiber Y)

/-- The restriction uses the actual fibre isomorphism and precomposition. -/
theorem pointedMappingFiberRestrict_eq (X Y : KanCat.{u}) :
    pointedMappingFiberRestrict X Y =
      (mappingRightFibrationFiberIso pointedSpacesProjection (pointedSpaceFiber (spaces.ofKan Y))
        (SSet.const (spaces.ofKan X))).hom ≫
      (pre (liftedSpaceToPointedFiber X)).app (pointedSpaceFiber (spaces.ofKan Y)) := by
  rw [pointedMappingFiberRestrict]

/-- The same simplicial set receives the lifted enriched Hom by evaluation
and the comparison of the target Kan complex with its pointed fibre. -/
def pointedMappingFiberPostcompose (X Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj X.obj)).obj (pointedSpaceFiber (spaces.ofKan Y)) :=
  simplicialULiftExpComparison.{u, u + 1} X.obj Y.obj ≫
    (ihom (liftedSpace X)).map (liftedSpaceToPointedFiber Y)

/-- Before currying, the lifted internal hom acts by the lifted evaluation
map followed by the comparison to the actual target pointed fibre. -/
theorem pointedMappingFiberPostcompose_uncurry (X Y : KanCat.{u}) :
    uncurry (pointedMappingFiberPostcompose X Y) =
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) X.obj ((ihom X.obj).obj Y.obj) ≫
        (SSet.uliftFunctor.{u + 1, u}).map ((ihom.ev X.obj).app Y.obj) ≫
          liftedSpaceToPointedFiber Y := by
  rw [pointedMappingFiberPostcompose, uncurry_natural_right, simplicialULiftExpComparison,
    uncurry_curry, Category.assoc]

/-- The leg from the actual strict target fibre has a simplicial homotopy inverse. -/
theorem pointedMappingFiberRestrict_inverse (X Y : KanCat.{u}) :
    HasSimplicialHomotopyInverse (pointedMappingFiberRestrict X Y) := by
  let := pointedFiber_kan Y
  let := targetFiber_kan X Y
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_pre_app (pointedFiber Y) (liftedSpaceToPointedFiber_inverse X))
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [pointedMappingFiberRestrict, Functor.map_comp]
  infer_instance

/-- The leg from the lifted enriched Hom has a simplicial homotopy inverse. -/
theorem pointedMappingFiberPostcompose_inverse (X Y : KanCat.{u}) :
    HasSimplicialHomotopyInverse (pointedMappingFiberPostcompose X Y) := by
  let : Y.obj.KanComplex := Y.property
  let := pointedFiber_kan Y
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_ihom_map (liftedSpace X) (liftedSpaceToPointedFiber_inverse Y))
  have := isIso_simplicialULiftExpComparison.{u, u + 1} X.obj Y.obj
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [pointedMappingFiberPostcompose, Functor.map_comp]
  infer_instance

/-- Converting the domain and codomain of the actual fibre map to the
displayed exponential model gives an equivalent homotopy-inverse test. -/
theorem pointedMappingYonedaFiberMap_inverse_iff (X Y : KanCat.{u}) :
    HasSimplicialHomotopyInverse (pointedMappingYonedaFiberMap X Y) ↔
      HasSimplicialHomotopyInverse (spacesInternalHomToRightMapping X Y ≫
        pointedMappingYonedaFiberMap X Y ≫ pointedMappingFiberRestrict X Y) := by
  let : Y.obj.KanComplex := Y.property
  let := pointedFiber_kan Y
  let := targetFiber_kan X Y
  let := rightMappingSpace_kanComplex (spaces.ofKan X) (spaces.ofKan Y)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (spacesInternalHomToRightMapping_homotopyInverse X Y)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (pointedMappingFiberRestrict_inverse X Y)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    Functor.map_comp, Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]

/-- To prove fibrewise equivalence of the actual pointed Yoneda map, it
suffices to identify its composite in the common exponential with
enriched evaluation up to simplicial homotopy. -/
theorem pointedMappingYonedaFiberMap_inverse_of_evaluation (X Y : KanCat.{u})
    (H : SSet.Homotopy
      (spacesInternalHomToRightMapping X Y ≫ pointedMappingYonedaFiberMap X Y ≫
        pointedMappingFiberRestrict X Y)
      (pointedMappingFiberPostcompose X Y)) :
    HasSimplicialHomotopyInverse (pointedMappingYonedaFiberMap X Y) := by
  let : Y.obj.KanComplex := Y.property
  let := pointedFiber_kan Y
  apply (pointedMappingYonedaFiberMap_inverse_iff X Y).2
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) H]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (pointedMappingFiberPostcompose_inverse X Y)

end

end HigherToposTheory
