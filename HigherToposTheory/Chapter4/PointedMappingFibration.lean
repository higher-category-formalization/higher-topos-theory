module

public import HigherToposTheory.Chapter3.MappingRightFibration
public import HigherToposTheory.Chapter4.FilteredPointedRightCones
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

/-!
# The mapping fibration associated with pointed spaces

The dependent product of the constant fibre at a point is a right
fibration. Right Yoneda evaluation supplies a map from the actual point
overcategory whose value at the identity is the identity of the fibre.
For a filtered strict Kan cocone satisfying the geometric test of
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237),
restriction of sections into the mapping fibration is a trivial Kan
fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.modelCategoryQuillen
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev pointMap {S : SSet.{u}} (y : S _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ S := SSet.const y

/-- The identity of the shared point overcategory transported to the
Book's actual point overcategory. -/
def actualPointOvercategoryIdentity {S : SSet.{u}} (y : S _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ S) :=
  SSet.const (pointOvercategoryIdentity y) ≫ (simplicialOvercategoryIsoShared (pointMap y)).inv

@[reassoc]
theorem actualPointOvercategoryIdentity_projection {S : SSet.{u}} (y : S _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫ simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S) = SSet.const y := by
  have h := (simplicialOvercategoryIsoShared (pointMap y)).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection (pointMap y)).symm
  rw [actualPointOvercategoryIdentity, Category.assoc, h, pointOvercategoryIdentity_comp_projection]

/-- The Book identity corresponds to the identity of the shared point overcategory. -/
theorem actualPointOvercategoryIdentity_shared {S : SSet.{u}} (y : S _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫
        (simplicialOvercategoryIsoShared (SSet.const y : Δ[0] ⟶ S)).hom =
      SSet.const (pointOvercategoryIdentity y) := by
  rw [actualPointOvercategoryIdentity, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual identity point classifies the constant two-vertex join diagram. -/
theorem actualPointOvercategoryIdentity_evaluation {S : SSet.{u}} (y : S _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ S) Δ[0] (actualPointOvercategoryIdentity y)).val =
      SSet.const y := by
  let adj := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk (pointMap y))
  let f := adj.symm (SSet.const (pointOvercategoryIdentity y))
  have h := simplicialOvercategoryIsoShared_homEquiv (pointMap y) (actualPointOvercategoryIdentity y)
  erw [actualPointOvercategoryIdentity_shared y] at h
  have h' := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [show adj f = SSet.const (pointOvercategoryIdentity y) from Equiv.apply_symm_apply _ _] at h'
  have hv : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [hv, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  have hv' : (SSet.const (X := Δ[0]) (pointOvercategoryIdentity y)).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = pointOvercategoryIdentity y := by
    change (leftJoinExtensions (pointMap y)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (pointOvercategoryIdentity y) = pointOvercategoryIdentity y
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  erw [hv'] at h'
  exact h.symm.trans (h'.symm.trans (pointOvercategoryIdentity_right y))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pointYoneda_map {S : SSet.{u}} [S.Quasicategory] (R : Over S)
    (hR : rightFibrations R.hom) (y : S _⦋0⦌) (d : Over.mk (pointMap y) ⟶ R) :
    ∃ f : Over.mk (simplicialOvercategoryProjection (pointMap y)) ⟶ R,
      actualPointOvercategoryIdentity y ≫ f.left = d.left := by
  -- The representable identity is final; its inclusion into the actual point slice is right anodyne.
  have hi : rightAnodyneExtensions (actualPointOvercategoryIdentity y) := by
    unfold actualPointOvercategoryIdentity
    exact rightFibrations.llp.comp_mem _ _
      (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
      (rightFibrations.llp.of_isIso (simplicialOvercategoryIsoShared (pointMap y)).inv)
  let sq : CommSq d.left (actualPointOvercategoryIdentity y) R.hom
      (simplicialOvercategoryProjection (pointMap y)) :=
    ⟨d.w.trans (actualPointOvercategoryIdentity_projection y).symm⟩
  let : HasLiftingProperty (actualPointOvercategoryIdentity y) R.hom := hi _ hR
  exact ⟨Over.homMk sq.lift sq.fac_right, sq.fac_left⟩

/-- A section of right Yoneda evaluation through the prescribed point in
the strict fibre. Its value at the representable identity is fixed. -/
def pointOvercategoryYonedaMap {S : SSet.{u}} [S.Quasicategory] (R : Over S)
    (hR : rightFibrations R.hom) (y : S _⦋0⦌) (d : Over.mk (SSet.const y : Δ[0] ⟶ S) ⟶ R) :
    Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)) ⟶ R :=
  (exists_pointYoneda_map R hR y d).choose

@[reassoc]
theorem pointOvercategoryYonedaMap_identity {S : SSet.{u}} [S.Quasicategory] (R : Over S)
    (hR : rightFibrations R.hom) (y : S _⦋0⦌) (d : Over.mk (SSet.const y : Δ[0] ⟶ S) ⟶ R) :
    actualPointOvercategoryIdentity y ≫ (pointOvercategoryYonedaMap R hR y d).left = d.left :=
  (exists_pointYoneda_map R hR y d).choose_spec

/-- The pointed fibre, in the pullback order of the dependent product. -/
abbrev pointedSpaceFiber (y : spaces.{u} _⦋0⦌) :=
  pullback (SSet.const y : Δ[0] ⟶ spaces.{u}) pointedSpacesProjection

/-- The strict fibre of the pointed-spaces projection is a Kan complex. -/
theorem pointedSpaceFiber_kan (y : spaces.{u} _⦋0⦌) : (pointedSpaceFiber y).KanComplex := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let p := pullback.fst (pointMap y) pointedSpacesProjection
  have hp : leftFibrations p := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback (pointMap y) pointedSpacesProjection).flip leftFibrations_pointedSpacesProjection
  let : Fibration p := fibration_of_leftFibrations_of_kanComplex p hp
  exact isFibrant_of_fibration p

/-- The identity map of the pointed fibre, regarded as a point of the
dependent product over `y`. -/
def pointedMappingIdentity (y : spaces.{u} _⦋0⦌) :
    Over.mk (SSet.const y : Δ[0] ⟶ spaces.{u}) ⟶ mappingRightFibration pointedSpacesProjection (pointedSpaceFiber y) :=
  (mappingRightAdjunction pointedSpacesProjection).homEquiv (Over.mk (pointMap y)) (pointedSpaceFiber y) (𝟙 _)

/-- The chosen point in the mapping right fibration transposes to the
identity of the actual pointed fibre. -/
theorem pointedMappingIdentity_adjoint (y : spaces.{u} _⦋0⦌) :
    ((mappingRightAdjunction pointedSpacesProjection).homEquiv
      (Over.mk (SSet.const y : Δ[0] ⟶ spaces.{u})) (pointedSpaceFiber y)).symm (pointedMappingIdentity y) =
      𝟙 (pointedSpaceFiber y) :=
  Equiv.symm_apply_apply _ _

/-- The right Yoneda map from the actual overcategory at a space to the
right fibration of maps into its pointed fibre. -/
def pointedMappingYoneda (y : spaces.{u} _⦋0⦌) :
    Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ spaces.{u})) ⟶
      mappingRightFibration pointedSpacesProjection (pointedSpaceFiber y) := by
  let : (pointedSpaceFiber y).KanComplex := pointedSpaceFiber_kan y
  exact pointOvercategoryYonedaMap _
    (rightFibrations_mappingRightFibration _ leftFibrations_pointedSpacesProjection) y (pointedMappingIdentity y)

@[reassoc]
theorem pointedMappingYoneda_identity (y : spaces.{u} _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫ (pointedMappingYoneda y).left = (pointedMappingIdentity y).left := by
  let : (pointedSpaceFiber y).KanComplex := pointedSpaceFiber_kan y
  exact pointOvercategoryYonedaMap_identity _
    (rightFibrations_mappingRightFibration _ leftFibrations_pointedSpacesProjection) y (pointedMappingIdentity y)

/-- Restricting the pulled-back diagram agrees with pulling back its total
space over the new indexing simplicial set. -/
theorem isPullback_mappingRightBaseRestriction {A B E S : SSet.{u}} (p : E ⟶ S)
    (b : B ⟶ S) (i : A ⟶ B) :
    IsPullback (((Over.pullback p).map (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)).left ≫
      (pullbackSymmetry b p).hom) (pullback.fst (i ≫ b) p) (pullback.snd p b) i := by
  let e := pullbackSymmetry b p
  apply (isPullback_overPullbackMap p (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
  · exact (Category.id_comp _).symm
  · simp
  · exact (Category.comp_id _).trans (pullbackSymmetry_hom_comp_snd b p).symm
  · simp

/-- The geometric test on the canonical base inclusion is the test on the
map obtained by pulling back the restriction of the diagram. -/
theorem geometric_rightConePullbackBaseInclusion_iff {E S K : SSet.{u}}
    (p : E ⟶ S) (b : simplicialRightCone K ⟶ S) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p b) (simplicialRightConeDiagram.app K)) ↔
    simplicialGeometricWeakEquivalences (((Over.pullback p).map
      (Over.homMk (simplicialRightConeDiagram.app K) rfl :
        Over.mk (simplicialRightConeDiagram.app K ≫ b) ⟶ Over.mk b)).left) := by
  let i := simplicialRightConeDiagram.app K
  have sq := isPullback_mappingRightBaseRestriction p b i
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso sq.isoPullback.hom,
    sq.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
/-- A geometric weak equivalence on the pulled-back total spaces of a cone
makes section restriction into its mapping right fibration a trivial Kan fibration. -/
theorem rlp_monomorphisms_mappingRightSectionRestriction_rightCone_of_geometric
    {E S K Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ S) (hp : leftFibrations p)
    (b : simplicialRightCone K ⟶ S)
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p b) (simplicialRightConeDiagram.app K))) :
    (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K) (mappingRightFibration p Y).hom b) := by
  let q := pullback.snd p b
  let i := simplicialRightConeDiagram.app K
  have hq : leftFibrations q := leftFibrations.of_isPullback (IsPullback.of_hasPullback p b) hp
  have hi := leftAnodyneExtensions_rightConeBaseInclusion_of_geometric q hq h
  let t : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  let j := ((Over.pullback p).map t).left
  let e := pullbackSymmetry b p
  have sq := isPullback_mappingRightBaseRestriction p b i
  apply rlp_monomorphisms_mappingRightSectionRestriction
  change anodyneExtensions j
  apply (MorphismProperty.cancel_right_of_respectsIso anodyneExtensions j e.hom).1
  rw [← sq.isoPullback_hom_fst]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (leftAnodyneExtensions_le_anodyneExtensions _ hi)

set_option backward.isDefEq.respectTransparency false in
/-- For the actual strict filtered pointed-spaces pullback, the ordinary
colimit comparison implies the lifting criterion on the restriction of
sections into the mapping right fibration. -/
theorem rlp_monomorphisms_mappingRightSectionRestriction_strictKanCocone
    {C : Type u} [SmallCategory C] [CategoryTheory.IsFiltered C] {F : C ⥤ SSet.{u}}
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex)
    (h : simplicialGeometricWeakEquivalences (colimit.desc F c)) (Y : SSet.{u + 1}) [Y.KanComplex] :
    (monomorphisms SSet.{u + 1}).rlp
      (sectionSpaceRestriction
        (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)))
        (mappingRightFibration pointedSpacesProjection Y).hom (strictKanCoconeNerve c hF hc)) := by
  exact rlp_monomorphisms_mappingRightSectionRestriction_rightCone_of_geometric
    pointedSpacesProjection leftFibrations_pointedSpacesProjection (strictKanCoconeNerve c hF hc)
    ((simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc c hF hc).2 h)

end

end HigherToposTheory
