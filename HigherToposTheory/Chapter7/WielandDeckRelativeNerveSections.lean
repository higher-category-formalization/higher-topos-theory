module

public import HigherToposTheory.Chapter4.GroupRelativeNerveSections
public import HigherToposTheory.Chapter7.WielandHomotopyFixedPoints
public import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-!
# Relative-nerve sections over the actual Wieland deck groupoid

The homogeneous internal mapping-space fixed-point model of the original
finite reduction kernel is the actual relative-nerve section space of the
internal mapping-space diagram pulled back to the deck groupoid. This
connects its native weak equivalence with the genuine smaller-circle loop
value to the section criterion for limit cones in spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory.GroupRelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

/-- Inversion identifies the native single-object group category with its
opposite, turning a contravariant action on the site into a left action. -/
def groupInverseToOpposite (G : Type) [Group G] : SingleObj G ⥤ (SingleObj G)ᵒᵖ where
  obj _ := op (SingleObj.star G)
  map a := (show SingleObj.star G ⟶ SingleObj.star G from (show G from a)⁻¹).op
  map_id c := by
    apply Quiver.Hom.unop_inj
    exact inv_one
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact mul_inv_rev _ _

variable (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : n ≤ m)
attribute [local instance] singularCoverMulAction

/-- Restrict the original opposite site to its genuine finite deck groupoid,
with inversion used to write the action on values covariantly. -/
def wielandDeckOppositeSite : SingleObj (singularCoverGroup p h) ⥤ (WielandObj p)ᵒᵖ :=
  groupInverseToOpposite (singularCoverGroup p h) ⋙
    (wielandDeckFunctor p h ⋙ wielandCoverSliceSource p h).op

/-- The actual canonical restriction cone on the opposite deck diagram of the site. -/
def wielandDeckSiteCone : Cone (wielandDeckOppositeSite p h) where
  pt := op ⟨n⟩
  π := {
    app _ := (proj h).op
    naturality c d a := by
      let b : singularCoverGroup p h := a
      change 𝟙 _ ≫ (proj h).op = (proj h).op ≫ (translate m (b⁻¹).toAdd.val).op
      rw [Category.id_comp, ← op_comp, translate_comp_proj_eq_proj h (b⁻¹).toAdd.property] }

/-- The actual original continuous-loop singular diagram on the finite deck groupoid. -/
def wielandDeckLoopDiagram (K : CompactlyGeneratedWeakHausdorff.{0}) :
    SingleObj (singularCoverGroup p h) ⥤ SSet.{0} :=
  wielandDeckOppositeSite p h ⋙ circleLoopSingularPresheaf p (cgForgetToTop.obj K)

/-- The native internal simplicial mapping-space diagram on the same groupoid. -/
def wielandDeckInternalDiagram (K : CompactlyGeneratedWeakHausdorff.{0}) :
    SingleObj (singularCoverGroup p h) ⥤ SSet.{0} :=
  wielandDeckOppositeSite p h ⋙ circleLoopInternalPresheaf p K

/-- The ordinary restriction cone of the original continuous-loop diagram. -/
def wielandDeckLoopConeMap (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (Functor.const (SingleObj (singularCoverGroup p h))).obj
      ((circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩)) ⟶
        wielandDeckLoopDiagram p h K :=
  (Functor.constComp _ _ _).inv ≫
    Functor.whiskerRight (wielandDeckSiteCone p h).π (circleLoopSingularPresheaf p (cgForgetToTop.obj K))

/-- The corresponding genuine restriction cone for the internal mapping diagram. -/
def wielandDeckInternalConeMap (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (Functor.const (SingleObj (singularCoverGroup p h))).obj
      ((circleLoopInternalPresheaf p K).obj (op ⟨n⟩)) ⟶ wielandDeckInternalDiagram p h K :=
  (Functor.constComp _ _ _).inv ≫
    Functor.whiskerRight (wielandDeckSiteCone p h).π (circleLoopInternalPresheaf p K)

/-- The literal action on the internal mapping-space value is precomposition
by the inverse of the original singular circle translation. -/
theorem wielandDeckInternalDiagram_map (K : CompactlyGeneratedWeakHausdorff.{0})
    (a : singularCoverGroup p h) :
    (wielandDeckInternalDiagram p h K).map
      (show SingleObj.star (singularCoverGroup p h) ⟶ SingleObj.star (singularCoverGroup p h) from a) =
    (pre (singularCoverTranslation p h a⁻¹)).app (TopCat.toSSet.obj (cgForgetToTop.obj K)) := rfl

/-- The actual deck-restricted loop-to-internal comparison is natural and
pointwise geometrically weakly equivalent. -/
def wielandDeckLoopMappingComparison (K : CompactlyGeneratedWeakHausdorff.{0}) :
    wielandDeckLoopDiagram p h K ⟶ wielandDeckInternalDiagram p h K :=
  Functor.whiskerLeft (wielandDeckOppositeSite p h) (circleLoopMappingComparison p K)

/-- Its component is the original continuous loop comparison at the larger circle. -/
theorem wielandDeckLoopMappingComparison_weak (K : CompactlyGeneratedWeakHausdorff.{0})
    (c : SingleObj (singularCoverGroup p h)) :
    simplicialGeometricWeakEquivalences ((wielandDeckLoopMappingComparison p h K).app c) :=
  circleLoopMappingComparison_weak p K (op ⟨m⟩)

/-- The generic relative-nerve equivariant mapping model agrees with the
previous native homogeneous homotopy fixed-point mapping model on this
specific original singular circle action. -/
def wielandDeckInternalMappingIso (K : CompactlyGeneratedWeakHausdorff.{0}) :
    groupEquivariantMappingSpace (singularCoverGroup p h) (wielandDeckInternalDiagram p h K) ≅
      singularCoverHomotopyFixedPointSpace p h (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  NatIso.ofComponents (fun k => (Equiv.refl ((singularCoverHomotopyFixedPointSpace p h _).obj k)).toIso)
    (by intros; rfl)

/-- The genuine relative-nerve section space over the native deck groupoid
is the previously constructed homogeneous homotopy fixed-point model. -/
def wielandDeckInternalSectionIso (K : CompactlyGeneratedWeakHausdorff.{0}) :
    sectionSpace (relativeNerveProjection (wielandDeckInternalDiagram p h K))
      (𝟙 (nerve (SingleObj (singularCoverGroup p h)))) ≅
    singularCoverHomotopyFixedPointSpace p h (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  groupSectionSpaceIso (singularCoverGroup p h) (wielandDeckInternalDiagram p h K) ≪≫
    wielandDeckInternalMappingIso p h K

/-- The smaller circle's native continuous-loop singular complex compares
to the actual relative-nerve sections of the larger internal deck diagram. -/
def loopMappingToDeckInternalSections (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      sectionSpace (relativeNerveProjection (wielandDeckInternalDiagram p h K))
        (𝟙 (nerve (SingleObj (singularCoverGroup p h)))) :=
  loopMappingToHomotopyFixedPoints p h K ≫ (wielandDeckInternalSectionIso p h K).inv

local instance : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The literal relative-nerve map induced by the natural original continuous
loop-space comparison on the deck groupoid. -/
def wielandDeckSectionComparison (K : CompactlyGeneratedWeakHausdorff.{0}) :
    sectionSpace (relativeNerveProjection (wielandDeckLoopDiagram p h K))
      (𝟙 (nerve (SingleObj (singularCoverGroup p h)))) ⟶
    sectionSpace (relativeNerveProjection (wielandDeckInternalDiagram p h K))
      (𝟙 (nerve (SingleObj (singularCoverGroup p h)))) :=
  sectionSpacePostcompose _ _ (relativeNerveMap (wielandDeckLoopMappingComparison p h K))
    (relativeNerveMap_projection (wielandDeckLoopMappingComparison p h K)) _

/-- The actual relative-nerve section comparison is a weak equivalence,
transporting from the continuous loop action to the internal mapping action. -/
theorem wielandDeckSectionComparison_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (wielandDeckSectionComparison p h K) := by
  apply groupSectionSpacePostcompose_weak (singularCoverGroup p h)
    (wielandDeckLoopMappingComparison p h K)
  · intro c
    exact circleLoopSingularPresheaf_kan p (cgForgetToTop.obj K) (op ⟨m⟩)
  · intro c
    let Q := TopCat.toSSet.obj (cgForgetToTop.obj K)
    let : Q.KanComplex := singularSet_kanComplex _
    change ((ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q).KanComplex
    infer_instance
  · exact wielandDeckLoopMappingComparison_weak p h K

/-- This comparison with the genuine relative-nerve section space is a weak equivalence. -/
theorem loopMappingToDeckInternalSections_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (loopMappingToDeckInternalSections p h K) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (loopMappingToHomotopyFixedPoints_weak p h K)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The original lower loop value maps into the actual sections of the original
continuous deck diagram by its genuine canonical period restrictions. -/
def loopToDeckSections (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      sectionSpace (relativeNerveProjection (wielandDeckLoopDiagram p h K))
        (𝟙 (nerve (SingleObj (singularCoverGroup p h)))) :=
  groupEquivariantMappingConstant (singularCoverGroup p h) (wielandDeckLoopConeMap p h K) ≫
    (groupSectionSpaceIso (singularCoverGroup p h) (wielandDeckLoopDiagram p h K)).inv

/-- The literal homogeneous quotient's augmentation forgets the homogeneous
coordinates and projects the original singular simplex. -/
theorem singularCoverHomogeneousQuotientMap_comp_projection :
    singularCoverHomogeneousQuotientMap p h ≫ singularCoverHomotopyQuotientProjection p h =
      CartesianMonoidalCategory.snd _ _ ≫ singularCoverProjection p h := by
  ext k x
  change (singularCoverHomotopyQuotientProjection p h).app k
    ((singularCoverHomogeneousQuotientMap p h).app k x) = (singularCoverProjection p h).app k x.2
  rw [singularCoverHomotopyQuotientProjection_app]
  change (singularCoverProjection p h).app k (((x.1.obj 0).as)⁻¹ • x.2) = _
  exact singularCover_projection_smul p h k _ x.2

/-- Under the native internal comparison, the lower-circle map to the
homogeneous homotopy fixed-point model is the constant-in-EG family of the
actual restriction cone. This identifies the comparison with the canonical
cone map, rather than just exhibiting a weak equivalence of values. -/
theorem loopMappingToHomotopyFixedPoints_eq_constant (K : CompactlyGeneratedWeakHausdorff.{0}) :
    loopMappingToHomotopyFixedPoints p h K =
      (circleLoopMappingComparison p K).app (op ⟨n⟩) ≫
        groupEquivariantMappingConstant (singularCoverGroup p h) (wielandDeckInternalConeMap p h K) ≫
        (wielandDeckInternalMappingIso p h K).hom := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply uncurry_injective
  let Q := TopCat.toSSet.obj (cgForgetToTop.obj K)
  let S := (wielandSingularCircleFunctor p).obj ⟨m⟩
  let E := singularCoverEG p h
  let T := SSet.stdSimplex.obj k.unop
  let e : S ⊗ (E ⊗ T) ≅ (E ⊗ S) ⊗ T := (α_ S E T).symm ≪≫ ((β_ S E) ⊗ᵢ Iso.refl T)
  let z : ((ihom ((wielandSingularCircleFunctor p).obj ⟨n⟩)).obj Q).obj k :=
    ((circleLoopMappingComparison p K).app (op ⟨n⟩)).app k x
  change uncurry (curry (e.hom ≫ (singularCoverHomogeneousQuotientMap p h ▷ T) ≫
    uncurry (SSet.yonedaEquiv.symm (((pre (singularCoverHomotopyQuotientProjection p h)).app Q).app k z)))) =
      uncurry (CartesianMonoidalCategory.snd E T ≫ SSet.yonedaEquiv.symm z ≫
        (pre (singularCoverProjection p h)).app Q)
  rw [uncurry_curry, ← SSet.yonedaEquiv_symm_comp z
    ((pre (singularCoverHomotopyQuotientProjection p h)).app Q), uncurry_pre_app,
    ← comp_whiskerRight_assoc, singularCoverHomogeneousQuotientMap_comp_projection,
    uncurry_natural_left, uncurry_pre_app]
  rfl

/-- Naturality of the actual loop mapping comparison identifies the two
canonical deck restriction cones. -/
theorem wielandDeckLoopConeMap_comp_comparison (K : CompactlyGeneratedWeakHausdorff.{0}) :
    wielandDeckLoopConeMap p h K ≫ wielandDeckLoopMappingComparison p h K =
      (Functor.const (SingleObj (singularCoverGroup p h))).map
        ((circleLoopMappingComparison p K).app (op ⟨n⟩)) ≫ wielandDeckInternalConeMap p h K := by
  apply NatTrans.ext
  funext c
  change (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op ≫
      (circleLoopMappingComparison p K).app (op ⟨m⟩) =
    (circleLoopMappingComparison p K).app (op ⟨n⟩) ≫ (circleLoopInternalPresheaf p K).map (proj h).op
  exact (circleLoopMappingComparison p K).naturality (proj h).op

/-- The canonical map into relative-nerve sections of the actual continuous
loop action commutes with its comparison to the original internal
homotopy fixed-point model. -/
theorem loopToDeckSections_comp_comparison (K : CompactlyGeneratedWeakHausdorff.{0}) :
    loopToDeckSections p h K ≫ wielandDeckSectionComparison p h K ≫ (wielandDeckInternalSectionIso p h K).hom =
      loopMappingToHomotopyFixedPoints p h K := by
  let G := singularCoverGroup p h
  let i := groupSectionSpaceIso G (wielandDeckLoopDiagram p h K)
  let j := groupSectionSpaceIso G (wielandDeckInternalDiagram p h K)
  let η := wielandDeckLoopMappingComparison p h K
  have hn : wielandDeckSectionComparison p h K ≫ j.hom = i.hom ≫ groupEquivariantMappingPostcomp G η :=
    groupSectionSpaceIso_postcomp G η
  rw [loopToDeckSections, wielandDeckInternalSectionIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (wielandDeckSectionComparison p h K), hn]
  simp only [Category.assoc]
  change groupEquivariantMappingConstant G (wielandDeckLoopConeMap p h K) ≫
    i.inv ≫ i.hom ≫ groupEquivariantMappingPostcomp G η ≫ (wielandDeckInternalMappingIso p h K).hom = _
  rw [i.inv_hom_id_assoc]
  rw [← Category.assoc (groupEquivariantMappingConstant G (wielandDeckLoopConeMap p h K)),
    groupEquivariantMappingConstant_postcomp, wielandDeckLoopConeMap_comp_comparison,
    ← groupEquivariantMappingConstant_precomp, Category.assoc,
    ← loopMappingToHomotopyFixedPoints_eq_constant]

/-- The original smaller circle's genuine continuous-loop value maps weakly
equivalently to the actual relative-nerve sections of its continuous deck
 action by canonical period restrictions. -/
theorem loopToDeckSections_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (loopToDeckSections p h K) := by
  let : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (wielandDeckSectionComparison_weak p h K)
      (simplicialGeometricWeakEquivalences.of_isIso (wielandDeckInternalSectionIso p h K).hom))
  rw [loopToDeckSections_comp_comparison]
  exact loopMappingToHomotopyFixedPoints_weak p h K

end HigherToposTheory.WielandProfiniteSite
