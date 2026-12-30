module

public import HigherToposTheory.Chapter7.WielandSieveRightKanIndex
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter7.WielandNativeRightKanSheafDescent
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-! # The right-extension counit on the original Wieland orbit site

The pointwise right Kan index over an included orbit has an initial object given by
the identity of that orbit. This is the comma category in the limit orientation.
The component of the right-extension counit is computed using the same identity
in the opposite cylinder. This gives the presheaf comparison used in the
finite-site presentation of HTT Warning 7.2.2.31.
-/

@[expose] public section

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The identity of an included orbit, in the ordinary limit-oriented comma category. -/
abbrev orbitRightKanIdentity (U : WielandObj p) :
    orbitRightKanComma ((orbitInclusion p).obj U) :=
  StructuredArrow.mk (𝟙 (op ((orbitInclusion p).obj U)))

/-- Every arrow from an original orbit to the included orbit factors uniquely through
its identity, by full faithfulness of the original inclusion. -/
def orbitRightKanIdentityIsInitial (U : WielandObj p) :
    Limits.IsInitial (orbitRightKanIdentity U) :=
  StructuredArrow.mkIdInitial

/-- The same identity vertex in the actual simplicial index of the right Kan limit. -/
abbrev orbitRightKanIdentityVertex (U : WielandObj p) :
    (orbitRightKanIndex p ((orbitInclusion p).obj U)) _⦋0⦌ :=
  (liftedOrbitRightKanIndexIso p ((orbitInclusion p).obj U)).hom.app (op ⦋0⦌)
    (ULift.up (nerveVertex (orbitRightKanIdentity U)))

/-- The identity vertex is initial in the native pointwise right Kan index. -/
theorem isInitial_orbitRightKanIdentityVertex (U : WielandObj p) :
    IsInitial _ (orbitRightKanIdentityVertex U) := by
  apply (isInitial_iff_isFinal_op _).2
  exact IsFinal.map_iso ((isInitial_ulift_iff.{0,1}).2
    ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨orbitRightKanIdentityIsInitial U⟩))
      (opFunctor.mapIso (liftedOrbitRightKanIndexIso p ((orbitInclusion p).obj U)))

/-- The identity vertex is evaluated at the original orbit itself. -/
theorem orbitRightKanIdentityVertex_proj (U : WielandObj p) :
    (Limits.pullback.fst _ _ : orbitRightKanIndex p ((orbitInclusion p).obj U) ⟶
      OrdinaryPresheafDensity.Index (D := WielandObj p)).app (op ⦋0⦌)
        (orbitRightKanIdentityVertex U) =
      OrdinaryPresheafDensity.siteVertex U := by
  change ((liftedOrbitRightKanIndexIso p ((orbitInclusion p).obj U)).hom ≫
    Limits.pullback.fst _ _).app (op ⦋0⦌) (ULift.up (nerveVertex (orbitRightKanIdentity U))) = _
  rw [liftedOrbitRightKanIndexIso_fst]
  rfl

open OrdinaryPresheafDensity (Index)
open LeftKanExtension CoveringSievePlus

local notation "OrbitPresheaves(" p ")" => presheaves (nerve (WielandObj p))
local notation "FinitePresheaves(" p ")" => presheaves (nerve (FiniteSite p))

local instance (p : ℕ) [Fact p.Prime] : (OrbitPresheaves(p)).op.Quasicategory :=
  quasicategory_op

local instance (p : ℕ) [Fact p.Prime] : (FinitePresheaves(p)).op.Quasicategory :=
  quasicategory_op

variable {R : OrbitPresheaves(p) ⟶ FinitePresheaves(p)}

private def oppositeOrbitUnit (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R) :
    AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map (orbitRestriction p)) :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR.op).choose

private theorem oppositeOrbitUnit_isUnit
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R) :
    (oppositeOrbitUnit hR).IsUnit :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR.op).choose_spec

/-- The native counit of the given right extension and literal orbit restriction. -/
@[no_expose] def orbitRightExtensionCounit (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R) :
    SSet.Homotopy (R ≫ orbitRestriction p) (𝟙 (OrbitPresheaves(p))) :=
  (oppositeOrbitUnit hR).opCounit

private theorem orbitIndexInclusion_op_isFullyFaithful :
    SimplicialMap.IsFullyFaithful (opFunctor.map (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))))) := by
  let : (nerve (WielandObj p)).op.Quasicategory := quasicategory_op
  let : (nerve (FiniteSite p)).op.Quasicategory := quasicategory_op
  let : (Index (D := WielandObj p)).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : (Index (D := FiniteSite p)).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  apply SimplicialMap.isFullyFaithful_op
  exact (isFullyFaithful_ulift_iff _).2
    (SimplicialMap.isFullyFaithful_op (isFullyFaithful_nerveMap
      (Functor.FullyFaithful.ofFullyFaithful (orbitInclusion p))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- Apply the existing native comma computation at every vertex of the source.
private theorem isIso_orbitPrism {A B D : SSet.{1}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} (hδ : SimplicialMap.IsFullyFaithful δ) {F : A ⟶ D}
    (e : LeftExtension δ F) (he : e.IsLeftKan) : IsIso (homMk e.edge) := by
  refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge.edge)))
    e.edge (Equiv.apply_symm_apply _ _) ?_
  change IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge.edge)
  apply (isEquivalenceEdge_iff_evalVertex (SSet.yonedaEquiv.symm e.edge.edge)).2
  intro a
  have hx (a' : A _⦋0⦌) : IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap δ a' a)) := by
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a' a).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (δ.app (op ⦋0⦌) a') (δ.app (op ⦋0⦌) a)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap δ).1
        hδ a' a)
  change IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge.edge ≫ evalAtVertex a D)
  rw [comp_evalAtVertex]
  exact e.isIso_component_of_isLeftKan he a hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem isIso_oppositeOrbitUnit
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    (hPointwise : IsPointwiseRightExtensionFunctor (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))) R)
    (f : (OrbitPresheaves(p)).op _⦋0⦌) :
    IsIso (homMk ((oppositeOrbitUnit hR).component f)) := by
  let A := Index (D := WielandObj p)
  let B := Index (D := FiniteSite p)
  let D := spaces.{0}
  let δ := opFunctor.map (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))))
  let r := (MonoidalClosed.pre δ).app D.op
  let E := functionSpaceOpIso A D
  let V := functionSpaceOpIso B D
  let η := oppositeOrbitUnit hR
  let G := SSet.opObjEquiv f
  let g := (opFunctor.map R).app (op ⦋0⦌) f
  let : D.Quasicategory := spaces.quasicategory
  let : D.op.Quasicategory := quasicategory_op
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : FunctorToTypes.Small.{0} A := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} B := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} A.op := small_op _
  let : FunctorToTypes.Small.{0} B.op := small_op _
  obtain ⟨H, hSource, _, w, _⟩ := hPointwise ((functionSpaceVertexEquiv A D).symm G)
  let e := LeftExtension.ofCylinder H rfl
  have he : e.IsLeftKan := by
    change IsLeftKanExtensionAlong ((LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩).toCylinder)
    have hs := congrArg Subtype.val (LeftExtension.cylinderEquiv.apply_symm_apply ⟨H, rfl⟩)
    change (LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩).toCylinder = H at hs
    rw [hs]
    exact ⟨w⟩
  let x := functionSpaceVertexEquiv A.op D.op (LeftExtensionCylinder.sourceIn δ ≫ H)
  let y := functionSpaceVertexEquiv B.op D.op (LeftExtensionCylinder.targetIn δ ≫ H)
  have hx : x = E.hom.app (op ⦋0⦌) f := by
    dsimp only [x]
    rw [hSource, ← functionSpaceOpIso_vertex, Equiv.apply_symm_apply]
    exact congrArg (E.hom.app (op ⦋0⦌)) (Equiv.symm_apply_apply SSet.opObjEquiv f)
  have hR' : opFunctor.map (orbitRestriction p) ≫ E.hom = V.hom ≫ r :=
    functionSpaceOpIso_pre (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))))
  have hr : mapHomotopyCategory (opFunctor.map (orbitRestriction p)) ⋙ mapHomotopyCategory E.hom =
      mapHomotopyCategory V.hom ⋙ mapHomotopyCategory r := by
    have hCat : hoFunctor.map (opFunctor.map (orbitRestriction p)) ≫ hoFunctor.map E.hom =
        hoFunctor.map V.hom ≫ hoFunctor.map r := by
      rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, hR']
    exact congrArg Cat.Hom.toFunctor hCat
  let i := eqToHom (congrArg HomotopyCategory.mk hx)
  let j := eqToHom (Functor.congr_obj hr (HomotopyCategory.mk g))
  let ε := (η.component f).map E.hom
  let c : HomotopyCategory.mk x ⟶ (mapHomotopyCategory r).obj (HomotopyCategory.mk y) :=
    homMk e.edge
  let ε' : HomotopyCategory.mk x ⟶
      (mapHomotopyCategory r).obj ((mapHomotopyCategory V.hom).obj (HomotopyCategory.mk g)) :=
    i ≫ (homMk ε ≫ j)
  have hε (z : ((ihom B.op).obj D.op).HomotopyCategory) :
      Function.Bijective (fun k :
        (mapHomotopyCategory V.hom).obj (HomotopyCategory.mk g) ⟶ z ↦
          ε' ≫ (mapHomotopyCategory r).map k) :=
    universalArrow_change_source _ (congrArg HomotopyCategory.mk hx) _
      (universalUnit_map η (oppositeOrbitUnit_isUnit hR) E V r hr f) z
  have hc (z : ((ihom B.op).obj D.op).HomotopyCategory) :
      Function.Bijective (fun k : HomotopyCategory.mk y ⟶ z ↦
        c ≫ (mapHomotopyCategory r).map k) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact cylinderPrism_universal δ @exists_colimitDiagram_spaces_op H ⟨w⟩ z
  -- The pointwise prism and the actual opposite unit represent the same functor.
  obtain ⟨a, ha⟩ := compareUniversalArrows (mapHomotopyCategory r) c ε' hc hε
  have : IsIso c := isIso_orbitPrism orbitIndexInclusion_op_isFullyFaithful e he
  have : IsIso (ε' ≫ (mapHomotopyCategory r).map a.hom) := ha.symm ▸ ‹IsIso c›
  have : IsIso ε' := IsIso.of_isIso_comp_right ε' ((mapHomotopyCategory r).map a.hom)
  have : IsIso (homMk ε ≫ j) := IsIso.of_isIso_comp_left i (homMk ε ≫ j)
  have : IsIso (homMk ε) := IsIso.of_isIso_comp_right (homMk ε) j
  let F := mapHomotopyCategory E.hom
  let : F.IsEquivalence := (Cat.equivOfIso (hoFunctor.mapIso E)).isEquivalence_functor
  have : IsIso (F.map (homMk (η.component f))) := by
    change IsIso ((mapHomotopyCategory E.hom).map (homMk (η.component f)))
    rw [mapHomotopyCategory_map_homMk]
    exact ‹IsIso (homMk ε)›
  exact isIso_of_reflects_iso (homMk (η.component f)) F

/-- Each component of the actual native counit is an equivalence of orbit presheaves. -/
theorem isIso_orbitRightExtensionCounit
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    (hPointwise : IsPointwiseRightExtensionFunctor (((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))) R)
    (F : (OrbitPresheaves(p)) _⦋0⦌) :
    IsIso (homMk (SliceClassification.homEdge (orbitRightExtensionCounit hR) F)) := by
  apply isIso_of_isIso_opEdge
  unfold orbitRightExtensionCounit
  exact (isIso_homMk_iff_of_edge_eq _ _
    (SliceClassification.opEdge_homEdge_opCounit (oppositeOrbitUnit hR) F)).2
      (isIso_oppositeOrbitUnit hR hPointwise (SSet.opObjEquiv.symm F))

/-- Transpose a map into the extension by restricting and composing with the actual
counit. This gives the adjunction's comparison on homotopy-category maps. -/
theorem orbitRightExtensionCounit_bijective
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    (G : (FinitePresheaves(p)) _⦋0⦌) (F : (OrbitPresheaves(p)) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk G ⟶
        HomotopyCategory.mk (R.app (op ⦋0⦌) F) ↦
      (mapHomotopyCategory (orbitRestriction p)).map g ≫
        homMk (SliceClassification.homEdge (orbitRightExtensionCounit hR) F)) := by
  unfold orbitRightExtensionCounit
  exact SliceClassification.bijective_opCounit (oppositeOrbitUnit hR)
    (oppositeOrbitUnit_isUnit hR) G F

/-- The counit commutes with all maps of orbit presheaves in the homotopy category. -/
@[reassoc]
theorem orbitRightExtensionCounit_naturality
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    {F G : (OrbitPresheaves(p)) _⦋0⦌}
    (f : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G) :
    (mapHomotopyCategory R ⋙ mapHomotopyCategory (orbitRestriction p)).map f ≫
        homMk (SliceClassification.homEdge (orbitRightExtensionCounit hR) G) =
      homMk (SliceClassification.homEdge (orbitRightExtensionCounit hR) F) ≫ f :=
  (ordinaryCounit (orbitRightExtensionCounit hR)).naturality f

/-- The pointwise right extension is fully faithful on the native mapping spaces. -/
theorem isFullyFaithful_orbitRightExtension
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    (hPointwise : IsPointwiseRightExtensionFunctor
      ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))) R) :
    SimplicialMap.IsFullyFaithful R :=
  hR.isFullyFaithful_right_iff_areHomotopic_id.2
    (SliceClassification.areHomotopic_of_homotopy (orbitRightExtensionCounit hR)
      (isIso_orbitRightExtensionCounit hR hPointwise))

section Sheaves

open SliceClassification (exists_cylinder_lift homEdge homotopyPostcomp homotopyPrecomp
  homEdge_homotopyPostcomp homEdge_homotopyPrecomp isIso_homMk_of_fullSubcategory_ι)

local notation "OrbitSheaves(" p ")" => (wielandInfinitySheaves p : SSet)
local notation "FiniteSheaves(" p ")" => (SiteSheaves.sheavesOnSite (finiteInfinityTopology p) : SSet)

/-- The chosen extension restricted to the actual space-valued sheaf subcategories. -/
def orbitSheafRightExtension (hSheaves : RightExtensionPreservesSheaves p R) :
    OrbitSheaves(p) ⟶ FiniteSheaves(p) :=
  Subcomplex.lift ((wielandInfinitySheaves p).ι ≫ R) (by
    apply range_le_fullSubcategory_of_vertices
    intro F
    exact (mem_fullSubcategory_obj_zero _ _).1 (hSheaves F.val F.property))

@[reassoc]
theorem orbitSheafRightExtension_ι (hSheaves : RightExtensionPreservesSheaves p R) :
    orbitSheafRightExtension hSheaves ≫ (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι =
      (wielandInfinitySheaves p).ι ≫ R :=
  Subcomplex.lift_ι _ _

variable (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
  (hPointwise : IsPointwiseRightExtensionFunctor
    ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))) R)

include hR hPointwise in
private theorem orbitRoundTrip_preservesSheaves (F : OrbitSheaves(p) _⦋0⦌) :
    (R ≫ orbitRestriction p).app (op ⦋0⦌) F.val ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) := by
  let := isIso_orbitRightExtensionCounit hR hPointwise F.val
  exact (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_of_iso (wielandInfinityTopology p)
    (asIso (homMk (homEdge (orbitRightExtensionCounit hR) F.val)))).2 F.property

include hR hPointwise in
/-- Extend a sheaf and restrict its underlying presheaf to the original orbits. The
counit shows that the resulting presheaf is again a sheaf on the original site. -/
@[no_expose] def orbitSheafRoundTrip : OrbitSheaves(p) ⟶ OrbitSheaves(p) :=
  Subcomplex.lift ((wielandInfinitySheaves p).ι ≫ (R ≫ orbitRestriction p)) (by
    apply range_le_fullSubcategory_of_vertices
    intro F
    exact (mem_fullSubcategory_obj_zero _ _).1 (orbitRoundTrip_preservesSheaves hR hPointwise F))

@[reassoc]
theorem orbitSheafRoundTrip_ι :
    orbitSheafRoundTrip hR hPointwise ≫ (wielandInfinitySheaves p).ι =
      (wielandInfinitySheaves p).ι ≫ R ≫ orbitRestriction p :=
  Subcomplex.lift_ι _ _

/-- The round trip is restriction of the extension through the finite-action sheaf
subcategory. This equality holds on all simplices. -/
theorem orbitSheafRoundTrip_eq_restrict (hSheaves : RightExtensionPreservesSheaves p R) :
    orbitSheafRoundTrip hR hPointwise ≫ (wielandInfinitySheaves p).ι =
      orbitSheafRightExtension hSheaves ≫
        (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι ≫ orbitRestriction p := by
  rw [← Category.assoc (orbitSheafRightExtension hSheaves), orbitSheafRightExtension_ι,
    Category.assoc, orbitSheafRoundTrip_ι]

include hR hPointwise in
/-- Extending along the original orbit inclusion preserves its mapping spaces on sheaves. -/
theorem isFullyFaithful_orbitSheafRightExtension (hSheaves : RightExtensionPreservesSheaves p R) :
    SimplicialMap.IsFullyFaithful (orbitSheafRightExtension hSheaves) :=
  isFullyFaithful_restrict_fullSubcategories (isFullyFaithful_orbitRightExtension hR hPointwise)
    (orbitSheafRightExtension_ι hSheaves)

/-- The natural counit on the original space-valued sheaf subcategory is the lift of
the same presheaf counit, and its components are equivalences there. -/
theorem exists_orbitSheafRightExtensionCounit :
    ∃ ε : SSet.Homotopy (orbitSheafRoundTrip hR hPointwise) (𝟙 (OrbitSheaves(p))),
      ε.h ≫ (wielandInfinitySheaves p).ι =
        ((wielandInfinitySheaves p).ι ▷ (Δ[1] : SSet.{1})) ≫ (orbitRightExtensionCounit hR).h ∧
      ∀ F : OrbitSheaves(p) _⦋0⦌, IsIso (homMk (homEdge ε F)) := by
  let i := (wielandInfinitySheaves p).ι
  let H := homotopyPrecomp i (orbitRightExtensionCounit hR)
  have hFull : ∃ P, wielandInfinitySheaves p = fullSubcategory (OrbitPresheaves(p)) P :=
    ⟨_, rfl⟩
  obtain ⟨K, hK, h₀, h₁⟩ := exists_cylinder_lift hFull H.h
    (orbitSheafRoundTrip hR hPointwise) (𝟙 (OrbitSheaves(p)))
    (H.h₀.trans (orbitSheafRoundTrip_ι hR hPointwise).symm)
    (H.h₁.trans ((Category.comp_id i).trans (Category.id_comp i).symm))
  let ε := simplicialHomotopyOfCylinder K h₀ h₁
  refine ⟨ε, hK, fun F ↦ isIso_homMk_of_fullSubcategory_ι hFull _ ?_⟩
  have hh : (homEdge (homotopyPostcomp i ε) F).edge = (homEdge H F).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda]
    exact congrArg (_ ≫ ·) hK
  rw [homEdge_homotopyPostcomp] at hh
  rw [homEdge_homotopyPrecomp] at hh
  exact isIso_homMk_of_edge_eq _ _ hh.symm
    (isIso_orbitRightExtensionCounit hR hPointwise F.val)

end Sheaves

end

end HigherToposTheory.WielandProfiniteSite.SieveComponents
