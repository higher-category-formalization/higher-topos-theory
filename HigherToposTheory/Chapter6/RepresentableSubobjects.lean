module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.SubterminalPresheaves

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.OvercategoryCompleteCompactness
import all HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import all HigherToposTheory.Chapter5.ContravariantColimitRestriction
import all HigherToposTheory.Chapter5.CorepresentableColimits
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Subobjects of a representable and sieves

[HTT Proposition 6.2.2.5, printed p. 579](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
uses the original arrows to a vertex and their literal images under Yoneda.
-/

public section

open CategoryTheory Limits Opposite SSet MorphismProperty MonoidalClosed HomotopicalAlgebra
open LeanFormalizations.Quasicategories (uliftPointOvercategoryIso uliftPointOvercategoryIso_projection
  exists_edge_of_homotopyCategory_hom rightMappingSpaceVertexEquiv fixedSourceArrowsTarget
  rightFibrations sectionSpace sectionSpaceRestriction sectionSpaceBaseChange pointSectionSpaceIso
  HasSimplicialHomotopyInverse hasSimplicialHomotopyInverse_of_iso_square kanComplex_standardPoint
  kanComplex_pullback_of_rightFibrations pointUndercategoryIdentity isInitial_pointUndercategoryIdentity
  leftAnodyneExtensions_le_anodyneExtensions rightAnodyneExtensions_le_anodyneExtensions leftFibrations leftMappingSpace IsFinal)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod SSet.modelCategoryQuillen

universe u w v

namespace HigherToposTheory.RepresentableSubobjects

noncomputable section

open IndAmbient (liftCone liftCone_diagram descendCone liftCone_descendCone shrinkLiftIso
  isColimitDiagram_liftCone_iff geometric_pullback_liftCone liftFixedSourceIso liftFixedSourceIso_target)

/-- The original overcategory at the chosen vertex. -/
abbrev pointSlice {C : SSet.{u}} (c : C _⦋0⦌) :=
  simplicialOvercategory (SSet.const (X := Δ[0]) c)

/-- The literal ambient Yoneda vertex. -/
abbrev representable {C : SSet.{u}} (c : C _⦋0⦌) :
    (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌ :=
  (PresheafAmbient.yoneda.{u,w} C).app (op ⦋0⦌) (ULift.up (ULift.up c))

/-- The actual presheaf slice at the literal representable. -/
abbrev presheafSlice {C : SSet.{u}} (c : C _⦋0⦌) :=
  pointSlice (representable.{u,w} c)

set_option backward.isDefEq.respectTransparency false in
private def pointSliceLiftIso {C : SSet.{u}} (c : C _⦋0⦌) :
    (SSet.uliftFunctor.{v,u}).obj (pointSlice c) ≅
      pointSlice (C := (SSet.uliftFunctor.{v,u}).obj C) (ULift.up.{v} c) :=
  (SSet.uliftFunctor.{v,u}).mapIso (simplicialOvercategoryIsoShared _) ≪≫
    uliftPointOvercategoryIso.{u,v} c ≪≫ (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem pointSliceLiftIso_projection {C : SSet.{u}} (c : C _⦋0⦌) :
    (pointSliceLiftIso.{u,v} c).hom ≫ simplicialOvercategoryProjection
      (SSet.const (X := Δ[0]) (Y := (SSet.uliftFunctor.{v,u}).obj C) (ULift.up c)) =
    (SSet.uliftFunctor.{v,u}).map (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c)) := by
  rw [pointSliceLiftIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    ← simplicialOvercategoryIsoShared_projection, Iso.symm_hom, Iso.inv_hom_id_assoc,
    uliftPointOvercategoryIso_projection, Functor.mapIso_hom, ← Functor.map_comp,
    simplicialOvercategoryIsoShared_projection]

private def pointSliceMap {C D : SSet.{v}} (F : C ⟶ D) (c : C _⦋0⦌) :
    pointSlice c ⟶ pointSlice (F.app (op ⦋0⦌) c) :=
  simplicialOvercategoryChange (SSet.const (X := Δ[0]) c) (𝟙 _) F
    (by rw [Category.id_comp, SSet.const_comp])

private theorem pointSliceMap_probe {C D T : SSet.{v}} (F : C ⟶ D) (c : C _⦋0⦌)
    (a : T ⟶ pointSlice c) :
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) c)) T
      (a ≫ pointSliceMap F c)).val =
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) c) T a).val ≫ F := by
  rw [pointSliceMap, simplicialOvercategoryHomEquiv_change, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]

private theorem pointSliceMap_comp {C D E : SSet.{v}} (F : C ⟶ D) (G : D ⟶ E) (c : C _⦋0⦌) :
    pointSliceMap (F ≫ G) c = pointSliceMap F c ≫ pointSliceMap G (F.app (op ⦋0⦌) c) := by
  apply (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) ((F ≫ G).app (op ⦋0⦌) c)) _).injective
  apply Subtype.ext
  have hL := pointSliceMap_probe (F ≫ G) c (𝟙 (pointSlice c))
  have hM := pointSliceMap_probe F c (𝟙 (pointSlice c))
  have hR := pointSliceMap_probe G (F.app (op ⦋0⦌) c) (pointSliceMap F c)
  rw [Category.id_comp] at hL hM
  exact hL.trans ((hR.trans (congrArg (· ≫ G) hM)).trans (Category.assoc _ _ _)).symm

@[reassoc]
private theorem pointSliceMap_projection {C D : SSet.{v}} (F : C ⟶ D) (c : C _⦋0⦌) :
    pointSliceMap F c ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) c)) =
      simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c) ≫ F :=
  simplicialOvercategoryChange_projection _ _ _ _

private theorem pointSliceMap_eq_postcomp {C D : SSet.{v}} (F : C ⟶ D) (c : C _⦋0⦌) :
    pointSliceMap F c =
      simplicialOvercategoryPostcomp (SSet.const (X := Δ[0]) c) F ≫
        eqToHom (congrArg simplicialOvercategory (SSet.const_comp c F)) := by
  have go {r : (Δ[0] : SSet.{v}) ⟶ D} (hr : (SSet.const (X := Δ[0]) c) ≫ F = r) :
      simplicialOvercategoryChange (SSet.const (X := Δ[0]) c) (𝟙 _) F
        ((Category.id_comp _).trans hr) =
      simplicialOvercategoryPostcomp (SSet.const (X := Δ[0]) c) F ≫
        eqToHom (congrArg simplicialOvercategory hr) := by
    subst r
    simp [simplicialOvercategoryPostcomp]
  exact go (SSet.const_comp c F)

private theorem categoricalEquivalences_pointSliceMap {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (c : C _⦋0⦌) :
    categoricalEquivalences (pointSliceMap F c) := by
  rw [pointSliceMap_eq_postcomp]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_simplicialOvercategoryPostcomp _ _ hF)
    (categoricalEquivalences.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private def doubleLiftSliceIso {C : SSet.{u}} (c : C _⦋0⦌) :
    (PresheafAmbient.ambientLift.{u,w}).obj ((SSet.uliftFunctor.{u+1,u}).obj (pointSlice c)) ≅
      pointSlice (C := PresheafAmbient.ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj C))
        (ULift.up (ULift.up c)) :=
  PresheafAmbient.ambientLift.{u,w}.mapIso (pointSliceLiftIso.{u,u+1} c) ≪≫
    pointSliceLiftIso.{u+1,w} (C := (SSet.uliftFunctor.{u+1,u}).obj C) (ULift.up c)

set_option backward.isDefEq.respectTransparency false in
/-- The literal map on slices induced by Yoneda after changing universe. -/
def yonedaSliceMap {C : SSet.{u}} (c : C _⦋0⦌) :
    (PresheafAmbient.ambientLift.{u,w}).obj ((SSet.uliftFunctor.{u+1,u}).obj (pointSlice c)) ⟶
      presheafSlice.{u,w} c :=
  (doubleLiftSliceIso.{u,w} c).hom ≫
    pointSliceMap (PresheafAmbient.yoneda.{u,w} C) (ULift.up (ULift.up c))

set_option backward.isDefEq.respectTransparency false in
/-- The map on slices retains the original source projection followed by Yoneda. -/
@[reassoc]
theorem yonedaSliceMap_projection {C : SSet.{u}} (c : C _⦋0⦌) :
    yonedaSliceMap.{u,w} c ≫ simplicialOvercategoryProjection
      (SSet.const (X := Δ[0]) (representable.{u,w} c)) =
    PresheafAmbient.ambientLift.{u,w}.map
      ((SSet.uliftFunctor.{u+1,u}).map (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c))) ≫
      PresheafAmbient.yoneda.{u,w} C := by
  unfold yonedaSliceMap doubleLiftSliceIso
  rw [Category.assoc, pointSliceMap_projection, Iso.trans_hom, Category.assoc,
    pointSliceLiftIso_projection_assoc, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, pointSliceLiftIso_projection]

/-- The actual slice vertex obtained from an original arrow to the chosen point. -/
abbrev yonedaSliceVertex {C : SSet.{u}} (c : C _⦋0⦌) (f : (pointSlice c) _⦋0⦌) :
    (presheafSlice.{u,w} c) _⦋0⦌ :=
  (yonedaSliceMap.{u,w} c).app (op ⦋0⦌) (ULift.up (ULift.up f))

/-- The subterminal objects in the actual slice, equivalently the original
monomorphisms into the representable. -/
abbrev SubobjectRepresentative {C : SSet.{u}} (c : C _⦋0⦌) :=
  {U : (presheafSlice.{u,w} c) _⦋0⦌ // IsTruncatedObject (-1) U}

/-- The equivalence relation in the actual presheaf slice. -/
def subobjectSetoid {C : SSet.{u}} (c : C _⦋0⦌) :
    Setoid (SubobjectRepresentative.{u,w} c) where
  r U V := Nonempty (HomotopyCategory.mk U.val ≅ HomotopyCategory.mk V.val)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e ≪≫ f⟩⟩

/-- Subobjects of the original Yoneda vertex. -/
abbrev Subobjects {C : SSet.{u}} (c : C _⦋0⦌) :=
  Quotient (subobjectSetoid.{u,w} c)

/-- An actual monomorphism into the literal representable gives a subobject. -/
def ofMonomorphism {C : SSet.{u}} {c : C _⦋0⦌}
    {U : (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌}
    (i : Edge U (representable.{u,w} c)) (hi : IsMonomorphism i) :
    Subobjects.{u,w} c :=
  Quotient.mk _ ⟨overcategoryVertex i, (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) i).1 hi⟩

/-- The actual edge obtained by applying Yoneda to a moving arrow of the slice. -/
@[expose]
def yonedaSliceEdge {C : SSet.{u}} (c : C _⦋0⦌)
    {f g : (pointSlice c) _⦋0⦌} (e : Edge f g) :
    Edge (yonedaSliceVertex.{u,w} c f) (yonedaSliceVertex.{u,w} c g) :=
  (show Edge
    (X := (PresheafAmbient.ambientLift.{u,w}).obj ((SSet.uliftFunctor.{u+1,u}).obj (pointSlice c)))
    (ULift.up (ULift.up f)) (ULift.up (ULift.up g)) from
    ⟨ULift.up (ULift.up e.edge), congrArg (fun t ↦ ULift.up (ULift.up t)) e.src_eq,
      congrArg (fun t ↦ ULift.up (ULift.up t)) e.tgt_eq⟩).map (yonedaSliceMap.{u,w} c)

/-- The support tests the existence of a morphism in the actual slice from
the Yoneda image of an original arrow into the given subobject. -/
def support {C : SSet.{u}} (c : C _⦋0⦌) (U : (presheafSlice.{u,w} c) _⦋0⦌) :
    InfinitySieve (pointSlice c) where
  obj f := Nonempty (HomotopyCategory.mk (yonedaSliceVertex.{u,w} c
    (HomotopyCategory.objEquiv f)) ⟶ HomotopyCategory.mk U)
  closed := (InfinitySieve.closed_iff_edges _).2 (by
    intro a ha
    let e := Edge.mk' (SSet.yonedaEquiv a)
    have hSrc : (pointSlice c).δ 1 (SSet.yonedaEquiv a) =
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := edge_δ_one a
    have hTgt : (pointSlice c).δ 0 (SSet.yonedaEquiv a) =
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := edge_δ_zero a
    have h := HomotopyCategory.homMk (yonedaSliceEdge.{u,w} c e)
    rw [hSrc, hTgt] at h
    exact ha.map (fun k ↦ h ≫ k))

/-- The support tests an original vertex via the literal slice functor. -/
theorem support_obj {C : SSet.{u}} (c : C _⦋0⦌) (U : (presheafSlice.{u,w} c) _⦋0⦌)
    (f : (pointSlice c) _⦋0⦌) :
    (support c U).obj (HomotopyCategory.mk f) ↔
      Nonempty (HomotopyCategory.mk (yonedaSliceVertex.{u,w} c f) ⟶ HomotopyCategory.mk U) :=
  Iff.rfl

/-- Membership is exactly the existence of a vertex in the actual
mapping-space fiber above the image of the original slice vertex. -/
theorem support_obj_iff_nonempty_fiber {C : SSet.{u}} (c : C _⦋0⦌)
    (U : (presheafSlice.{u,w} c) _⦋0⦌) (f : (pointSlice c) _⦋0⦌) :
    (support c U).obj (HomotopyCategory.mk f) ↔
      Nonempty ((rightMappingSpace (yonedaSliceVertex.{u,w} c f) U) _⦋0⦌) := by
  rw [support_obj]
  let a := yonedaSliceVertex.{u,w} c f
  let e := rightMappingSpaceIso a U
  let τ := rightMappingSpaceVertexEquiv a U
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  constructor
  · rintro ⟨h⟩
    obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom h
    exact ⟨e.inv.app (op ⦋0⦌) (τ.symm g)⟩
  · rintro ⟨x⟩
    exact ⟨HomotopyCategory.homMk (τ (e.hom.app (op ⦋0⦌) x))⟩

private theorem support_eq_of_iso {C : SSet.{u}} (c : C _⦋0⦌)
    {U V : (presheafSlice.{u,w} c) _⦋0⦌} (e : HomotopyCategory.mk U ≅ HomotopyCategory.mk V) :
    support c U = support c V := by
  apply InfinitySieve.ext
  intro f
  exact ⟨fun ⟨g⟩ ↦ ⟨g ≫ e.hom⟩, fun ⟨g⟩ ↦ ⟨g ≫ e.inv⟩⟩

/-- The forward map of HTT Proposition 6.2.2.5 on actual subobjects. -/
def toSieve {C : SSet.{u}} (c : C _⦋0⦌) : Subobjects.{u,w} c → InfinitySieve (pointSlice c) :=
  Quotient.lift (fun U ↦ support c U.val) (fun _ _ ⟨e⟩ ↦ support_eq_of_iso c e)

open PointwiseKanExtension

private abbrev representableProperty (C : SSet.{u}) :
    ObjectProperty (PresheafAmbient.presheaves.{u,w} C).HomotopyCategory :=
  fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range ((PresheafAmbient.yoneda.{u,w} C).app (op ⦋0⦌))

private abbrev representableArrowSubcategory {C : SSet.{u}} (c : C _⦋0⦌) :
    (presheafSlice.{u,w} c).Subcomplex :=
  overcategoryFullSubcategory (representableProperty.{u,w} C)
    (SSet.const (X := Δ[0]) (representable.{u,w} c))

private def pointSliceFullIso {D : SSet.{v}} (P : ObjectProperty D.HomotopyCategory)
    (x : (fullSubcategory D P : SSet.{v}) _⦋0⦌) :
    pointSlice x ≅ (overcategoryFullSubcategory P
      (SSet.const (X := Δ[0]) ((fullSubcategory D P).ι.app (op ⦋0⦌) x)) : SSet.{v}) :=
  fullSubcategoryLinkIso P (SSet.const x) ≪≫
    eqToIso (congrArg (relativeLink (fullSubcategory D P).ι) (SSet.const_comp x (fullSubcategory D P).ι)) ≪≫
    (overcategoryFullSubcategoryIso P _).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem pointSliceFullIso_ι {D : SSet.{v}} (P : ObjectProperty D.HomotopyCategory)
    (x : (fullSubcategory D P : SSet.{v}) _⦋0⦌) :
    (pointSliceFullIso P x).hom ≫ (overcategoryFullSubcategory P
      (SSet.const (X := Δ[0]) ((fullSubcategory D P).ι.app (op ⦋0⦌) x))).ι =
    pointSliceMap (fullSubcategory D P).ι x := by
  let i := (fullSubcategory D P).ι
  let q := (SSet.const (X := Δ[0]) x)
  have hs (r : (Δ[0] : SSet.{v}) ⟶ D) (hr : q ≫ i = r) :
      (fullSubcategoryLinkIso P q).hom ≫ eqToHom (congrArg (relativeLink i) hr) ≫ pullback.fst _ _ =
        simplicialOvercategoryPostcomp q i ≫ eqToHom (congrArg simplicialOvercategory hr) := by
    subst r
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact fullSubcategoryLinkIso_hom_fst P q
  unfold pointSliceFullIso
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, Iso.symm_hom]
  rw [← overcategoryFullSubcategoryIso_hom_fst, Iso.inv_hom_id_assoc, pointSliceMap_eq_postcomp]
  exact hs _ (SSet.const_comp x i)

set_option backward.isDefEq.respectTransparency false in
private def yonedaSliceCorestriction {C : SSet.{u}} (c : C _⦋0⦌) :
    (PresheafAmbient.ambientLift.{u,w}).obj ((SSet.uliftFunctor.{u+1,u}).obj (pointSlice c)) ⟶
      (representableArrowSubcategory.{u,w} c : SSet.{max (u+1) w}) := by
  let j := PresheafAmbient.yoneda.{u,w} C
  let k := toFullVertexImage j
  let c' : (PresheafAmbient.ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj C)) _⦋0⦌ :=
    ULift.up (ULift.up c)
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) c') (toFullVertexImage_ι j)
  let e := eqToIso (congrArg (fun z ↦ (overcategoryFullSubcategory (representableProperty.{u,w} C)
    (SSet.const (X := Δ[0]) z) : SSet.{max (u+1) w})) h)
  exact (doubleLiftSliceIso.{u,w} c).hom ≫ pointSliceMap k c' ≫
    (pointSliceFullIso (representableProperty.{u,w} C) (k.app (op ⦋0⦌) c')).hom ≫ e.hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem yonedaSliceCorestriction_ι {C : SSet.{u}} (c : C _⦋0⦌) :
    yonedaSliceCorestriction.{u,w} c ≫ (representableArrowSubcategory.{u,w} c).ι = yonedaSliceMap.{u,w} c := by
  have hι {a b : (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌} (h : a = b) :
      eqToHom (congrArg (fun z ↦ (overcategoryFullSubcategory (representableProperty.{u,w} C)
        (SSet.const (X := Δ[0]) z) : SSet.{max (u+1) w})) h) ≫
        (overcategoryFullSubcategory (representableProperty.{u,w} C) (SSet.const (X := Δ[0]) b)).ι =
      (overcategoryFullSubcategory (representableProperty.{u,w} C) (SSet.const (X := Δ[0]) a)).ι ≫
        eqToHom (congrArg pointSlice h) := by
    cases h
    simp
  have hF {A : SSet.{max (u+1) w}} {f g : A ⟶ PresheafAmbient.presheaves.{u,w} C}
      (h : f = g) (a : A _⦋0⦌) :
      pointSliceMap f a ≫ eqToHom (congrArg pointSlice (congrArg (fun f ↦ f.app (op ⦋0⦌) a) h)) =
        pointSliceMap g a := by
    cases h
    simp
  let j := PresheafAmbient.yoneda.{u,w} C
  let k := toFullVertexImage j
  let i := (PresheafAmbient.representables.{u,w} C).ι
  let c' : (PresheafAmbient.ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj C)) _⦋0⦌ :=
    ULift.up (ULift.up c)
  let x := k.app (op ⦋0⦌) c'
  have hKI : k ≫ i = j := toFullVertexImage_ι j
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) c') hKI
  have hEq := hι (a := i.app (op ⦋0⦌) x) (b := j.app (op ⦋0⦌) c') h
  change ((doubleLiftSliceIso.{u,w} c).hom ≫ pointSliceMap k c' ≫
    (pointSliceFullIso (representableProperty.{u,w} C) x).hom ≫
    eqToHom (congrArg (fun z ↦ (overcategoryFullSubcategory (representableProperty.{u,w} C)
      (SSet.const (X := Δ[0]) z) : SSet.{max (u+1) w})) h)) ≫
      (representableArrowSubcategory.{u,w} c).ι =
    (doubleLiftSliceIso.{u,w} c).hom ≫ pointSliceMap j c'
  simp only [Category.assoc]
  rw [hEq, pointSliceFullIso_ι_assoc, ← Category.assoc (pointSliceMap k c') (pointSliceMap i x) _,
    ← pointSliceMap_comp, hF hKI c']

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_yonedaSliceCorestriction {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) : categoricalEquivalences (yonedaSliceCorestriction.{u,w} c) := by
  let L := (SSet.uliftFunctor.{u+1,u})
  let W := PresheafAmbient.ambientLift.{u,w}
  let : (L.obj C).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  let : (W.obj (L.obj C)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (L.obj C)).2 inferInstance
  unfold yonedaSliceCorestriction
  apply categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
  apply categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _))
  exact categoricalEquivalences_pointSliceMap (PresheafAmbient.categoricalEquivalences_yonedaCorestriction C) _

private abbrev representableSliceProjection {C : SSet.{u}} (c : C _⦋0⦌) :
    presheafSlice.{u,w} c ⟶ PresheafAmbient.presheaves.{u,w} C :=
  simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (representable.{u,w} c))

private abbrev sliceDensityIndex {C : SSet.{u}} (c : C _⦋0⦌)
    (U : (presheafSlice.{u,w} c) _⦋0⦌) :=
  PresheafAmbient.densityIndex.{u,w} C ((representableSliceProjection.{u,w} c).app (op ⦋0⦌) U)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sliceDensityCone {C : SSet.{u}} (c : C _⦋0⦌)
    (U : (presheafSlice.{u,w} c) _⦋0⦌) :
    ∃ q : simplicialRightCone (sliceDensityIndex.{u,w} c U) ⟶ presheafSlice.{u,w} c,
      simplicialRightConePoint.app _ ≫ q = SSet.const U ∧
      q ≫ representableSliceProjection.{u,w} c =
        PresheafAmbient.densityCone.{u,w} C ((representableSliceProjection.{u,w} c).app (op ⦋0⦌) U) ∧
      IsColimitDiagram q := by
  let π := representableSliceProjection.{u,w} c
  let K := sliceDensityIndex.{u,w} c U
  let V := π.app (op ⦋0⦌) U
  let base := PresheafAmbient.densityCone.{u,w} C V
  have hp : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hj := (isRightAnodyne_iff_rightAnodyneExtensions _).1
    (isRightAnodyne_simplicialRightConePoint K)
  let : HasLiftingProperty (simplicialRightConePoint.app K) π :=
    hj _ ((isRightFibration_iff_rightFibrations π).1 hp)
  let square : CommSq (SSet.const U) (simplicialRightConePoint.app K) π base :=
    ⟨by
      rw [SSet.const_comp]
      exact (PointwiseKanExtension.linkEvaluation_inr (PresheafAmbient.yoneda.{u,w} C)
        (SSet.const V)).symm⟩
  refine ⟨square.lift, square.fac_left, square.fac_right, ?_⟩
  apply isColimitDiagram_of_isColimitDiagram_comp_projection
  rw [square.fac_right]
  exact PresheafAmbient.isColimitDiagram_densityCone C V

set_option backward.isDefEq.respectTransparency false in
private theorem ambientPresheaves_admitsSmallColimits (C : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} C) := by
  intro K hSmall d
  let : FunctorToTypes.Small.{u+1} K := by
    intro n
    let : Small.{u} (K.obj n) := hSmall n
    exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u+1}.symm)
  let J : SSet.{u+1} := FunctorToTypes.shrink.{u+1} K
  let : FunctorToTypes.Small.{u} J := by
    intro n
    let : Small.{u} (K.obj n) := hSmall n
    change Small.{u} (Shrink.{u+1} (K.obj n))
    let g : K.obj n ≃ Shrink.{u+1} (K.obj n) := equivShrink _
    exact small_of_injective g.symm.injective
  let e := shrinkLiftIso.{u+1,w} K
  let W := PresheafAmbient.ambientLift.{u,w}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u+1,w}
  let D := ff.preimage (e.hom ≫ d)
  have hD : W.map D = e.hom ≫ d := ff.map_preimage _
  obtain ⟨q, hq, hcolim⟩ := exists_colimitDiagram_functorSpaces
    (S := (SSet.uliftFunctor.{u+1,u}).obj C.op) D
  let q' : simplicialRightCone (W.obj J) ⟶ PresheafAmbient.presheaves.{u,w} C :=
    liftCone.{u+1,w} q
  let qK : simplicialRightCone K ⟶ PresheafAmbient.presheaves.{u,w} C :=
    simplicialRightConeFunctor.map e.inv ≫ q'
  refine ⟨qK, ?_, ?_⟩
  · change simplicialRightConeDiagram.app K ≫ (simplicialRightConeFunctor.map e.inv ≫ q') = d
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    change e.inv ≫ simplicialRightConeDiagram.app (W.obj J) ≫ liftCone.{u+1,w} q = d
    rw [liftCone_diagram, hq, hD, Iso.inv_hom_id_assoc]
  · let : (PresheafAmbient.presheaves.{u,w} C).Quasicategory :=
      PresheafAmbient.presheaves_quasicategory C
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) qK).2
    change IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫
      simplicialRightConeFunctor.map e.inv ≫ q')
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id simplicialRightConeFunctor]
    change IsColimitDiagram (𝟙 (simplicialRightCone (W.obj J)) ≫ q')
    exact (congrArg (fun z : simplicialRightCone (W.obj J) ⟶ PresheafAmbient.presheaves.{u,w} C ↦
      IsColimitDiagram z) (Category.id_comp q')).mpr ((isColimitDiagram_liftCone_iff q).2 hcolim)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_counit_reindex_iff {J K D E : SSet.{u}}
    (e : J ≅ K) (p : E ⟶ D) (q : simplicialRightCone K ⟶ D) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p ((simplicialRightConeFunctor.mapIso e).hom ≫ q))
        (simplicialRightConeDiagram.app J)) ↔
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p q) (simplicialRightConeDiagram.app K)) := by
  let a := simplicialRightConeFunctor.mapIso e
  let j := simplicialRightConeDiagram.app J
  let k := simplicialRightConeDiagram.app K
  let r := a.hom ≫ q
  let P := pullback.snd p r
  let Q := pullback.snd p q
  have h₀ : IsPullback (pullback.fst p r) (P ≫ a.hom) p q := by
    apply ((IsPullback.of_hasPullback p r).of_iso (Iso.refl _) (Iso.refl _) a (Iso.refl _))
    all_goals simp [P, r]
  let f := h₀.isoPullback
  have hf : P ≫ a.hom = f.hom ≫ Q := h₀.isoPullback_hom_snd.symm
  have hj : j ≫ a.hom = e.hom ≫ k := (simplicialRightConeDiagram.naturality e.hom).symm
  have h₁ : IsPullback (pullback.fst P j ≫ f.hom) (pullback.snd P j ≫ e.hom) Q k := by
    refine (IsPullback.of_hasPullback P j).of_iso (Iso.refl _) f e a ?_ ?_ hf hj
    all_goals simp
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ f.hom,
    ← h₁.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientRepresentable_isCompletelyCompact {C : SSet.{u}} (c : C _⦋0⦌) :
    IsCompletelyCompact.{u,max (u+1) w} (C := PresheafAmbient.presheaves.{u,w} C)
      (ULift.up.{w} (printedYonedaVertex c)) := by
  intro K hSmall q hColim
  let : FunctorToTypes.Small.{u+1} K := by
    intro n
    let : Small.{u} (K.obj n) := hSmall n
    exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u+1}.symm)
  let J : SSet.{u+1} := FunctorToTypes.shrink.{u+1} K
  let : FunctorToTypes.Small.{u} J := by
    intro n
    let : Small.{u} (K.obj n) := hSmall n
    change Small.{u} (Shrink.{u+1} (K.obj n))
    let g : K.obj n ≃ Shrink.{u+1} (K.obj n) := equivShrink _
    exact small_of_injective g.symm.injective
  let e := shrinkLiftIso.{u+1,w} K
  let W := PresheafAmbient.ambientLift.{u,w}
  let q' : simplicialRightCone (W.obj J) ⟶ PresheafAmbient.presheaves.{u,w} C :=
    (simplicialRightConeFunctor.mapIso e).hom ≫ q
  let q₀ := descendCone.{u+1,w} q'
  have he : liftCone.{u+1,w} q₀ = q' := liftCone_descendCone q'
  let : (PresheafAmbient.presheaves.{u,w} C).Quasicategory := PresheafAmbient.presheaves_quasicategory C
  have hq' : IsColimitDiagram q' := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).1 hColim
  have hq₀ := (isColimitDiagram_liftCone_iff q₀).1 (he.symm ▸ hq')
  let a := printedYonedaVertex c
  let p := fixedSourceArrowsTarget (X := PresheafAmbient.presheaves.{u,w} C) (ULift.up a)
  apply (geometric_counit_reindex_iff e p q).1
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p q')
    (simplicialRightConeDiagram.app (W.obj J)))
  have transport (r s : simplicialRightCone (W.obj J) ⟶ PresheafAmbient.presheaves.{u,w} C)
      (h : r = s) (hr : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p r) (simplicialRightConeDiagram.app (W.obj J)))) :
      simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p s)
        (simplicialRightConeDiagram.app (W.obj J))) := by
    subst s
    exact hr
  apply transport _ _ he
  exact geometric_pullback_liftCone (fixedSourceArrowsTarget a) q₀ p (liftFixedSourceIso.{u+1,w} a)
    (liftFixedSourceIso_target a) (isCompletelyCompact_printedYonedaVertex c q₀ hq₀)

private theorem nonempty_truncated_mapping_contractible {D : SSet.{v}} [D.Quasicategory]
    (x y : D _⦋0⦌) (h : IsHomotopyTruncated (-1) (rightMappingSpace x y))
    (hne : Nonempty ((rightMappingSpace x y) _⦋0⦌)) :
    HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace x y)) := by
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  rcases (isHomotopyTruncated_neg_one_iff.1 h) with hinit | hcontr
  · exact False.elim ((nonempty_isInitial_iff_isEmpty.1 hinit).false hne.some)
  · let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have he : terminal.from (rightMappingSpace x y) ≫ e.hom =
        stdSimplex.isTerminalObj₀.from (rightMappingSpace x y) := stdSimplex.isTerminalObj₀.hom_ext _ _
    let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    let : (⊤_ SSet.{v}).KanComplex := isFibrant_of_fibration e.hom
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.inv
      (by rw [Category.id_comp, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]) hcontr

set_option backward.isDefEq.respectTransparency false in
private theorem contractible_mapping_atColimitApex {K D : SSet.{v}} [D.Quasicategory]
    (q : simplicialRightCone K ⟶ D) (hq : IsColimitDiagram q)
    {x U : D _⦋0⦌} (hx : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (hContract : ∀ k : K _⦋0⦌, HasSimplicialHomotopyInverse (terminal.from
      (rightMappingSpace ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) U))) :
    IsWeaklyContractible (rightMappingSpace x U) := by
  let p := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) U)
  let d := simplicialRightConeDiagram.app K ≫ q
  let a := simplicialRightConePoint.app K
  have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
  have hp' : rightFibrations p := (isRightFibration_iff_rightFibrations _).1 hp
  have hA := isRightAnodyne_simplicialRightConePoint K
  let P := pullback.snd p d
  have hP' : rightFibrations P := rightFibrations.of_isPullback (IsPullback.of_hasPullback p d) hp'
  have hP : trivialKanFibrations P := by
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers P
      ((isRightFibration_iff_rightFibrations _).2 hP')
    intro t
    let k := SSet.yonedaEquiv t
    have ht : t = SSet.const k := (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)).symm
    let y := d.app (op ⦋0⦌) k
    have hy : t ≫ d = SSet.const y := by rw [ht, SSet.const_comp]
    have hpb := (IsPullback.of_hasPullback P t).paste_horiz (IsPullback.of_hasPullback p d)
    rw [hy] at hpb
    have : (rightMappingSpace y U).KanComplex := rightMappingSpace_kanComplex y U
    let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    have : (pullback P t).KanComplex := kanComplex_pullback_of_rightFibrations P hP' t
    let e := terminalIsTerminal.uniqueUpToIso (SSet.stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{v}))
    let : (⊤_ SSet.{v}).KanComplex := isFibrant_of_fibration e.hom
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ hpb.isoPullback.inv (𝟙 _)
      (terminalIsTerminal.hom_ext _ _) (hContract k)
  let changeBase := sectionSpaceBaseChange p d (𝟙 K) d (Category.id_comp _)
  have hTriv := ParametrizedFatUndercategory.trivialKanFibrations_sectionSpace_toPoint hP (𝟙 K)
  let g : sectionSpace p d ⟶ (Δ[0] : SSet.{v}) := changeBase ≫ pullback.snd _ _
  have hg : simplicialGeometricWeakEquivalences g :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso changeBase)
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hTriv)
  have hSection : IsWeaklyContractible (sectionSpace p d) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hg).2
      (isWeaklyContractible_stdSimplex ⦋0⦌)
  have hCone : IsWeaklyContractible (sectionSpace p q) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((isColimitDiagram_iff_representableSectionRestriction q).1 hq U))).2 hSection
  let f : Over.mk (a ≫ q) ⟶ Over.mk q := Over.homMk a rfl
  let : Mono a := mono_of_isRightAnodyne hA
  have hApex := trivialKanFibrations_sectionSpaceRestriction_of_contravariant p hp' q a
    (contravariantHEquivalences_of_isRightAnodyne f hA)
  have hApexTr := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hApex)).1 hCone
  rw [show a ≫ q = SSet.const x from hx] at hApexTr
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso (pointSectionSpaceIso p (SSet.const x)).hom)).1 hApexTr

private theorem negOne_of_weaklyContractible {X : SSet.{v}} (h : IsWeaklyContractible X) :
    IsHomotopyTruncated (-1 : ℤ) X := by
  have h' : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X) := h
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence h' (-1)).2
  let point := (Δ[0] : SSet.{v})
  let : point.KanComplex := kanComplex_standardPoint
  let : IsIso (stdSimplex.isTerminalObj₀.from point) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  exact (isHomotopyTruncated_neg_one_iff.2 (Or.inr
    (hasSimplicialHomotopyInverse_of_isIso (stdSimplex.isTerminalObj₀.from point))))

set_option backward.isDefEq.respectTransparency false in
private theorem truncated_atColimitApex {K D : SSet.{v}} [D.Quasicategory]
    (q : simplicialRightCone K ⟶ D) (hq : IsColimitDiagram q)
    {x U : D _⦋0⦌} (hx : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (hTr : ∀ k : K _⦋0⦌, IsHomotopyTruncated (-1)
      (rightMappingSpace ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) U)) :
    IsHomotopyTruncated (-1) (rightMappingSpace x U) := by
  let : (rightMappingSpace x U).KanComplex := rightMappingSpace_kanComplex x U
  classical
  by_cases hne : Nonempty ((rightMappingSpace x U) _⦋0⦌)
  · apply negOne_of_weaklyContractible (contractible_mapping_atColimitApex q hq hx ?_)
    let p := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) U)
    let d := simplicialRightConeDiagram.app K ≫ q
    let b : (Δ[0] : SSet.{v}) ⟶ pullback p (SSet.const x : Δ[0] ⟶ D) := SSet.const hne.some
    let a := simplicialRightConePoint.app K
    have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
    have hp' : rightFibrations p := (isRightFibration_iff_rightFibrations _).1 hp
    have hA := isRightAnodyne_simplicialRightConePoint K
    let : HasLiftingProperty a p := (isRightAnodyne_iff_rightAnodyneExtensions _).1 hA _ hp'
    let square : CommSq (b ≫ pullback.fst p (SSet.const x)) a p q := ⟨by
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      exact hx.symm⟩
    let s := simplicialRightConeDiagram.app K ≫ square.lift
    have hs : s ≫ p = d := by rw [Category.assoc, square.fac_right]
    intro k
    let y := d.app (op ⦋0⦌) k
    let g : Δ[0] ⟶ rightMappingSpace y U :=
      pullback.lift (SSet.const k ≫ s) (𝟙 _) (by
        rw [Category.assoc, hs, SSet.const_comp, Category.id_comp]
        rfl)
    exact nonempty_truncated_mapping_contractible y U (hTr k) ⟨SSet.yonedaEquiv g⟩
  · exact isHomotopyTruncated_neg_one_iff.2 (Or.inl (nonempty_isInitial_iff_isEmpty.2
      ⟨fun a ↦ hne ⟨a⟩⟩))

private theorem geometric_nonempty_vertices_iff {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) :
    Nonempty (X _⦋0⦌) ↔ Nonempty (Y _⦋0⦌) := by
  constructor
  · exact Nonempty.map (f.app (op ⦋0⦌))
  · rintro ⟨y⟩
    obtain ⟨a, _⟩ := component_surjective f hf (π₀.mk y)
    obtain ⟨x, _⟩ := π₀.mk_surjective a
    exact ⟨x⟩

private theorem zigzag_nonempty_vertices_iff {K : SSet.{v}} {A B : Over K}
    (h : LeftFibrationCovariantZigzag A B) :
    Nonempty (A.left _⦋0⦌) ↔ Nonempty (B.left _⦋0⦌) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨_, hp, f, hf⟩ := h
    exact geometric_nonempty_vertices_iff
      (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hp hf)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem geometric_rightMap_of_isFullyFaithful {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) (h : SimplicialMap.IsFullyFaithful f)
    (a b : A _⦋0⦌) : simplicialGeometricWeakEquivalences (rightMappingSpaceMap f a b) := by
  have hg := simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 h a b)
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (rightMappingSpaceIso (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)).hom, rightMappingSpaceIso_naturality]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hg

private abbrev sieveUnderTotal {C : SSet.{v}} (S : InfinitySieve C) (a : C _⦋0⦌) :=
  pullback (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a)) S.subcomplex.ι

set_option backward.isDefEq.respectTransparency false in
private theorem sieveUnderTotal_nonempty_iff {C : SSet.{v}} [C.Quasicategory]
    (S : InfinitySieve C) (a : C _⦋0⦌) :
    Nonempty ((sieveUnderTotal S a) _⦋0⦌) ↔ S.obj (HomotopyCategory.mk a) := by
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a)
  let i := S.subcomplex.ι
  constructor
  · rintro ⟨z⟩
    let g := SSet.const (X := Δ[0]) z
    let x := (pullback.snd p i).app (op ⦋0⦌) z
    have hx : S.obj (HomotopyCategory.mk x.val) := (S.mem_subcomplex_obj_zero x.val).1 x.property
    have w : g ≫ pullback.fst p i ≫ p = SSet.const x.val := by
      rw [pullback.condition, SSet.const_comp]
      rfl
    let b := underArrow (g ≫ pullback.fst p i) w
    exact S.closed (HomotopyCategory.homMk b) hx
  · intro han
    let x : (S.subcomplex : SSet.{v}) _⦋0⦌ := ⟨a, (S.mem_subcomplex_obj_zero a).2 han⟩
    let idp := underPointOfEdge (Edge.id a)
    let z : (Δ[0] : SSet.{v}) ⟶ sieveUnderTotal S a :=
      pullback.lift idp (SSet.const (X := Δ[0]) x) (by
      rw [underPointOfEdge_projection, SSet.const_comp]
      rfl)
    exact ⟨SSet.yonedaEquiv z⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sieveUnderTotal_isWeaklyContractible {C : SSet.{v}} [C.Quasicategory]
    (S : InfinitySieve C) (a : C _⦋0⦌) (ha : S.obj (HomotopyCategory.mk a)) :
    IsWeaklyContractible (sieveUnderTotal S a) := by
  let B : SSet.{v} := S.subcomplex
  let x : B _⦋0⦌ := ⟨a, (S.mem_subcomplex_obj_zero a).2 ha⟩
  let i := S.subcomplex.ι
  let : B.Quasicategory := fullSubcategory_quasicategory _
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  let Z : Over B := (Over.pullback (𝟙 B)).obj (Over.mk p)
  have h := pointUnderComparison_pullback_zigzag i x (𝟙 B) (fun z ↦
    geometric_rightMap_of_isFullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x z)
  let Q : Over C := Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  have hQ : (Over.pullback (𝟙 B ≫ i)).obj Q = (Over.pullback i).obj Q :=
    congrArg (fun g : B ⟶ C ↦ (Over.pullback g).obj Q) (Category.id_comp i)
  change LeftFibrationCovariantZigzag Z ((Over.pullback (𝟙 B ≫ i)).obj Q) at h
  rw [hQ] at h
  obtain ⟨e⟩ := h.nonempty_totalIso
  have hP : IsWeaklyContractible (simplicialUndercategory (SSet.const (X := Δ[0]) x)) := by
    have hA := (isInitial_pointUndercategoryIdentity x).leftAnodyneExtensions_point
    have hGeom := simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ hA)
    have hW := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hGeom).1
      (isWeaklyContractible_stdSimplex ⦋0⦌)
    exact (isWeaklyContractible_iff_of_iso (simplicialUndercategoryIsoShared (SSet.const (X := Δ[0]) x))).2 hW
  have hZ : IsWeaklyContractible Z.left :=
    (isWeaklyContractible_iff_of_iso (asIso (pullback.fst p (𝟙 B)))).2 hP
  exact isWeaklyContractible_of_totalIso e hZ


private abbrev liftShape (A : SSet.{u}) : SSet.{max (u+1) w} :=
  PresheafAmbient.ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)

set_option backward.isDefEq.respectTransparency false in
private theorem yonedaSliceMap_isFullyFaithful {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (yonedaSliceMap.{u,w} c) := by
  let A := liftShape.{u,w} (pointSlice c)
  let B := (representableArrowSubcategory.{u,w} c : SSet.{max (u+1) w})
  let j := yonedaSliceCorestriction.{u,w} c
  let i := (representableArrowSubcategory.{u,w} c).ι
  let : (pointSlice c).Quasicategory := quasicategory_simplicialOvercategory _
  let : A.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      ((LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance)
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  let : B.Quasicategory := fullSubcategory_quasicategory _
  have h := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences j
    (categoricalEquivalences_yonedaSliceCorestriction c)
  have hj := ((SimplicialMap.isGeometricEquivalence_iff j).1 h).1
  have hi := isFullyFaithful_fullSubcategory_ι
    (representableProperty.{u,w} C |>.inverseImage (SSet.mapHomotopyCategory (representableSliceProjection c)))
  rw [← yonedaSliceCorestriction_ι]
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (j.app (op ⦋0⦌) x)
      (j.app (op ⦋0⦌) y)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace ((j ≫ i).app (op ⦋0⦌) x)
      ((j ≫ i).app (op ⦋0⦌) y)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_comp_of_kan
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1 hj x y)
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap i).1 hi _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem density_leg_is_yoneda {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    (U : (presheafSlice.{u,w} c) _⦋0⦌)
    (q : simplicialRightCone (sliceDensityIndex.{u,w} c U) ⟶ presheafSlice.{u,w} c)
    (hq : q ≫ representableSliceProjection.{u,w} c =
      PresheafAmbient.densityCone.{u,w} C ((representableSliceProjection.{u,w} c).app (op ⦋0⦌) U))
    (k : (sliceDensityIndex.{u,w} c U) _⦋0⦌) :
    ∃ f : (pointSlice c) _⦋0⦌, Nonempty
      (HomotopyCategory.mk (yonedaSliceVertex.{u,w} c f) ≅
        HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k)) := by
  let π := representableSliceProjection.{u,w} c
  let j := PresheafAmbient.yoneda.{u,w} C
  let x := π.app (op ⦋0⦌) U
  let v := ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k)
  have hv : v ∈ (representableArrowSubcategory.{u,w} c).obj (op ⦋0⦌) := by
    let P := (representableProperty.{u,w} C).inverseImage (SSet.mapHomotopyCategory π)
    change v ∈ (fullSubcategory (presheafSlice.{u,w} c) P).obj (op ⦋0⦌)
    apply (mem_fullSubcategory_obj_zero P v).2
    change π.app (op ⦋0⦌) v ∈ Set.range (j.app (op ⦋0⦌))
    refine ⟨(linkProjection j (SSet.const (X := Δ[0]) x)).app (op ⦋0⦌) k, ?_⟩
    change (linkProjection j (SSet.const (X := Δ[0]) x) ≫ j).app (op ⦋0⦌) k =
      ((simplicialRightConeDiagram.app _ ≫ q) ≫ π).app (op ⦋0⦌) k
    rw [Category.assoc, hq]
    change _ = (simplicialJoinInl _ _ ≫ linkEvaluation j (SSet.const (X := Δ[0]) x)).app (op ⦋0⦌) k
    rw [linkEvaluation_inl]
  let B := (representableArrowSubcategory.{u,w} c : SSet.{max (u+1) w})
  let i : B ⟶ presheafSlice.{u,w} c := (representableArrowSubcategory.{u,w} c).ι
  let F := yonedaSliceCorestriction.{u,w} c
  let v' : B _⦋0⦌ := ⟨v, hv⟩
  let : (mapHomotopyCategory F).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F
      (categoricalEquivalences_yonedaSliceCorestriction c)).isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk v')
  induction a using SSet.HomotopyCategory.rec with
  | mk a =>
    change HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk v' at e
    obtain ⟨b, rfl⟩ := ULift.up_surjective a
    obtain ⟨f, rfl⟩ := ULift.up_surjective b
    refine ⟨f, ?_⟩
    have h := (mapHomotopyCategory i).mapIso e
    change HomotopyCategory.mk ((F ≫ i).app (op ⦋0⦌) (ULift.up (ULift.up f))) ≅
      HomotopyCategory.mk v at h
    rw [yonedaSliceCorestriction_ι] at h
    exact ⟨h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem yonedaSliceVertex_isCompletelyCompact {C : SSet.{u}} (c : C _⦋0⦌)
    (f : (pointSlice c) _⦋0⦌) : IsCompletelyCompact.{u,max (u+1) w} (yonedaSliceVertex.{u,w} c f) := by
  apply IsCompletelyCompact.overcategory (ambientPresheaves_admitsSmallColimits C)
    (SSet.const (X := Δ[0]) (representable.{u,w} c))
  let x := (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c)).app (op ⦋0⦌) f
  change IsCompletelyCompact.{u,max (u+1) w}
    ((yonedaSliceMap.{u,w} c ≫ representableSliceProjection.{u,w} c).app (op ⦋0⦌) (ULift.up (ULift.up f)))
  rw [yonedaSliceMap_projection]
  exact ambientRepresentable_isCompletelyCompact x

/-- A sieve in the original size bound, viewed in the larger presheaf ambient. -/
private def liftSieve {K : SSet.{u}} (S : InfinitySieve K) : InfinitySieve (liftShape.{u,w} K) where
  obj a := S.obj (HomotopyCategory.mk (HomotopyCategory.objEquiv a).down.down)
  closed := (InfinitySieve.closed_iff_edges _).2 (by
    intro f hf
    let e : K.Edge
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down.down
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).down.down :=
      ⟨(SSet.yonedaEquiv f).down.down, congrArg (fun t ↦ t.down.down) (edge_δ_one f),
        congrArg (fun t ↦ t.down.down) (edge_δ_zero f)⟩
    exact S.closed (HomotopyCategory.homMk e) hf)

private theorem liftedSieve_small {K : SSet.{u}} (S : InfinitySieve K) :
    FunctorToTypes.Small.{u} ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) := by
  intro d
  refine small_of_injective (f := fun t ↦ (t.val.down.down : K.obj d)) ?_
  intro a b h
  exact Subtype.ext (ULift.down_injective (ULift.down_injective h))

private abbrev sieveDiagram {C : SSet.{u}} (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) ⟶ presheafSlice.{u,w} c :=
  (liftSieve.{u,w} S).subcomplex.ι ≫ yonedaSliceMap.{u,w} c

private theorem exists_sieveColimitCone {C : SSet.{u}} (c : C _⦋0⦌)
    (S : InfinitySieve (pointSlice c)) :
    ∃ q : simplicialRightCone ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) ⟶ presheafSlice.{u,w} c,
      simplicialRightConeDiagram.app _ ≫ q = sieveDiagram.{u,w} c S ∧ IsColimitDiagram q := by
  let : FunctorToTypes.Small.{u} ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) := liftedSieve_small S
  let p := SSet.const (X := Δ[0]) (representable.{u,w} c)
  let D := sieveDiagram.{u,w} c S
  obtain ⟨r, hr, hColim⟩ := ambientPresheaves_admitsSmallColimits C (D ≫ representableSliceProjection c)
  let v := (simplicialUndercategoryVertexEquiv (D ≫ representableSliceProjection c)).symm ⟨r, hr⟩
  have hv : IsInfinityColimit (D ≫ representableSliceProjection c) v := by
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    simpa only [v, Equiv.apply_symm_apply] using hColim
  obtain ⟨q, hq, hqColim, _⟩ := exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p D ⟨v, hv⟩
  exact ⟨q, hq, hqColim⟩

set_option backward.isDefEq.respectTransparency false in
private theorem compact_colimitApex_leftMapping {K D : SSet.{v}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (a : D _⦋0⦌) (hCompact : IsCompletelyCompact.{u,v} a)
    (q : simplicialRightCone K ⟶ D) (hq : IsColimitDiagram q) {x : D _⦋0⦌}
    (hx : simplicialRightConePoint.app K ≫ q = SSet.const x) :
    let T := pullback (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
      (simplicialRightConeDiagram.app K ≫ q)
    (Nonempty ((leftMappingSpace a x) _⦋0⦌) ↔ Nonempty (T _⦋0⦌)) ∧
      (IsWeaklyContractible (leftMappingSpace a x) ↔ IsWeaklyContractible T) := by
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a)
  let P := pullback.snd p q
  let j := simplicialRightConeDiagram.app K
  let t := simplicialRightConePoint.app K
  have hz := (zigzag_pullback q (fixedSource_zigzag_pointUnder a)).geometric_restriction_iff j
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hz
  have hBase : simplicialGeometricWeakEquivalences (pullback.fst P j) := hz.1 (hCompact q hq)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hApex := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion P hP))
  have hTest (i : (Δ[0] : SSet.{v}) ⟶ simplicialRightCone K) (w : i ≫ q = SSet.const x) :
      IsPullback (pullback.fst P i ≫ pullback.fst p q) (pullback.snd P i) p
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ D) := by
    have h := (IsPullback.of_hasPullback P i).paste_horiz (IsPullback.of_hasPullback p q)
    rw [w] at h
    exact h
  let eA := (hTest t hx).isoPullback ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace a x
  have hBasePb := (IsPullback.of_hasPullback P j).paste_horiz (IsPullback.of_hasPullback p q)
  let eB := hBasePb.isoPullback
  have hW₁ : simplicialGeometricWeakEquivalences (eA.inv ≫ pullback.fst P t) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hApex
  have hW₂ : simplicialGeometricWeakEquivalences (eB.inv ≫ pullback.fst P j) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hBase
  exact ⟨(geometric_nonempty_vertices_iff hW₁).trans (geometric_nonempty_vertices_iff hW₂).symm,
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW₁).trans
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW₂).symm⟩

private theorem nonempty_leftMappingSpace_iff_rightMappingSpace {D : SSet.{v}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    Nonempty ((leftMappingSpace x y) _⦋0⦌) ↔ Nonempty ((rightMappingSpace x y) _⦋0⦌) :=
  (geometric_nonempty_vertices_iff (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y))).trans
    (geometric_nonempty_vertices_iff (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x y))).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sieveColimit_mapping {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    (S : InfinitySieve (pointSlice c)) {x : (presheafSlice.{u,w} c) _⦋0⦌}
    (q : simplicialRightCone ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) ⟶ presheafSlice.{u,w} c)
    (hDiagram : simplicialRightConeDiagram.app _ ≫ q = sieveDiagram.{u,w} c S)
    (hColim : IsColimitDiagram q) (hx : simplicialRightConePoint.app _ ≫ q = SSet.const x)
    (f : (pointSlice c) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace (yonedaSliceVertex.{u,w} c f) x) ∧
      (Nonempty ((rightMappingSpace (yonedaSliceVertex.{u,w} c f) x) _⦋0⦌) ↔
        S.obj (HomotopyCategory.mk f)) := by
  let A := liftShape.{u,w} (pointSlice c)
  let B := ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w})
  let j := yonedaSliceMap.{u,w} c
  let i : B ⟶ A := (liftSieve.{u,w} S).subcomplex.ι
  let a : A _⦋0⦌ := ULift.up (ULift.up f)
  let ja := yonedaSliceVertex.{u,w} c f
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) ja)
  let : (pointSlice c).Quasicategory := quasicategory_simplicialOvercategory _
  let : A.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      ((LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance)
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  let : FunctorToTypes.Small.{u} B := liftedSieve_small S
  have hzig := pointUnderComparison_pullback_zigzag j a i (fun b ↦
    geometric_rightMap_of_isFullyFaithful j (yonedaSliceMap_isFullyFaithful c) a (i.app (op ⦋0⦌) b))
  let ht (d : B ⟶ presheafSlice.{u,w} c) : Prop :=
    (Nonempty ((leftMappingSpace ja x) _⦋0⦌) ↔ Nonempty ((pullback p d) _⦋0⦌)) ∧
      (IsWeaklyContractible (leftMappingSpace ja x) ↔ IsWeaklyContractible (pullback p d))
  have hTest : ht (i ≫ j) :=
    (congrArg ht hDiagram).mp (compact_colimitApex_leftMapping ja (yonedaSliceVertex_isCompletelyCompact c f)
      q hColim hx)
  have hN : Nonempty ((leftMappingSpace ja x) _⦋0⦌) ↔ S.obj (HomotopyCategory.mk f) :=
    hTest.1.trans ((zigzag_nonempty_vertices_iff hzig).symm.trans
      (sieveUnderTotal_nonempty_iff (liftSieve.{u,w} S) a))
  refine ⟨?_, (nonempty_leftMappingSpace_iff_rightMappingSpace ja x).symm.trans hN⟩
  classical
  by_cases ha : S.obj (HomotopyCategory.mk f)
  · obtain ⟨e⟩ := hzig.nonempty_totalIso
    have hSeed := sieveUnderTotal_isWeaklyContractible (liftSieve.{u,w} S) a ha
    exact (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace ja x (-1)).1
      (negOne_of_weaklyContractible (hTest.2.2 (isWeaklyContractible_of_totalIso e hSeed)))
  · let : (rightMappingSpace ja x).KanComplex := rightMappingSpace_kanComplex ja x
    apply isHomotopyTruncated_neg_one_iff.2
    left
    exact nonempty_isInitial_iff_isEmpty.2
      ⟨fun z ↦ ha (hN.1 ((nonempty_leftMappingSpace_iff_rightMappingSpace ja x).2 ⟨z⟩))⟩

private def characteristicCone {C : SSet.{u}} (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    {q : simplicialRightCone ((liftSieve.{u,w} S).subcomplex : SSet.{max (u+1) w}) ⟶ presheafSlice.{u,w} c //
      simplicialRightConeDiagram.app _ ≫ q = sieveDiagram.{u,w} c S ∧ IsColimitDiagram q} :=
  ⟨Classical.choose (exists_sieveColimitCone.{u,w} c S),
    Classical.choose_spec (exists_sieveColimitCone.{u,w} c S)⟩

/-- The actual vertex obtained by taking the colimit of the original sieve's
Yoneda arrows in the presheaf slice. -/
def characteristicApex {C : SSet.{u}} (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    (presheafSlice.{u,w} c) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ (characteristicCone.{u,w} c S).val)

set_option backward.isDefEq.respectTransparency false in
private theorem characteristicApex_mapping {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) (f : (pointSlice c) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace (yonedaSliceVertex.{u,w} c f) (characteristicApex.{u,w} c S)) ∧
      (Nonempty ((rightMappingSpace (yonedaSliceVertex.{u,w} c f) (characteristicApex.{u,w} c S)) _⦋0⦌) ↔
        S.obj (HomotopyCategory.mk f)) := by
  let q := characteristicCone.{u,w} c S
  apply sieveColimit_mapping c S q.val q.property.1 q.property.2 _ f
  unfold characteristicApex
  exact (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)).symm

/-- Testing the characteristic apex on an original arrow recovers sieve membership. -/
theorem characteristicApex_nonempty_fiber_iff {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) (f : (pointSlice c) _⦋0⦌) :
    Nonempty ((rightMappingSpace (yonedaSliceVertex.{u,w} c f) (characteristicApex.{u,w} c S)) _⦋0⦌) ↔
      S.obj (HomotopyCategory.mk f) :=
  (characteristicApex_mapping c S f).2

/-- The characteristic vertex of the sieve is an original subobject. -/
theorem characteristicApex_isTruncatedObject {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    IsTruncatedObject (-1) (characteristicApex.{u,w} c S) := by
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  intro U
  obtain ⟨q, hapex, hProjection, hcolim⟩ := exists_sliceDensityCone.{u,w} c U
  apply truncated_atColimitApex q hcolim hapex
  intro k
  obtain ⟨f, ⟨e⟩⟩ := density_leg_is_yoneda c U q hProjection k
  exact (isHomotopyTruncated_rightMappingSpace_iff_of_iso_left e (characteristicApex c S) (-1)).1
    (characteristicApex_mapping c S f).1

/-- The characteristic subobject is given by the colimit of its selected
representable arrows, using the original inclusion into the slice. -/
def ofSieve {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    Subobjects.{u,w} c :=
  Quotient.mk _ ⟨characteristicApex.{u,w} c S, characteristicApex_isTruncatedObject c S⟩

/-- The actual nonempty-fiber test recovers the original sieve. -/
theorem toSieve_ofSieve {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) :
    toSieve c (ofSieve.{u,w} c S) = S := by
  apply InfinitySieve.ext
  intro a
  induction a using HomotopyCategory.rec with
  | mk f =>
    exact (support_obj_iff_nonempty_fiber c (characteristicApex.{u,w} c S) f).trans
      (characteristicApex_nonempty_fiber_iff c S f)

private theorem nonempty_rightMappingSpace_iff_hom {D : SSet.{v}} [D.Quasicategory] (x y : D _⦋0⦌) :
    Nonempty ((rightMappingSpace x y) _⦋0⦌) ↔ Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let E := rightMappingSpaceIso x y
  let e := rightMappingSpaceVertexEquiv x y
  constructor
  · rintro ⟨z⟩
    exact ⟨HomotopyCategory.homMk (e (E.hom.app (op ⦋0⦌) z))⟩
  · rintro ⟨h⟩
    obtain ⟨f, _⟩ := exists_edge_of_homotopyCategory_hom h
    exact ⟨E.inv.app (op ⦋0⦌) (e.symm f)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hom_of_support_eq {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    {U V : (presheafSlice.{u,w} c) _⦋0⦌} (hV : IsTruncatedObject (-1) V)
    (h : support c U = support c V) :
    Nonempty (HomotopyCategory.mk U ⟶ HomotopyCategory.mk V) := by
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨q, hapex, hProjection, hColim⟩ := exists_sliceDensityCone.{u,w} c U
  apply (nonempty_rightMappingSpace_iff_hom U V).1
  apply IsWeaklyContractible.nonempty
  apply contractible_mapping_atColimitApex q hColim hapex
  intro k
  let x := (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k
  obtain ⟨f, ⟨e⟩⟩ := density_leg_is_yoneda c U q hProjection k
  let leg := coneLeg q hapex k
  have hU' : (support c U).obj (HomotopyCategory.mk f) :=
    (support_obj c U f).2 ⟨e.hom ≫ HomotopyCategory.homMk leg⟩
  have hV' : (support c V).obj (HomotopyCategory.mk f) := h ▸ hU'
  obtain ⟨g⟩ := (support_obj c V f).1 hV'
  exact nonempty_truncated_mapping_contractible x V (hV x)
    ((nonempty_rightMappingSpace_iff_hom x V).2 ⟨e.inv ≫ g⟩)

private theorem negTwo_of_negOne_of_nonempty {X : SSet.{v}} [X.KanComplex]
    (h : IsHomotopyTruncated (-1) X) (hX : Nonempty (X _⦋0⦌)) :
    IsHomotopyTruncated (-2) X := by
  rcases isHomotopyTruncated_neg_one_iff.1 h with hEmpty | hContr
  · exact False.elim ((nonempty_isInitial_iff_isEmpty.1 hEmpty).false hX.some)
  · exact isHomotopyTruncated_neg_two_iff.2 hContr

set_option backward.isDefEq.respectTransparency false in
private theorem equiv_of_subterminal_hom_both {D : SSet.{v}} [D.Quasicategory] {U V : D _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) (hV : IsTruncatedObject (-1) V)
    (f : HomotopyCategory.mk U ⟶ HomotopyCategory.mk V)
    (g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk U) :
    Nonempty (HomotopyCategory.mk U ≅ HomotopyCategory.mk V) := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun x ↦ HomotopyCategory.objEquiv x = U ∨ HomotopyCategory.objEquiv x = V
  let T : SSet.{v} := fullSubcategory D P
  let i : T ⟶ D := (fullSubcategory D P).ι
  let u' : T _⦋0⦌ := ⟨U, (mem_fullSubcategory_obj_zero P _).2 (Or.inl rfl)⟩
  let v' : T _⦋0⦌ := ⟨V, (mem_fullSubcategory_obj_zero P _).2 (Or.inr rfl)⟩
  let : T.Quasicategory := fullSubcategory_quasicategory P
  have hFinal (y : T _⦋0⦌) (hy : IsTruncatedObject (-1) (i.app (op ⦋0⦌) y))
      (hHom : ∀ z : T _⦋0⦌,
        Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) z) ⟶ HomotopyCategory.mk (i.app (op ⦋0⦌) y))) :
      IsFinal T y := by
    apply (isTruncatedObject_neg_two_iff_isFinal y).1
    intro z
    have hGeo := geometric_rightMap_of_isFullyFaithful i (isFullyFaithful_fullSubcategory_ι P) z y
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence hGeo (-2)).2
    let : (rightMappingSpace (i.app (op ⦋0⦌) z) (i.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    exact negTwo_of_negOne_of_nonempty (hy (i.app (op ⦋0⦌) z))
      ((nonempty_rightMappingSpace_iff_hom _ _).2 (hHom z))
  have hFu : IsFinal T u' := hFinal u' hU fun z ↦ by
    have hz : z.val = U ∨ z.val = V := (mem_fullSubcategory_obj_zero P z.val).1 z.property
    change Nonempty (HomotopyCategory.mk z.val ⟶ HomotopyCategory.mk U)
    rcases hz with hz | hz
    · rw [hz]; exact ⟨𝟙 _⟩
    · rw [hz]; exact ⟨g⟩
  have hFv : IsFinal T v' := hFinal v' hV fun z ↦ by
    have hz : z.val = U ∨ z.val = V := (mem_fullSubcategory_obj_zero P z.val).1 z.property
    change Nonempty (HomotopyCategory.mk z.val ⟶ HomotopyCategory.mk V)
    rcases hz with hz | hz
    · rw [hz]; exact ⟨f⟩
    · rw [hz]; exact ⟨𝟙 _⟩
  obtain ⟨hU'⟩ := (SimplicialMap.isHFinal_of_isFinal hFu).isTerminal_homotopyCategory
  obtain ⟨hV'⟩ := (SimplicialMap.isHFinal_of_isFinal hFv).isTerminal_homotopyCategory
  exact ⟨(mapHomotopyCategory i).mapIso (hU'.uniqueUpToIso hV')⟩

/-- The original support detects equivalence of subobjects. -/
theorem toSieve_injective {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    Function.Injective (toSieve.{u,w} c) := by
  let : (presheafSlice.{u,w} c).Quasicategory := quasicategory_simplicialOvercategory _
  intro U V
  induction U using Quotient.inductionOn with
  | _ U =>
    induction V using Quotient.inductionOn with
    | _ V =>
      intro h
      change support c U.val = support c V.val at h
      obtain ⟨f⟩ := hom_of_support_eq c V.property h
      obtain ⟨g⟩ := hom_of_support_eq c U.property h.symm
      exact Quotient.sound (equiv_of_subterminal_hom_both U.property V.property f g)

/-- HTT Proposition 6.2.2.5 for the literal Yoneda representable at the chosen
original vertex, with a separate smallness bound and presheaf ambient. -/
def subobjectsEquivSieve {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    Subobjects.{u,w} c ≃ InfinitySieve (pointSlice c) where
  toFun := toSieve c
  invFun := ofSieve c
  left_inv := fun U ↦ toSieve_injective c (toSieve_ofSieve c (toSieve c U))
  right_inv := toSieve_ofSieve c

/-- The printed forward map sends the actual monomorphism to its
nonempty-fiber test on the original slice. -/
theorem subobjectsEquivSieve_ofMonomorphism {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {U : (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌}
    (i : Edge U (representable.{u,w} c)) (hi : IsMonomorphism i) (f : (pointSlice c) _⦋0⦌) :
    (subobjectsEquivSieve c (ofMonomorphism i hi)).obj (HomotopyCategory.mk f) ↔
      Nonempty ((rightMappingSpace (yonedaSliceVertex.{u,w} c f) (overcategoryVertex i)) _⦋0⦌) :=
  support_obj_iff_nonempty_fiber c (overcategoryVertex i) f

/-- The inverse uses the same characteristic values as the subterminal
presheaf on the original slice. -/
theorem subobjectsEquivSieve_symm_apply_obj {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) (S : InfinitySieve (pointSlice c)) (f : (pointSlice c) _⦋0⦌) :
    (toSieve c ((subobjectsEquivSieve.{u,w} c).symm S)).obj (HomotopyCategory.mk f) ↔
      Nonempty ((presheaves.kanValue (presheaves.ofSieve S) f).obj _⦋0⦌) := by
  change (toSieve c (ofSieve.{u,w} c S)).obj (HomotopyCategory.mk f) ↔ _
  rw [toSieve_ofSieve]
  have hs := congrArg (fun sieve : InfinitySieve (pointSlice c) ↦ sieve.obj (HomotopyCategory.mk f))
    (presheaves.supportSieve_ofSieve S).symm
  exact (iff_of_eq hs).trans (presheaves.supportSieve_obj_mk _ _)

end
end HigherToposTheory.RepresentableSubobjects
