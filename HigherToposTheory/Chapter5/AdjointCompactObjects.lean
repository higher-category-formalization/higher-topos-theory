module

public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import all HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter4.Cofinality
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpaceTransport
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Left adjoints and compact objects

[HTT Lemma 5.5.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=477),
April 2017, printed p. 459.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev point {X : SSet.{u}} (x : X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ X := SSet.const x

private abbrev pointUnder {X : SSet.{u}} (x : X _⦋0⦌) : Over X :=
  Over.mk (simplicialUndercategoryProjection (point x))

private abbrev liftIndex := SSet.uliftFunctor.{u + 1, u}

/-- The space-valued diagram on the actual universe lift of a given cocone,
obtained by evaluation of the printed covariant Yoneda functor at the chosen object. -/
def compactTestCone {K C : SSet.{u}} (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u} :=
  (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c ≫ printedCovariantYonedaRestriction x

/-- Existence of κ-filtered colimits for diagrams small in the specified
indexing universe, in an ambient quasicategory of possibly larger size. -/
structure HasSmallKappaFilteredColimits (C : SSet.{u}) (κ : Cardinal.{v}) : Prop where
  quasicategory : C.Quasicategory
  isRegular : κ.IsRegular
  exists_colimit {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ)
    (p : K ⟶ C) : ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

/-- The shape-unrestricted existence property supplies all size-bounded
small κ-filtered colimits. -/
theorem HasKappaFilteredColimits.of_indexSize {C : SSet.{u}} {κ : Cardinal.{v}}
    (h : HasKappaFilteredColimits C κ) : HasSmallKappaFilteredColimits.{u, v, w} C κ :=
  ⟨h.quasicategory, h.isRegular, fun hK p ↦ h.exists_colimit hK p⟩

/-- κ-continuity is preservation of those actual colimit cones whose
κ-filtered indices are small in the specified universe. -/
structure IsSmallKappaContinuous {C D : SSet.{u}} (G : D ⟶ C) (κ : Cardinal.{v}) : Prop where
  domain : HasSmallKappaFilteredColimits.{u, v, w} D κ
  codomain : C.Quasicategory
  preserves_colimit {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (_hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ D) :
    IsColimitDiagram c → IsColimitDiagram (c ≫ G)

/-- κ-continuity in the common universe gives κ-continuity for diagrams
subject to the specified size bound. -/
theorem IsKappaContinuous.of_indexSize {C D : SSet.{u}} {G : D ⟶ C} {κ : Cardinal.{v}}
    (h : IsKappaContinuous G κ) : IsSmallKappaContinuous.{u, v, w} G κ :=
  ⟨h.domain.of_indexSize, h.codomain, fun hK c hc ↦ h.preserves_colimit hK c hc⟩

/-- An object is κ-compact when its corepresented functor carries every
small κ-filtered colimit cone to a colimit cone. The indexing universe is
independent of the universe of the category and its mapping spaces. -/
def IsKappaCompactObject {C : SSet.{u}} (κ : Cardinal.{v}) (x : C _⦋0⦌) : Prop :=
  HasSmallKappaFilteredColimits.{u, v, w} C κ ∧
    ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (_hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ C), IsColimitDiagram c → IsColimitDiagram (compactTestCone x c)

private abbrev sliceRestriction {K X S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X) : Over S :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection p) b)

private theorem leftFibrations_sliceRestriction {K X S : SSet.{u}} [X.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) : leftFibrations (sliceRestriction p b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))

set_option backward.isDefEq.respectTransparency false in
private def sliceRestrictionMap {K L X Y S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X)
    (q : X ⟶ Y) (i : L ⟶ K) {r : L ⟶ Y} (hr : i ≫ p ≫ q = r)
    {b' : S ⟶ Y} (hb : b ≫ q = b') :
    sliceRestriction p b ⟶ sliceRestriction r b' :=
  Over.homMk (pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange p i q hr)
    (pullback.snd _ _) (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, hb])) (pullback.lift_snd ..)

set_option backward.isDefEq.respectTransparency false in
private def sliceRestrictionFiberIso {K X S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback v).obj (sliceRestriction p b)).left ≅
      simplicialUndercategoryFiber p (v ≫ b) := by
  let π := simplicialUndercategoryProjection p
  let h₁ := IsPullback.of_hasPullback (pullback.snd π b) v
  let h₂ := IsPullback.of_hasPullback π b
  exact (h₁.paste_horiz h₂).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem sliceRestrictionFiberIso_naturality {K L X Y S : SSet.{u}}
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K)
    {r : L ⟶ Y} (hr : i ≫ p ≫ q = r) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback v).map (sliceRestrictionMap p b q i hr hb)).left ≫
        (sliceRestrictionFiberIso r b' v).hom =
      (sliceRestrictionFiberIso p b v).hom ≫
        simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]) := by
  apply pullback.hom_ext
  · simp [sliceRestrictionFiberIso, sliceRestrictionMap, sliceRestriction, Category.assoc,
      simplicialUndercategoryFiberChange_fst]
  · simp [sliceRestrictionFiberIso, sliceRestrictionMap, sliceRestriction, Category.assoc,
      simplicialUndercategoryFiberChange_snd]

private theorem sliceRestriction_zigzag {K L X Y S : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K)
    {r : L ⟶ Y} (hr : i ≫ p ≫ q = r) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, simplicialGeometricWeakEquivalences
      (simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]))) :
    LeftFibrationCovariantZigzag (sliceRestriction p b) (sliceRestriction r b') := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres (sliceRestrictionMap p b q i hr hb)
    (leftFibrations_sliceRestriction p b) (leftFibrations_sliceRestriction r b')
  intro v
  let W := simplicialGeometricWeakEquivalences.{u}
  change W _
  exact (W.cancel_right_of_respectsIso _ (sliceRestrictionFiberIso r b' v).hom).mp (by
    rw [sliceRestrictionFiberIso_naturality, W.cancel_left_of_respectsIso]
    exact h v)

private theorem pointSliceRestriction_zigzag {X Y S : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (x : X _⦋0⦌) (b : S ⟶ X) (q : X ⟶ Y) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (h : ∀ y : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse
      (leftMappingSpaceMap q x (SSet.yonedaEquiv (y ≫ b)))) :
    LeftFibrationCovariantZigzag (sliceRestriction (point x) b)
      (sliceRestriction (point (q.app (op ⦋0⦌) x)) b') := by
  apply sliceRestriction_zigzag (q := q) (i := 𝟙 _) (hr := by rw [Category.id_comp, SSet.const_comp])
    (hb := hb)
  intro y
  have hf (a : (Δ[0] : SSet.{u}) ⟶ X) (a' : (Δ[0] : SSet.{u}) ⟶ Y) (ha : a ≫ q = a')
      (hh : HasSimplicialHomotopyInverse (leftMappingSpaceMap q x (SSet.yonedaEquiv a))) :
      simplicialGeometricWeakEquivalences (simplicialUndercategoryFiberChange
        (r := point (q.app (op ⦋0⦌) x)) (point x) (𝟙 _) q
          (by rw [Category.id_comp, SSet.const_comp]) a ha) := by
    have ha₀ : point (SSet.yonedaEquiv a) = a := by
      change SSet.const _ = _
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    generalize hn : SSet.yonedaEquiv a = z at ha₀ hh
    subst a
    have he : a' = point (q.app (op ⦋0⦌) z) := ha.symm.trans (SSet.const_comp z q)
    cases he
    dsimp only [point]
    change simplicialGeometricWeakEquivalences
      (simplicialUndercategoryFiberChange (r := SSet.const (X := Δ[0]) (q.app (op ⦋0⦌) x))
        (SSet.const (X := Δ[0]) x) (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp])
        (SSet.const z) (SSet.const_comp z q))
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
        q x z).2 (by rwa [leftMappingSpacePostcomp_eq_leftMappingSpaceMap]))
  exact hf (y ≫ b) (y ≫ b') (by rw [Category.assoc, hb]) (h y)

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinProjection {K C : SSet.{u}} (p : K ⟶ C) :
    (uliftJoinExtensionsIso.{u, u + 1} p).hom ≫ joinExtensionsProjection (liftIndex.map p) =
      liftIndex.map (joinExtensionsProjection p) := by
  let L := liftIndex.{u}
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u, u + 1} K d.unop
  let T := SSet.stdSimplex.{u}.obj d.unop
  let δ := uliftStdIso.{u, u + 1} d.unop
  have h : L.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (L.obj K) (SSet.stdSimplex.obj d.unop) := by
    change L.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{u, u + 1} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u, u + 1} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ L.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ L.map s.down.right) = _
  rw [← Category.assoc, h', Category.assoc, ← L.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftPointSliceIso {C : SSet.{u}} (x : C _⦋0⦌) :
    liftIndex.obj (pointUnder x).left ≅ (pointUnder (X := liftIndex.obj C) (ULift.up x)).left := by
  let p := point x
  let k := (uliftStdIso.{u, u + 1} ⦋0⦌).symm
  have hx : k.hom ≫ liftIndex.map p = point (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  let I := simplicialUndercategoryIsoOfIso k (liftIndex.map p)
  exact liftIndex.mapIso (simplicialUndercategoryIsoShared p) ≪≫
    uliftJoinExtensionsIso p ≪≫ (simplicialUndercategoryIsoShared (liftIndex.map p)).symm ≪≫
    I ≪≫ eqToIso (congrArg simplicialUndercategory hx)

set_option backward.isDefEq.respectTransparency false in
private theorem liftPointSliceIso_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    (liftPointSliceIso x).hom ≫ (pointUnder (X := liftIndex.obj C) (ULift.up x)).hom =
      liftIndex.map (pointUnder x).hom := by
  simp only [liftPointSliceIso, pointUnder, Over.mk_hom, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, eqToIso.hom]
  have eqProjection {P : SSet.{u + 1}} {f g : P ⟶ liftIndex.obj C} (h : f = g) :
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection g =
        simplicialUndercategoryProjection f := by subst g; simp
  have hx : (uliftStdIso.{u, u + 1} ⦋0⦌).symm.hom ≫ liftIndex.map (point x) =
      point (X := liftIndex.obj C) (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  rw [eqProjection hx, simplicialUndercategoryIsoOfIso_projection]
  rw [← simplicialUndercategoryIsoShared_projection (liftIndex.map (point x)), Iso.symm_hom, Iso.inv_hom_id_assoc,
    uliftJoinProjection, ← liftIndex.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private def liftSliceConeIso {K C : SSet.{u}} (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    Over.mk (uliftRightConeProjection.{u, u + 1} (sliceRestriction (point x) c).hom) ≅
      sliceRestriction (point (ULift.up x : (liftIndex.obj C) _⦋0⦌))
        ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ liftIndex.map c) := by
  let L := liftIndex.{u}
  let e := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  let π := (pointUnder x).hom
  let π' := (pointUnder (X := L.obj C) (ULift.up x)).hom
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L liftIndex SSet.uliftFunctor
    infer_instance
  let b := e.inv ≫ L.map c
  have hp : IsPullback
      (L.map (pullback.fst π c) ≫ (liftPointSliceIso x).hom)
      (L.map (pullback.snd π c) ≫ e.hom) π' b := by
    apply ((IsPullback.of_hasPullback π c).map L).of_iso (Iso.refl _)
      (liftPointSliceIso x) e (Iso.refl _)
    · rw [Iso.refl_hom, Category.id_comp]
    · rw [Iso.refl_hom, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id]
      exact (liftPointSliceIso_projection x).symm
    · simp [b]
  exact Over.isoMk hp.isoPullback hp.isoPullback_hom_snd

private theorem zigzagTrans {S : SSet.{u}} {P Q R : Over S}
    (h₁ : LeftFibrationCovariantZigzag P Q) (h₂ : LeftFibrationCovariantZigzag Q R) :
    LeftFibrationCovariantZigzag P R :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

private theorem zigzagSymm {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) : LeftFibrationCovariantZigzag Q P :=
  Relation.EqvGen.symm _ _ h


private theorem pullbackZigzag {X S : SSet.{u}} {A B : Over X}
    (h : LeftFibrationCovariantZigzag A B) (b : S ⟶ X) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj A) ((Over.pullback b).obj B) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback b).map f)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq)
    intro v
    let e := Over.pullbackComp v b
    have hn :
        ((Over.pullback (v ≫ b)).map f).left ≫ (e.hom.app Q).left =
          (e.hom.app P).left ≫ ((Over.pullback v).map ((Over.pullback b).map f)).left :=
      congrArg Over.Hom.left (e.hom.naturality f)
    let L := Over.forget (Δ[0] : SSet.{u})
    let : IsIso (e.hom.app P).left := (L.mapIso (e.app P)).isIso_hom
    let : IsIso (e.hom.app Q).left := (L.mapIso (e.app Q)).isIso_hom
    let W := simplicialGeometricWeakEquivalences.{u}
    change W _
    apply (W.cancel_left_of_respectsIso (e.hom.app P).left _).mp
    rw [← hn, W.cancel_right_of_respectsIso]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf (v ≫ b)

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_iff_geometric {K C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactTestCone x c) ↔
      simplicialGeometricWeakEquivalences (pullback.fst (sliceRestriction (point x) c).hom
        (simplicialRightConeDiagram.app K)) := by
  let L := liftIndex.{u}
  let b := (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ L.map c
  let i := realizationSingularCovariantPresentation C
  let z := i.app (op ⦋0⦌) (ULift.up x)
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (simplicialNerveFunctor.obj
      (coherentYonedaLift (realizationSingularCategory C.op))).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift (realizationSingularCategory C.op))) _ _
      (fun a d ↦ (kanComplex_ulift_iff _).2 (realizationSingularCategory_kan C.op a.down d.down))
  let : (simplicialNerveFunctor.obj
      (coherentYonedaLift (realizationSingularCategory C.op))).op.Quasicategory := quasicategory_op
  have hi := ((SimplicialMap.isGeometricEquivalence_iff i).1
    (realizationSingularCovariantPresentation_isCategoricalEquivalence C)).1
  have hpt : LeftFibrationCovariantZigzag
      (sliceRestriction (point (ULift.up x : (L.obj C) _⦋0⦌)) b) (sliceRestriction (point z) (b ≫ i)) :=
    pointSliceRestriction_zigzag _ b i rfl (fun y ↦ by
      rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
      exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp i).1
        hi _ (SSet.yonedaEquiv (y ≫ b)))
  have hc := printedCovariantYonedaRestriction_zigzag x (AreHomotopic.refl _)
  have hpb := pullbackZigzag hc b
  have hz : LeftFibrationCovariantZigzag (sliceRestriction (point z) (b ≫ i))
      (Over.mk (pullback.snd pointedSpacesProjection (compactTestCone x c))) := by
    let h₁ := (Over.pullbackComp b i).app (pointUnder z)
    let h₂ := (Over.pullbackComp b (printedCovariantYonedaRestriction x)).app
      (Over.mk pointedSpacesProjection)
    have hleft : leftFibrations ((Over.pullback b).obj ((Over.pullback i).obj (pointUnder z))).hom :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (leftFibrations_sliceRestriction _ _)
    exact zigzagTrans (LeftFibrationCovariantZigzag.of_iso h₁ hleft)
      (zigzagTrans (zigzagSymm hpb) (LeftFibrationCovariantZigzag.of_iso h₂.symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)))
  have hn := zigzagTrans (LeftFibrationCovariantZigzag.of_iso (liftSliceConeIso x c)
    (leftFibrations_sliceRestriction _ b)) (zigzagTrans hpt hz)
  exact (classifiedLeftFibrationColimitConditions_native_tfae.{u, u} _
    _ (leftFibrations_sliceRestriction (point x) c) hn).out 1 3

private abbrev edgeInitial : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private abbrev edgeFinal : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private theorem baseJoin_ext {A B : SSet.{u}} {f g : simplicialJoin A B ⟶ (Δ[1] : SSet.{u})}
    (ha : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (hb : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro a
  rcases simplicialJoin_vertex_mem_range A B a with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha _) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) x

set_option backward.isDefEq.respectTransparency false in
private def baseJoinCone (B : SSet.{u}) :
    {f : simplicialJoin (Δ[1] : SSet.{u}) B ⟶ Δ[1] //
      simplicialJoinInl Δ[1] B ≫ f = 𝟙 _ ∧
      simplicialJoinInr Δ[1] B ≫ f = stdSimplex.isTerminalObj₀.from B ≫ edgeFinal} := by
  let t := stdSimplex.isTerminalObj₀.from B
  let k := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ t)
  let σ := stdSimplex.σ (1 : Fin 2)
  refine ⟨k ≫ (simplicialJoinStdIso 1 0).hom ≫ σ, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      simplicialJoinStdIso_inl]
    change stdSimplex.map _ ≫ stdSimplex.map _ = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg stdSimplex.map (show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ 1 = 𝟙 _ by
        ext i
        fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
    ext i
    fin_cases i
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_cocartesianFiberInitial {X : SSet.{u}} (p : X ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hp : e ≫ p = 𝟙 _) (he : IsCocartesianEdge p e)
    (z : (Δ[0] : SSet.{u}) ⟶ X) (hz : z ≫ p = edgeFinal) :
    (monomorphisms SSet.{u}).rlp
      (simplicialUndercategoryFiberChange (r := edgeInitial ≫ e) e edgeInitial (𝟙 X)
        (by rw [Category.comp_id]) z (Category.comp_id z)) := by
  let i := edgeInitial.{u}
  let E := simplicialUndercategory e
  let A := simplicialUndercategory (i ≫ e)
  let V := relativeSimplicialUndercategory i e p
  let R : E ⟶ V := simplicialUndercategoryRelativeComparison i e p
  let a : E ⟶ A := simplicialUndercategoryChange e i (𝟙 X) (by simp)
  let b := simplicialUndercategoryChange (i ≫ e) (𝟙 (Δ[0] : SSet.{u})) p (r := i ≫ e ≫ p) (by simp)
  let d := simplicialUndercategoryChange (e ≫ p) i (𝟙 (Δ[1] : SSet.{u}))
    (r := i ≫ e ≫ p) (by simp)
  have hR₁ : R ≫ pullback.fst b d = a :=
    simplicialUndercategoryRelativeComparison_fst i e p
  have hR₂ : R ≫ pullback.snd b d =
      simplicialUndercategoryChange e (𝟙 _) p (r := e ≫ p) (by simp) :=
    simplicialUndercategoryRelativeComparison_snd i e p
  have hR : (monomorphisms SSet.{u}).rlp R := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms,
      trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared]
    exact (isCocartesianEdge_iff_shared p e).1 he
  intro J K m hm
  constructor
  intro u v sq
  let U := simplicialUndercategoryFiber e z
  let W := simplicialUndercategoryFiber (i ≫ e) z
  let ρ : U ⟶ W := simplicialUndercategoryFiberChange e i (𝟙 X) (by simp) z (by simp)
  let j := pullback.fst (simplicialUndercategoryProjection e) z
  let k := pullback.fst (simplicialUndercategoryProjection (i ≫ e)) z
  have hρ : ρ ≫ k = j ≫ a := simplicialUndercategoryFiberChange_fst ..
  have huv : u ≫ j ≫ a = m ≫ v ≫ k := by
    rw [← hρ, ← Category.assoc, sq.w, Category.assoc]
  let w : K ⟶ simplicialUndercategory (e ≫ p) :=
    (simplicialUndercategoryHomEquiv (e ≫ p) K).symm
      ⟨(baseJoinCone K).val, (baseJoinCone K).property.1.trans hp.symm⟩
  have hw : w ≫ simplicialUndercategoryProjection (e ≫ p) =
      stdSimplex.isTerminalObj₀.from K ≫ edgeFinal := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact (baseJoinCone K).property.2
  have hterminal {T : SSet.{u}} (l : T ⟶ (Δ[0] : SSet.{u})) :
      l = stdSimplex.isTerminalObj₀.from T := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwcomp : (v ≫ k) ≫ b = w ≫ d := by
    apply (simplicialUndercategoryHomEquiv (i ≫ e ≫ p) K).injective
    apply Subtype.ext
    apply baseJoin_ext
    · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
        ((simplicialUndercategoryHomEquiv _ _ _).property).symm
    · have hb₀ : b ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (i ≫ e) ≫ p :=
        simplicialUndercategoryChange_projection _ _ _ _
      have hd₀ : d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) := by
        rw [show d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) ≫ 𝟙 _ from simplicialUndercategoryChange_projection _ _ _ _,
          Category.comp_id]
      rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv,
        Category.assoc (v ≫ k), Category.assoc w, hb₀, hd₀, hw]
      change (v ≫ k) ≫ simplicialUndercategoryProjection (i ≫ e) ≫ p = _
      rw [Category.assoc, ← Category.assoc k, pullback.condition]
      simp only [Category.assoc, hz]
      exact congrArg (· ≫ edgeFinal) (hterminal (v ≫ pullback.snd _ _))
  let bot : K ⟶ V := pullback.lift (v ≫ k) w hwcomp
  have hs : (u ≫ j) ≫ R = m ≫ bot := by
    apply pullback.hom_ext
    · change (u ≫ j) ≫ R ≫ pullback.fst b d = m ≫ bot ≫ pullback.fst b d
      rw [hR₁, show bot ≫ pullback.fst b d = v ≫ k from pullback.lift_fst .., Category.assoc]
      exact huv
    · change (u ≫ j) ≫ R ≫ pullback.snd b d = m ≫ bot ≫ pullback.snd b d
      rw [hR₂, show bot ≫ pullback.snd b d = w from pullback.lift_snd ..]
      apply (simplicialUndercategoryHomEquiv (e ≫ p) J).injective
      apply Subtype.ext
      apply baseJoin_ext
      · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
          ((simplicialUndercategoryHomEquiv _ _ _).property).symm
      · rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv]
        have hpost : simplicialUndercategoryChange e (𝟙 _) p
              (r := e ≫ p) (by simp) ≫ simplicialUndercategoryProjection (e ≫ p) =
            simplicialUndercategoryProjection e ≫ p :=
          simplicialUndercategoryChange_projection _ _ _ _
        simp only [Category.assoc] at ⊢
        rw [hpost, ← Category.assoc j, pullback.condition, hw]
        simp only [Category.assoc, hz]
        have ht : u ≫ pullback.snd (simplicialUndercategoryProjection e) z =
            m ≫ stdSimplex.isTerminalObj₀.from K := stdSimplex.isTerminalObj₀.hom_ext _ _
        exact congrArg (· ≫ edgeFinal) ht
  obtain ⟨lift⟩ := (hR m hm).sq_hasLift (CommSq.mk hs) |>.exists_lift
  have hl : lift.l ≫ a = v ≫ k := by
    simpa only [R, bot, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst] using
      congrArg (· ≫ pullback.fst _ _) lift.fac_right
  have hlp : lift.l ≫ simplicialUndercategoryProjection e = v ≫ pullback.snd _ _ ≫ z := by
    have h := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ e)) hl
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      Category.assoc, pullback.condition] at h
    exact h
  let k' : K ⟶ U := pullback.lift lift.l (v ≫ pullback.snd _ _) (by rw [hlp, Category.assoc])
  refine CommSq.HasLift.mk' ⟨k', ?_, ?_⟩
  · apply pullback.hom_ext
    · simpa only [k', Category.assoc, pullback.lift_fst] using lift.fac_left
    · simp only [k', Category.assoc, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_fst, k', pullback.lift_fst_assoc]
      exact hl
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_snd, k', pullback.lift_snd]

open CartesianIntervalCorrespondence

private theorem leftMappingSpaceInvertible_of_cylinderMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (q : X ⟶ Y) (x y : X _⦋0⦌) [IsIso (cylinderMappingFiberMap q x y)] :
    HasSimplicialHomotopyInverse (leftMappingSpaceMap q x y) := by
  let Q := toKanHomotopyCategory.{u}
  let x' := q.app (op ⦋0⦌) x
  let y' := q.app (op ⦋0⦌) y
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (leftMappingSpace x' y').KanComplex := leftMappingSpace_kanComplex x' y'
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  have h := congrArg Q.map (leftMappingSpaceToCylinderFiber_naturality q x y)
  simp only [Functor.map_comp] at h
  have hs : IsIso (Q.map (leftMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  have ht : IsIso (Q.map (leftMappingSpaceToCylinderFiber
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
  have hi : IsIso (Q.map (leftMappingSpaceMap q x y) ≫ Q.map (leftMappingSpaceToCylinderFiber
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))) := h ▸ inferInstance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (Q.map (leftMappingSpaceMap q x y))
      (Q.map (leftMappingSpaceToCylinderFiber x' y')))

set_option backward.isDefEq.respectTransparency false in
private theorem correspondenceTarget_mappingSpace
    {C D : SSet.{u}} [D.Quasicategory] (g : D ⟶ C)
    (x y : D _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (correspondence g).targetInclusion x y) := by
  let N := correspondence g
  let f : N.total ⟶ Δ[1] := N.projection
  let t := (point (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : Δ[0] ⟶ Δ[1])
  let j := N.target
  let p := pullback.fst f t
  change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ p) x y)
  rw [rightMappingSpaceMap_comp]
  have hi : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap p
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) :=
    isIso_rightMappingSpaceMap_fiber f 1 _ _
  have hj : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y) :=
    rightMappingSpaceMap_isIso (asIso j) x y
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem adjunctionSliceComparison {C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    (x : C _⦋0⦌) (b : S ⟶ D) :
    LeftFibrationCovariantZigzag (sliceRestriction (point (F.app (op ⦋0⦌) x)) b)
      (sliceRestriction (point x) (b ≫ G)) := by
  let N := correspondence G
  let I := N.targetInclusion
  let J := N.sourceInclusion
  let β := b ≫ I
  let Q := toKanHomotopyCategory.{u}
  let : InnerFibration N.projection := (isCartesianFibration_correspondence G).innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  obtain ⟨H, hH⟩ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint h
  let e := SSet.yonedaEquiv.symm (cylinderComponent H x).edge
  have hE : e = IntervalCorrespondence.intervalEdge x ≫ H.hom :=
    cylinderComponent_yoneda H x
  have hp : e ≫ N.projection = 𝟙 _ := by
    rw [hE, Category.assoc]
    exact H.edge_over x
  have he : IsCocartesianEdge N.projection e := hE.symm ▸ hH x
  have h₀ : edgeInitial ≫ e = point (J.app (op ⦋0⦌) x) :=
    (cylinderComponent H x).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have h₁ : edgeFinal ≫ e = point (I.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) :=
    (cylinderComponent H x).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have htarget : ∀ z : (Δ[0] : SSet.{u}) ⟶ S, (z ≫ β) ≫ N.projection = edgeFinal := by
    intro z
    have hi : I ≫ N.projection =
        stdSimplex.isTerminalObj₀.from D ≫ edgeFinal := by
      change (N.target ≫ pullback.fst _ _) ≫ N.projection = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change _ ≫ point (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = _
      have ht : point (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = edgeFinal :=
        stdSimplex.δ_zero_eq_const.symm
      exact congrArg₂ (· ≫ ·) (stdSimplex.isTerminalObj₀.hom_ext _ _) ht
    rw [Category.assoc, show β = b ≫ I from rfl, Category.assoc, hi,
      ← Category.assoc b, ← Category.assoc, show z ≫ b ≫ stdSimplex.isTerminalObj₀.from D = 𝟙 _
        from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  have hD : LeftFibrationCovariantZigzag (sliceRestriction (point (F.app (op ⦋0⦌) x)) b)
      (sliceRestriction (edgeFinal ≫ e) β) := by
    rw [h₁]
    apply pointSliceRestriction_zigzag _ b I rfl
    intro y
    apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap I _ _).2
    let a := F.app (op ⦋0⦌) x
    let v := SSet.yonedaEquiv (y ≫ b)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a v).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a v
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (I.app (op ⦋0⦌) a) (I.app (op ⦋0⦌) v)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (I.app (op ⦋0⦌) a) (I.app (op ⦋0⦌) v)
    let := correspondenceTarget_mappingSpace G a v
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (Q.map_isIso _)
  have hLast : LeftFibrationCovariantZigzag (sliceRestriction e β)
      (sliceRestriction (edgeFinal ≫ e) β) := by
    apply sliceRestriction_zigzag e β (𝟙 N.total) edgeFinal (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_fiberRestrictTo edgeFinal isRightAnodyne_terminalEndpoint rfl _)
  have hFirst : LeftFibrationCovariantZigzag (sliceRestriction e β)
      (sliceRestriction (edgeInitial ≫ e) β) := by
    apply sliceRestriction_zigzag e β (𝟙 N.total) edgeInitial (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_cocartesianFiberInitial
        N.projection e hp he (v ≫ β) (htarget v)))
  have hx : (sourceCoordinate G).app (op ⦋0⦌) (J.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sourceInclusion_sourceCoordinate G) _) x
  have hC : LeftFibrationCovariantZigzag (sliceRestriction (edgeInitial ≫ e) β)
      (sliceRestriction (point x) (b ≫ G)) := by
    have hpC : β ≫ sourceCoordinate G = b ≫ G := by
      rw [show β = b ≫ N.targetInclusion from rfl, Category.assoc, targetInclusion_sourceCoordinate]
    have hc := pointSliceRestriction_zigzag (J.app (op ⦋0⦌) x) β (sourceCoordinate G) hpC (fun v ↦ by
      rw [show β = b ≫ I from rfl, ← Category.assoc, SSet.yonedaEquiv_comp]
      have hi := isIso_cylinderMappingFiberMap_sourceCoordinate G x (SSet.yonedaEquiv (v ≫ b))
      exact leftMappingSpaceInvertible_of_cylinderMap _ _ _)
    rw [hx] at hc
    rwa [h₀]
  exact Relation.EqvGen.trans _ _ _ hD (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ hLast) (Relation.EqvGen.trans _ _ _ hFirst hC))

/-- HTT Lemma 5.5.1.4. A left adjoint carries κ-compact objects to κ-compact
objects if its right adjoint preserves small κ-filtered colimits. -/
theorem IsQuasicategoryLeftAdjoint.isKappaCompactObject_image
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{v}} (hG : IsSmallKappaContinuous.{u, v, w} G κ)
    {x : C _⦋0⦌} (hx : IsKappaCompactObject.{u, v, w} κ x) :
    IsKappaCompactObject.{u, v, w} κ (F.app (op ⦋0⦌) x) := by
  refine ⟨hG.domain, fun hK c hc ↦ ?_⟩
  apply (compactTestCone_iff_geometric _ c).2
  apply (LeftFibrationCovariantZigzag.geometric_restriction_iff
    (adjunctionSliceComparison h x c) (simplicialRightConeDiagram.app _)).2
  exact (compactTestCone_iff_geometric x (c ≫ G)).1
    (hx.2 hK (c ≫ G) (hG.preserves_colimit hK c hc))

end

end HigherToposTheory
