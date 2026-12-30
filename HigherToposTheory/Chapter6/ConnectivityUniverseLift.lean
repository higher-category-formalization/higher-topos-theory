module

public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter6.RealizationLocalization
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter4.PushoutPasting
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Universe change for the tests of connectivity

In the reduction of [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697)
to spaces, lifting the ambient simplicial set keeps the original objects. Here we compare
the Čech resolution and the homotopy groups in the two successive point slices on
the actual lifted edges. `isNConnective_liftEdge_iff` treats every index of HTT
Definition 6.5.1.10. `isNConnective_uliftStdMapEquiv_iff` uses the precise map
of the presheaf reduction, not an inclusion into a larger category of spaces.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift uliftStdIso boundaryLastVertex
  quasicategory_ulift_iff uliftPointOvercategoryIso uliftPointOvercategoryIso_projection
  uliftStdJoinIso leftJoinExtensions leftJoinExtensionsSimplexEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.IndAmbient

noncomputable section

private def fillsLast {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ) : Prop :=
  ∀ f : (∂Δ[n + 1] : SSet.{u}) ⟶ X, f.app (op ⦋0⦌) (boundaryLastVertex n) = x →
    ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ X, (boundary (n + 1)).ι ≫ g = f

set_option backward.isDefEq.respectTransparency false in
private theorem fillsLast_lift_iff {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ) :
    fillsLast (X := lift.{u,v}.obj C) (ULift.up x) n ↔ fillsLast x n := by
  let ff := fullyFaithfulSSetULift.{u,v}
  constructor
  · intro h f hf
    let b := liftBoundaryIso.{u,v} (n + 1)
    let d := uliftStdIso.{u,v} ⦋n + 1⦌
    have hi : b.hom ≫ (boundary (n + 1)).ι =
        lift.{u,v}.map (boundary (n + 1)).ι ≫ d.hom := rfl
    have hv : (b.inv ≫ lift.{u,v}.map f).app (op ⦋0⦌) (boundaryLastVertex n) =
        ULift.up x := congrArg ULift.up hf
    obtain ⟨g, hg⟩ := h _ hv
    refine ⟨ff.preimage (d.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hi,
      Category.assoc, hg, Iso.hom_inv_id_assoc]
  · intro h f hf
    let b := liftBoundaryIso.{u,v} (n + 1)
    let d := uliftStdIso.{u,v} ⦋n + 1⦌
    let f' := ff.preimage (b.hom ≫ f)
    have hv := congrArg (fun m : lift.{u,v}.obj (∂Δ[n + 1] : SSet.{u}) ⟶
        lift.{u,v}.obj C ↦ m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n)))
      (ff.map_preimage (b.hom ≫ f))
    change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex n)) =
      f.app (op ⦋0⦌) (boundaryLastVertex n) at hv
    rw [hf] at hv
    obtain ⟨g, hg⟩ := h f' (ULift.up.inj hv)
    refine ⟨d.inv ≫ lift.map g, (cancel_epi b.hom).1 ?_⟩
    have hi : b.hom ≫ (boundary (n + 1)).ι =
        lift.{u,v}.map (boundary (n + 1)).ι ≫ d.hom := rfl
    rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
    exact ff.map_preimage _

set_option backward.isDefEq.respectTransparency false in
/-- The final vertex condition in HTT Lemma 5.5.6.3 is unchanged by lifting the
boundary. In particular this works for both degrees `-2` and `0` of the sphere test. -/
theorem isTruncatedObject_lift_iff {C : SSet.{u}} [C.Quasicategory] (k : ℤ) (x : C _⦋0⦌) :
    IsTruncatedObject (C := lift.{u,v}.obj C) k (ULift.up x) ↔ IsTruncatedObject k x := by
  let : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  rw [isTruncatedObject_iff_exists_boundary_extension, isTruncatedObject_iff_exists_boundary_extension]
  exact forall_congr' fun n ↦ forall_congr' fun _ ↦ fillsLast_lift_iff x n

/-- The prescribed edge, with both endpoints lifted. -/
@[expose] def liftEdge {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    Edge (X := lift.{u,v}.obj C) (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq)

/-- Agreement with the change of probes used on the augmentation map. -/
theorem liftEdge_map {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    SSet.yonedaEquiv.symm (liftEdge.{u,v} f).edge =
      uliftStdMapEquiv.{u,v} ⦋1⦌ C (SSet.yonedaEquiv.symm f.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, uliftStdMapEquiv_apply]
  exact congrArg ULift.up (SSet.yonedaEquiv.apply_symm_apply f.edge).symm

/-- The point slice of the lifted simplicial set, in the Book model. -/
def liftPointSliceIso {C : SSet.{u}} (x : C _⦋0⦌) :
    lift.{u,v}.obj (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) ≅
      simplicialOvercategory (SSet.const (ULift.up x) : Δ[0] ⟶ lift.{u,v}.obj C) :=
  lift.mapIso (simplicialOvercategoryIsoShared _) ≪≫ uliftPointOvercategoryIso.{u,v} x ≪≫
    (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison lies over the lifted projection. -/
theorem liftPointSliceIso_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    (liftPointSliceIso.{u,v} x).hom ≫ simplicialOvercategoryProjection _ =
      lift.{u,v}.map (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p : Δ[0] ⟶ lift.{u,v}.obj C := SSet.const (ULift.up x)
  have h := (simplicialOvercategoryIsoShared p).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection p).symm
  rw [liftPointSliceIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, h, uliftPointOvercategoryIso_projection,
    ← Functor.map_comp, simplicialOvercategoryIsoShared_projection]

private abbrev pointJoinIso :
    lift.{u,v}.obj (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≅
      simplicialJoin (Δ[0] : SSet.{max u v}) Δ[0] :=
  uliftStdJoinIso.{u,v} ⦋0⦌ (Δ[0] : SSet.{u}) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (uliftStdIso.{u,v} ⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
private theorem liftSharedVertex {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    (uliftPointOvercategoryIso.{u,v} y).hom.app (op ⦋0⦌) (ULift.up (sharedOvercategoryVertex f)) =
      sharedOvercategoryVertex (liftEdge.{u,v} f) := by
  let z := sharedOvercategoryVertex f
  have hz : ((uliftPointOvercategoryIso.{u,v} y).hom.app (op ⦋0⦌) (ULift.up z)).right =
      pointJoinIso.{u,v}.inv ≫ lift.map z.right := by
    unfold uliftPointOvercategoryIso
    simp only [Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, asIso_hom]
    change simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).inv) ≫
        ((uliftStdJoinIso.{u,v} ⦋0⦌ (Δ[0] : SSet.{u})).inv ≫ lift.map z.right ≫ 𝟙 _) = _
    simp only [Category.comp_id, pointJoinIso, Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
  have hi : pointJoinIso.{u,v} ≪≫ LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0 =
      lift.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0) ≪≫
        uliftStdIso.{u,v} ⦋1⦌ := RelativeNerve.iso_to_stdSimplex_eq _ _
  have hh : pointJoinIso.{u,v}.hom ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      lift.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        (uliftStdIso.{u,v} ⦋1⦌).hom := congrArg Iso.hom hi
  apply (leftJoinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  rw [sharedOvercategoryVertex_simplexEquiv_val, liftEdge_map, uliftStdMapEquiv_apply]
  refine hz.trans ?_
  have h := sharedOvercategoryVertex_simplexEquiv_val f
  change z.right = _ at h
  rw [h, Functor.map_comp]
  apply (cancel_epi pointJoinIso.{u,v}.hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, hh, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends the vertex represented by `f` to the vertex represented
by its specified lift, not merely to some vertex over the same source. -/
theorem liftPointSliceIso_overcategoryVertex {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    (liftPointSliceIso.{u,v} y).hom.app (op ⦋0⦌) (ULift.up (overcategoryVertex f)) =
      overcategoryVertex (liftEdge.{u,v} f) := by
  let e := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have h : e.hom.app (op ⦋0⦌) (overcategoryVertex f) = sharedOvercategoryVertex f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  let d := simplicialOvercategoryIsoShared (SSet.const (ULift.up y) : Δ[0] ⟶ lift.{u,v}.obj C)
  change d.inv.app (op ⦋0⦌) ((uliftPointOvercategoryIso.{u,v} y).hom.app (op ⦋0⦌)
    (ULift.up (e.hom.app (op ⦋0⦌) (overcategoryVertex f)))) = _
  rw [h, liftSharedVertex]
  rfl

/-- Truncation of the prescribed morphism is invariant in every degree. -/
theorem isTruncatedMorphism_liftEdge_iff {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) {x y : C _⦋0⦌} (f : Edge x y) :
    letI : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    IsTruncatedMorphism k (liftEdge.{u,v} f) ↔ IsTruncatedMorphism k f := by
  let : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  let q : Δ[0] ⟶ lift.{u,v}.obj C := SSet.const (ULift.up y)
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_simplicialOvercategory q
  let : (lift.{u,v}.obj (simplicialOvercategory p)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine (isTruncatedMorphism_iff_isTruncatedObject_overcategory k (liftEdge.{u,v} f)).trans
    (Iff.trans ?_ (isTruncatedMorphism_iff_isTruncatedObject_overcategory k f).symm)
  have h := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
    (SSet.categoricalEquivalences.of_isIso (liftPointSliceIso.{u,v} y).hom)
    (ULift.up (overcategoryVertex f))
  rw [liftPointSliceIso_overcategoryVertex] at h
  exact h.trans (isTruncatedObject_lift_iff k _)

open CategoryTheory.Limits
open LeanFormalizations.Quasicategories (uliftJoinExtensionsIso joinExtensionsProjection
  uliftJoinStdIso)

set_option backward.isDefEq.respectTransparency false in
private theorem liftJoinProjection {K C : SSet.{u}} (p : K ⟶ C) :
    (uliftJoinExtensionsIso.{u,v} p).hom ≫ joinExtensionsProjection (lift.map p) =
      lift.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u,v} K d.unop
  let T := SSet.stdSimplex.{u}.obj d.unop
  let δ := uliftStdIso.{u,v} d.unop
  have h : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ lift.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, liftJoinStdIso_inr, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ lift.map s.down.right) = _
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  rfl

/-- The point undercategory commutes with universe lift. -/
def liftUnderIso {C : SSet.{u}} (x : C _⦋0⦌) :
    lift.{u,v}.obj (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) ≅
      simplicialUndercategory (SSet.const (ULift.up x) : Δ[0] ⟶ lift.{u,v}.obj C) :=
  let p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  lift.mapIso (simplicialUndercategoryIsoShared p) ≪≫ uliftJoinExtensionsIso.{u,v} p ≪≫
    (simplicialUndercategoryIsoShared (lift.map p)).symm ≪≫
    simplicialUndercategoryReindexIso (uliftStdIso.{u,v} ⦋0⦌).symm (lift_const x)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of lifted point undercategories respects the projection to the base. -/
theorem liftUnderIso_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    (liftUnderIso.{u,v} x).hom ≫ simplicialUndercategoryProjection _ =
      lift.{u,v}.map (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  simp only [liftUnderIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.symm_hom,
    simplicialUndercategoryReindexIso, simplicialUndercategoryChange_projection, Category.comp_id]
  rw [← simplicialUndercategoryIsoShared_projection (lift.{u,v}.map p), Iso.inv_hom_id_assoc,
    liftJoinProjection, ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem liftUnderIso_vertex {C : SSet.{u}} (x : C _⦋0⦌)
    (z : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv _
      ((liftUnderIso.{u,v} x).hom.app (op ⦋0⦌) (ULift.up z))).val =
    simplicialJoinBifunctor.map ((uliftStdIso.{u,v} ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      liftCone.{u,v} (simplicialUndercategoryVertexEquiv _ z).val := by
  let p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let e := simplicialUndercategoryIsoShared (lift.{u,v}.map p)
  let t := (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) z
  let w := (uliftJoinExtensionsIso.{u,v} p).hom.app (op ⦋0⦌) (ULift.up t)
  let b := e.inv.app (op ⦋0⦌) w
  have hb : (simplicialUndercategoryVertexEquiv (lift.map p) b).val =
      liftCone.{u,v} (simplicialUndercategoryVertexEquiv p z).val := by
    rw [← sharedUndercategoryVertex_right, ← sharedUndercategoryVertex_right]
    have he : e.hom.app (op ⦋0⦌) b = w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
    rw [he]
    change liftCone.{u,v} t.right ≫ 𝟙 _ = liftCone.{u,v} t.right
    exact Category.comp_id _
  let r : Δ[0] ⟶ lift.{u,v}.obj C := SSet.const (ULift.up x)
  let a := (uliftStdIso.{u,v} ⦋0⦌).inv
  have ha : a ≫ lift.map p ≫ 𝟙 _ = r := by rw [Category.comp_id]; exact lift_const x
  change (simplicialUndercategoryVertexEquiv r
    ((simplicialUndercategoryChange (lift.map p) a (𝟙 _) ha).app (op ⦋0⦌) b)).val = _
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialUndercategoryHomEquiv_change, ← simplicialUndercategoryVertexEquiv_apply_val,
    hb, Category.comp_id]

/-- The entire full subcategory of truncated objects, with the same degrees. -/
def liftTruncatedObjectsIso (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    lift.{u,v}.obj (truncatedObjects k C : SSet.{u}) ≅
      (truncatedObjects k (lift.{u,v}.obj C) : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨ULift.up z.down.val, fun i ↦
        (isTruncatedObject_lift_iff.{u,v} k (C.map i.op z.down.val)).2 (z.down.property i)⟩
      invFun := fun z ↦ ULift.up ⟨z.val.down, fun i ↦
        (isTruncatedObject_lift_iff.{u,v} k (C.map i.op z.val.down)).1 (z.property i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private abbrev underProj {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

private abbrev truncFst {C : SSet.{u}} (k : ℤ) (x : C _⦋0⦌) :=
  pullback.fst (underProj x) (truncatedObjects k C).ι

set_option backward.isDefEq.respectTransparency false in
private theorem liftLocalizationPullback {C : SSet.{u}} [C.Quasicategory] (k : ℤ) (x : C _⦋0⦌) :
    IsPullback (lift.{u,v}.map (truncFst k x) ≫ (liftUnderIso x).hom)
      (lift.map (pullback.snd (underProj x) (truncatedObjects k C).ι) ≫
        (liftTruncatedObjectsIso C k).hom)
      (underProj (C := lift.{u,v}.obj C) (ULift.up x)) (truncatedObjects k (lift.{u,v}.obj C)).ι := by
  let : PreservesLimitsOfShape WalkingCospan lift.{u,v} := by
    unfold lift SSet.uliftFunctor
    infer_instance
  apply ((IsPullback.of_hasPullback (underProj x) (truncatedObjects k C).ι).map lift.{u,v}).of_iso
    (Iso.refl _) (liftUnderIso x) (liftTruncatedObjectsIso C k) (Iso.refl _)
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (liftUnderIso_projection x).symm
  · rw [Iso.refl_hom, Category.comp_id]
    rfl

private abbrev tip {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

set_option backward.isDefEq.respectTransparency false in
private theorem localizationCone {C : SSet.{u}} (k : ℤ) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h : IsTruncatedObject k (tip f 1)) :
    (simplicialUndercategoryVertexEquiv _ ((truncFst k (tip f 0)).app (op ⦋0⦌)
      (localizationUndercategoryVertex (truncatedObjectProperty k C) f h))).val =
        (simplicialJoinStdIso 0 0).hom ≫ f := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    SSet.yonedaEquiv_symm_zero]
  unfold truncFst underProj tip
  rw [localizationUndercategoryVertex_fst (truncatedObjectProperty k C) f h, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem liftLocalizationVertex {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) (f : (Δ[1] : SSet.{u}) ⟶ C) (h : IsTruncatedObject k (tip f 1)) :
    let g := (uliftStdIso.{u,v} ⦋1⦌).inv ≫ lift.map f
    let h' : IsTruncatedObject k (tip g 1) := (isTruncatedObject_lift_iff.{u,v} k _).2 h
    (liftLocalizationPullback.{u,v} k (tip f 0)).isoPullback.hom.app (op ⦋0⦌)
        (ULift.up (localizationUndercategoryVertex (truncatedObjectProperty k C) f h)) =
      localizationUndercategoryVertex (truncatedObjectProperty k _) g h' := by
  intro g h'
  let p := liftLocalizationPullback.{u,v} k (tip f 0)
  let z := localizationUndercategoryVertex (truncatedObjectProperty k C) f h
  let π := truncFst k (tip g 0)
  have hp : p.isoPullback.hom ≫ π = lift.map (truncFst k (tip f 0)) ≫
      (liftUnderIso (tip f 0)).hom := p.isoPullback_hom_fst
  have inj {X Y : SSet.{max u v}} (i : X ⟶ Y) [Mono i] : Function.Injective (i.app (op ⦋0⦌)) :=
    fun _ _ h ↦ SSet.yonedaEquiv.symm.injective ((cancel_mono i).1 (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]))
  apply inj π
  have hz : π.app (op ⦋0⦌) (p.isoPullback.hom.app (op ⦋0⦌) (ULift.up z)) =
      (liftUnderIso.{u,v} (tip f 0)).hom.app (op ⦋0⦌)
        (ULift.up ((truncFst k (tip f 0)).app (op ⦋0⦌) z)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) _
  refine hz.trans ?_
  apply (simplicialUndercategoryVertexEquiv _).injective
  apply Subtype.ext
  refine Eq.trans ?_ (localizationCone k g h').symm
  rw [liftUnderIso_vertex, localizationCone k f h]
  let e := uliftJoinStdIso.{u,v} (Δ[0] : SSet.{u}) ⦋0⦌ ≪≫
    simplicialJoinBifunctor.mapIso ((uliftStdIso.{u,v} ⦋0⦌).prod (Iso.refl _))
  have hi : e ≪≫ simplicialJoinStdIso 0 0 =
      lift.mapIso (simplicialJoinStdIso.{u} 0 0) ≪≫ uliftStdIso.{u,v} ⦋1⦌ :=
    RelativeNerve.iso_to_stdSimplex_eq _ _
  have hh : e.hom ≫ (simplicialJoinStdIso 0 0).hom =
      lift.map (simplicialJoinStdIso.{u} 0 0).hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom := congrArg Iso.hom hi
  change e.inv ≫ lift.map ((simplicialJoinStdIso 0 0).hom ≫ f) = _
  apply (cancel_epi e.hom).1
  dsimp only [g]
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, hh, Category.assoc, Iso.hom_inv_id_assoc,
    Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A given arrow is the unit of truncation precisely when its lift is. The initial
object comparison uses the full localized undercategory, not only its objects. -/
theorem truncationUnit_lift_iff {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism (truncatedObjectProperty k (lift.{u,v}.obj C))
      (uliftStdMapEquiv.{u,v} ⦋1⦌ C f) ↔
    IsLocalizationMorphism (truncatedObjectProperty k C) f := by
  let : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  rw [uliftStdMapEquiv_apply]
  let g := (uliftStdIso.{u,v} ⦋1⦌).inv ≫ lift.map f
  have ht : IsTruncatedObject k (tip g 1) ↔ IsTruncatedObject k (tip f 1) :=
    isTruncatedObject_lift_iff.{u,v} k (tip f 1)
  by_cases h : IsTruncatedObject k (tip f 1)
  · rw [isLocalizationMorphism_iff_isInitial _ g (ht.2 h), isLocalizationMorphism_iff_isInitial _ f h]
    let e := (liftLocalizationPullback.{u,v} k (tip f 0)).isoPullback
    let z := localizationUndercategoryVertex (truncatedObjectProperty k C) f h
    have hi := isInitial_iff_of_iso e (ULift.up z)
    have he : e.hom.app (op ⦋0⦌) (ULift.up z) =
        localizationUndercategoryVertex (truncatedObjectProperty k _) g (ht.2 h) :=
      liftLocalizationVertex k f h
    rw [he] at hi
    exact hi.symm.trans (isInitial_lift_iff z)
  · exact iff_of_false (fun a ↦ h (ht.1 a.choose)) (fun a ↦ h a.choose)

/-- The same criterion for the explicitly lifted edge with its fixed endpoints. -/
theorem truncationUnit_liftEdge_iff {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    {x y : C _⦋0⦌} (f : Edge x y) :
    IsLocalizationMorphism (truncatedObjectProperty k (lift.{u,v}.obj C))
      (SSet.yonedaEquiv.symm (liftEdge.{u,v} f).edge) ↔
    IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm f.edge) := by
  rw [liftEdge_map, truncationUnit_lift_iff]

open LeanFormalizations.Quasicategories (IsFinal uliftLeftJoinExtensionsIso uliftStdJoinIso_inr)

private theorem limit_iff_shared {K C : SSet.{u}} (p : K ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (h : simplicialJoinInr _ _ ≫ q = p) :
    IsLimitDiagram q ↔ IsFinal (leftJoinExtensions p) (Under.homMk q h) := by
  subst p
  let p := simplicialJoinInr _ _ ≫ q
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let e := simplicialOvercategoryIsoShared p
  have he : e.hom.app (op ⦋0⦌) v = Under.homMk q rfl := by
    apply Under.UnderMorphism.ext
    rw [sharedOvercategoryVertex_right, Equiv.apply_symm_apply]
    rfl
  rw [← he]
  refine ⟨fun hf ↦ IsFinal.map_iso hf e, fun hf ↦ ?_⟩
  have hi : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) _
  have ht := IsFinal.map_iso hf e.symm
  rw [Iso.symm_hom, hi] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- Universe change on an arbitrary specified left cone preserves and reflects limits. -/
private theorem isLimitDiagram_lift_iff {K C : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram ((uliftStdJoinIso.{u,v} ⦋0⦌ K).inv ≫ lift.map q) ↔ IsLimitDiagram q := by
  let p := simplicialJoinInr _ _ ≫ q
  let x : (leftJoinExtensions p) _⦋0⦌ := Under.homMk q rfl
  let e := uliftLeftJoinExtensionsIso.{u,v} p
  let r := (uliftStdJoinIso.{u,v} ⦋0⦌ K).inv ≫ lift.map q
  have hr : simplicialJoinInr _ _ ≫ r = lift.map p := by
    rw [← Category.assoc, show simplicialJoinInr Δ[0] (lift.{u,v}.obj K) ≫
      (uliftStdJoinIso.{u,v} ⦋0⦌ K).inv = lift.map (simplicialJoinInr Δ[0] K) from
        (Iso.comp_inv_eq _).2 (uliftStdJoinIso_inr.{u,v} ⦋0⦌ K).symm, ← Functor.map_comp]
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) = Under.homMk r hr := by
    apply Under.UnderMorphism.ext
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    exact Category.comp_id r
  rw [limit_iff_shared _ _ hr, limit_iff_shared p q rfl, ← he]
  have hx : IsFinal (lift.{u,v}.obj (leftJoinExtensions p)) (ULift.up x) ↔
      IsFinal (leftJoinExtensions p) x := forall_congr' (fillsLast_lift_iff x)
  refine Iff.trans ?_ hx
  refine ⟨fun h ↦ ?_, fun h ↦ IsFinal.map_iso h e⟩
  have hi : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up x)) = ULift.up x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) _
  have ht := IsFinal.map_iso h e.symm
  rw [Iso.symm_hom, hi] at ht
  exact ht

/-- Transport of the entire left cone, with an explicit change of the lifted index. -/
def liftLeftConeIso {K : SSet.{u}} {L : SSet.{max u v}} (e : lift.{u,v}.obj K ≅ L) :
    lift.{u,v}.obj (simplicialJoin Δ[0] K) ≅ simplicialJoin Δ[0] L :=
  uliftStdJoinIso.{u,v} ⦋0⦌ K ≪≫ simplicialJoinBifunctor.mapIso ((Iso.refl _).prod e)

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing by the specified comparison of shapes retains the limit test. -/
theorem isLimitDiagram_liftLeftCone_iff {K C : SSet.{u}} {L : SSet.{max u v}}
    (e : lift.{u,v}.obj K ≅ L) (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram ((liftLeftConeIso e).inv ≫ lift.map q) ↔ IsLimitDiagram q := by
  rw [liftLeftConeIso, Iso.trans_inv, Category.assoc]
  exact (isLimitDiagram_iff_of_iso e.symm _).symm.trans (isLimitDiagram_lift_iff q)

set_option backward.isDefEq.respectTransparency false in
theorem liftLeftConeIso_inr {K : SSet.{u}} {L : SSet.{max u v}} (e : lift.{u,v}.obj K ≅ L) :
    lift.map (simplicialJoinInr Δ[0] K) ≫ (liftLeftConeIso e).hom =
      e.hom ≫ simplicialJoinInr Δ[0] L := by
  have hi : lift.{u,v}.map (simplicialJoinInr Δ[0] K) ≫ (uliftStdJoinIso ⦋0⦌ K).hom =
      simplicialJoinInr Δ[0] (lift.obj K) := uliftStdJoinIso_inr _ _
  rw [liftLeftConeIso, Iso.trans_hom, ← Category.assoc, hi]
  exact simplicialJoinInr_naturality _ _

open LeanFormalizations.Quasicategories (uliftJoinIso uliftJoinIso_naturality)

set_option backward.isDefEq.respectTransparency false in
private theorem liftLeftConeIso_hom {K : SSet.{u}} {L : SSet.{max u v}}
    (e : lift.{u,v}.obj K ≅ L) :
    (liftLeftConeIso e).hom = (uliftJoinIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map ((uliftStdIso ⦋0⦌).hom ×ₘ e.hom) := by
  change (_ ≫ simplicialJoinBifunctor.map ((uliftStdIso.{u,v} ⦋0⦌).hom ×ₘ 𝟙 _)) ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) = _
  rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]

private abbrev sphereIso (n : ℕ) := liftLeftConeIso (liftBoundaryIso.{u,v} (n + 1))

set_option backward.isDefEq.respectTransparency false in
private theorem sphereIso_eval (n : ℕ) :
    lift.{u,v}.map (sphereEvaluationEdge n) ≫ (sphereIso.{u,v} n).hom =
      (uliftStdIso.{u,v} ⦋1⦌).hom ≫ sphereEvaluationEdge n := by
  let p := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let p' := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u v} 0 0
  let a := liftLeftConeIso (uliftStdIso.{u,v} ⦋0⦌)
  have hi : a ≪≫ p' = lift.mapIso p ≪≫ uliftStdIso.{u,v} ⦋1⦌ :=
    RelativeNerve.iso_to_stdSimplex_eq _ _
  have hh : lift.map p.inv ≫ a.hom = (uliftStdIso.{u,v} ⦋1⦌).hom ≫ p'.inv := by
    rw [← cancel_mono p'.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      show a.hom ≫ p'.hom = lift.map p.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom from congrArg Iso.hom hi,
      ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  let b : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.const (boundaryLastVertex n)
  let b' : (Δ[0] : SSet.{max u v}) ⟶ ∂Δ[n + 1] := SSet.const (boundaryLastVertex n)
  have hb : lift.map b ≫ (liftBoundaryIso.{u,v} (n+1)).hom =
      (uliftStdIso.{u,v} ⦋0⦌).hom ≫ b' := rfl
  have hn : lift.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ b)) ≫ (sphereIso.{u,v} n).hom =
      a.hom ≫ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ b') := by
    have h : lift.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ b)) ≫
        (uliftJoinIso.{u,v} _ _).hom = (uliftJoinIso _ _).hom ≫
        simplicialJoinBifunctor.map (lift.map (𝟙 _) ×ₘ lift.map b) := uliftJoinIso_naturality _ _
    rw [liftLeftConeIso_hom, liftLeftConeIso_hom, ← Category.assoc, h, Category.assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, hb,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  change lift.map (p.inv ≫ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ b)) ≫ _ =
    _ ≫ p'.inv ≫ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ b')
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc, hh, Category.assoc]

private def finalUnit {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  ∃ t : C _⦋0⦌, IsTruncatedObject (-2) t ∧ ∃ unit : Edge x t,
    IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm unit.edge)

private theorem finalUnit_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (x : C _⦋0⦌) (h : finalUnit x) : finalUnit (e.hom.app (op ⦋0⦌) x) := by
  obtain ⟨t, ht, u, hu⟩ := h
  have he := categoricalEquivalences.of_isIso e.hom
  exact ⟨_, (isTruncatedObject_iff_of_categoricalEquivalence he t).2 ht, u.map e.hom,
    truncationUnit_map he _ u hu⟩

private theorem finalUnit_iso_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (x : C _⦋0⦌) : finalUnit (e.hom.app (op ⦋0⦌) x) ↔ finalUnit x := by
  refine ⟨fun h ↦ ?_, finalUnit_map e x⟩
  have he : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) _
  exact he ▸ finalUnit_map e.symm _ h

private def lowerEdge {C : SSet.{u}} {x y : (lift.{u,v}.obj C) _⦋0⦌} (f : Edge x y) :
    Edge (X := C) x.down y.down :=
  Edge.mk f.edge.down (congrArg ULift.down f.src_eq) (congrArg ULift.down f.tgt_eq)

private theorem finalUnit_lift_iff {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    finalUnit (C := lift.{u,v}.obj C) (ULift.up x) ↔ finalUnit x := by
  constructor
  · rintro ⟨t, ht, u, hu⟩
    exact ⟨t.down, (isTruncatedObject_lift_iff.{u,v} _ _).1 ht, lowerEdge u,
      (truncationUnit_liftEdge_iff.{u,v} _ _).1 hu⟩
  · rintro ⟨t, ht, u, hu⟩
    exact ⟨ULift.up t, (isTruncatedObject_lift_iff.{u,v} _ _).2 ht, liftEdge u,
      (truncationUnit_liftEdge_iff _ _).2 hu⟩

private theorem finalUnit_eval_iff {C : SSet.{u}} [C.Quasicategory] {a x : C _⦋0⦌}
    (ev : Edge a x) : finalUnit (overcategoryVertex (liftEdge.{u,v} ev)) ↔
      finalUnit (overcategoryVertex ev) := by
  let : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let := quasicategory_simplicialOvercategory
    (SSet.const (ULift.up x) : Δ[0] ⟶ lift.{u,v}.obj C)
  let : (lift.{u,v}.obj (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  rw [← liftPointSliceIso_overcategoryVertex]
  exact (finalUnit_iso_iff (liftPointSliceIso.{u,v} x) (ULift.up (overcategoryVertex ev))).trans
    (finalUnit_lift_iff _)

private def liftMapEquiv {K C : SSet.{u}} {L : SSet.{max u v}} (e : lift.{u,v}.obj K ≅ L) :
    (K ⟶ C) ≃ (L ⟶ lift.{u,v}.obj C) :=
  fullyFaithfulSSetULift.homEquiv.trans (Iso.homCongr e (Iso.refl _))

private theorem liftMapEquiv_apply {K C : SSet.{u}} {L : SSet.{max u v}}
    (e : lift.{u,v}.obj K ≅ L) (q : K ⟶ C) : liftMapEquiv e q = e.inv ≫ lift.map q :=
  congrArg (e.inv ≫ ·) (Category.comp_id (lift.map q))

set_option backward.isDefEq.respectTransparency false in
private theorem sphereConstant_iff {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ)
    (q : simplicialJoin Δ[0] (∂Δ[n+1] : SSet.{u}) ⟶ C) :
    simplicialJoinInr _ _ ≫ liftMapEquiv (sphereIso.{u,v} n) q = SSet.const (ULift.up x) ↔
      simplicialJoinInr _ _ ≫ q = SSet.const x := by
  rw [liftMapEquiv_apply, ← cancel_epi (liftBoundaryIso.{u,v} (n+1)).hom, ← Category.assoc,
    ← liftLeftConeIso_inr, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
    SSet.comp_const]
  have hc : (SSet.const (ULift.up x) : lift.{u,v}.obj (∂Δ[n+1] : SSet.{u}) ⟶ lift.obj C) =
      lift.map (SSet.const x) := rfl
  rw [hc]
  exact ⟨fullyFaithfulSSetULift.map_injective, congrArg _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sphereEval_iff {C : SSet.{u}} {x a : C _⦋0⦌} (ev : Edge a x) (n : ℕ)
    (q : simplicialJoin Δ[0] (∂Δ[n+1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv.symm (liftEdge.{u,v} ev).edge =
      sphereEvaluationEdge n ≫ liftMapEquiv (sphereIso.{u,v} n) q ↔
    SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q := by
  have he : sphereEvaluationEdge n ≫ liftMapEquiv (sphereIso.{u,v} n) q =
      uliftStdMapEquiv.{u,v} ⦋1⦌ C (sphereEvaluationEdge n ≫ q) := by
    rw [liftMapEquiv_apply, uliftStdMapEquiv_apply, ← cancel_epi (uliftStdIso.{u,v} ⦋1⦌).hom,
      ← Category.assoc, ← sphereIso_eval, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [liftEdge_map, he, Equiv.apply_eq_iff_eq]

/-- The sphere limit, its evaluation at the last vertex, and the `0`-truncation
unit to a final object in the point slice all transport in both directions. -/
theorem hasTrivialHomotopyGroup_lift_iff {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) (n : ℕ) :
    HasTrivialHomotopyGroup (C := lift.{u,v}.obj C) (ULift.up x) n ↔
      HasTrivialHomotopyGroup x n := by
  constructor
  · rintro ⟨r, hr, hl, a, ev, he, ht⟩
    obtain ⟨q, rfl⟩ := (liftMapEquiv (C := C) (sphereIso.{u,v} n)).surjective r
    rw [liftMapEquiv_apply] at hl
    exact ⟨q, (sphereConstant_iff.{u,v} x n q).1 hr,
      (isLimitDiagram_liftLeftCone_iff _ _).1 hl, a.down, lowerEdge ev,
      (sphereEval_iff.{u,v} (lowerEdge ev) n q).1 he, (finalUnit_eval_iff.{u,v} (lowerEdge ev)).1 ht⟩
  · rintro ⟨q, hq, hl, a, ev, he, ht⟩
    refine ⟨liftMapEquiv (sphereIso.{u,v} n) q, (sphereConstant_iff x n q).2 hq, ?_,
      ULift.up a, liftEdge ev, (sphereEval_iff ev n q).2 he, (finalUnit_eval_iff ev).2 ht⟩
    rw [liftMapEquiv_apply]
    exact (isLimitDiagram_liftLeftCone_iff _ _).2 hl

/-! ### The augmented diagram, its cocone and its edge -/

open RealizationLocalization (indexIso)

/-- Change of universe on the augmented index, using the same ordinary index
comparison as the localization step and retaining the cone point. -/
def liftAugmentedIso : lift.{u,v}.obj augmentedSimplicialObjectIndex.{u} ≅
    augmentedSimplicialObjectIndex.{max u v} :=
  lift.mapIso simplicialObjectAugmentationIso.symm ≪≫
    uliftJoinStdIso.{u,v} simplexCategoryNerve.op ⦋0⦌ ≪≫
    simplicialJoinBifunctor.mapIso (indexIso.prod (Iso.refl _)) ≪≫
    simplicialObjectAugmentationIso

/-- The change of diagrams is an equivalence, including the augmentation. -/
def liftAugmented (C : SSet.{u}) : AugmentedSimplicialObjectIn C ≃
    AugmentedSimplicialObjectIn (lift.{u,v}.obj C) :=
  liftMapEquiv liftAugmentedIso

set_option backward.isDefEq.respectTransparency false in
private theorem liftAugmented_cone {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    augmentedSimplicialObjectConeEquiv _ (liftAugmented.{u,v} C V) =
      simplicialJoinBifunctor.map (indexIso.{u,v}.inv ×ₘ 𝟙 Δ[0]) ≫
        liftCone.{u,v} (K := simplexCategoryNerve.op) (augmentedSimplicialObjectConeEquiv C V) := by
  rw [liftAugmented, liftMapEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
    augmentedSimplicialObjectConeEquiv_apply]
  simp only [liftAugmentedIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc, liftCone, Functor.map_comp]

theorem isSimplicialResolution_lift_iff {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    IsSimplicialResolution (liftAugmented.{u,v} C V) ↔ IsSimplicialResolution V := by
  rw [IsSimplicialResolution, liftAugmented_cone]
  exact (isColimitDiagram_iff_of_iso indexIso.symm _).symm.trans (isColimitDiagram_liftCone_iff _)

private abbrev degreeVertex (k : ℕ) : simplexCategoryNerve.{u}.op _⦋0⦌ :=
  opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))

set_option backward.isDefEq.respectTransparency false in
private theorem degree_eval {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) (k : ℕ) :
    (simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv C V).app (op ⦋0⦌)
      (degreeVertex k) = V.app (op ⦋0⦌) (augmentedSimplexVertex k) := by
  rw [augmentedSimplicialObjectConeEquiv_inl, degreeVertex, ← SimplicialObjectIn.yonedaEquiv_degree,
    AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem liftAugmented_degree {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) (k : ℕ) :
    (liftAugmented.{u,v} C V).app (op ⦋0⦌) (augmentedSimplexVertex k) =
      ULift.up (V.app (op ⦋0⦌) (augmentedSimplexVertex k)) := by
  rw [← degree_eval, ← degree_eval, liftAugmented_cone, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc]
  change (indexIso.{u,v}.inv ≫ simplicialRightConeDiagram.app (lift.{u,v}.obj simplexCategoryNerve.op) ≫
    liftCone.{u,v} (K := simplexCategoryNerve.op) (augmentedSimplicialObjectConeEquiv C V)).app _ _ = _
  rw [liftCone_diagram (K := simplexCategoryNerve.op)]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem liftAugmented_empty {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    (liftAugmented.{u,v} C V).app (op ⦋0⦌) augmentedEmptyVertex =
      ULift.up (V.app (op ⦋0⦌) augmentedEmptyVertex) := by
  have h (D : SSet) (W : AugmentedSimplicialObjectIn D) :
      SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ augmentedSimplicialObjectConeEquiv D W) =
        W.app (op ⦋0⦌) augmentedEmptyVertex := by
    rw [augmentedSimplicialObjectConeEquiv_inr, AugmentedSimplicialObjectIn.augmentationVertex,
      simplicialObjectAugmentationPoint, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [← h, liftAugmented_cone, ← Category.assoc, simplicialJoinInr_naturality,
    Category.id_comp, liftCone_point (K := simplexCategoryNerve.op), augmentedSimplicialObjectConeEquiv_inr,
    AugmentedSimplicialObjectIn.augmentationVertex, simplicialObjectAugmentationPoint,
    SSet.const_comp, lift_const, SSet.yonedaEquiv_const]
  rfl

private theorem augmentedIso_degree (k : ℕ) :
    liftAugmentedIso.{u,v}.inv.app (op ⦋0⦌) (augmentedSimplexVertex k) =
      ULift.up (augmentedSimplexVertex k) := by
  have h := liftAugmented_degree.{u,v} (𝟙 augmentedSimplicialObjectIndex) k
  rw [liftAugmented, liftMapEquiv_apply] at h
  exact h

private theorem augmentedIso_empty :
    liftAugmentedIso.{u,v}.inv.app (op ⦋0⦌) augmentedEmptyVertex = ULift.up augmentedEmptyVertex := by
  have h := liftAugmented_empty.{u,v} (𝟙 augmentedSimplicialObjectIndex)
  rw [liftAugmented, liftMapEquiv_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem augmentedIso_edge :
    liftAugmentedIso.{u,v}.inv.app (op ⦋1⦌) augmentationEdge = ULift.up augmentationEdge := by
  let i := liftAugmentedIso.{u,v}.inv
  let a := (i.app (op ⦋1⦌) augmentationEdge).down
  have h (k : Fin 2) : augmentedSimplicialObjectIndex.{u}.δ k a =
      (i.app (op ⦋0⦌) (augmentedSimplicialObjectIndex.δ k augmentationEdge)).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom
      (i.naturality (SimplexCategory.δ k).op).symm augmentationEdge)
  have hl := h 1
  have hr := h 0
  rw [augmentationEdge_δ_one, augmentedIso_degree] at hl
  rw [augmentationEdge_δ_zero, augmentedIso_empty] at hr
  have l : a.left = augmentationEdge.left := congrArg (fun z ↦ z.obj 0) hl
  have r : a.right = augmentationEdge.right := congrArg (fun z ↦ z.obj 0) hr
  apply ULift.ext
  refine ComposableArrows.ext₁ l r ?_
  let := subsingleton_augIdx_hom a.left a.right (by rw [l]; exact le_rfl) (by
    rw [r]; exact show (-1 : ℤ) ≤ 0 by decide)
  exact Subsingleton.elim _ _

/-- This is the specified edge of the diagram, not just an edge with the right ends. -/
theorem liftAugmented_augmentationEdge {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    (liftAugmented.{u,v} C V).app (op ⦋1⦌) augmentationEdge =
      ULift.up (V.app (op ⦋1⦌) augmentationEdge) := by
  rw [liftAugmented, liftMapEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    augmentedIso_edge]
  rfl

private theorem augmentedIso_property (n : ℤ) (x : augmentedSimplicialObjectIndex.{max u v} _⦋0⦌) :
    truncatedAugmentedSimplexProperty.{u} n
      (HomotopyCategory.mk (liftAugmentedIso.{u,v}.inv.app (op ⦋0⦌) x).down) ↔
    truncatedAugmentedSimplexProperty.{max u v} n (HomotopyCategory.mk x) := by
  obtain ⟨a, rfl⟩ : ∃ a : (AsSmall.{max u v} AugmentedSimplexCategory)ᵒᵖ, x = nerveVertex a :=
    ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  rcases a with ⟨⟨⟨k⟩ | _⟩⟩
  · rw [show nerveVertex _ = augmentedSimplexVertex.{max u v} k.len from rfl, augmentedIso_degree]
    rfl
  · rw [show nerveVertex _ = augmentedEmptyVertex.{max u v} from rfl, augmentedIso_empty]
    rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private def liftAugmentedTrunc (n : ℤ) :
    lift.{u,v}.obj (truncatedAugmentedSimplexIndex.{u} n : SSet.{u}) ≅
      (truncatedAugmentedSimplexIndex.{max u v} n : SSet.{max u v}) := by
  let e := liftAugmentedIso.{u,v}
  have ht (d : SimplexCategoryᵒᵖ) (s : augmentedSimplicialObjectIndex.{max u v}.obj d) :
      (e.inv.app d s).down ∈ (truncatedAugmentedSimplexIndex.{u} n).obj d ↔
        s ∈ (truncatedAugmentedSimplexIndex.{max u v} n).obj d := by
    apply forall_congr'
    intro i
    have h := augmentedIso_property.{u,v} n (augmentedSimplicialObjectIndex.map i.op s)
    have hi : liftAugmentedIso.{u,v}.inv.app _ (augmentedSimplicialObjectIndex.map i.op s) =
        ULift.up (augmentedSimplicialObjectIndex.map i.op (e.inv.app d s).down) :=
      ConcreteCategory.congr_hom (e.inv.naturality i.op) s
    rw [hi] at h
    exact h
  have h₁ (d : SimplexCategoryᵒᵖ) (s : (lift.{u,v}.obj augmentedSimplicialObjectIndex).obj d) :
      e.inv.app d (e.hom.app d s) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) s
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨e.hom.app d (ULift.up z.down.val), (ht d _).1 (by rw [h₁]; exact z.down.property)⟩
      invFun := fun z ↦ ULift.up ⟨(e.inv.app d z.val).down, (ht d _).2 z.property⟩
      left_inv := fun z ↦ ULift.ext (Subtype.ext (congrArg ULift.down (h₁ d _)))
      right_inv := fun z ↦ Subtype.ext (ConcreteCategory.congr_hom
        (NatTrans.congr_app e.inv_hom_id d) z.val) }) ?_
  intro d d' i
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  let t : (lift.{u,v}.obj augmentedSimplicialObjectIndex).obj d := ULift.up z.down.val
  have h := ConcreteCategory.congr_hom (e.hom.naturality i) t
  exact h

/-! ### Outgoing comma cones -/

set_option backward.isDefEq.respectTransparency false in
private theorem liftUnder_eval {K T B : SSet.{u}} (p : K ⟶ B)
    (x : T ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv (lift.map p) (lift.{u,v}.obj T)
      (lift.map x ≫ (uliftJoinExtensionsIso.{u,v} p).hom)).val =
    (uliftJoinIso.{u,v} K T).inv ≫ lift.map (simplicialUndercategoryHomEquiv p T x).val := by
  let e := uliftJoinIso.{u,v} K T
  let g := (simplicialUndercategoryHomEquiv p T x).val
  have hl : simplicialJoinInl _ _ ≫ e.inv ≫ lift.map g = lift.map p := by
    have h : lift.{u,v}.map (simplicialJoinInl K T) ≫ e.hom =
        simplicialJoinInl (lift.obj K) (lift.obj T) :=
      LeanFormalizations.Quasicategories.uliftJoinIso_inl K T
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      (simplicialUndercategoryHomEquiv p T x).property]
  suffices lift.{u,v}.map x ≫ (uliftJoinExtensionsIso.{u,v} p).hom =
      (simplicialUndercategoryHomEquiv (lift.map p) _).symm ⟨_, hl⟩ by
    rw [this, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let a := SSet.yonedaEquiv.symm s.down
  let b := SSet.yonedaEquiv.symm s
  let δ := uliftStdIso.{u,v} d.unop
  have hb : b = δ.inv ≫ lift.map a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg ULift.up (SSet.yonedaEquiv.apply_symm_apply s.down).symm
  let y := (simplicialUndercategoryHomEquiv (lift.map p) _).symm ⟨_, hl⟩
  have hy := simplicialUndercategoryHomEquiv_naturality (lift.map p) b y
  unfold y at hy
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    show SSet.yonedaEquiv b = s from Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply] at hy
  have hx := simplicialUndercategoryHomEquiv_naturality p a x
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    show SSet.yonedaEquiv a = s.down from Equiv.apply_symm_apply _ _] at hx
  refine Eq.trans ?_ hy.symm
  change ((uliftJoinStdIso.{u,v} K d.unop).inv ≫ lift.map (x.app d s.down).right) ≫ 𝟙 _ = _
  rw [Category.comp_id, hx, Functor.map_comp, hb]
  have hn : lift.{u,v}.map (simplicialJoinBifunctor.map (𝟙 K ×ₘ a)) ≫ e.hom =
      (uliftJoinIso.{u,v} K _).hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ lift.map a) := by
    have h := uliftJoinIso_naturality.{u,v} (𝟙 K) a
    rw [SSet.uliftFunctor.map_id] at h
    exact h
  rw [← Category.assoc, ← Category.assoc _ e.inv]
  apply congrArg (· ≫ lift.{u,v}.map g)
  rw [← cancel_epi (uliftJoinStdIso.{u,v} K d.unop).hom,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc, Iso.eq_comp_inv, hn]
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, HigherToposTheory.simplicialJoinBifunctor, δ, ← Functor.map_comp, prod_comp,
    Category.id_comp, Iso.hom_inv_id_assoc]

section

local notation:80 f " ⋆ₘ " g => simplicialJoinBifunctor.map (f ×ₘ g)

private theorem joinMap_comp {X X' X'' Y Y' Y'' : SSet.{u}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') : (f ⋆ₘ g) ≫ (f' ⋆ₘ g') = (f ≫ f') ⋆ₘ (g ≫ g') := by
  rw [← Functor.map_comp, prod_comp]

private theorem joinMap_id (X Y : SSet.{u}) : ((𝟙 X) ⋆ₘ (𝟙 Y)) = 𝟙 (simplicialJoin X Y) :=
  simplicialJoinBifunctor.map_id (X, Y)

end

private def changeUnder {K L B D : SSet.{u}} (p : K ⟶ B) (q : L ⟶ D)
    (d : L ≅ K) (e : B ≅ D) (h : d.hom ≫ p ≫ e.hom = q) :
    simplicialUndercategory p ≅ simplicialUndercategory q where
  hom := simplicialUndercategoryChange p d.hom e.hom h
  inv := simplicialUndercategoryChange q d.inv e.inv (by rw [← h]; simp)
  hom_inv_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change,
      Category.comp_id, ← Category.assoc, joinMap_comp, Iso.inv_hom_id, joinMap_id, Category.id_comp]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv q T.unop).injective; apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change,
      Category.comp_id, ← Category.assoc, joinMap_comp, Iso.hom_inv_id, joinMap_id, Category.id_comp]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

open PointwiseKanExtension (coLinkEvaluation relativeCoLink)

private abbrev raisedPoint {B : SSet.{u}} {D : SSet.{max u v}}
    (e : lift.{u,v}.obj B ≅ D) (x : B _⦋0⦌) := e.hom.app (op ⦋0⦌) (ULift.up x)

private abbrev pt {B : SSet.{u}} (x : B _⦋0⦌) := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)

set_option backward.isDefEq.respectTransparency false in
private def raisedUnder {B : SSet.{u}} {D : SSet.{max u v}}
    (e : lift.{u,v}.obj B ≅ D) (x : B _⦋0⦌) :
    lift.{u,v}.obj (simplicialUndercategory (pt x)) ≅ simplicialUndercategory (pt (raisedPoint e x)) :=
  uliftJoinExtensionsIso.{u,v} (pt x) ≪≫
    changeUnder (lift.map (pt x)) (pt (raisedPoint e x)) (uliftStdIso ⦋0⦌).symm e (by
      rw [Iso.symm_hom, ← Category.assoc, pt, lift_const, SSet.const_comp])

set_option backward.isDefEq.respectTransparency false in
private theorem raisedUnder_projection {B : SSet.{u}} {D : SSet.{max u v}}
    (e : lift.{u,v}.obj B ≅ D) (x : B _⦋0⦌) :
    (raisedUnder e x).hom ≫ underProj (raisedPoint e x) = lift.map (underProj x) ≫ e.hom := by
  have h (K C : SSet.{u}) (p : K ⟶ C) :
      (uliftJoinExtensionsIso.{u,v} p).hom ≫ simplicialUndercategoryProjection (lift.map p) =
        lift.map (simplicialUndercategoryProjection p) := by
    rw [← simplicialUndercategoryIsoShared_projection, ← simplicialUndercategoryIsoShared_projection p]
    simp only [simplicialUndercategoryIsoShared, Iso.refl_hom, Category.id_comp]
    exact liftJoinProjection p
  unfold underProj raisedUnder changeUnder
  rw [Iso.trans_hom, Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc, h]

section Comma

variable {A B : SSet.{u}} {A' D : SSet.{max u v}} (i : A ⟶ B) (j : A' ⟶ D)
    (a : lift.{u,v}.obj A ≅ A') (e : lift.{u,v}.obj B ≅ D)
    (h : lift.map i ≫ e.hom = a.hom ≫ j) (x : B _⦋0⦌)

include h in
set_option backward.isDefEq.respectTransparency false in
private theorem raisedPullback :
    IsPullback (lift.{u,v}.map (pullback.fst (underProj x) i) ≫ (raisedUnder e x).hom)
      (lift.map (pullback.snd (underProj x) i) ≫ a.hom) (underProj (raisedPoint e x)) j := by
  let : PreservesLimitsOfShape WalkingCospan lift.{u,v} := by
    unfold lift SSet.uliftFunctor
    infer_instance
  apply ((IsPullback.of_hasPullback (underProj x) i).map lift.{u,v}).of_iso
    (Iso.refl _) (raisedUnder e x) a e
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
  · exact (raisedUnder_projection e x).symm
  · exact h

set_option backward.isDefEq.respectTransparency false in
private theorem raisedUnder_eval {T : SSet.{u}} (g : T ⟶ simplicialUndercategory (pt x)) :
    (simplicialUndercategoryHomEquiv (pt (raisedPoint e x)) (lift.obj T)
      (lift.map g ≫ (raisedUnder e x).hom)).val =
    (uliftStdJoinIso.{u,v} ⦋0⦌ T).inv ≫
      lift.map (simplicialUndercategoryHomEquiv (pt x) T g).val ≫ e.hom := by
  unfold raisedUnder changeUnder
  rw [Iso.trans_hom, ← Category.assoc, simplicialUndercategoryHomEquiv_change,
    liftUnder_eval, Category.assoc]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem raisedComma_eval (hh : lift.map i ≫ e.hom = a.hom ≫ j) :
    let c := (raisedPullback i j a e hh x).isoPullback
    (liftLeftConeIso c).hom ≫ coLinkEvaluation j (pt (raisedPoint e x)) =
      lift.map (coLinkEvaluation i (pt x)) ≫ e.hom := by
  intro c
  have hc : c.hom ≫ pullback.fst (underProj (raisedPoint e x)) j =
      lift.map (pullback.fst (underProj x) i) ≫ (raisedUnder e x).hom :=
    (raisedPullback i j a e hh x).isoPullback_hom_fst
  rw [liftLeftConeIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.prod_hom,
    Iso.refl_hom, coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, hc,
    raisedUnder_eval, Iso.hom_inv_id_assoc]
  rfl

end Comma

set_option backward.isDefEq.respectTransparency false in
private theorem commaLimit_iff {A B C : SSet.{u}} {A' D : SSet.{max u v}}
    (i : A ⟶ B) (j : A' ⟶ D) (a : lift.{u,v}.obj A ≅ A') (e : lift.{u,v}.obj B ≅ D)
    (h : lift.map i ≫ e.hom = a.hom ≫ j) (x : B _⦋0⦌) (V : B ⟶ C) :
    IsLimitDiagram (coLinkEvaluation j (pt (raisedPoint e x)) ≫ liftMapEquiv e V) ↔
      IsLimitDiagram (coLinkEvaluation i (pt x) ≫ V) := by
  let c := (raisedPullback i j a e h x).isoPullback
  refine Iff.trans ?_ (isLimitDiagram_liftLeftCone_iff c _)
  have he : (liftLeftConeIso c).hom ≫ coLinkEvaluation j (pt (raisedPoint e x)) =
      lift.map (coLinkEvaluation i (pt x)) ≫ e.hom := raisedComma_eval i j a e x h
  have hc : coLinkEvaluation j (pt (raisedPoint e x)) ≫ liftMapEquiv e V =
      (liftLeftConeIso c).inv ≫ lift.map (coLinkEvaluation i (pt x) ≫ V) := by
    rw [← cancel_epi (liftLeftConeIso c).hom, ← Category.assoc, he, liftMapEquiv_apply,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [hc]

set_option backward.isDefEq.respectTransparency false in
private theorem cechLimit_iff {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (x : augmentedSimplicialObjectIndex.{u} _⦋0⦌) :
    IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone (truncatedAugmentedSimplexProperty 0)
      (liftAugmented.{u,v} C V) (raisedPoint liftAugmentedIso x)) ↔
    IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone (truncatedAugmentedSimplexProperty 0)
      V x) := by
  unfold PointwiseKanExtension.inducedRightCommaCone PointwiseKanExtension.rightCommaLink
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
  exact commaLimit_iff (truncatedAugmentedSimplexIndex 0).ι (truncatedAugmentedSimplexIndex 0).ι
    (liftAugmentedTrunc.{u,v} 0) liftAugmentedIso rfl x V

/-- The right Kan test for Čech nerves is preserved and reflected. Every vertex of
   the raised augmented index is tested, via the inverse index isomorphism. -/
theorem isCechNerve_lift_iff {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve (liftAugmented.{u,v} C V) ↔ IsCechNerve V := by
  refine ⟨fun h x ↦ (cechLimit_iff.{u,v} V x).1 (h _), fun h y ↦ ?_⟩
  let e := liftAugmentedIso.{u,v}
  let x := (e.inv.app (op ⦋0⦌) y).down
  have hx : raisedPoint e x = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) y
  rw [← hx]
  exact (cechLimit_iff.{u,v} V x).2 (h x)

/-- The comparison retains the prescribed augmentation simplex. -/
theorem isCechNerveOf_lift_iff {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    {x y : C _⦋0⦌} (f : Edge x y) :
    IsCechNerveOf (liftAugmented.{u,v} C V) (liftEdge.{u,v} f) ↔ IsCechNerveOf V f := by
  unfold IsCechNerveOf
  rw [isCechNerve_lift_iff, liftAugmented_augmentationEdge]
  exact and_congr Iff.rfl ⟨fun h ↦ ULift.up.inj h, fun h ↦ congrArg ULift.up h⟩

/-- The whole Čech resolution criterion transports along the lift of the ambient
simplicial set. This does not need a colimit or pullback existence assumption. -/
theorem isEffectiveEpimorphism_liftEdge_iff {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    IsEffectiveEpimorphism (liftEdge.{u,v} f) ↔ IsEffectiveEpimorphism f := by
  unfold IsEffectiveEpimorphism
  rw [← (liftAugmented.{u,v} C).exists_congr_right]
  exact exists_congr fun V ↦ and_congr (isCechNerveOf_lift_iff V f)
    (isSimplicialResolution_lift_iff V)

/-- Connectivity is unchanged at every index, including `-1` and `∞`, for the
actual lifted edge. No larger category of test objects is substituted. -/
theorem isNConnective_liftEdge_iff {C : SSet.{u}} [C.Quasicategory]
    (n : WithBot (WithTop ℕ)) {x y : C _⦋0⦌} (f : Edge x y) :
    IsNConnective n (liftEdge.{u,v} f) ↔ IsNConnective n f := by
  cases n with
  | bot => rfl
  | coe n =>
    unfold IsNConnective
    refine and_congr (isEffectiveEpimorphism_liftEdge_iff f) ?_
    refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
    let : (lift.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
    let q : Δ[0] ⟶ lift.{u,v}.obj C := SSet.const (ULift.up y)
    let := quasicategory_simplicialOvercategory p
    let := quasicategory_simplicialOvercategory q
    let : (lift.{u,v}.obj (simplicialOvercategory p)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    have h := hasTrivialHomotopyGroup_iff_of_trivialKanFibration
      (trivialKanFibrations.of_isIso (liftPointSliceIso.{u,v} y).hom)
      (ULift.up (overcategoryVertex f)) k
    rw [liftPointSliceIso_overcategoryVertex] at h
    exact h.symm.trans (hasTrivialHomotopyGroup_lift_iff _ _)

/-- Map form for the augmentation in `RealizationLocalization.pointwise_replacement`.
In particular `C` can be `spaces.{u}` or the small-space-valued presheaf category,
with the lift operating on its ambient simplicial set. -/
theorem isNConnective_uliftStdMapEquiv_iff {C : SSet.{u}} [C.Quasicategory]
    (n : WithBot (WithTop ℕ)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsNConnective n (edgeOfMap (uliftStdMapEquiv.{u,v} ⦋1⦌ C f)) ↔ IsNConnective n (edgeOfMap f) := by
  exact isNConnective_liftEdge_iff.{u,v} n (edgeOfMap f)

end

end HigherToposTheory.IndAmbient
