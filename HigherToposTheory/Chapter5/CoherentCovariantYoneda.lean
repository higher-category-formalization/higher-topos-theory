module
public import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
public import HigherToposTheory.Chapter5.CorepresentableColimits
public import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import HigherToposTheory.Chapter2.OvercategoryChange
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# The covariant Yoneda diagram in a coherent nerve presentation

[HTT §5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338)
obtains the Yoneda functor from enriched Homs with Kan values. With the
source object fixed in a coherent nerve presentation, this gives a
spaces-valued diagram on the original index. Evaluating the corresponding
enriched Hom presheaf at the point of spaces identifies its literal pointed
pullback with the restricted point undercategory. Reversal takes the
contravariant Hom on the opposite model to the covariant diagram.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private theorem unitNatIso_action (X Y : SSet.{u}) :
    (ihom.ev Y).app X ≫ (unitNatIso.app X).hom =
      (unitNatIso.app Y).hom ▷ ((ihom Y).obj X) ≫ MonoidalClosed.comp (𝟙_ SSet.{u}) Y X := by
  apply uncurry_injective
  have h (Z : SSet.{u}) : uncurry (unitNatIso.app Z).hom = (λ_ Z).hom := by
    change uncurry (curry (λ_ Z).hom) = _
    exact uncurry_curry _
  rw [uncurry_natural_left, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq, h, h]
  change _ = (α_ (𝟙_ SSet.{u}) Y ((ihom Y).obj X)).inv ≫ (λ_ Y).hom ▷ _ ≫ _
  rw [← leftUnitor_tensor_hom_assoc]
  exact (leftUnitor_naturality ((ihom.ev Y).app X)).symm

section KanLabel

variable {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
  (hP : ∀ x, (P.value x).KanComplex)

set_option backward.isDefEq.respectTransparency false in
/-- The opposite Kan label of an actual presheaf, before taking its coherent nerve. -/
def coherentKanPresheafLabel : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ where
  obj x := op ⟨P.value x, hP x⟩
  map x y := P.map (op y) (op x)
  map_id x := P.map_id (op x)
  map_comp x y z := by
    let X : KanCat.{u} := ⟨P.value x, hP x⟩
    let Y : KanCat.{u} := ⟨P.value y, hP y⟩
    let Z : KanCat.{u} := ⟨P.value z, hP z⟩
    change _ = (_ ⊗ₘ _) ≫ eComp SSet.{u} (op X) (op Y) (op Z)
    have hcomp := tensorHom_eComp_op_eq SSet.{u} (x := op Z) (y := op Y) (z := op X)
      (P.map (op y) (op x)) (P.map (op z) (op y))
    rw [hcomp]
    have h := P.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc] at h
    let H₁ := x ⟶[SSet.{u}] y
    let H₂ := y ⟶[SSet.{u}] z
    apply (cancel_epi (β_ H₂ H₁).hom).mp
    change _ = (β_ H₂ H₁).hom ≫ (β_ H₁ H₂).hom ≫ _
    rw [SymmetricCategory.symmetry_assoc, RelativeNerve.kanComposition]
    exact h


set_option backward.isDefEq.respectTransparency false in
private theorem kanPresheaf_action (x y : B) :
    P.action x y ≫ (unitNatIso.app (P.value x)).hom =
      ((coherentKanPresheafLabel P hP).map x y ⊗ₘ (unitNatIso.app (P.value y)).hom) ≫
        eComp SSet.{u} ((coherentKanPresheafLabel P hP).obj x)
          ((coherentKanPresheafLabel P hP).obj y) (op onePointSpace) := by
  let X : KanCat.{u} := ⟨P.value x, hP x⟩
  let Y : KanCat.{u} := ⟨P.value y, hP y⟩
  change _ = (P.map (op y) (op x) ⊗ₘ _) ≫ eComp SSet.{u} (op X) (op Y) (op onePointSpace)
  have hcomp := tensorHom_eComp_op_eq SSet.{u} (x := op onePointSpace) (y := op Y) (z := op X)
    (P.map (op y) (op x)) ((unitNatIso.app (P.value y)).hom)
  rw [hcomp, RelativeNerve.kanComposition]
  change P.action x y ≫ _ =
    (β_ (x ⟶[SSet.{u}] y) (P.value y)).hom ≫
      ((unitNatIso.app (P.value y)).hom ⊗ₘ P.map (op y) (op x)) ≫
      MonoidalClosed.comp (𝟙_ SSet.{u}) (P.value y) (P.value x)
  rw [SimplicialPresheaf.action, uncurry_eq, Category.assoc, Category.assoc, unitNatIso_action]
  rw [tensorHom_def', Category.assoc]
  rfl

end KanLabel

private abbrev liftSSet := SSet.uliftFunctor.{u + 1, u}

/-- The widened object type with its original simplicial Homs. -/
@[expose, instance_reducible] def coherentYonedaLiftObjectEnrichment (B : SmallSimplicialCategory.{u}) :
    EnrichedCategory SSet.{u} (ULift.{u + 1} B) where
  Hom x y := x.down ⟶[SSet.{u}] y.down
  id x := eId SSet.{u} x.down
  comp x y z := eComp SSet.{u} x.down y.down z.down
  id_comp x y := e_id_comp SSet.{u} x.down y.down
  comp_id x y := e_comp_id SSet.{u} x.down y.down
  assoc w x y z := e_assoc SSet.{u} w.down x.down y.down z.down

attribute [local instance] coherentYonedaLiftObjectEnrichment

/-- Widen objects and Hom simplicial sets for the common-universe coherent nerve. -/
abbrev coherentYonedaLift (B : SmallSimplicialCategory.{u}) :=
  @simplicialEnrichmentULift.{u, u + 1} (ULift.{u + 1} B) (coherentYonedaLiftObjectEnrichment B)

/-- Forgetting the object lift acts by the identity on each original Hom. -/
@[expose] def coherentYonedaLiftForgetObject (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} (ULift.{u + 1} B) B where
  obj := ULift.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ 𝟙 _ =
      (𝟙 (x.down ⟶[SSet.{u}] y.down) ⊗ₘ 𝟙 (y.down ⟶[SSet.{u}] z.down)) ≫ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The object with the same Homs in the widened coherent model. -/
abbrev coherentYonedaLiftObject {B : SmallSimplicialCategory.{u}} (a : B) :
    coherentYonedaLift B := ULift.up a

/-- The strict enriched Hom label, taking its values in opposites of Kan complexes. -/
@[expose] def coherentRepresentableKanLabel {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) : coherentYonedaLift B ⟶ coherentOppositeSpaces.{u} := by
  exact enrichedFunctorTransport (C := ULift.{u + 1} B) (D := KanCat.{u}ᵒᵖ) SSet.uliftFunctor.{u + 1, u}
    ((coherentYonedaLiftForgetObject B).comp SSet.{u} (coherentKanPresheafLabel
      (coherentRepresentableDiagram a).presheaf h))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRepresentable_action {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) (x y : coherentYonedaLift B) :
    let g := coherentRepresentableKanLabel a h
    let m (x : coherentYonedaLift B) := liftSSet.map (unitNatIso.app (x.down ⟶[SSet.{u}] a)).hom
    (coherentRepresentableDiagram (coherentYonedaLiftObject a)).presheaf.action x y ≫ m x =
      (x ⟶[SSet.{u + 1}] y) ◁ m y ≫ (enrichedHomPresheaf g coherentOppositeSpacesPoint).action x y := by
  dsimp only
  rw [show (coherentRepresentableDiagram (coherentYonedaLiftObject a)).presheaf.action x y =
    eComp SSet.{u + 1} x y (coherentYonedaLiftObject a) by
    change (enrichedHomPresheaf (𝟙 (coherentYonedaLift B)) (coherentYonedaLiftObject a)).action x y = _
    rw [enrichedHomPresheaf_action]
    change 𝟙 (x ⟶[SSet.{u + 1}] y) ▷ _ ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]
    rfl]
  rw [enrichedHomPresheaf_action, ← Category.assoc]
  let g := coherentRepresentableKanLabel a h
  let my := liftSSet.map (unitNatIso.app (y.down ⟶[SSet.{u}] a)).hom
  have hm : (x ⟶[SSet.{u + 1}] y) ◁ my ≫
      g.map x y ▷ (g.obj y ⟶[SSet.{u + 1}] coherentOppositeSpacesPoint) =
        g.map x y ⊗ₘ my := (tensorHom_def' (g.map x y) my).symm
  change _ = ((x ⟶[SSet.{u + 1}] y) ◁ my ≫
      g.map x y ▷ (g.obj y ⟶[SSet.{u + 1}] coherentOppositeSpacesPoint)) ≫ _
  rw [hm]
  let P := (coherentRepresentableDiagram a).presheaf
  let F := coherentKanPresheafLabel P h
  let L := liftSSet.{u}
  let X := x.down ⟶[SSet.{u}] a
  let Y := y.down ⟶[SSet.{u}] a
  let m (Z : SSet.{u}) := (unitNatIso.app Z).hom
  change (Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} x.down y.down a)) ≫ L.map (m X) =
    (L.map (𝟙 _ ≫ F.map x.down y.down) ⊗ₘ L.map (m Y)) ≫
      Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} (F.obj x.down) (F.obj y.down) (op onePointSpace))
  rw [Category.id_comp, Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (fun f ↦ Functor.LaxMonoidal.μ L _ _ ≫ L.map f)
  have hn := kanPresheaf_action P h x.down y.down
  change (enrichedHomPresheaf (𝟙 B) a).action x.down y.down ≫ m X = _ at hn
  rw [enrichedHomPresheaf_action] at hn
  change (𝟙 (x.down ⟶[SSet.{u}] y.down)) ▷ Y ≫ eComp SSet.{u} x.down y.down a ≫ m X = _ at hn
  rw [id_whiskerRight, Category.id_comp] at hn
  exact hn

set_option backward.isDefEq.respectTransparency false in
private def liftedRepresentableDiagramIso {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    coherentRepresentableDiagram (coherentYonedaLiftObject a) ≅
      (⟨enrichedHomPresheaf (coherentRepresentableKanLabel a h) coherentOppositeSpacesPoint⟩ :
        SimplicialPresheafDiagram (coherentYonedaLift B)) := by
  let P := (coherentRepresentableDiagram (coherentYonedaLiftObject a)).presheaf
  let g := coherentRepresentableKanLabel a h
  let Q := enrichedHomPresheaf g coherentOppositeSpacesPoint
  let e (x : coherentYonedaLift B) : P.value x ≅ Q.value x :=
    liftSSet.mapIso (unitNatIso.app (x.down ⟶[SSet.{u}] a))
  let f : P.Transformation Q := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (e x).hom) (liftedRepresentable_action a h)
  let r : Q.Transformation P := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (e x).inv) (fun x y ↦ by
      apply (cancel_mono (e x).hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn : P.action x y ≫ (e x).hom = _ ◁ (e y).hom ≫ Q.action x y :=
        liftedRepresentable_action a h x y
      rw [hn]
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp])
  refine ⟨f, r, ?_, ?_⟩
  · apply SimplicialPresheafDiagram.hom_ext
    intro x
    simp [f, r]
  · apply SimplicialPresheafDiagram.hom_ext
    intro x
    simp [f, r]

/-- The opposite spaces-valued diagram obtained by taking the coherent nerve of
the enriched Hom into the given object. Reversing this diagram gives the
covariant Hom out of that object in the opposite indexing model. -/
def coherentRepresentableOppositeSpacesDiagram {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift B) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) : S ⟶ spaces.{u}.op :=
  (coherentRealizationAdjunction.homEquiv S _)
    (φ ≫ coherentRepresentableKanLabel a h) ≫ (liftedToOppositeSpaces.{u}).hom

set_option backward.isDefEq.respectTransparency false in
/-- The point slice and the actual pointed-spaces pullback agree over the
original coherent base. The diagram is given by the nerve of the enriched Hom. -/
def coherentRepresentableOppositeSpacesDiagramIso {B : SmallSimplicialCategory.{u}}
    {S : SSet.{u + 1}} (φ : coherentRealization.obj S ⟶ coherentYonedaLift B) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    coherentUnstraightening φ (coherentYonedaLiftObject a) ≅
      Over.mk (pullback.snd (opFunctor.map pointedSpacesProjection)
        (coherentRepresentableOppositeSpacesDiagram φ a h)) := by
  let g := coherentRepresentableKanLabel a h
  let b := coherentRepresentableOppositeSpacesDiagram φ a h
  have hg : coherentOppositeSpacesLabel b = φ ≫ g := by
    apply (coherentRealizationAdjunction.homEquiv S _).injective
    rw [coherentOppositeSpacesLabel, Equiv.apply_symm_apply]
    change (_ ≫ liftedNerveIso.hom ≫ oppositeSpacesIso.inv) ≫
      oppositeSpacesIso.hom ≫ liftedNerveIso.inv = _
    simp [Category.assoc, g]
  exact (coherentRepresentableUnstraighteningIso φ (coherentYonedaLiftObject a)).symm ≪≫
    (coherentUnstraighteningFunctor φ).mapIso (liftedRepresentableDiagramIso a h) ≪≫
    coherentHomUnstraighteningIso φ g coherentOppositeSpacesPoint ≪≫
    (coherentRepresentableUnstraighteningIso (φ ≫ g) coherentOppositeSpacesPoint).symm ≪≫
    eqToIso (congrArg (fun k ↦ coherentRepresentableUnstraightening k coherentOppositeSpacesPoint)
      hg.symm) ≪≫ coherentPointedRightUnstraighteningIso b

private abbrev O := SSet.opFunctor

/-- The object in the opposite coherent nerve corresponding to the chosen enriched object. -/
abbrev coherentCovariantYonedaVertex {B : SmallSimplicialCategory.{u}} (a : B) :
    (simplicialNerveFunctor.obj (coherentYonedaLift B)).op _⦋0⦌ :=
  SSet.opObjEquiv.symm ((coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject a))

private def covariantLabel {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) :
    coherentRealization.obj S.op ⟶ coherentYonedaLift B :=
  (coherentRealizationAdjunction.homEquiv S.op _).symm
    (O.map i ≫ (opFunctorCompOpFunctorIso.app _).hom)

/-- The covariant Hom from the chosen object, restricted to the original index. -/
def coherentCovariantYonedaDiagram {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) : S ⟶ spaces.{u} := by
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  exact O.preimage (coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeVertexPoint {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.const (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x)) :
      (Δ[0] : SSet.{u}) ⟶ C.op.op) ≫ (opFunctorCompOpFunctorIso.app C).hom = SSet.const x := by
  rw [SSet.const_comp]
  rfl

private def pointSliceOppositeIso {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm x) : Δ[0] ⟶ C.op)).op ≅
      simplicialOvercategory (SSet.const x : Δ[0] ⟶ C) :=
  O.mapIso (simplicialUndercategoryIsoShared _) ≪≫
    oppositePointUndercategoryIso (SSet.opObjEquiv.symm x) ≪≫
    ambientOvercategoryIso (opFunctorCompOpFunctorIso.app C) _ _ (oppositeVertexPoint x) ≪≫
    (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointSliceOppositeIso_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    (pointSliceOppositeIso x).hom ≫ simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C) =
      O.map (simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm x) : Δ[0] ⟶ C.op)) ≫
        (opFunctorCompOpFunctorIso.app C).hom := by
  rw [pointSliceOppositeIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.mapIso_hom]
  rw [← simplicialOvercategoryIsoShared_projection (SSet.const x : Δ[0] ⟶ C), Iso.inv_hom_id_assoc,
    ambientOvercategoryIso_hom _ _ _ (oppositeVertexPoint x), Category.assoc,
    leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection,
    reassoc_of% (oppositePointUndercategoryIso_projection (opObjEquiv.symm x)),
    ← O.map_comp_assoc, simplicialUndercategoryIsoShared_projection]
  exact oppositeVertexPoint x

private def reverseSlice {S : SSet.{u}} (P : Over S.op) : Over S :=
  Over.mk (O.map P.hom ≫ (opFunctorCompOpFunctorIso.app S).hom)

private def reverseSliceIso {S : SSet.{u}} {P Q : Over S.op} (e : P ≅ Q) :
    reverseSlice P ≅ reverseSlice Q := by
  refine Over.isoMk (O.mapIso ((Over.forget S.op).mapIso e)) ?_
  change O.map e.hom.left ≫ O.map Q.hom ≫ _ = _
  rw [← Category.assoc, ← O.map_comp, e.hom.w]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def reversePullbackIso {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T) :
    reverseSlice (Over.mk (pullback.snd (O.map p) (O.map i))) ≅ Over.mk (pullback.snd p i) := by
  let U := opFunctorCompOpFunctorIso.{u}
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  let sq := (O.map_isPullback (IsPullback.of_hasPullback (O.map p) (O.map i))).of_iso (Iso.refl _)
    (U.app X) (U.app S) (U.app T) (Category.id_comp _).symm (Category.id_comp _).symm
    (U.hom.naturality p) (U.hom.naturality i)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private def modelSliceIso {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B) :
    Over.mk (pullback.snd (O.map (simplicialUndercategoryProjection
      (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a)))) (O.map i)) ≅
      coherentUnstraightening (covariantLabel i) (coherentYonedaLiftObject a) := by
  let C := simplicialNerveFunctor.obj (coherentYonedaLift B)
  let x := (coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject a)
  let p := simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm x) : Δ[0] ⟶ C.op)
  let j := (coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)
  let e := pointSliceOppositeIso x
  have hj : O.map i ≫ (opFunctorCompOpFunctorIso.app C).hom = j :=
    (Equiv.apply_symm_apply _ _).symm
  let sq := (IsPullback.of_hasPullback (O.map p) (O.map i)).of_iso (Iso.refl _)
    e (Iso.refl _) (opFunctorCompOpFunctorIso.app C)
    (Category.id_comp _).symm (Category.id_comp _).symm (pointSliceOppositeIso_projection x).symm
    (hj.trans (Category.id_comp _).symm)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

/-- The nerve of the enriched covariant Hom classifies the pullback of the
literal point undercategory over the original index. -/
def coherentCovariantYonedaDiagramIso {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    Over.mk (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a))) i) ≅
      Over.mk (pullback.snd pointedSpacesProjection (coherentCovariantYonedaDiagram i a h)) := by
  let b := coherentCovariantYonedaDiagram i a h
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  have hb : O.map b = coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h :=
    O.map_preimage _
  exact (reversePullbackIso _ i).symm ≪≫ reverseSliceIso (modelSliceIso i a) ≪≫
    reverseSliceIso (coherentRepresentableOppositeSpacesDiagramIso (covariantLabel i) a h) ≪≫
    (hb ▸ reversePullbackIso pointedSpacesProjection b)

private theorem oppositeSpacesIso_vertex (z : spaces.{u} _⦋0⦌) :
    (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)
      ((simplicialNerveOppositeIso KanCat.{u}).hom.app (op ⦋0⦌) (opObjEquiv.symm z))).unop =
      spaces.vertexEquiv z := by
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
/-- On reversing the index and the diagram, the covariant Yoneda map is the
coherent nerve of the original enriched Hom label. -/
theorem coherentCovariantYonedaDiagram_op {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    SSet.opFunctor.map (coherentCovariantYonedaDiagram i a h) ≫ (simplicialNerveOppositeIso KanCat.{u}).hom =
      (SSet.opFunctor.map i ≫ (opFunctorCompOpFunctorIso.app _).hom) ≫
        simplicialNerveFunctor.map (coherentRepresentableKanLabel a h) ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom := by
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  have he : O.map (coherentCovariantYonedaDiagram i a h) =
      coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h := O.map_preimage _
  rw [he, coherentRepresentableOppositeSpacesDiagram, Category.assoc,
    show liftedToOppositeSpaces.hom ≫ (simplicialNerveOppositeIso KanCat.{u}).hom =
      liftedNerveIso.hom by simp [liftedToOppositeSpaces, oppositeSpacesIso],
    Adjunction.homEquiv_naturality_right, covariantLabel, Equiv.apply_symm_apply, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual value at an original vertex is the corresponding enriched Hom. -/
theorem coherentCovariantYonedaDiagram_vertex {B : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) (x : S _⦋0⦌) :
    (spaces.vertexEquiv ((coherentCovariantYonedaDiagram i a h).app (op ⦋0⦌) x)).obj =
      ((coherentNerveVertexEquiv (coherentYonedaLift B)
        (opObjEquiv (i.app (op ⦋0⦌) x))).down ⟶[SSet.{u}] a) := by
  let b := coherentCovariantYonedaDiagram i a h
  let g := coherentRepresentableKanLabel a h
  have hb := coherentCovariantYonedaDiagram_op i a h
  have hx := congrArg (fun k : S.op ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) ↦
    k.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) hb
  change (oppositeSpacesIso.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (b.app (op ⦋0⦌) x))) =
    liftedNerveIso.hom.app (op ⦋0⦌)
      ((simplicialNerveFunctor.map g).app (op ⦋0⦌) (opObjEquiv (i.app (op ⦋0⦌) x))) at hx
  have heval := congrArg (fun k ↦ ((simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ) k).unop).obj) hx
  rw [oppositeSpacesIso_vertex, simplicialNerveEnrichmentULiftIso_vertex,
    coherentNerveVertexEquiv_naturality] at heval
  exact heval

/-- The actual pointed pullback of a diagram equivalent to the covariant Hom
is covariantly equivalent to the literal point undercategory restricted along
the chosen presentation. -/
theorem coherentCovariantYonedaDiagram_zigzag {B : SmallSimplicialCategory.{u}}
    {S : SSet.{u + 1}} (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op)
    (a : B) (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex)
    {f : S ⟶ spaces.{u}} (hf : AreHomotopic f (coherentCovariantYonedaDiagram i a h)) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a))) i)) := by
  have hp := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (coherentCovariantYonedaDiagram i a h))
    leftFibrations_pointedSpacesProjection
  exact Relation.EqvGen.trans _ _ _ (pointedSpacesPullback_zigzag_of_areHomotopic hf)
    (Relation.EqvGen.symm _ _ (LeftFibrationCovariantZigzag.of_iso (coherentCovariantYonedaDiagramIso i a h) hp))

/-- HTT Lemma 5.3.3.2 for an index presented by the opposite coherent nerve of
a locally Kan simplicial category with small Homs and objects. The hypothesis
is an equivalence between the actual restricted cone and the nerve of the
covariant enriched Hom. -/
theorem isWeaklyContractible_colimitApex_of_equivalent_coherentCovariantYoneda
    {B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) {K : SSet.{u + 1}}
    (i : K ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op)
    (hi : SimplicialMap.IsCategoricalEquivalence i) (a : B)
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (hf : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (coherentCovariantYonedaDiagram i a (fun x ↦ hB x a))) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let hKan (x y : coherentYonedaLift B) : (x ⟶[SSet.{u + 1}] y).KanComplex :=
    (kanComplex_ulift_iff (x.down ⟶[SSet.{u}] y.down)).2 (hB x.down y.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  exact isWeaklyContractible_colimitApex_of_corepresentable_of_categoricalEquivalence i hi q hq
    _ (Relation.EqvGen.refl _) (coherentCovariantYonedaVertex a)
    (coherentCovariantYonedaDiagram_zigzag i a _ hf)

end

end HigherToposTheory
