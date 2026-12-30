module

public import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
import HigherToposTheory.Chapter1.EnrichedDiagramHomGraded
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
import all HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
import HigherToposTheory.Chapter4.EnrichedChunkPathObject

/-!
# Weighted colimits of simplicially enriched diagrams

In a cocomplete, tensored simplicial category the weighted colimit is the
coequalizer of two maps between coproducts of tensors. Its enriched universal
property uses cotensors and the same coequalizer.
-/

public section

open CategoryTheory Category Limits MonoidalCategory Opposite
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.SimplicialWeightedDiagramColimit

universe u a h

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  (T : EnrichedTensors SSet.{u} A) (F : EnrichedFunctor SSet.{u} B A)
  (P : SimplicialPresheaf B)

private abbrev coefficients (x : B) := T.tensor (F.obj x) (P.value x)

private abbrev relations (xy : B × B) :=
  T.tensor (F.obj xy.1) ((xy.1 ⟶[SSet.{u}] xy.2) ⊗ P.value xy.2)

private def weightLeg (x y : B) : relations T F P (x, y) ⟶ coefficients T F P x :=
  (T.tensorParameter (F.obj x)).map (P.action x y)

private def diagramLeg (x y : B) : relations T F P (x, y) ⟶ coefficients T F P y :=
  (T.homEquiv (F.obj x) _ _).symm
    ((F.map x y ⊗ₘ T.unit (F.obj y) (P.value y)) ≫ eComp SSet.{u} _ _ _)

variable [HasColimitsOfSize.{u, u} A]

private def weightRel : (∐ relations T F P) ⟶ ∐ coefficients T F P :=
  Sigma.desc fun xy ↦ weightLeg T F P xy.1 xy.2 ≫ Sigma.ι _ xy.1

private def diagramRel : (∐ relations T F P) ⟶ ∐ coefficients T F P :=
  Sigma.desc fun xy ↦ diagramLeg T F P xy.1 xy.2 ≫ Sigma.ι _ xy.2

/-- The weighted colimit with the literal coequalizer presentation. -/
def obj : A := coequalizer (weightRel T F P) (diagramRel T F P)

/-- The inclusion from the tensor with the weight at an original object. -/
def incl (x : B) : T.tensor (F.obj x) (P.value x) ⟶ obj T F P :=
  Sigma.ι (coefficients T F P) x ≫ coequalizer.π _ _

private theorem incl_condition (x y : B) :
    weightLeg T F P x y ≫ incl T F P x = diagramLeg T F P x y ≫ incl T F P y := by
  have h := Sigma.ι (relations T F P) (x, y) ≫= coequalizer.condition
    (f := weightRel T F P) (g := diagramRel T F P)
  simpa only [incl, ← assoc, weightRel, diagramRel, Sigma.ι_comp_desc] using h

/-- Maps out of the weighted colimit are determined on all its tensor inclusions. -/
theorem hom_ext {Y : A} {f g : obj T F P ⟶ Y}
    (h : ∀ x, incl T F P x ≫ f = incl T F P x ≫ g) : f = g :=
  coequalizer.hom_ext (Sigma.hom_ext _ _ fun x ↦ by simpa only [incl, assoc] using h x)

/-- Descend a family of maps satisfying the two action relations. -/
private def desc {Y : A} (a : ∀ x, coefficients T F P x ⟶ Y)
    (ha : ∀ x y, weightLeg T F P x y ≫ a x = diagramLeg T F P x y ≫ a y) :
    obj T F P ⟶ Y :=
  coequalizer.desc (Sigma.desc a) (Sigma.hom_ext _ _ fun xy ↦ by
    rw [← assoc, ← assoc, weightRel, diagramRel, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
      assoc, assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact ha xy.1 xy.2)

@[reassoc (attr := simp)]
private theorem incl_desc {Y : A} (a : ∀ x, coefficients T F P x ⟶ Y) (ha) (x : B) :
    incl T F P x ≫ desc T F P a ha = a x := by
  simp only [incl, desc, assoc, coequalizer.π_desc, Sigma.ι_comp_desc]

section Graded

variable (R : EnrichedCotensors SSet.{u} A) {K : SSet.{u}} {Y : A}

/-- The action equation on a family graded by the simplicial set `K`. -/
def Compatible (t : ∀ x : B, P.value x ⊗ K ⟶ (F.obj x ⟶[SSet.{u}] Y)) : Prop :=
  ∀ x y : B, P.action x y ▷ K ≫ t x =
    (α_ (x ⟶[SSet.{u}] y) (P.value y) K).hom ≫ (F.map x y ⊗ₘ t y) ≫
      eComp SSet.{u} (F.obj x) (F.obj y) Y

omit [HasColimitsOfSize.{u, u} A] in
private theorem equiv_whisker_parameter {X : A} {J L : SSet.{u}} (e : J ⟶ L)
    (g : K ⟶ (T.tensor X L ⟶[SSet.{u}] Y)) :
    T.equiv X (g ≫ eHomWhiskerRight SSet.{u} ((T.tensorParameter X).map e) Y) =
      e ▷ K ≫ T.equiv X g := by
  rw [T.equiv_precomp, T.homEquiv_apply, T.unit_tensorParameter_map, T.equiv_apply,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp]

omit [HasColimitsOfSize.{u, u} A] in
private theorem equiv_diagramLeg (x y : B)
    (g : K ⟶ (coefficients T F P y ⟶[SSet.{u}] Y)) :
    T.equiv (F.obj x) (g ≫ eHomWhiskerRight SSet.{u} (diagramLeg T F P x y) Y) =
      (α_ (x ⟶[SSet.{u}] y) (P.value y) K).hom ≫
        (F.map x y ⊗ₘ T.equiv (F.obj y) g) ≫ eComp SSet.{u} (F.obj x) (F.obj y) Y := by
  rw [T.equiv_precomp, diagramLeg, Equiv.apply_symm_apply, T.equiv_apply]
  conv_lhs =>
    rw [← comp_id g, ← tensorHom_comp_tensorHom_assoc, tensorHom_id]
  rw [← cancel_epi (α_ _ _ _).inv, Iso.inv_hom_id_assoc,
    ← associator_inv_naturality_assoc, e_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, comp_id]

private def gradeTransport (X : A) :
    (X ⟶ R.cotensor Y K) ≃ (K ⟶ (X ⟶[SSet.{u}] Y)) :=
  Quiver.Hom.opEquiv.trans (R.homEquiv Y K (op X))

omit [HasColimitsOfSize.{u, u} A] in
@[reassoc]
private theorem gradeTransport_precomp {X X' : A} (k : X ⟶ X')
    (g : X' ⟶ R.cotensor Y K) :
    gradeTransport R X (k ≫ g) =
      gradeTransport R X' g ≫ eHomWhiskerRight SSet.{u} k Y := by
  exact R.homEquiv_naturality Y K _ _ k.op g.op

private def tensorGrade (x : B) :
    (coefficients T F P x ⟶ R.cotensor Y K) ≃
      (P.value x ⊗ K ⟶ (F.obj x ⟶[SSet.{u}] Y)) :=
  (gradeTransport R (coefficients T F P x)).trans (T.equiv (F.obj x))

omit [HasColimitsOfSize.{u, u} A] in
private theorem compatible_iff (a : ∀ x, coefficients T F P x ⟶ R.cotensor Y K) :
    Compatible F P (fun x ↦ tensorGrade T F P R x (a x)) ↔
      ∀ x y, weightLeg T F P x y ≫ a x = diagramLeg T F P x y ≫ a y := by
  unfold Compatible
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← (gradeTransport R (relations T F P (x, y))).injective.eq_iff,
    gradeTransport_precomp, gradeTransport_precomp,
    ← (T.equiv (F.obj x)).injective.eq_iff, weightLeg, equiv_whisker_parameter, equiv_diagramLeg]
  rfl

/-- The graded universal property of the weighted colimit. -/
def gradedHomEquiv :
    (K ⟶ (obj T F P ⟶[SSet.{u}] Y)) ≃
      {t : ∀ x : B, P.value x ⊗ K ⟶ (F.obj x ⟶[SSet.{u}] Y) // Compatible F P t} :=
  (gradeTransport R (obj T F P)).symm.trans
    { toFun g := ⟨fun x ↦ tensorGrade T F P R x (incl T F P x ≫ g),
        (compatible_iff T F P R _).2 fun x y ↦ by
          rw [← assoc, ← assoc, incl_condition T F P x y]⟩
      invFun t := desc T F P (fun x ↦ (tensorGrade T F P R x).symm (t.val x))
        ((compatible_iff T F P R _).1 (by
          simpa only [Equiv.apply_symm_apply] using t.property))
      left_inv g := hom_ext T F P fun x ↦ by
        rw [incl_desc, Equiv.symm_apply_apply]
      right_inv t := Subtype.ext (funext fun x ↦ by
        change tensorGrade T F P R x (incl T F P x ≫ desc T F P
          (fun y ↦ (tensorGrade T F P R y).symm (t.val y)) _) = t.val x
        rw [incl_desc, Equiv.apply_symm_apply]) }

include R in
theorem gradedHomEquiv_apply (g : K ⟶ (obj T F P ⟶[SSet.{u}] Y)) (x : B) :
    (gradedHomEquiv T F P R g).val x =
      T.equiv (F.obj x) (g ≫ eHomWhiskerRight SSet.{u} (incl T F P x) Y) := by
  change T.equiv (F.obj x) (gradeTransport R _ (incl T F P x ≫
    (gradeTransport R _).symm g)) = _
  rw [gradeTransport_precomp, Equiv.apply_symm_apply]

end Graded

section Functor

open BraidedCategory MonoidalClosed

variable {P Q U : SimplicialPresheaf B}

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

private abbrev grades (P Q : SimplicialPresheaf B) := diagramEnrichedHom P Q

private abbrev gradeAction (P Q : SimplicialPresheaf B) (x : B) :
    P.value x ⊗ grades P Q ⟶ Q.value x :=
  uncurry (diagramEnrichedHomProjection P Q (op x))

omit [HasColimitsOfSize.{u, u} A] in
private theorem gradeAction_naturality (x y : B) :
    P.action x y ▷ grades P Q ≫ gradeAction P Q x =
      (α_ (x ⟶[SSet.{u}] y) (P.value y) (grades P Q)).hom ≫
        (x ⟶[SSet.{u}] y) ◁ gradeAction P Q y ≫ Q.action x y := by
  have h := (diagramHomGraded P Q).naturality (op y) (op x)
  change (β_ (grades P Q) (x ⟶[SSet.{u}] y)).hom ≫
      (P.map (op y) (op x) ⊗ₘ diagramEnrichedHomProjection P Q (op x)) ≫
        MonoidalClosed.comp (P.value y) (P.value x) (Q.value x) =
      (diagramEnrichedHomProjection P Q (op y) ⊗ₘ Q.map (op y) (op x)) ≫
        MonoidalClosed.comp (P.value y) (Q.value y) (Q.value x) at h
  have h' := congrArg (fun f ↦ MonoidalClosed.uncurry f) h
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
    MonoidalClosed.uncurry_curry] at h'
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨g, v⟩, k⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' d) ⟨v, k, g⟩

private def cocone (P : SimplicialPresheaf B) (x : B) :
    P.value x ⟶ (F.obj x ⟶[SSet.{u}] obj T F P) :=
  T.homEquiv (F.obj x) _ _ (incl T F P x)

private theorem cocone_condition (P : SimplicialPresheaf B) (x y : B) :
    P.action x y ≫ cocone T F P x =
      (F.map x y ⊗ₘ cocone T F P y) ≫ eComp SSet.{u} _ _ _ := by
  have he := congrArg (T.homEquiv (F.obj x) _ (obj T F P)) (incl_condition T F P x y)
  have hl : T.homEquiv (F.obj x) _ _ (weightLeg T F P x y ≫ incl T F P x) =
      P.action x y ≫ cocone T F P x :=
    by
      simpa only [weightLeg, cocone, EnrichedTensors.tensorParameterAdjunction,
        Adjunction.adjunctionOfEquivLeft, Adjunction.mkOfHomEquiv_homEquiv] using!
        (T.tensorParameterAdjunction (F.obj x)).homEquiv_naturality_left
          (P.action x y) (incl T F P x)
  have hr : T.homEquiv (F.obj x) _ _ (diagramLeg T F P x y ≫ incl T F P y) =
      (F.map x y ⊗ₘ cocone T F P y) ≫ eComp SSet.{u} _ _ _ := by
    rw [T.homEquiv_naturality, diagramLeg, Equiv.apply_symm_apply]
    change (((F.map x y ⊗ₘ T.unit _ _) ≫ eComp SSet.{u} _ _ _) ≫
      eHomWhiskerLeft SSet.{u} _ (incl T F P y)) = _
    rw [Category.assoc, eComp_eHomWhiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, cocone, T.homEquiv_apply]
  exact hl.symm.trans (he.trans hr)

private def onHom (R : EnrichedCotensors SSet.{u} A) (P Q : SimplicialPresheaf B) :
    grades P Q ⟶ (obj T F P ⟶[SSet.{u}] obj T F Q) :=
  (gradedHomEquiv T F P R).symm
    ⟨fun x ↦ gradeAction P Q x ≫ cocone T F Q x, fun x y ↦ by
      dsimp only
      rw [← Category.assoc, gradeAction_naturality, Category.assoc, Category.assoc, cocone_condition,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]⟩

private theorem onHom_incl (R : EnrichedCotensors SSet.{u} A) (P Q : SimplicialPresheaf B) (x : B) :
    T.equiv (F.obj x) (onHom T F R P Q ≫ eHomWhiskerRight SSet.{u} (incl T F P x) _) =
      gradeAction P Q x ≫ cocone T F Q x := by
  rw [← gradedHomEquiv_apply T F P R, onHom, Equiv.apply_symm_apply]

omit [HasColimitsOfSize.{u, u} A] in
private theorem gradeAction_id (P : SimplicialPresheaf B) (x : B) :
    P.value x ◁ eId SSet.{u} (EnrichedFunctorCategory.of P) ≫ gradeAction P P x =
      (ρ_ (P.value x)).hom := by
  rw [gradeAction, ← uncurry_natural_left]
  change uncurry (eId SSet.{u} (EnrichedFunctorCategory.of P) ≫
    diagramEnrichedHomProjection P P (op x)) = _
  have he : eId SSet.{u} (EnrichedFunctorCategory.of P) ≫
      diagramEnrichedHomProjection P P (op x) = eId SSet.{u} (P.value x) :=
    diagram_eId_π (EnrichedFunctorCategory.of P) (op x)
  rw [he]
  change uncurry (MonoidalClosed.id _) = _
  rw [MonoidalClosed.id_eq, uncurry_curry]

omit [HasColimitsOfSize.{u, u} A] in
private theorem gradeAction_comp (P Q U : SimplicialPresheaf B) (x : B) :
    P.value x ◁ eComp SSet.{u} (EnrichedFunctorCategory.of P)
        (EnrichedFunctorCategory.of Q) (EnrichedFunctorCategory.of U) ≫ gradeAction P U x =
      (α_ (P.value x) (grades P Q) (grades Q U)).inv ≫
        gradeAction P Q x ▷ grades Q U ≫ gradeAction Q U x := by
  rw [gradeAction, ← uncurry_natural_left]
  rw [show eComp SSet.{u} (EnrichedFunctorCategory.of P) (EnrichedFunctorCategory.of Q)
      (EnrichedFunctorCategory.of U) ≫ diagramEnrichedHomProjection P U (op x) =
      (diagramEnrichedHomProjection P Q (op x) ⊗ₘ diagramEnrichedHomProjection Q U (op x)) ≫
        eComp SSet.{u} (P.value x) (Q.value x) (U.value x) from diagram_eComp_π _ _ _ _]
  change uncurry ((_ ⊗ₘ _) ≫ MonoidalClosed.comp _ _ _) = _
  rw [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, k, l⟩
  rfl

/-- Weighted colimits of the fixed enriched diagram, with their enriched
functoriality in the weight. -/
def enriched (R : EnrichedCotensors SSet.{u} A) :
    EnrichedFunctor SSet.{u} (EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}) A where
  obj P := obj T F P.toEnrichedFunctor
  map P Q := onHom T F R P.toEnrichedFunctor Q.toEnrichedFunctor
  map_id P := by
    apply (gradedHomEquiv T F P.toEnrichedFunctor R).injective
    apply Subtype.ext
    funext x
    have hi :
        eId SSet.{u} (obj T F P.toEnrichedFunctor) ≫
          eHomWhiskerRight SSet.{u} (incl T F P.toEnrichedFunctor x) _ =
        eHomEquiv SSet.{u} (incl T F P.toEnrichedFunctor x) :=
      EnrichedChunkPathObject.Span.unit_pre _
    rw [gradedHomEquiv_apply, gradedHomEquiv_apply, hi, Category.assoc, T.equiv_natural_parameter]
    erw [onHom_incl T F R P.toEnrichedFunctor P.toEnrichedFunctor x]
    rw [← Category.assoc]
    erw [gradeAction_id P.toEnrichedFunctor x]
    change (ρ_ _).hom ≫ (ρ_ _).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  map_comp P Q U := by
    apply (gradedHomEquiv T F P.toEnrichedFunctor R).injective
    apply Subtype.ext
    funext x
    rw [gradedHomEquiv_apply, gradedHomEquiv_apply, Category.assoc, T.equiv_natural_parameter]
    erw [onHom_incl T F R P.toEnrichedFunctor U.toEnrichedFunctor x]
    rw [← Category.assoc]
    erw [gradeAction_comp P.toEnrichedFunctor Q.toEnrichedFunctor U.toEnrichedFunctor x]
    conv_rhs =>
      rw [Category.assoc, eComp_eHomWhiskerRight, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, T.equiv_comp]
    erw [onHom_incl T F R P.toEnrichedFunctor Q.toEnrichedFunctor x]
    rw [Category.assoc]
    congr 1
    rw [Category.assoc]
    erw [← onHom_incl T F R Q.toEnrichedFunctor U.toEnrichedFunctor x]
    rw [T.equiv_precomp]
    change _ ≫ ((cocone T F Q.toEnrichedFunctor x ⊗ₘ _) ≫ _) = _
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end Functor

section Adjunction

open BraidedCategory MonoidalClosed

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

local notation "Weights" => EnrichedPresheafEmbeddingComplete.SimplicialPresheafCategory B

private def withApex (Y : A) : SmallSimplicialCategory.{u} :=
  let image : Option B → A := fun x ↦ x.elim Y F.obj
  let e : EnrichedCategory SSet.{u} (Option B) :=
    { Hom := fun x y ↦ image x ⟶[SSet.{u}] image y
      id := fun x ↦ eId SSet.{u} (image x)
      comp := fun x y z ↦ eComp SSet.{u} (image x) (image y) (image z)
      id_comp := fun x y ↦ e_id_comp SSet.{u} (image x) (image y)
      comp_id := fun x y ↦ e_comp_id SSet.{u} (image x) (image y)
      assoc := fun w x y z ↦ e_assoc SSet.{u} (image w) (image x) (image y) (image z) }
  @EnrichedCat.of _ _ _ (Option B) e

private def intoApex (Y : A) : B ⟶ withApex F Y where
  obj x := some x
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

private def mappingWeight (Y : A) : SimplicialPresheaf B :=
  enrichedHomPresheaf (intoApex F Y) none

omit [HasColimitsOfSize.{u, u} A] in
private theorem mappingWeight_action (Y : A) (x y : B) :
    (mappingWeight F Y).action x y =
      F.map x y ▷ (F.obj y ⟶[SSet.{u}] Y) ≫ eComp SSet.{u} (F.obj x) (F.obj y) Y :=
  enrichedHomPresheaf_action (intoApex F Y) none x y

omit [HasColimitsOfSize.{u, u} A] in
private theorem mappingWeight_natural {Y Z : A} (p : Y ⟶ Z) (x y : B) :
    (mappingWeight F Y).action x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x) p =
      (x ⟶[SSet.{u}] y) ◁ eHomWhiskerLeft SSet.{u} (F.obj y) p ≫
        (mappingWeight F Z).action x y := by
  rw [mappingWeight_action F Y, mappingWeight_action F Z, Category.assoc,
    eComp_eHomWhiskerLeft, whisker_exchange_assoc]

/-- The presheaf of maps from the original diagram to a variable target object. -/
def right : A ⥤ Weights where
  obj Y := EnrichedFunctorCategory.of (mappingWeight F Y)
  map {Y Z} p :=
    homOfOrdinaryComponents (F := EnrichedFunctorCategory.of (mappingWeight F Y))
      (G := EnrichedFunctorCategory.of (mappingWeight F Z))
      (fun x ↦ eHomWhiskerLeft SSet.{u} (F.obj x.unop) p)
      ((action_naturality_iff_enriched B (F := mappingWeight F Y) (G := mappingWeight F Z)
        (fun x : B ↦ eHomWhiskerLeft SSet.{u} (F.obj x) p)).1 (mappingWeight_natural F p))
  map_id Y := ordinaryComponent_ext fun x ↦ by
    rw [component_homOfOrdinaryComponents, component_id]
    exact eHomWhiskerLeft_id SSet.{u} (F.obj x.unop) Y
  map_comp p q := ordinaryComponent_ext fun x ↦ by
    simp only [component_comp, component_homOfOrdinaryComponents, eHomWhiskerLeft_comp]

/-- The ordinary functor underlying the enriched weighted colimit. -/
abbrev left (R : EnrichedCotensors SSet.{u} A) :=
  enrichedUnderlying (enriched T F R)

private theorem left_map_ι (R : EnrichedCotensors SSet.{u} A)
    {P Q : Weights} (f : P ⟶ Q) (x : B) :
    incl T F P.toEnrichedFunctor x ≫ (left T F R).map f =
      (T.tensorParameter (F.obj x)).map (component f (op x)) ≫ incl T F Q.toEnrichedFunctor x := by
  apply (T.homEquiv (F.obj x) _ _).injective
  have hl := (T.tensorParameterAdjunction (F.obj x)).homEquiv_naturality_left
    (component f (op x)) (incl T F Q.toEnrichedFunctor x)
  simp only [EnrichedTensors.tensorParameterAdjunction, Adjunction.adjunctionOfEquivLeft,
    Adjunction.mkOfHomEquiv_homEquiv] at hl
  erw [hl]
  change (ρ_ _).inv ≫ T.equiv (F.obj x) (eHomEquiv SSet.{u} (_ ≫ _)) =
    component f (op x) ≫ cocone T F Q.toEnrichedFunctor x
  rw [eHomEquiv_comp_eHomWhiskerRight]
  change (ρ_ _).inv ≫ T.equiv (F.obj x) (eHomEquiv SSet.{u}
    ((eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ _)) ≫ _) = _
  rw [Equiv.apply_symm_apply]
  change (ρ_ _).inv ≫ T.equiv (F.obj x)
    ((eHomEquiv SSet.{u} f ≫ onHom T F R P.toEnrichedFunctor Q.toEnrichedFunctor) ≫
      eHomWhiskerRight SSet.{u} (incl T F P.toEnrichedFunctor x) _) = _
  rw [Category.assoc, T.equiv_natural_parameter]
  erw [onHom_incl T F R P.toEnrichedFunctor Q.toEnrichedFunctor x]
  rw [← Category.assoc _ (gradeAction _ _ _),
    gradeAction, ← uncurry_natural_left]
  erw [diagram_eHomEquiv_π f (op x)]
  change (ρ_ _).inv ≫ uncurry (curry' (component f (op x))) ≫ _ = _
  rw [curry', uncurry_curry, ← Category.assoc, Iso.inv_hom_id_assoc]

omit [HasColimitsOfSize.{u, u} A] in
private theorem ordinaryCompatible (Y : A) (a : ∀ x, coefficients T F P x ⟶ Y) :
    (∀ x y : B, P.action x y ≫ T.homEquiv (F.obj x) _ Y (a x) =
      (x ⟶[SSet.{u}] y) ◁ T.homEquiv (F.obj y) _ Y (a y) ≫
        (mappingWeight F Y).action x y) ↔
      ∀ x y, weightLeg T F P x y ≫ a x = diagramLeg T F P x y ≫ a y := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← (T.homEquiv (F.obj x) ((x ⟶[SSet.{u}] y) ⊗ P.value y) Y).injective.eq_iff]
  have hl := (T.tensorParameterAdjunction (F.obj x)).homEquiv_naturality_left
    (P.action x y) (a x)
  simp only [EnrichedTensors.tensorParameterAdjunction, Adjunction.adjunctionOfEquivLeft,
    Adjunction.mkOfHomEquiv_homEquiv] at hl
  erw [hl]
  rw [mappingWeight_action, T.homEquiv_naturality, diagramLeg, Equiv.apply_symm_apply]
  change _ ↔ _ = (((F.map x y ⊗ₘ T.unit _ _) ≫ eComp SSet.{u} _ _ _) ≫
    eHomWhiskerLeft SSet.{u} _ (a y))
  rw [Category.assoc, eComp_eHomWhiskerLeft]
  have hr :
      (F.map x y ⊗ₘ T.unit (F.obj y) (P.value y)) ≫
        (F.obj x ⟶[SSet.{u}] F.obj y) ◁ eHomWhiskerLeft SSet.{u} (F.obj y) (a y) ≫
        eComp SSet.{u} (F.obj x) (F.obj y) Y =
      (x ⟶[SSet.{u}] y) ◁ T.homEquiv (F.obj y) _ Y (a y) ≫
        F.map x y ▷ (F.obj y ⟶[SSet.{u}] Y) ≫ eComp SSet.{u} (F.obj x) (F.obj y) Y := by
    rw [← id_tensorHom (F.obj x ⟶[SSet.{u}] F.obj y), tensorHom_comp_tensorHom_assoc,
      Category.comp_id, T.homEquiv_apply, tensorHom_def'_assoc]
  rw [hr]
  rfl

set_option maxHeartbeats 600000 in
private def ordinaryHomEquiv (P : Weights) (Y : A) :
    (obj T F P.toEnrichedFunctor ⟶ Y) ≃ (P ⟶ (right F).obj Y) where
  toFun g := homOfOrdinaryComponents
    (fun x ↦ T.homEquiv (F.obj x.unop) _ Y (incl T F P.toEnrichedFunctor x.unop ≫ g))
    ((action_naturality_iff_enriched B (F := P.toEnrichedFunctor) (G := mappingWeight F Y)
      (fun x : B ↦ T.homEquiv (F.obj x) _ Y (incl T F P.toEnrichedFunctor x ≫ g))).1
      ((ordinaryCompatible T F P.toEnrichedFunctor Y _).2 fun x y ↦ by
        rw [← Category.assoc, ← Category.assoc, incl_condition]))
  invFun p := desc T F P.toEnrichedFunctor
    (fun x ↦ (T.homEquiv (F.obj x) _ Y).symm (component p (op x)))
    ((ordinaryCompatible T F P.toEnrichedFunctor Y _).1 (by
      simpa only [Equiv.apply_symm_apply] using
        (action_naturality_iff_enriched B (F := P.toEnrichedFunctor) (G := mappingWeight F Y)
          (fun x : B ↦ component p (op x))).2 (component_naturality p)))
  left_inv g := hom_ext T F P.toEnrichedFunctor fun x ↦ by
    simp only [incl_desc, component_homOfOrdinaryComponents, Equiv.symm_apply_apply]
  right_inv p := ordinaryComponent_ext fun x ↦ by
    simp only [component_homOfOrdinaryComponents, incl_desc, Equiv.apply_symm_apply]

private theorem incl_ordinaryHomEquiv_symm {P : Weights} {Y : A}
    (p : P ⟶ (right F).obj Y) (x : B) :
    incl T F P.toEnrichedFunctor x ≫ (ordinaryHomEquiv T F P Y).symm p =
      (T.homEquiv (F.obj x) _ Y).symm (component p (op x)) := by
  simp only [ordinaryHomEquiv, Equiv.coe_fn_symm_mk, incl_desc]

private theorem component_ordinaryHomEquiv {P : Weights} {Y : A}
    (p : obj T F P.toEnrichedFunctor ⟶ Y) (x : Bᵒᵖ) :
    component (ordinaryHomEquiv T F P Y p) x =
      T.homEquiv (F.obj x.unop) _ Y (incl T F P.toEnrichedFunctor x.unop ≫ p) :=
  by
    simp only [ordinaryHomEquiv, Equiv.coe_fn_mk, component_homOfOrdinaryComponents]

omit [HasColimitsOfSize.{u, u} A] in
private theorem right_map_component {Y Z : A} (p : Y ⟶ Z) (x : Bᵒᵖ) :
    component ((right F).map p) x = eHomWhiskerLeft SSet.{u} (F.obj x.unop) p := by
  simp only [right, component_homOfOrdinaryComponents]

/-- The weighted colimit is left adjoint to the presheaf of mapping spaces out
of the original enriched diagram. -/
def adjunction (R : EnrichedCotensors SSet.{u} A) : left T F R ⊣ right F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ordinaryHomEquiv T F
      homEquiv_naturality_left_symm := fun {P Q Y} f g ↦ by
        apply hom_ext T F P.toEnrichedFunctor
        intro x
        erw [incl_ordinaryHomEquiv_symm T F (f ≫ g) x]
        rw [← Category.assoc]
        erw [left_map_ι T F R f x]
        rw [Category.assoc]
        erw [incl_ordinaryHomEquiv_symm T F g x, component_comp]
        apply (T.homEquiv (F.obj x) _ Y).injective
        rw [Equiv.apply_symm_apply]
        have hn := (T.tensorParameterAdjunction (F.obj x)).homEquiv_naturality_left
          (component f (op x)) ((T.homEquiv (F.obj x) _ Y).symm (component g (op x)))
        simp only [EnrichedTensors.tensorParameterAdjunction, Adjunction.adjunctionOfEquivLeft,
          Adjunction.mkOfHomEquiv_homEquiv] at hn
        erw [Equiv.apply_symm_apply] at hn
        exact hn.symm
      homEquiv_naturality_right := fun {P Y Z} f g ↦ ordinaryComponent_ext fun x ↦ by
        erw [component_ordinaryHomEquiv T F (f ≫ g) x, component_comp,
          component_ordinaryHomEquiv T F f x, right_map_component F g x]
        rw [← Category.assoc]
        exact T.homEquiv_naturality _ _ _ _ _ _ }


section Quillen

open HomotopicalAlgebra MorphismProperty

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A]

/-- Weighted colimit against a pointwise cofibrant diagram is left Quillen
from the projective model on the simplicial weights. -/
theorem isQuillenAdjunction (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (hF : ∀ x, IsCofibrant (F.obj x)) (M : ModelCategory Weights)
    (hf : letI := M; fibrations Weights = EnrichedFunctorCategory.projectiveFibrations
      (V := SSet.{u}) (C := (B : Type u)ᵒᵖ) (A := SSet.{u}))
    (hw : letI := M; weakEquivalences Weights = EnrichedFunctorCategory.diagramWeakEquivalences
      (V := SSet.{u}) (C := (B : Type u)ᵒᵖ) (A := SSet.{u})) :
    letI := M; IsQuillenAdjunction (adjunction T F R) := by
  let := M
  have fib {X Y : A} (p : X ⟶ Y) [Fibration p] :
      fibrations Weights ((right F).map p) := by
    rw [hf]
    intro x
    erw [right_map_component F p x]
    let := hF x.unop
    exact (fibration_iff _).1
      (EnrichedChunkPathObject.post_fibration T R hT (F.obj x.unop) p)
  have trivFib {X Y : A} (p : X ⟶ Y) [Fibration p] [WeakEquivalence p] :
      trivialFibrations Weights ((right F).map p) := by
    refine ⟨fib p, ?_⟩
    rw [hw]
    intro x
    erw [right_map_component F p x]
    let := hF x.unop
    exact (EnrichedChunkPathObject.post_trivialFibration T R hT (F.obj x.unop) p).2
  constructor
  · intro P Q i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro X Y p hp
    obtain ⟨h₁, h₂⟩ := (mem_trivialFibrations_iff p).1 hp
    let := h₁
    let := h₂
    exact ((adjunction T F R).hasLiftingProperty_iff i p).2 (hi _ (trivFib p))
  · intro P Q i hi
    rw [← fibrations_llp] at hi ⊢
    intro X Y p hp
    let := (fibration_iff p).2 hp
    exact ((adjunction T F R).hasLiftingProperty_iff i p).2 (hi _ (fib p))

end Quillen

section Yoneda

open EnrichedPresheafEmbedding EnrichedPresheafEmbeddingComplete
open EnrichedChunkPathObject.Span

private def yonedaDesc (b : B) : obj T F (representablePresheaf B b) ⟶ F.obj b :=
  desc T F (representablePresheaf B b)
    (fun x ↦ (T.homEquiv (F.obj x) _ _).symm (F.map x b))
    ((ordinaryCompatible T F _ _ _).1 fun x y ↦ by
      simp only [Equiv.apply_symm_apply, representablePresheaf_action, mappingWeight_action]
      rw [F.map_comp, tensorHom_def'_assoc])

private theorem yonedaDesc_cocone (b x : B) :
    cocone T F (representablePresheaf B b) x ≫ eHomWhiskerLeft SSet.{u} _ (yonedaDesc T F b) =
      F.map x b := by
  erw [cocone, ← T.homEquiv_naturality, yonedaDesc, incl_desc, Equiv.apply_symm_apply]

private theorem yonedaDesc_isIso (b : B) : IsIso (yonedaDesc T F b) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro Z
  let e : (obj T F (representablePresheaf B b) ⟶ Z) ≃ (F.obj b ⟶ Z) :=
    (ordinaryHomEquiv T F ((enrichedYonedaEmbedding B).obj b) Z).trans
      ((enrichedYonedaHomEquiv B b ((right F).obj Z)).trans
        (eHomEquiv SSet.{u} (X := F.obj b) (Y := Z)).symm)
  have he (g : F.obj b ⟶ Z) : e (yonedaDesc T F b ≫ g) = g := by
    change (eHomEquiv SSet.{u}).symm (eId SSet.{u} b ≫ component
      (ordinaryHomEquiv T F ((enrichedYonedaEmbedding B).obj b) Z (yonedaDesc T F b ≫ g)) (op b)) = g
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply]
    erw [component_ordinaryHomEquiv T F (yonedaDesc T F b ≫ g) (op b)]
    change eId SSet.{u} b ≫ T.homEquiv (F.obj b) _ Z
      (incl T F (representablePresheaf B b) b ≫ yonedaDesc T F b ≫ g) = _
    rw [← Category.assoc (incl T F (representablePresheaf B b) b), T.homEquiv_naturality,
      yonedaDesc, incl_desc]
    erw [Equiv.apply_symm_apply]
    rw [F.map_id_assoc]
    exact unit_post g
  have he' : (fun g : F.obj b ⟶ Z ↦ yonedaDesc T F b ≫ g) = e.symm :=
    funext fun g ↦ e.injective ((he g).trans (e.apply_symm_apply g).symm)
  exact he'.symm ▸ e.symm.bijective

/-- The colimit weighted by a representable presheaf is the value of the
diagram at the represented object. -/
def representableIso (b : B) : obj T F (representablePresheaf B b) ≅ F.obj b :=
  let := yonedaDesc_isIso T F b
  asIso (yonedaDesc T F b)


/-- The weighted-colimit comparison on representables as an enriched
natural transformation on the original index. -/
def yonedaComparison (R : EnrichedCotensors SSet.{u} A) :
    EnrichedFunctorCategory.of ((enrichedYonedaEmbedding B).comp SSet.{u} (enriched T F R)) ⟶
      EnrichedFunctorCategory.of F :=
  homOfOrdinaryComponents (yonedaDesc T F) (by
    intro x y
    let P := representablePresheaf B x
    let Q := representablePresheaf B y
    let j := (enrichedYonedaEmbedding B).map x y
    change (j ≫ onHom T F R P Q) ≫
        eHomWhiskerLeft SSet.{u} _ (yonedaDesc T F y) =
      F.map x y ≫ eHomWhiskerRight SSet.{u} (yonedaDesc T F x) _
    apply (gradedHomEquiv T F P R).injective
    apply Subtype.ext
    funext d
    rw [gradedHomEquiv_apply, gradedHomEquiv_apply]
    have eq₁ :
        ((j ≫ onHom T F R P Q) ≫ eHomWhiskerLeft SSet.{u} _ (yonedaDesc T F y)) ≫
            eHomWhiskerRight SSet.{u} (incl T F P d) _ =
          j ≫ (onHom T F R P Q ≫ eHomWhiskerRight SSet.{u} (incl T F P d) _) ≫
            eHomWhiskerLeft SSet.{u} _ (yonedaDesc T F y) := by
      simp only [Category.assoc]
      erw [eHom_whisker_exchange]
    rw [eq₁, T.equiv_natural_parameter, T.equiv_postcomp]
    erw [onHom_incl T F R P Q d]
    rw [Category.assoc, yonedaDesc_cocone]
    have ej : P.value d ◁ j ≫ gradeAction P Q d = eComp SSet.{u} d x y := by
      rw [gradeAction, ← uncurry_natural_left]
      change MonoidalClosed.uncurry ((representableDiagramEnrichedHomIso B x y).inv ≫
        diagramEnrichedHomProjection P Q (op d)) = _
      rw [representableDiagramEnrichedHomIso_inv_projection, uncurry_curry]
    rw [← Category.assoc, ej, F.map_comp]
    rw [Category.assoc, ← eHomWhiskerRight_comp, T.equiv_precomp]
    have hdesc : T.homEquiv (F.obj d) _ _ (incl T F P d ≫ yonedaDesc T F x) =
        F.map d x := by
      erw [yonedaDesc, incl_desc, Equiv.apply_symm_apply]
    erw [hdesc])

/-- The comparison is invertible at each original object. -/
theorem yonedaComparison_isIso (R : EnrichedCotensors SSet.{u} A) (b : B) :
    IsIso (component (yonedaComparison T F R) b) := by
  rw [yonedaComparison, component_homOfOrdinaryComponents]
  exact yonedaDesc_isIso T F b

end Yoneda

end Adjunction

end

end HigherToposTheory.SimplicialWeightedDiagramColimit
