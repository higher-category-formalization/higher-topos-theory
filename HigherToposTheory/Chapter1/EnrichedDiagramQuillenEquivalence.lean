module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Quillen equivalences for enriched diagram restriction

The relative unit in HTT Proposition A.3.3.8, printed pp. 872–873.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Functor
  HomotopicalAlgebra MorphismProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v w a h

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  [IsLocallyPresentable.{w} A]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)

local notation "Source" => EnrichedFunctorCategory V C A
local notation "Target" => EnrichedFunctorCategory V D A
local notation "L" => extensionLeft T S f
local notation "R" => restriction A f
local notation "η" => (extensionLeftAdjunction T S f).unit

omit [IsLocallyPresentable.{w} A] in
private theorem freeEvaluation_unit (x : C) (X : A) :
    (T.freeEvaluationAdjunction x).unit.app X = T.generator x X := by
  change T.generator x X ≫ component (𝟙 ((T.freeEvaluation x).obj X)) x = _
  rw [component_id]
  exact Category.comp_id _

/-- Extension sends the free diagram at `x` to the free diagram at `f.obj x`.
The comparison represents the identity on the corresponding evaluation functors. -/
def freeExtensionIso (x : C) : T.freeEvaluation x ⋙ L ≅ T.freeEvaluation (f.obj x) :=
  (((T.freeEvaluationAdjunction x).comp (extensionLeftAdjunction T S f)).ofNatIsoRight
    (restrictionEvaluation f x)).leftAdjointUniq (T.freeEvaluationAdjunction (f.obj x))

/-- The original extension unit on a free diagram induces precisely the original
enriched hom map, tensored with the coefficient object. -/
theorem freeExtension_unit_component (X : A) (x y : C) :
    component ((η).app ((T.freeEvaluation x).obj X) ≫
      (R).map ((freeExtensionIso T S f x).hom.app X)) y =
      (T.tensorParameter X).map (f.map x y) := by
  let e := freeExtensionIso T S f x
  let k := (η).app ((T.freeEvaluation x).obj X) ≫ (R).map (e.hom.app X)
  have hk : T.generator x X ≫ component k x = T.generator (f.obj x) X := by
    have hh := Adjunction.homEquiv_leftAdjointUniq_hom_app
      (((T.freeEvaluationAdjunction x).comp (extensionLeftAdjunction T S f)).ofNatIsoRight
        (restrictionEvaluation (A := A) f x)) (T.freeEvaluationAdjunction (f.obj x)) X
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at hh
    change (T.freeEvaluationAdjunction x).homEquiv _ _
      ((extensionLeftAdjunction T S f).homEquiv _ _ (e.hom.app X)) ≫ 𝟙 _ = _ at hh
    rw [show (extensionLeftAdjunction T S f).homEquiv _ _ (e.hom.app X) = k
      from (extensionLeftAdjunction T S f).homEquiv_unit _ _ _] at hh
    rw [Adjunction.homEquiv_unit, freeEvaluation_unit, freeEvaluation_unit] at hh
    change (T.generator x X ≫ component k x) ≫ 𝟙 _ = _ at hh
    rw [Category.comp_id] at hh
    exact hh
  change component k y = _
  rw [← T.fromFree_unique x k, hk]
  simp only [EnrichedTensors.fromFree, component_homOfOrdinaryComponents]
  apply (T.homEquiv X (x ⟶[V] y) _).symm_apply_eq.mpr
  change (f.map x y ≫ T.freeAction X (f.obj x) (f.obj x) (f.obj y)) ≫
    eHomWhiskerRight V (T.generator (f.obj x) X) _ =
    (T.homEquiv X (x ⟶[V] y) _) ((T.tensorParameter X).map (f.map x y))
  rw [Category.assoc, T.freeAction_generator, T.homEquiv_apply]
  exact (T.unit_tensorParameter_map X (f.map x y)).symm

section RelativeUnit

variable [HasPushouts (EnrichedFunctorCategory V C A)]

/-- The relative map of the actual unit on a map of enriched diagrams. -/
def relativeExtensionUnit {F G : Source} (i : F ⟶ G) :
    pushout ((η).app F) i ⟶ (R).obj ((L).obj G) :=
  pushout.desc ((L ⋙ R).map i) ((η).app G) ((η).naturality i).symm

end RelativeUnit

section Generators

variable [ModelCategory V] [ModelCategory A] [HasPushouts (EnrichedFunctorCategory V C A)]

include S in
/-- Evaluating the relative unit on a free generator gives a single pushout-product
of the coefficient map with `f.map x y`, with the target identified by free extension. -/
def freeRelativeExtensionUnitPushout (x y : C) {X Y : A} (i : X ⟶ Y) :
    T.tensorBifunctor.PushoutObjObj i (f.map x y) := by
  let E : Source ⥤ A := evaluation y
  let e (Z : A) := E.mapIso ((R).mapIso ((freeExtensionIso T S f x).app Z))
  let g := (T.freeEvaluation x).map i
  let α := (η).app ((T.freeEvaluation x).obj X)
  have hη (Z : A) :
      E.map ((η).app ((T.freeEvaluation x).obj Z)) ≫ (e Z).hom =
        (T.tensorParameter Z).map (f.map x y) := by
    change E.map _ ≫ E.map ((R).map _) = _
    rw [← E.map_comp]
    exact freeExtension_unit_component T S f Z x y
  let (Z : A) : ((eHomFunctor V A).flip.obj Z).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Z).isRightAdjoint
  let : PreservesColimitsOfShape WalkingSpan E := evaluation_preservesColimitsOfShape y
  have hp := (IsPushout.of_hasPushout α g).map E
  let l := (e X).inv ≫ E.map (pushout.inl α g)
  let r := E.map (pushout.inr α g)
  have hι : E.map ((L ⋙ R).map g) ≫ (e Y).hom =
      (e X).hom ≫ (T.tensorCoefficient (f.obj x ⟶[V] f.obj y)).map i := by
    have hn := (freeExtensionIso T S f x).hom.naturality i
    change (L).map g ≫ (freeExtensionIso T S f x).hom.app Y =
      (freeExtensionIso T S f x).hom.app X ≫ (T.freeEvaluation (f.obj x)).map i at hn
    have hm := congrArg (fun k ↦ E.map ((R).map k)) hn
    simp only [Functor.map_comp] at hm
    have hc : E.map ((R).map ((T.freeEvaluation (f.obj x)).map i)) =
        (T.tensorCoefficient (f.obj x ⟶[V] f.obj y)).map i := by
      change component ((R).map ((T.freeEvaluation (f.obj x)).map i)) y = _
      rw [restriction_map_component, T.freeEvaluation_map_component]
    exact hm.trans (congrArg ((e X).hom ≫ ·) hc)
  have hP : IsPushout ((T.tensorParameter X).map (f.map x y))
      ((T.tensorCoefficient (x ⟶[V] y)).map i) l r := by
    refine hp.of_iso (Iso.refl _) (e X) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa only [Iso.refl_hom, Category.id_comp] using hη X
    · simp [E, g]
    · simp [l]
    · simp [r]
  exact
    { pt := E.obj (pushout α g)
      inl := r
      inr := l
      isPushout := hP.flip
      ι := E.map (relativeExtensionUnit T S f g) ≫ (e Y).hom
      inl_ι := by
        dsimp only [r]
        rw [← E.map_comp_assoc, relativeExtensionUnit, pushout.inr_desc]
        exact hη Y
      inr_ι := by
        dsimp only [l]
        rw [Category.assoc, ← E.map_comp_assoc, relativeExtensionUnit, pushout.inl_desc, hι]
        exact Iso.inv_hom_id_assoc _ _ }

omit [ModelCategory V] [ModelCategory A] in
/-- The map of the displayed pushout-product is the evaluated relative unit
followed by the free-extension comparison at its target. -/
theorem freeRelativeExtensionUnitPushout_ι (x y : C) {X Y : A} (i : X ⟶ Y) :
    (freeRelativeExtensionUnitPushout T S f x y i).ι =
      component (relativeExtensionUnit T S f ((T.freeEvaluation x).map i)) y ≫
        component ((R).map ((freeExtensionIso T S f x).hom.app Y)) y :=
  rfl

/-- The relative unit on a free map is componentwise a trivial cofibration when
the enriched hom maps of the index functor are trivial cofibrations. -/
theorem relativeExtensionUnit_free_mem (hT : T.IsModelCompatible)
    (hf : ∀ x y, trivialCofibrations V (f.map x y)) (x : C) {X Y : A} (i : X ⟶ Y)
    (hi : cofibrations A i) :
    componentwise (trivialCofibrations A)
      (relativeExtensionUnit T S f ((T.freeEvaluation x).map i)) := by
  intro y
  let P := freeRelativeExtensionUnitPushout T S f x y i
  have H := hT i (f.map x y) P hi (hf x y).1
  have hp : trivialCofibrations A P.ι := ⟨H.1, H.2 (Or.inr (hf x y).2)⟩
  let e := (evaluation y : Source ⥤ A).mapIso
    ((R).mapIso ((freeExtensionIso T S f x).app Y))
  exact (cancel_right_of_respectsIso (trivialCofibrations A) _ e.hom).1 hp

end Generators

section Saturation

open Opposite

variable [HasPushouts (EnrichedFunctorCategory V C A)]
  [HasPullbacks (EnrichedFunctorCategory V C A)]

private def unitDiagram : ComposableArrows (Source ⥤ Source) 1 :=
  ComposableArrows.mk₁ (η)

private def unitTargetAdjunction : L ⋙ R ⊣ extensionRight T S f ⋙ R :=
  (extensionLeftAdjunction T S f).comp (extensionRightAdjunction T S f)

private def unitMateDiagram : (Fin 2)ᵒᵖ ⥤ Source ⥤ Source :=
  (ComposableArrows.mk₁ ((conjugateEquiv
    (unitTargetAdjunction T S f) Adjunction.id (η)).op)).leftOp

private def unitDiagramAdjunction : unitDiagram T S f ⊣₂ unitMateDiagram T S f := by
  let a (t : Fin 2) : (unitDiagram T S f).obj t ⊣ (unitMateDiagram T S f).obj (op t) :=
    Fin.cases Adjunction.id (Fin.cases (unitTargetAdjunction T S f) (fun i ↦ i.elim0)) t
  refine ParametrizedAdjunction.mk' a ?_
  intro s t k X Y g
  fin_cases s <;> fin_cases t
  · have hk : k = 𝟙 _ := Subsingleton.elim _ _
    subst k
    simp
  · have hk : k = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
    subst k
    change (L ⋙ R).obj X ⟶ Y at g
    change Adjunction.id.homEquiv X Y ((η).app X ≫ g) =
      (unitTargetAdjunction T S f).homEquiv _ _ g ≫
        (conjugateEquiv (unitTargetAdjunction T S f) Adjunction.id (η)).app Y
    rw [Adjunction.homEquiv_unit Adjunction.id, conjugateEquiv_adjunction_id]
    change 𝟙 X ≫ ((η).app X ≫ g) = _
    rw [Category.id_comp, ← Category.assoc]
    let a := unitTargetAdjunction T S f
    have hn := (η).naturality (a.homEquiv X Y g)
    change a.homEquiv X Y g ≫ (η).app _ =
      (η).app X ≫ (L ⋙ R).map (a.homEquiv X Y g) at hn
    calc
      (η).app X ≫ g = (η).app X ≫ (a.homEquiv X Y).symm (a.homEquiv X Y g) := by
        rw [Equiv.symm_apply_apply]
      _ = (a.homEquiv X Y g ≫ (η).app _ ) ≫ a.counit.app Y := by
        rw [hn, Adjunction.homEquiv_counit, Category.assoc]
  · exact False.elim (by simpa using leOfHom k)
  · have hk : k = 𝟙 _ := Subsingleton.elim _ _
    subst k
    simp

/-- The relative unit lifts on the left against a class precisely when the original
map lifts against the pullback maps of the adjoint mate. Thus this test is weakly saturated. -/
theorem relativeExtensionUnit_llp_isWeaklySaturated (P : MorphismProperty Source) :
    IsWeaklySaturated.{w} (fun _ _ i ↦ P.llp (relativeExtensionUnit T S f i)) := by
  let k := homOfLE (by decide : (0 : Fin 2) ≤ 1)
  let mate (p : P.toSet) := (Functor.PullbackObjObj.ofHasPullback
    (unitMateDiagram T S f) k p.val.hom).π
  have h : (fun _ _ i ↦ P.llp (relativeExtensionUnit T S f i) : MorphismProperty Source) =
      (ofHoms mate).llp := by
    ext X Y i
    let sq : (unitDiagram T S f).PushoutObjObj k i :=
      Functor.PushoutObjObj.ofHasPushout _ _ _
    have hs : sq.ι = relativeExtensionUnit T S f i := rfl
    constructor
    · rintro hi _ _ _ ⟨p⟩
      exact ((unitDiagramAdjunction T S f).hasLiftingProperty_iff sq
        (Functor.PullbackObjObj.ofHasPullback _ _ _)).1 (hs ▸ hi _ p.prop)
    · intro hi U W p hp
      rw [← hs]
      exact ((unitDiagramAdjunction T S f).hasLiftingProperty_iff sq
        (Functor.PullbackObjObj.ofHasPullback _ _ _)).2
          (hi (mate ⟨Arrow.mk p, hp⟩) (ofHoms.mk _))
  rw [h]
  exact isWeaklySaturated_llp _

end Saturation

section Projective

variable [ModelCategory V] [ModelCategory A]
  [injectiveModel : ModelCategory (EnrichedFunctorCategory V C A)]

/-- The relative unit on every projective cofibration is an injective trivial
cofibration. The good maps form a lifting class by the adjoint mate computation. -/
theorem relativeExtensionUnit_mem_of_projectiveCofibration
    (hT : T.IsModelCompatible) (hf : ∀ x y, trivialCofibrations V (f.map x y))
    (htriv : trivialCofibrations Source = componentwise (trivialCofibrations A))
    (I : MorphismProperty A) [IsSmall.{w} I] (hI : I.rlp = trivialFibrations A)
    {F G : Source} (i : F ⟶ G) (hi : projectiveCofibrations i) :
    trivialCofibrations Source (relativeExtensionUnit T S f i) := by
  let W : MorphismProperty Source :=
    fun _ _ k ↦ (fibrations Source).llp (relativeExtensionUnit T S f k)
  let : IsWeaklySaturated.{w} W :=
    relativeExtensionUnit_llp_isWeaklySaturated T S f _
  have hg : evaluationGenerators (fun x : C ↦ T.freeEvaluation x) (cofibrations A) ≤ W := by
    rintro _ _ _ ⟨⟨x, g⟩⟩
    change (fibrations Source).llp (relativeExtensionUnit T S f _)
    rw [fibrations_llp, htriv]
    exact relativeExtensionUnit_free_mem T S f hT hf x g.val.hom g.prop
  rw [projectiveCofibrations_eq_weakSaturation_free T S I hI] at hi
  rw [← fibrations_llp]
  exact weakSaturation_le hg _ hi

/-- On a projectively cofibrant diagram the original unit is a pointwise weak equivalence. -/
theorem extensionUnit_mem_of_projectiveInitialCofibration
    (hT : T.IsModelCompatible) (hf : ∀ x y, trivialCofibrations V (f.map x y))
    (htriv : trivialCofibrations Source = componentwise (trivialCofibrations A))
    (I : MorphismProperty A) [IsSmall.{w} I] (hI : I.rlp = trivialFibrations A)
    {Z F : Source} (hZ : IsInitial Z) (i : Z ⟶ F) (hF : projectiveCofibrations i) :
    diagramWeakEquivalences ((η).app F) := by
  let := (extensionLeftAdjunction T S f).isLeftAdjoint
  let := (extensionRightAdjunction T S f).isLeftAdjoint
  let H := L ⋙ R
  let j := relativeExtensionUnit T S f i
  let e := hZ.uniqueUpToIso (hZ.isInitialObj H Z)
  have hα : (η).app Z = e.hom := hZ.hom_ext _ _
  let : IsIso ((η).app Z) := hα ▸ (show IsIso e.hom from inferInstance)
  let p := pushout.inr ((η).app Z) i
  let : IsIso p := (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
  have hη : p ≫ j = (η).app F := pushout.inr_desc _ _ _
  have hj := relativeExtensionUnit_mem_of_projectiveCofibration T S f hT hf htriv I hI i hF
  rw [htriv] at hj
  rw [← hη]
  intro x
  have : IsIso (component p x) := (evaluation x : Source ⥤ A).map_isIso p
  rw [component_comp]
  exact RespectsIso.precomp _ _ _ (hj x).2

end Projective

section Localization

variable [ModelCategory A]

omit [IsLocallyPresentable.{w} A] in
/-- The literal restriction preserves the common weak equivalences of the native
enriched diagram structures. -/
theorem restriction_mem_diagramWeakEquivalences {F G : Target} (g : F ⟶ G)
    (hg : diagramWeakEquivalences g) :
    diagramWeakEquivalences ((R).map g) := fun x ↦ by
  simpa only [restriction_map_component] using hg (f.obj x)

omit [IsLocallyPresentable.{w} A] in
/-- A.3.3.8 uses this same induced restriction for both model structures. -/
def localizedRestriction :
    (diagramWeakEquivalences (V := V) (C := D) (A := A)).Localization ⥤
      (diagramWeakEquivalences (V := V) (C := C) (A := A)).Localization :=
  Localization.lift ((R) ⋙ (diagramWeakEquivalences (V := V) (C := C) (A := A)).Q)
    (fun _ _ g hg ↦ Localization.inverts (diagramWeakEquivalences (V := V) (C := C) (A := A)).Q
      diagramWeakEquivalences ((R).map g) (restriction_mem_diagramWeakEquivalences f g hg))
    (diagramWeakEquivalences (V := V) (C := D) (A := A)).Q

omit [IsLocallyPresentable.{w} A] in
/-- The lift agrees with literal restriction on the original diagrams and maps. -/
def localizedRestrictionComparison :
    (diagramWeakEquivalences (V := V) (C := D) (A := A)).Q ⋙ localizedRestriction f ≅
      (R) ⋙ (diagramWeakEquivalences (V := V) (C := C) (A := A)).Q :=
  Localization.fac _ _ _

omit [IsLocallyPresentable.{w} A] in
/-- Comparison of the actual precomposition functors along a composite. -/
def restrictionCompIso {E : Type w} [EnrichedCategory V E] (g : EnrichedFunctor V D E) :
    restriction A g ⋙ (R) ≅ restriction A (EnrichedFunctor.comp V f g) := by
  let e (F : EnrichedFunctorCategory V E A) :
      (restriction A g ⋙ (R)).obj F ≅ (restriction A (EnrichedFunctor.comp V f g)).obj F :=
    { hom := homOfOrdinaryComponents (F := (restriction A g ⋙ (R)).obj F)
        (G := (restriction A (EnrichedFunctor.comp V f g)).obj F) (fun _ ↦ 𝟙 _) (by
        intro x y
        erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
        exact (Category.assoc _ _ _).symm)
      inv := homOfOrdinaryComponents (F := (restriction A (EnrichedFunctor.comp V f g)).obj F)
        (G := (restriction A g ⋙ (R)).obj F) (fun _ ↦ 𝟙 _) (by
        intro x y
        erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
        exact Category.assoc _ _ _)
      hom_inv_id := ordinaryComponent_ext (fun _ ↦ by
        simp only [component_comp, component_homOfOrdinaryComponents, component_id]
        exact Category.comp_id _)
      inv_hom_id := ordinaryComponent_ext (fun _ ↦ by
        simp only [component_comp, component_homOfOrdinaryComponents, component_id]
        exact Category.comp_id _) }
  refine NatIso.ofComponents e (fun k ↦ ordinaryComponent_ext (fun x ↦ ?_))
  simp only [Functor.comp_map, component_comp, restriction_map_component, e,
    component_homOfOrdinaryComponents]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [IsLocallyPresentable.{w} A] in
/-- Comparing the two lifts shows that restriction composes on the original localizations. -/
def localizedRestrictionCompIso {E : Type w} [EnrichedCategory V E] (g : EnrichedFunctor V D E) :
    localizedRestriction (A := A) g ⋙ localizedRestriction f ≅
      localizedRestriction (A := A) (EnrichedFunctor.comp V f g) := by
  let WC := diagramWeakEquivalences (V := V) (C := C) (A := A)
  let WD := diagramWeakEquivalences (V := V) (C := D) (A := A)
  let WE := diagramWeakEquivalences (V := V) (C := E) (A := A)
  let Lf := localizedRestriction (A := A) f
  let Lg := localizedRestriction (A := A) g
  let Lfg := localizedRestriction (A := A) (EnrichedFunctor.comp V f g)
  let τ := Functor.associator WE.Q Lg Lf |>.symm
  let e : WE.Q ⋙ (Lg ⋙ Lf) ≅ restriction A (EnrichedFunctor.comp V f g) ⋙ WC.Q :=
    τ ≪≫ isoWhiskerRight (localizedRestrictionComparison (A := A) g) Lf ≪≫
      Functor.associator (restriction A g) WD.Q Lf ≪≫
      isoWhiskerLeft (restriction A g) (localizedRestrictionComparison (A := A) f) ≪≫
      (Functor.associator (restriction A g) (R) WC.Q).symm ≪≫
      isoWhiskerRight (restrictionCompIso (A := A) f g) WC.Q
  let : Localization.Lifting WE.Q WE _ (Lg ⋙ Lf) := ⟨e⟩
  let : Localization.Lifting WE.Q WE _ Lfg :=
    ⟨localizedRestrictionComparison (A := A) (EnrichedFunctor.comp V f g)⟩
  exact Localization.liftNatIso WE.Q WE (restriction A (EnrichedFunctor.comp V f g) ⋙ WC.Q)
    _ (Lg ⋙ Lf) Lfg (Iso.refl _)

variable [ModelCategory (EnrichedFunctorCategory V C A)]
  [ModelCategory (EnrichedFunctorCategory V D A)]

omit [IsLocallyPresentable.{w} A] in
theorem modelRestriction_inverts
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).IsInvertedBy ((R) ⋙ (weakEquivalences Source).Q) := by
  intro X Y g hg
  change IsIso ((weakEquivalences Source).Q.map ((R).map g))
  apply Localization.inverts (weakEquivalences Source).Q (weakEquivalences Source)
  rw [wd] at hg
  rw [wc]
  exact restriction_mem_diagramWeakEquivalences f g hg

omit [IsLocallyPresentable.{w} A] in
/-- On the actual weak-equivalence localizations of the chosen original models. -/
def modelLocalizedRestriction
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).Localization ⥤ (weakEquivalences Source).Localization :=
  Localization.lift ((R) ⋙ (weakEquivalences Source).Q) (modelRestriction_inverts f wc wd)
    (weakEquivalences Target).Q

omit [IsLocallyPresentable.{w} A] in
/-- The comparison with literal restriction before localization at the model
weak equivalences. -/
def modelLocalizedRestrictionComparison
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).Q ⋙ modelLocalizedRestriction f wc wd ≅
      (R) ⋙ (weakEquivalences Source).Q :=
  Localization.fac ((R) ⋙ (weakEquivalences Source).Q)
    (modelRestriction_inverts f wc wd) (weakEquivalences Target).Q

omit [IsLocallyPresentable.{w} A] in
/-- The model localization uses the same morphism property and literal restriction
as the common diagram localization. -/
theorem modelLocalizedRestriction_isEquivalence_iff
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (modelLocalizedRestriction f wc wd).IsEquivalence ↔
      (localizedRestriction (A := A) f).IsEquivalence := by
  let P (W : MorphismProperty Source) (W' : MorphismProperty Target)
      (h : W'.IsInvertedBy ((R) ⋙ W.Q)) :=
    (Localization.lift ((R) ⋙ W.Q) h W'.Q).IsEquivalence
  have go (W : MorphismProperty Source) (W' : MorphismProperty Target)
      (e : W = diagramWeakEquivalences) (e' : W' = diagramWeakEquivalences)
      (h : W'.IsInvertedBy ((R) ⋙ W.Q)) : P W W' h ↔
        (localizedRestriction (A := A) f).IsEquivalence := by
    subst W W'
    rfl
  exact go _ _ wc wd (modelRestriction_inverts f wc wd)

/-- The projective right derived functor is the lift of the literal restriction. -/
def projectiveRightDerivedIso
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences)
    (q : IsQuillenAdjunction (extensionLeftAdjunction T S f)) :
    q.rightDerived ≅ modelLocalizedRestriction f wc wd := by
  let b := modelLocalizedRestrictionComparison f wc wd
  let : (modelLocalizedRestriction f wc wd).IsRightDerivedFunctor b.inv
      (weakEquivalences Target) := Functor.isRightDerivedFunctor_of_inverts _ _ b
  exact Functor.rightDerivedUnique q.rightDerived (modelLocalizedRestriction f wc wd)
    q.rightComparison b.inv (weakEquivalences Target)

/-- The injective left derived functor is the lift of the literal restriction. -/
def injectiveLeftDerivedIso
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences)
    (q : IsQuillenAdjunction (extensionRightAdjunction T S f)) :
    q.leftDerived ≅ modelLocalizedRestriction f wc wd := by
  let b := modelLocalizedRestrictionComparison f wc wd
  let : (modelLocalizedRestriction f wc wd).IsLeftDerivedFunctor b.hom
      (weakEquivalences Target) := Functor.isLeftDerivedFunctor_of_inverts _ _ b
  exact Functor.leftDerivedUnique (modelLocalizedRestriction f wc wd) q.leftDerived
    q.leftComparison b.hom (weakEquivalences Target)

/-- The original two Quillen adjunctions are decided by the common localization
of restriction, using their respective right and left derived functors. -/
theorem projective_injective_criterion_iff
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (∀ q : IsQuillenAdjunction (extensionLeftAdjunction T S f),
      q.WeakEquivalenceCriterion ↔ (localizedRestriction (A := A) f).IsEquivalence) ∧
    (∀ q : IsQuillenAdjunction (extensionRightAdjunction T S f),
      q.WeakEquivalenceCriterion ↔ (localizedRestriction (A := A) f).IsEquivalence) := by
  rw [← modelLocalizedRestriction_isEquivalence_iff f wc wd]
  constructor
  · intro q
    rw [← q.right_isEquivalence_iff_criterion]
    let e := projectiveRightDerivedIso T S f wc wd q
    exact ⟨fun _ ↦ Functor.isEquivalence_of_iso e, fun _ ↦ Functor.isEquivalence_of_iso e.symm⟩
  · intro q
    rw [← q.left_isEquivalence_iff_criterion]
    let e := injectiveLeftDerivedIso T S f wc wd q
    exact ⟨fun _ ↦ Functor.isEquivalence_of_iso e, fun _ ↦ Functor.isEquivalence_of_iso e.symm⟩

end Localization

section LocallyTrivialCofibration

variable [ModelCategory V] [ModelCategory A]
  [projectiveSource : ModelCategory (EnrichedFunctorCategory V C A)]
  [projectiveTarget : ModelCategory (EnrichedFunctorCategory V D A)]

/-- The projective Quillen criterion for a homwise trivial cofibration whose
restriction reflects the pointwise weak equivalences. -/
theorem projectiveCriterion_of_locallyTrivialCofibration
    (hc : cofibrations Source = projectiveCofibrations)
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences)
    (q : IsQuillenAdjunction (extensionLeftAdjunction T S f))
    (hT : T.IsModelCompatible) (hf : ∀ x y, trivialCofibrations V (f.map x y))
    (hreflect : ∀ ⦃F G : Target⦄ (g : F ⟶ G),
      diagramWeakEquivalences ((R).map g) → diagramWeakEquivalences g)
    (I : MorphismProperty A) [IsSmall.{w} I] (hI : I.rlp = trivialFibrations A)
    (hinj : ∃ M : ModelCategory Source, letI := M
      trivialCofibrations Source = componentwise (trivialCofibrations A)) :
    q.WeakEquivalenceCriterion := by
  intro F G _ _ g
  let k := ((extensionLeftAdjunction T S f).homEquiv F G).symm g
  have hF : projectiveCofibrations (initial.to F) :=
    hc ▸ (cofibration_iff (initial.to F)).1 inferInstance
  have hη : diagramWeakEquivalences ((η).app F) := by
    let hZ : IsInitial (⊥_ Source) := initialIsInitial
    obtain ⟨M, hM⟩ := hinj
    let := M
    exact extensionUnit_mem_of_projectiveInitialCofibration T S f hT hf hM I hI hZ _ hF
  have hg : g = (η).app F ≫ (R).map k := by
    exact (((extensionLeftAdjunction T S f).homEquiv F G).apply_symm_apply g).symm.trans
      ((extensionLeftAdjunction T S f).homEquiv_unit F G k)
  have : WeakEquivalence ((η).app F) := (weakEquivalence_iff _).2 (wc ▸ hη)
  change WeakEquivalence g ↔ WeakEquivalence k
  rw [hg, weakEquivalence_precomp_iff, weakEquivalence_iff, weakEquivalence_iff, wc, wd]
  exact ⟨hreflect k, restriction_mem_diagramWeakEquivalences f k⟩

end LocallyTrivialCofibration

section Reduction

variable [ModelCategory A]

omit [IsLocallyPresentable.{w} A] in
/-- The identity restriction on the common localization is an equivalence. -/
theorem localizedRestriction_id_isEquivalence :
    (localizedRestriction (A := A) (EnrichedFunctor.id V C)).IsEquivalence := by
  let W := diagramWeakEquivalences (V := V) (C := C) (A := A)
  let E := restriction A (EnrichedFunctor.id V C)
  let p (F : Source) : E.obj F ≅ F :=
    { hom := homOfOrdinaryComponents (F := E.obj F) (G := F) (fun _ ↦ 𝟙 _) (by
        intro x y
        erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
        exact Category.id_comp _)
      inv := homOfOrdinaryComponents (F := F) (G := E.obj F) (fun _ ↦ 𝟙 _) (by
        intro x y
        erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
        exact (Category.id_comp _).symm)
      hom_inv_id := ordinaryComponent_ext (fun _ ↦ by
        simp only [component_comp, component_homOfOrdinaryComponents, component_id]
        exact Category.comp_id _)
      inv_hom_id := ordinaryComponent_ext (fun _ ↦ by
        simp only [component_comp, component_homOfOrdinaryComponents, component_id]
        exact Category.comp_id _) }
  let e : restriction A (EnrichedFunctor.id V C) ≅ 𝟭 Source := by
    refine NatIso.ofComponents p (fun k ↦ ordinaryComponent_ext (fun x ↦ ?_))
    change component ((restriction A (EnrichedFunctor.id V C)).map k ≫ (p _).hom) x =
      component ((p _).hom ≫ k) x
    simp only [component_comp, restriction_map_component, p, component_homOfOrdinaryComponents]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let K := localizedRestriction (A := A) (EnrichedFunctor.id V C)
  let : Localization.Lifting W.Q W _ K :=
    ⟨localizedRestrictionComparison (A := A) (EnrichedFunctor.id V C)⟩
  let : Localization.Lifting W.Q W (W.Q ⋙ 𝟭 _) (𝟭 _) := ⟨Iso.refl _⟩
  let h := Localization.liftNatIso W.Q W (E ⋙ W.Q) (W.Q ⋙ 𝟭 _) K (𝟭 _)
    (isoWhiskerRight e W.Q ≪≫ W.Q.leftUnitor.symm ≪≫ W.Q.rightUnitor.symm)
  exact Functor.isEquivalence_of_iso h.symm

omit [IsLocallyPresentable.{w} A] in
/-- Two-out-of-three for the target enlargement in the printed proof. -/
theorem localizedRestriction_isEquivalence_of_postcomp {E : Type w} [EnrichedCategory V E]
    (g : EnrichedFunctor V D E)
    (hg : (localizedRestriction (A := A) g).IsEquivalence)
    (hfg : (localizedRestriction (A := A) (EnrichedFunctor.comp V f g)).IsEquivalence) :
    (localizedRestriction (A := A) f).IsEquivalence := by
  let e := localizedRestrictionCompIso (A := A) f g
  let : (localizedRestriction (A := A) g ⋙ localizedRestriction f).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (localizedRestriction (A := A) g) _

omit [IsLocallyPresentable.{w} A] in
/-- The section of the product projection and the graph map suffice for the
two-out-of-three argument on the literal restrictions. -/
theorem localizedRestriction_isEquivalence_of_section {E : Type w} [EnrichedCategory V E]
    (i : EnrichedFunctor V C E) (p : EnrichedFunctor V E D) (s : EnrichedFunctor V D E)
    (hfactor : EnrichedFunctor.comp V i p = f)
    (hsection : EnrichedFunctor.comp V s p = EnrichedFunctor.id V D)
    (hi : (localizedRestriction (A := A) i).IsEquivalence)
    (hs : (localizedRestriction (A := A) s).IsEquivalence) :
    (localizedRestriction (A := A) f).IsEquivalence := by
  have hid : (localizedRestriction (A := A) (EnrichedFunctor.comp V s p)).IsEquivalence := by
    rw [hsection]
    exact localizedRestriction_id_isEquivalence
  let e := localizedRestrictionCompIso (A := A) s p
  let : (localizedRestriction (A := A) p ⋙ localizedRestriction s).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  let : (localizedRestriction (A := A) p).IsEquivalence :=
    Functor.isEquivalence_of_comp_right (localizedRestriction (A := A) p) (localizedRestriction s)
  rw [← hfactor]
  exact Functor.isEquivalence_of_iso (localizedRestrictionCompIso (A := A) i p)

end Reduction

section OriginalModels

variable [ModelCategory V] [ModelCategory A]

/-- The unit and counit of the actual total derived adjunction are isomorphisms
whenever its original point-set criterion holds. -/
theorem derivedUnitCounit_isIso {B : Type*} {E : Type*} [Category* B] [Category* E]
    [ModelCategory B] [ModelCategory E] {L' : B ⥤ E} {R' : E ⥤ B}
    {a' : L' ⊣ R'} (q : IsQuillenAdjunction a') (hq : q.WeakEquivalenceCriterion) :
    IsIso q.derivedAdjunction.unit ∧ IsIso q.derivedAdjunction.counit := by
  let := q.left_isEquivalence_iff_criterion.2 hq
  exact ⟨inferInstance, inferInstance⟩

/-- The original projective and injective Quillen equivalences, with the
localized restrictions and derived units and counits of the two adjunctions. -/
def OriginalDiagramQuillenEquivalences : Prop :=
    (∃ (Pc : ModelCategory Source) (Pd : ModelCategory Target), letI := Pc; letI := Pd
      cofibrations Source = projectiveCofibrations ∧ cofibrations Target = projectiveCofibrations ∧
      fibrations Source = projectiveFibrations ∧ fibrations Target = projectiveFibrations ∧
      ∃ (wc : weakEquivalences Source = diagramWeakEquivalences)
        (wd : weakEquivalences Target = diagramWeakEquivalences),
      (modelLocalizedRestriction f wc wd).IsEquivalence ∧
      ∃ q : IsQuillenAdjunction (extensionLeftAdjunction T S f), q.WeakEquivalenceCriterion ∧
        IsIso q.derivedAdjunction.unit ∧ IsIso q.derivedAdjunction.counit ∧
        Nonempty (q.rightDerived ≅ modelLocalizedRestriction f wc wd)) ∧
    (∃ (Ic : ModelCategory Source) (Id : ModelCategory Target), letI := Ic; letI := Id
      cofibrations Source = injectiveCofibrations ∧ cofibrations Target = injectiveCofibrations ∧
      fibrations Source = injectiveFibrations ∧ fibrations Target = injectiveFibrations ∧
      ∃ (wc : weakEquivalences Source = diagramWeakEquivalences)
        (wd : weakEquivalences Target = diagramWeakEquivalences),
      (modelLocalizedRestriction f wc wd).IsEquivalence ∧
      ∃ q : IsQuillenAdjunction (extensionRightAdjunction T S f), q.WeakEquivalenceCriterion ∧
        IsIso q.derivedAdjunction.unit ∧ IsIso q.derivedAdjunction.counit ∧
        Nonempty (q.leftDerived ≅ modelLocalizedRestriction f wc wd))

include T S in
/-- Equivalence of the common localized restriction gives both original Quillen
equivalences with their native diagram model classes. -/
theorem exists_originalDiagramQuillenEquivalences_of_localizedRestriction
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (he : (localizedRestriction (A := A) f).IsEquivalence) :
    OriginalDiagramQuillenEquivalences T S f := by
  obtain ⟨Pc, Ic, _, _, _, _, _, ⟨cc, wc, fc, _, _⟩, ⟨ic, vc, jc, _, _⟩⟩ :=
    exists_enrichedDiagramModelStructures (C := C) T S hV hT I J hI hJ
  obtain ⟨Pd, Id, _, _, _, _, _, ⟨cd, wd, fd, _, _⟩, ⟨id, vd, jd, _, _⟩⟩ :=
    exists_enrichedDiagramModelStructures (C := D) T S hV hT I J hI hJ
  constructor
  · let := Pc
    let := Pd
    let q := extensionLeft_isQuillen_projective T S f fc fd wc wd
    have hq := ((projective_injective_criterion_iff T S f wc wd).1 q).2 he
    obtain ⟨hu, hv⟩ := derivedUnitCounit_isIso q hq
    exact ⟨Pc, Pd, cc, cd, fc, fd, wc, wd, (modelLocalizedRestriction_isEquivalence_iff f wc wd).2 he,
      q, hq, hu, hv, ⟨projectiveRightDerivedIso T S f wc wd q⟩⟩
  · let := Ic
    let := Id
    let q := extensionRight_isQuillen_injective T S f ic id vc vd
    have hq := ((projective_injective_criterion_iff T S f vc vd).2 q).2 he
    obtain ⟨hu, hv⟩ := derivedUnitCounit_isIso q hq
    exact ⟨Ic, Id, ic, id, jc, jd, vc, vd, (modelLocalizedRestriction_isEquivalence_iff f vc vd).2 he,
      q, hq, hu, hv, ⟨injectiveLeftDerivedIso T S f vc vd q⟩⟩

end OriginalModels

end HigherToposTheory.EnrichedFunctorCategory
