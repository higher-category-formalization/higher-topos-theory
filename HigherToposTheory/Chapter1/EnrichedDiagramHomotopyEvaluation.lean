module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenEquivalence
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Homotopy-category evaluation of enriched diagrams

The pointwise weak equivalence test in HTT Proposition A.3.3.8.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v w a h

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

local notation "Qv" => (weakEquivalences V).Q
local notation "Qa" => (weakEquivalences A).Q

include S in
private theorem tensorParameterIsQuillen (ht : T.IsModelCompatible) (U : A) [IsCofibrant U] :
    IsQuillenAdjunction (T.tensorParameterAdjunction U) := by
  let (K : V) : (T.tensorBifunctor.flip.obj K).IsLeftAdjoint :=
    (EnrichedCotensors.tensorCotensorAdjunction S T K).isLeftAdjoint
  let u := initial.to U
  have hu : cofibrations A u := (cofibration_iff u).1 inferInstance
  constructor
  · intro K L j hj
    exact (ht u j (Functor.PushoutObjObj.ofIsInitialLeft _ _ _ initialIsInitial) hu hj).1
  · intro K L j hj
    have H := ht u j (Functor.PushoutObjObj.ofIsInitialLeft _ _ _ initialIsInitial) hu hj.1
    exact ⟨H.1, H.2 (Or.inr hj.2)⟩

private def unitTensorIso (U : A) : T.tensor U (𝟙_ V) ≅ U := by
  let e (Y : A) := (T.homEquiv U (𝟙_ V) Y).trans (eHomEquiv V).symm
  let h : coyoneda.obj (op (T.tensor U (𝟙_ V))) ≅ coyoneda.obj (op U) :=
    NatIso.ofComponents (fun Y ↦ (e Y).toIso) (by
      intro Y Z g
      apply ConcreteCategory.hom_ext
      intro f
      change e Z (f ≫ g) = e Y f ≫ g
      apply (eHomEquiv V).injective
      simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, T.homEquiv_naturality]
      change (T.homEquiv U (𝟙_ V) Y) f ≫ eHomWhiskerLeft V U g = _
      rw [eHomEquiv_comp, Equiv.apply_symm_apply, tensorHom_def, Category.assoc,
        eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, unitors_inv_equal])
  exact (Coyoneda.fullyFaithful.preimageIso h).symm.unop

include S in
/-- Weak equivalences between fibrant objects are detected by the points in the
localized enriched homs from all cofibrant coefficient objects. -/
theorem weakEquivalence_of_bijective_localized_enrichedHom
    (ht : T.IsModelCompatible) (hunit : IsCofibrant (𝟙_ V))
    {X Y : A} [IsFibrant X] [IsFibrant Y] (g : X ⟶ Y)
    (hg : ∀ (U : A) [IsCofibrant U], Function.Bijective
      (fun k : (Qv).obj (𝟙_ V) ⟶ (Qv).obj (U ⟶[V] X) ↦ k ≫ (Qv).map (eHomWhiskerLeft V U g))) :
    WeakEquivalence g := by
  have test (U : A) [IsCofibrant U] :
      Function.Bijective (fun k : (Qa).obj U ⟶ (Qa).obj X ↦ k ≫ (Qa).map g) := by
    let q := tensorParameterIsQuillen T S ht U
    let e := ((Qa).mapIso (unitTensorIso T U)).symm ≪≫
      (asIso (q.leftComparison.app (𝟙_ V))).symm
    let r (Z : A) [IsFibrant Z] :
        (Qv).obj (U ⟶[V] Z) ≅ q.rightDerived.obj ((Qa).obj Z) :=
      asIso (q.rightComparison.app Z)
    let toPoint (Z : A) [IsFibrant Z] :
        ((Qa).obj U ⟶ (Qa).obj Z) ≃ ((Qv).obj (𝟙_ V) ⟶ (Qv).obj (U ⟶[V] Z)) :=
      ((Iso.homCongr e (Iso.refl _)).trans (q.derivedAdjunction.homEquiv _ _)).trans
        (Iso.homCongr (Iso.refl _) (r Z).symm)
    have hn (k : (Qa).obj U ⟶ (Qa).obj X) :
        toPoint Y (k ≫ (Qa).map g) = toPoint X k ≫ (Qv).map (eHomWhiskerLeft V U g) := by
      simp only [toPoint, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
        Iso.symm_hom, Category.id_comp, Category.comp_id]
      have hcomp := q.rightComparison.naturality g
      change (Qv).map (eHomWhiskerLeft V U g) ≫ (r Y).hom =
        (r X).hom ≫ q.rightDerived.map ((Qa).map g) at hcomp
      erw [← Category.assoc e.inv k,
        q.derivedAdjunction.homEquiv_naturality_right]
      apply (cancel_mono (r Y).hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomp, Iso.inv_hom_id_assoc]
      rfl
    have hb := (toPoint Y).symm.bijective.comp ((hg U).comp (toPoint X).bijective)
    simpa only [Function.comp_def, ← hn, Equiv.symm_apply_apply] using hb
  apply (weakEquivalence_iff_localization_isIso g).2
  apply isIso_of_yoneda_map_bijective
  intro Z
  let U := (Qa).objPreimage Z
  let p := CofibrantObject.HoCat.pResolutionObj U
  let : IsIso ((Qa).map p) := Localization.inverts Qa _ p (mem_weakEquivalences p)
  let e := asIso ((Qa).map p) ≪≫ (Qa).objObjPreimageIso Z
  let eX := Iso.homCongr e.symm (Iso.refl ((Qa).obj X))
  let eY := Iso.homCongr e (Iso.refl ((Qa).obj Y))
  have H := eY.bijective.comp ((test _).comp eX.bijective)
  simpa only [Function.comp_def, eX, eY, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc] using H

section BaseChange

variable {B : Type w} [EnrichedCategory V B]
  {W : Type*} [Category* W] [MonoidalCategory W] (L : V ⥤ W) [L.LaxMonoidal]

local notation "Underlying" => ForgetEnrichment W (TransportEnrichment L A)

/-- Change the enrichment on an original diagram by a lax monoidal functor, retaining
its indexing and coefficient objects in their respective universes. -/
def transportDiagram (F : EnrichedFunctorCategory V B A) :
    EnrichedFunctor W (TransportEnrichment L B) (TransportEnrichment L A) where
  obj := F.toEnrichedFunctor.obj
  map x y := L.map (F.toEnrichedFunctor.map x y)
  map_id x := by
    change (ε L ≫ L.map (eId V (C := B) x)) ≫ L.map (F.toEnrichedFunctor.map x x) =
      ε L ≫ L.map (eId V (F.toEnrichedFunctor.obj x))
    rw [Category.assoc, ← L.map_comp, EnrichedFunctor.map_id]
  map_comp x y z := by
    change (μ L _ _ ≫ L.map (eComp V (C := B) x y z)) ≫ L.map (F.toEnrichedFunctor.map x z) =
      (L.map (F.toEnrichedFunctor.map x y) ⊗ₘ L.map (F.toEnrichedFunctor.map y z)) ≫
        μ L _ _ ≫ L.map (eComp V (F.toEnrichedFunctor.obj x) _ _)
    rw [Category.assoc, ← L.map_comp, EnrichedFunctor.map_comp, L.map_comp, μ_natural_assoc]

private def transportComponent {X Y : A} (g : X ⟶ Y) :
    (ForgetEnrichment.of W X : Underlying) ⟶ ForgetEnrichment.of W Y :=
  ForgetEnrichment.homOf W (ε L ≫ L.map (eHomEquiv V g))

omit [ModelCategory V] [ModelCategory A] in
private theorem point_comp_whiskerLeft {K : Type*} [EnrichedCategory W K]
    {X Y Z : ForgetEnrichment W K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ForgetEnrichment.homTo W (f ≫ g) =
      ForgetEnrichment.homTo W f ≫ eHomWhiskerLeft W X g := by
  erw [ForgetEnrichment.homTo_comp, Category.assoc, eHomWhiskerLeft, tensorHom_def,
    Category.assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal]
  rfl

omit [ModelCategory V] [ModelCategory A] in
private theorem point_comp_whiskerRight {K : Type*} [EnrichedCategory W K]
    {X Y Z : ForgetEnrichment W K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ForgetEnrichment.homTo W (f ≫ g) =
      ForgetEnrichment.homTo W g ≫ eHomWhiskerRight W f Z := by
  erw [ForgetEnrichment.homTo_comp, Category.assoc, eHomWhiskerRight, tensorHom_def',
    Category.assoc, leftUnitor_inv_naturality_assoc]
  rfl

omit [ModelCategory V] [ModelCategory A] in
private theorem whiskerLeft_transport (X : A) {Y Z : A} (g : Y ⟶ Z) :
    eHomWhiskerLeft W (ForgetEnrichment.of W X : Underlying) (transportComponent L g) =
      L.map (eHomWhiskerLeft V X g) := by
  change (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo W (transportComponent L g) ≫
      μ L (X ⟶[V] Y) (Y ⟶[V] Z) ≫ L.map (eComp V X Y Z) =
    L.map ((ρ_ (X ⟶[V] Y)).inv ≫ (X ⟶[V] Y) ◁ eHomEquiv V g ≫ eComp V X Y Z)
  rw [transportComponent, ForgetEnrichment.homTo_homOf, whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, right_unitality_inv_assoc, ← L.map_comp, ← L.map_comp]

omit [ModelCategory V] [ModelCategory A] in
private theorem whiskerRight_transport {X Y : A} (g : X ⟶ Y) (Z : A) :
    eHomWhiskerRight W (transportComponent L g) (ForgetEnrichment.of W Z : Underlying) =
      L.map (eHomWhiskerRight V g Z) := by
  change (λ_ _).inv ≫ ForgetEnrichment.homTo W (transportComponent L g) ▷ _ ≫
      μ L (X ⟶[V] Y) (Y ⟶[V] Z) ≫ L.map (eComp V X Y Z) =
    L.map ((λ_ (Y ⟶[V] Z)).inv ≫ eHomEquiv V g ▷ (Y ⟶[V] Z) ≫ eComp V X Y Z)
  rw [transportComponent, ForgetEnrichment.homTo_homOf, comp_whiskerRight, Category.assoc,
    μ_natural_left_assoc, left_unitality_inv_assoc, ← L.map_comp, ← L.map_comp]

private def transportTransformation {F G : EnrichedFunctorCategory V B A} (g : F ⟶ G) :
    (transportDiagram L F).forget ⟶ (transportDiagram L G).forget where
  app x := transportComponent (A := A) L
    (component g (ForgetEnrichment.to (C := TransportEnrichment L B) W x))
  naturality {x y} k := by
    refine (ForgetEnrichment.homOf_homTo W _).symm.trans
      ((congrArg (ForgetEnrichment.homOf W) ?_).trans (ForgetEnrichment.homOf_homTo W _))
    rw [point_comp_whiskerLeft, point_comp_whiskerRight (transportComponent L _),
      EnrichedFunctor.forget_map, EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_homOf]
    have hn := congrArg L.map (component_naturality g
      (ForgetEnrichment.to (C := TransportEnrichment L B) W x)
      (ForgetEnrichment.to (C := TransportEnrichment L B) W y))
    rw [L.map_comp, L.map_comp, ← whiskerLeft_transport L, ← whiskerRight_transport L] at hn
    erw [Category.assoc, Category.assoc]
    exact congrArg (ForgetEnrichment.homTo W k ≫ ·) hn

end BaseChange

section Reflection

variable {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [((weakEquivalences V)).IsMonoidal]
  (f : EnrichedFunctor V C D)

local notation "B" => EnrichedModel.homotopyBase V
local notation "HoV" => LocalizedMonoidal (Qv) (weakEquivalences V) (Iso.refl _)
local notation "HoD" => ForgetEnrichment HoV (TransportEnrichment (B) D)
local notation "HoA" => ForgetEnrichment HoV (TransportEnrichment (B) A)
local notation "Diagrams" => EnrichedFunctorCategory V D A

/-- Essential surjectivity on the underlying category after the monoidal localization
of the enriching category. This is the object clause of HTT A.3.2.1. -/
@[expose] def HomotopyEssSurj : Prop :=
  ∀ y : D, ∃ x : C, Nonempty
    ((ForgetEnrichment.of HoV (f.obj x) : HoD) ≅ ForgetEnrichment.of HoV y)

omit [ModelCategory A] in
private theorem postcomp_transportComponent (U : A) {X Y : A} (g : X ⟶ Y)
    (k : (ForgetEnrichment.of HoV U : HoA) ⟶ ForgetEnrichment.of HoV X) :
    ForgetEnrichment.homTo HoV (k ≫ transportComponent (B) g) =
      ForgetEnrichment.homTo HoV k ≫ (Qv).map (eHomWhiskerLeft V U g) := by
  exact (point_comp_whiskerLeft k (transportComponent (B) g)).trans
    (congrArg (ForgetEnrichment.homTo HoV k ≫ ·) (whiskerLeft_transport (B) U g))

include T S in
private theorem component_weakEquivalence_of_fibrant_values
    (ht : T.IsModelCompatible) (hu : IsCofibrant (𝟙_ V))
    (hf : HomotopyEssSurj f)
    {F G : Diagrams} (g : F ⟶ G)
    [∀ y : D, IsFibrant (F.toEnrichedFunctor.obj y)]
    [∀ y : D, IsFibrant (G.toEnrichedFunctor.obj y)]
    (hg : ∀ x : C, WeakEquivalence (component g (f.obj x))) (y : D) :
    WeakEquivalence (component g y) := by
  apply weakEquivalence_of_bijective_localized_enrichedHom T S ht hu
  intro U _
  let N := transportTransformation (B) g
  let P := coyoneda.obj (op (ForgetEnrichment.of HoV U : HoA))
  let α := Functor.whiskerRight N P
  have app_eq (z : D) :
      (fun k ↦ (α.app (ForgetEnrichment.of HoV z : HoD)) k) =
        (fun k : (Qv).obj (𝟙_ V) ⟶ (Qv).obj (U ⟶[V] F.toEnrichedFunctor.obj z) ↦
          k ≫ (Qv).map (eHomWhiskerLeft V U (component g z))) := by
    funext k
    exact postcomp_transportComponent U (component g z) k
  obtain ⟨x, ⟨e⟩⟩ := hf y
  have h₁ : IsIso (α.app (ForgetEnrichment.of HoV (f.obj x) : HoD)) := by
    have := hg x
    let q := tensorParameterIsQuillen T S ht U
    have hw := q.map_fibrant_weakEquivalence (component g (f.obj x))
    have : IsIso ((Qv).map (eHomWhiskerLeft V U (component g (f.obj x)))) :=
      Localization.inverts (Qv) _ _ ((weakEquivalence_iff _).1 hw)
    apply (CategoryTheory.isIso_iff_bijective _).2
    let m := (Qv).map (eHomWhiskerLeft V U (component g (f.obj x)))
    let H :
        ((Qv).obj (𝟙_ V) ⟶ (Qv).obj (U ⟶[V] F.toEnrichedFunctor.obj (f.obj x))) ≃
          ((Qv).obj (𝟙_ V) ⟶ (Qv).obj (U ⟶[V] G.toEnrichedFunctor.obj (f.obj x))) :=
      Iso.homCongr (Iso.refl _) (asIso m)
    have hp : Function.Bijective (fun k : (Qv).obj (𝟙_ V) ⟶
        (Qv).obj (U ⟶[V] F.toEnrichedFunctor.obj (f.obj x)) ↦
          k ≫ m) := by
      have hh : (H : _ → _) = (fun k ↦ k ≫ m) := by
        funext k
        change 𝟙 _ ≫ k ≫ m = _
        exact Category.id_comp _
      rw [← hh]
      exact H.bijective
    change Function.Bijective (fun k ↦ (α.app (ForgetEnrichment.of HoV (f.obj x) : HoD)) k)
    exact Eq.mpr (congrArg Function.Bijective (app_eq (f.obj x))) hp
  have h₂ := (NatTrans.isIso_app_iff_of_iso α e).1 h₁
  rw [← app_eq y]
  exact (CategoryTheory.isIso_iff_bijective _).1 h₂

variable [ModelCategory (EnrichedFunctorCategory V D A)]

include T S in
/-- Essential surjectivity in the enriched homotopy category makes literal restriction
reflect the weak equivalences of the original projective diagram model. -/
theorem restriction_reflects_diagramWeakEquivalences
    (ht : T.IsModelCompatible) (hu : IsCofibrant (𝟙_ V)) (hf : HomotopyEssSurj f)
    (hFib : fibrations Diagrams = projectiveFibrations)
    (hW : weakEquivalences Diagrams = diagramWeakEquivalences)
    {F G : Diagrams} (g : F ⟶ G) (hg : diagramWeakEquivalences ((restriction A f).map g)) :
    diagramWeakEquivalences g := by
  let r := FibrantObject.HoCat.resolutionMap g
  have pointFibrant (H : Diagrams) [IsFibrant H] (y : D) :
      IsFibrant (H.toEnrichedFunctor.obj y) := by
    let E : Diagrams ⥤ A := evaluation y
    let : E.IsRightAdjoint := (T.freeEvaluationAdjunction y).isRightAdjoint
    have hp : fibrations Diagrams (terminal.from H) := (fibration_iff _).1 inferInstance
    rw [hFib] at hp
    let : Fibration (E.map (terminal.from H)) := (fibration_iff _).2 (hp y)
    exact (isFibrant_iff_of_isTerminal (E.map (terminal.from H))
      (terminalIsTerminal.isTerminalObj E _)).2 inferInstance
  let (y : D) : IsFibrant ((FibrantObject.HoCat.resolutionObj F).toEnrichedFunctor.obj y) :=
    pointFibrant _ y
  let (y : D) : IsFibrant ((FibrantObject.HoCat.resolutionObj G).toEnrichedFunctor.obj y) :=
    pointFibrant _ y
  have hi (H : Diagrams) : diagramWeakEquivalences (FibrantObject.HoCat.iResolutionObj H) :=
    hW ▸ mem_weakEquivalences _
  have same (y : D) : WeakEquivalence (component r y) ↔ WeakEquivalence (component g y) := by
    have hF : WeakEquivalence (component (FibrantObject.HoCat.iResolutionObj F) y) :=
      (weakEquivalence_iff _).2 (hi F y)
    have hG : WeakEquivalence (component (FibrantObject.HoCat.iResolutionObj G) y) :=
      (weakEquivalence_iff _).2 (hi G y)
    have h := congrArg (fun k ↦ component k y) (FibrantObject.HoCat.resolutionMap_fac g)
    simp only [component_comp] at h
    rw [← weakEquivalence_precomp_iff (component (FibrantObject.HoCat.iResolutionObj F) y),
      show component (FibrantObject.HoCat.iResolutionObj F) y ≫ component r y = _ from h,
      weakEquivalence_postcomp_iff]
  intro y
  apply (weakEquivalence_iff _).1
  apply (same y).1
  exact component_weakEquivalence_of_fibrant_values T S f ht hu hf r (fun x ↦ (same (f.obj x)).2
    ((weakEquivalence_iff _).2 (by simpa only [restriction_map_component] using hg x))) y

end Reflection

section LocalEquivalence

variable {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [(weakEquivalences V).IsMonoidal] [IsLocallyPresentable.{w} A]
  (f : EnrichedFunctor V C D)
  (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]

include T S in
/-- The local-cofibration case of HTT A.3.3.8 on the literal restriction.
The diagram model structures come from the original projective and injective
constructions. -/
theorem localizedRestriction_isEquivalence_of_locallyTrivialCofibration
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (hf : HomotopyEssSurj f) (hloc : ∀ x y, trivialCofibrations V (f.map x y)) :
    (localizedRestriction (A := A) f).IsEquivalence := by
  obtain ⟨Pc, Ic, _, _, _, _, _, ⟨hc, wc, fc, _, _⟩, ⟨ci, wi, _, _, _⟩⟩ :=
    exists_enrichedDiagramModelStructures (C := C) T S hV hT I J hI hJ
  obtain ⟨Pd, _, _, wd, fd, _, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := D) T S hV hT I J hI hJ
  let := Pc
  let := Pd
  let q := extensionLeft_isQuillen_projective T S f fc fd wc wd
  apply ((projective_injective_criterion_iff T S f wc wd).1 q).1
  apply projectiveCriterion_of_locallyTrivialCofibration T S f hc wc wd q hT hloc
    (fun {_ _} g h ↦ restriction_reflects_diagramWeakEquivalences T S f hT (hV _) hf fd wd g h) I hI
  refine ⟨Ic, ?_⟩
  let := Ic
  rw [trivialCofibrations, ci, wi, ← componentwise_inf]
  rfl

end LocalEquivalence

end HigherToposTheory.EnrichedFunctorCategory
