module

public import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations
import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter1.KanModelStructure
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Bergner fibrations over arbitrary targets

[HTT Remark A.3.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=883),
April 2017, printed p. 865. See [Bergner, Theorem 1.1](https://arxiv.org/abs/math/0406507).

For equivalence lifting, extend the given edge to the Book's walking isomorphism cylinder
in the locally Kan replacement. Pull back a fibration replacement of the extension.
Right properness on the mapping simplicial sets gives an interval over the original target.

Conversely, apply the fibrant-target theorem after applying `Ex∞` to the mapping objects.
The comparison into the pullback of the resulting fibration is surjective on objects
and a weak equivalence on homs. The fixed-object lifting lemma then gives the required
lift into the original source.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory HomotopicalAlgebra
open MorphismProperty SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.JoyalBergner
namespace HigherToposTheory.EnrichedModel

noncomputable section

universe u

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
attribute [local instance] preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset
set_option backward.isDefEq.respectTransparency false

open FilteredEnrichedColimits
open scoped Simplicial
open LeanFormalizations.Quasicategories.SimplicialComponents

private abbrev SC := SmallSimplicialCategory.{u}

private theorem hom_isPullback {P A B D : SC.{u}} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (h : IsPullback a b f g) (x y : P) :
    IsPullback (a.map x y) (b.map x y)
      (mapHom f rfl rfl)
      (mapHom g (congrArg (fun k : P ⟶ D ↦ k.obj x) h.w.symm)
        (congrArg (fun k : P ⟶ D ↦ k.obj y) h.w.symm)) := by
  let e := ULiftHomULiftCategory.equiv.{u, u} WalkingCospan
  let c : Cone (cospan f g) := PullbackCone.mk a b h.w
  let c' := c.whisker e.inverse
  let H := originalHomCone (V := SSet.{u}) c' x y
  let H' := H.whisker e.functor
  let d := diagramIsoCospan (e.functor ⋙ limitHomDiagram _ (coneObject c' x) (coneObject c' y))
  let K := (Cone.postcompose d.hom).obj H'
  have hH := originalHomConeIsLimit (V := SSet.{u}) (c := c')
    (h.isLimit.whiskerEquivalence e.symm) x y
  have hK : IsLimit K := (IsLimit.postcomposeHomEquiv d H').symm
    (hH.whiskerEquivalence e)
  have h₁ : K.π.app WalkingCospan.left = a.map x y :=
    Category.comp_id _
  have h₂ : K.π.app WalkingCospan.right = b.map x y :=
    Category.comp_id _
  have w₁ := K.w WalkingCospan.Hom.inl
  have w₂ := K.w WalkingCospan.Hom.inr
  rw [h₁] at w₁
  rw [h₂] at w₂
  refine ⟨⟨w₁.trans w₂.symm⟩, ⟨?_⟩⟩
  refine IsLimit.ofIsoLimit hK (WalkingCospan.ext (Iso.refl _) ?_ ?_)
  · exact h₁.trans (Category.id_comp _).symm
  · exact h₂.trans (Category.id_comp _).symm

private local instance : HasLimitsOfShape WalkingCospan SC.{u} := by
  let e := ULiftHomULiftCategory.equiv.{u, u} WalkingCospan
  let := hasLimitsOfShape_enrichedCat (V := SSet.{u}) (J := ULiftHom.{u} (ULift.{u} WalkingCospan))
  exact hasLimitsOfShape_of_equivalence e.symm

private theorem pullback_fst_weakEquivalence_on_homs {A B D : SC.{u}}
    (p : A ⟶ D) (r : B ⟶ D) (hp : HasHomFibrations p)
    (hr : ∀ x y, WeakEquivalence (r.map x y)) (x y : (pullback (C := SC.{u}) p r).α) :
    WeakEquivalence ((pullback.fst p r).map x y) := by
  have h := (hom_isPullback (IsPullback.of_hasPullback p r) x y).flip
  rw [mapHom_rfl] at h
  apply (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper h (hp _ _)
  unfold mapHom castHom
  let := hr ((pullback.snd p r).obj x) ((pullback.snd p r).obj y)
  infer_instance

private theorem pullback_obj_ext {A B D : SC.{u}} (p : A ⟶ D) (r : B ⟶ D)
    {x y : (pullback (C := SC.{u}) p r).α}
    (h₁ : (pullback.fst p r).obj x = (pullback.fst p r).obj y)
    (h₂ : (pullback.snd p r).obj x = (pullback.snd p r).obj y) : x = y := by
  have h : selectObject SSet.{u} x = selectObject SSet.{u} y := by
    apply pullback.hom_ext
    · rw [selectObject_comp, selectObject_comp, h₁]
    · rw [selectObject_comp, selectObject_comp, h₂]
  exact congrArg (fun k : point SSet.{u} ⟶ pullback p r ↦ k.obj PUnit.unit) h

private theorem pullback_fst_surjective {A B D : SC.{u}} (p : A ⟶ D) (r : B ⟶ D)
    (hr : Function.Surjective r.obj) : Function.Surjective (pullback.fst p r).obj := by
  intro x
  obtain ⟨y, hy⟩ := hr (p.obj x)
  let k := pullback.lift (selectObject SSet.{u} x) (selectObject SSet.{u} y)
    (by rw [selectObject_comp, selectObject_comp, hy])
  exact ⟨k.obj PUnit.unit, congrArg (fun t : point SSet.{u} ⟶ A ↦ t.obj PUnit.unit)
    (pullback.lift_fst ..)⟩

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts in
private def exInfinityEnrichment : SC.{u} ⥤ SC.{u} := changeBase exInfinity

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts in
private def exInfinityEnrichmentUnit : 𝟭 SC.{u} ⟶ exInfinityEnrichment where
  app A :=
    { obj := id
      map := fun x y ↦ exInfinityUnit.app (x ⟶[SSet.{u}] y)
      map_id x := by
        have h := NatTrans.IsMonoidal.unit (τ := exInfinityUnit)
        change eId SSet.{u} x ≫ exInfinityUnit.app _ =
          Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map (eId SSet.{u} x)
        rw [← h, Functor.LaxMonoidal.id_ε, Category.id_comp]
        exact exInfinityUnit.naturality (eId SSet.{u} x)
      map_comp x y z := by
        have h := NatTrans.IsMonoidal.tensor (τ := exInfinityUnit)
          (X := x ⟶[SSet.{u}] y) (Y := y ⟶[SSet.{u}] z)
        change eComp SSet.{u} x y z ≫ exInfinityUnit.app _ =
          (_ ⊗ₘ _) ≫ Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (eComp SSet.{u} x y z)
        rw [← Category.assoc, ← h, Functor.LaxMonoidal.id_μ, Category.id_comp]
        exact exInfinityUnit.naturality (eComp SSet.{u} x y z) }
  naturality A B F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    change (F.map x y ≫ exInfinityUnit.app _) ≫ 𝟙 _ =
      exInfinityUnit.app _ ≫ exInfinity.map (F.map x y)
    rw [Category.comp_id]
    exact exInfinityUnit.naturality (F.map x y)

private theorem exInfinityEnrichmentUnit_hom_weakEquivalence (A : SC.{u}) (x y : A) :
    WeakEquivalence ((exInfinityEnrichmentUnit.app A).map x y) :=
  (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (isIso_toKanHomotopyCategory_map_exInfinityUnit _))

private abbrev kanExcellent := isExcellentModelCategory_kan.{u}

-- Use the excellent model over Kan–Quillen simplicial sets. Its classes are the Bergner classes.
private local instance : ModelCategory SC.{u} := kanExcellent.enrichedModel

private theorem cofibrations_eq_bergner :
    cofibrations SC.{u} = weakSaturation.{u} bergnerGenerators := by
  rw [kanExcellent.enrichedModel_cofibrations, enrichedCofibrations_kan]
  let := isLocallyPresentable_smallSimplicialCategory.{u}
  exact (weakSaturation_eq_llp_rlp_of_isLocallyPresentable _).symm

private theorem weakEquivalences_eq_bergner :
    weakEquivalences SC.{u} = bergnerWeakEquivalences :=
  kanExcellent.enrichedModel_weakEquivalences.trans enrichedWeakEquivalences_kan

private theorem exInfinityEnrichment_isFibrant (A : SC.{u}) :
    IsFibrant (exInfinityEnrichment.obj A) :=
  kanExcellent.isFibrant_of_isLocallyFibrant _ fun _ _ ↦ kanComplex_exInfinity _

private abbrev sourcePoint : point.{u} SSet.{u} ⟶ walkingArrow (𝟙_ SSet.{u}) :=
  selectObject SSet.{u} WalkingArrow.Obj.source

/-- An equivalence in an arbitrary simplicial category factors through a simplicial category
whose source inclusion is a Bergner trivial cofibration. -/
private theorem exists_bergnerEquivalenceInterval {D : SC.{u}} (f : walkingArrow (𝟙_ SSet.{u}) ⟶ D)
    (hf : IsIso (localizedClassifiedEdge f)) :
    ∃ (H : SC.{u}) (j : walkingArrow (𝟙_ SSet.{u}) ⟶ H) (k : H ⟶ D),
      trivialCofibrations SC.{u} (sourcePoint ≫ j) ∧
        IsIso (localizedClassifiedEdge j) ∧ j ≫ k = f := by
  let r := exInfinityEnrichmentUnit.app D
  let : WeakEquivalence r := (weakEquivalence_iff _).2 (by
    rw [kanExcellent.enrichedModel_weakEquivalences]
    exact enrichedWeakEquivalences_of_surjective SSet.{u} r Function.surjective_id
      (exInfinityEnrichmentUnit_hom_weakEquivalence D))
  let : IsFibrant (exInfinityEnrichment.obj D) := exInfinityEnrichment_isFibrant D
  let hW := kanExcellent.enrichedModel_weakEquivalences
  let q := factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism SSet.{u})
  let : Cofibration q.i := (cofibration_iff _).2 q.hi
  let : WeakEquivalence q.p := (weakEquivalence_iff _).2 q.hp.2
  let : IsCofibrant (𝟙_ SSet.{u}) := kanExcellent.allCofibrant _
  let : IsCofibrant (point.{u} SSet.{u}) := by
    let : IsLocallyPresentable.{u} SSet.{u} := kanExcellent.isLocallyPresentable
    obtain ⟨I, S, T, i, _, _, hI, _⟩ := kanExcellent.exists_generators
    exact isCofibrant_point
      (kanExcellent.enrichedModel_cofibrations.trans
        (weakSaturation_eq_enrichedCofibrations i hI).symm)
  let cyl := walkingCylinder hW q.i q.p
  let : cyl.IsGood := walkingCylinder_isGood hW q.i q.p kanExcellent.enrichedModel_cofibrations
  have hs : IsIso (localizedClassifiedEdge (f ≫ r)) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f r).2 hf
  obtain ⟨g, hg⟩ := (kanExcellent.isEnrichedEquivalence_iff_exists_extension q.i q.p q.fac
    (f ≫ r)).1 hs
  let t := factorizationData (trivialCofibrations _) (fibrations _) g
  let : WeakEquivalence t.i := ((mem_trivialCofibrations_iff _).1 t.hi).2
  let : Fibration t.p := (fibration_iff _).2 t.hp
  let H₀ := pullback t.p r
  let a : walkingArrow (𝟙_ SSet.{u}) ⟶ H₀ :=
    pullback.lift (q.i ≫ t.i) f (by rw [Category.assoc, t.fac, hg])
  let b : H₀ ⟶ _ := pullback.fst t.p r
  let : WeakEquivalence b := (weakEquivalence_iff _).2 (by
    rw [hW]
    exact enrichedWeakEquivalences_of_surjective SSet.{u} b
      (pullback_fst_surjective t.p r Function.surjective_id)
      (pullback_fst_weakEquivalence_on_homs t.p r
        (hasHomFibrations_of_bergner_fibration cofibrations_eq_bergner weakEquivalences_eq_bergner t.p)
          (exInfinityEnrichmentUnit_hom_weakEquivalence D)))
  have hfac : a ≫ b = q.i ≫ t.i := pullback.lift_fst ..
  have h₀ : WeakEquivalence (sourcePoint ≫ a) := by
    have hEnd : WeakEquivalence (sourcePoint ≫ q.i) := inferInstanceAs (WeakEquivalence cyl.i₀)
    exact weakEquivalence_of_postcomp_of_fac (g := b) (by rw [Category.assoc, hfac, ← Category.assoc])
  let d := factorizationData (cofibrations _) (trivialFibrations _) (sourcePoint ≫ a)
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : Fibration d.p := (fibration_iff _).2 d.hp.1
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have hSource : Cofibration sourcePoint := by
    have hEnds : Cofibration (coprod.desc sourcePoint
        (selectObject SSet.{u} (show walkingArrow (𝟙_ SSet.{u}) from WalkingArrow.Obj.target))) :=
      (cofibration_iff _).2 (kanExcellent.enrichedModel_cofibrations.symm ▸
        enrichedCofibrations_endpoints)
    rw [← coprod.inl_desc sourcePoint
      (selectObject SSet.{u} (show walkingArrow (𝟙_ SSet.{u}) from WalkingArrow.Obj.target))]
    infer_instance
  let s : CommSq d.i sourcePoint d.p a := ⟨d.fac⟩
  let j := s.lift
  refine ⟨_, j, d.p ≫ pullback.snd t.p r, ?_, ?_, ?_⟩
  · rw [s.fac_left]
    exact (mem_trivialCofibrations_iff _).2 ⟨inferInstance, weakEquivalence_of_postcomp_of_fac d.fac⟩
  · apply (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW j d.p).1
    rw [s.fac_right]
    apply (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW a b).1
    rw [hfac]
    apply (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW q.i t.i).2
    apply (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW q.i q.p).1
    rw [q.fac]
    exact isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  · rw [← Category.assoc, s.fac_right]
    exact pullback.lift_snd ..

private theorem equivalenceLifts_of_fibration {A B : SC.{u}} (P : A ⟶ B) [Fibration P] :
    HasEquivalenceLifts (homotopyBase SSet.{u}) P := by
  intro x y f hf
  let c := WalkingArrow.desc (𝟙_ SSet.{u}) (P.obj x) y f
  have lift : ∃ l : walkingArrow (𝟙_ SSet.{u}) ⟶ A,
      l.obj .source = x ∧ l ≫ P = c ∧ IsIso (localizedClassifiedEdge l) := by
    obtain ⟨H, j, k, hj, he, hk⟩ := exists_bergnerEquivalenceInterval c hf
    let : Cofibration (sourcePoint ≫ j) := ((mem_trivialCofibrations_iff _).1 hj).1
    let : WeakEquivalence (sourcePoint ≫ j) := ((mem_trivialCofibrations_iff _).1 hj).2
    let s : CommSq (selectObject SSet.{u} x) (sourcePoint ≫ j) P k := ⟨by
      rw [Category.assoc, hk, selectObject_comp, selectObject_comp]
      rfl⟩
    refine ⟨j ≫ s.lift, ?_, by rw [Category.assoc, s.fac_right, hk], ?_⟩
    · exact congrArg (fun t : point SSet.{u} ⟶ A ↦ t.obj PUnit.unit) s.fac_left
    · let : IsIso (localizedClassifiedEdge j) := he
      rw [localizedClassifiedEdge_comp]
      infer_instance
  obtain ⟨l, hx, hl, hlIso⟩ := lift
  subst x
  have hy : P.obj (l.obj .target) = y :=
    congrArg (fun k : walkingArrow (𝟙_ SSet.{u}) ⟶ B ↦ k.obj .target) hl
  refine ⟨l.obj .target, hy, l.map .source .target, hlIso, ?_⟩
  change l.map .source .target ≫ mapHom P rfl hy = f
  have eq := mapHom_comp hl (a := WalkingArrow.Obj.source) (b := WalkingArrow.Obj.target)
    rfl rfl rfl hy rfl rfl
  rw [mapHom_rfl, mapHom_rfl] at eq
  exact eq.trans (show c.map .source .target = f from rfl)

private theorem localFibration_of_fibration {A B : SC.{u}} (P : A ⟶ B) [Fibration P] :
    IsLocalFibration (homotopyBase SSet.{u}) P := by
  refine (isLocalFibration_kan_iff_strictEquivalenceLifting P).2
    ⟨hasHomFibrations_of_bergner_fibration cofibrations_eq_bergner weakEquivalences_eq_bergner P, ?_⟩
  intro x y a ha
  obtain ⟨x', rfl, b, hb, hab⟩ := equivalenceLifts_of_fibration P x y
    (SSet.const (X := 𝟙_ SSet.{u}) a) ((isEnrichedEquivalence_kan_iff a).2 ha)
  let v := SSet.unitHomEquiv _ b
  have hv : SSet.const (X := 𝟙_ SSet.{u}) v = b := (SSet.unitHomEquiv _).symm_apply_apply b
  refine ⟨x', rfl, v, (isEnrichedEquivalence_kan_iff v).1 (hv.symm ▸ hb), ?_⟩
  have he : b ≫ P.map x x' = SSet.const (X := 𝟙_ SSet.{u}) a := by
    simpa only [mapHomToEndpoint, eqToHom_refl, Category.comp_id] using hab
  rw [← hv, SSet.const_comp] at he
  exact (SSet.unitHomEquiv _).symm.injective he

private theorem fibrations_eq_kanExcellent (M : ModelCategory SC.{u})
    (hC : letI := M; cofibrations SC.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : letI := M; weakEquivalences SC.{u} = bergnerWeakEquivalences) :
    (letI := M; fibrations SC.{u}) = (letI := kanExcellent.enrichedModel; fibrations SC.{u}) := by
  have h₁ : (letI := M; trivialCofibrations SC.{u}) =
      weakSaturation.{u} bergnerGenerators ⊓ bergnerWeakEquivalences := by
    let _ := M
    rw [trivialCofibrations, hC, hW]
  have h₂ : (letI := kanExcellent.enrichedModel; trivialCofibrations SC.{u}) =
      weakSaturation.{u} bergnerGenerators ⊓ bergnerWeakEquivalences := by
    let _ : ModelCategory SmallSimplicialCategory.{u} := kanExcellent.enrichedModel
    rw [trivialCofibrations, cofibrations_eq_bergner, weakEquivalences_eq_bergner]
  have eq₁ : (letI := M; (trivialCofibrations SC.{u}).rlp) = (letI := M; fibrations SC.{u}) := by
    let _ := M
    exact trivialCofibrations_rlp _
  have eq₂ : (letI := kanExcellent.enrichedModel; (trivialCofibrations SC.{u}).rlp) =
      (letI := kanExcellent.enrichedModel; fibrations SC.{u}) := by
    let _ : ModelCategory SmallSimplicialCategory.{u} := kanExcellent.enrichedModel
    exact trivialCofibrations_rlp _
  exact eq₁.symm.trans ((congrArg MorphismProperty.rlp (h₁.trans h₂.symm)).trans eq₂)

/-- A Bergner fibration of small simplicial categories is a local fibration over any target. -/
theorem isLocalFibration_of_bergner_fibration [M : ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    {A B : SmallSimplicialCategory.{u}} (P : A ⟶ B) [Fibration P] :
    IsLocalFibration (homotopyBase SSet.{u}) P := by
  have hP := mem_fibrations P
  let eq := fibrations_eq_kanExcellent M hC hW
  let _ : ModelCategory SmallSimplicialCategory.{u} := kanExcellent.enrichedModel
  let : Fibration P := (fibration_iff P).2
    (congrArg (fun T : MorphismProperty SmallSimplicialCategory.{u} ↦ T P) eq ▸ hP)
  exact localFibration_of_fibration P

private def exInfinityEnrichmentUnit_fullyFaithful (A : SC.{u}) :
    (componentFunctor (exInfinityEnrichmentUnit.app A)).FullyFaithful :=
  ((fullyFaithful_iff _).2 fun x y ↦
    bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory _
      (isIso_toKanHomotopyCategory_map_exInfinityUnit
        (EnrichedCategory.Hom (V := SSet.{u}) x y))).some

private theorem localFibration_exInfinityEnrichment {A B : SC.{u}} (P : A ⟶ B)
    (hP : IsLocalFibration (homotopyBase SSet.{u}) P) :
    IsLocalFibration (homotopyBase SSet.{u}) (exInfinityEnrichment.map P) := by
  have hp := (isLocalFibration_kan_iff_strictEquivalenceLifting P).1 hP
  refine (isLocalFibration_kan_iff_strictEquivalenceLifting _).2 ⟨fun x y ↦ ?_, ?_⟩
  · let := hp.1 (show A from x) (show A from y)
    exact fibration_exInfinity_map (P.map _ _)
  · intro x y a ha
    change A at x
    change B at y
    let rB := exInfinityEnrichmentUnit.app B
    let rA := exInfinityEnrichmentUnit.app A
    let η := (rB.map (P.obj x) y).app (Opposite.op ⦋0⦌)
    let : IsIso η := isIso_exInfinityUnit_app_zero _
    obtain ⟨a₀, rfl⟩ := ((isIso_iff_bijective η).1 inferInstance).2 a
    have ha₀ : IsIso (homMk a₀) := by
      change IsIso (homMk ((rB.map _ _).app _ a₀)) at ha
      rw [← componentFunctor_map_homMk] at ha
      let ff := exInfinityEnrichmentUnit_fullyFaithful B
      let := ff.full
      let := ff.faithful
      exact isIso_of_reflects_iso (homMk a₀) (componentFunctor rB)
    obtain ⟨z, hz, b, hb, hpb⟩ := hp.2 x y a₀ ha₀
    subst y
    refine ⟨z, rfl, (rA.map x z).app _ b, ?_, ?_⟩
    · rw [← componentFunctor_map_homMk]
      exact (componentFunctor rA).map_isIso (homMk b)
    · have hnat := mapHom_congr (exInfinityEnrichmentUnit.naturality P)
        (x := x) (y := z) rfl rfl rfl rfl
      simp only [mapHom_rfl] at hnat
      change P.map x z ≫ rB.map (P.obj x) (P.obj z) =
        rA.map x z ≫ (exInfinityEnrichment.map P).map x z at hnat
      change ((rA.map x z ≫ (exInfinityEnrichment.map P).map x z).app _ b) = η a₀
      rw [← hnat]
      exact congrArg η hpb

private theorem fibration_of_localFibration {A B : SC.{u}} (P : A ⟶ B)
    (hP : IsLocalFibration (homotopyBase SSet.{u}) P) : Fibration P := by
  let p := exInfinityEnrichment.map P
  let r := exInfinityEnrichmentUnit.app B
  let Q := pullback p r
  let q : Q ⟶ B := pullback.snd p r
  let i : A ⟶ Q := pullback.lift (exInfinityEnrichmentUnit.app A) P
    (exInfinityEnrichmentUnit.naturality P).symm
  have hi₁ : i ≫ pullback.fst p r = exInfinityEnrichmentUnit.app A := pullback.lift_fst ..
  have hi₂ : i ≫ q = P := pullback.lift_snd ..
  let : Fibration p := (kanExcellent.fibration_iff_isLocalFibration p
    (exInfinityEnrichment_isFibrant B)).2 (localFibration_exInfinityEnrichment P hP)
  let : Fibration q := inferInstanceAs (Fibration (pullback.snd p r))
  have hsurj : Function.Surjective i.obj := by
    intro z
    let x : A := (pullback.fst p r).obj z
    have h₁ : (pullback.fst p r).obj (i.obj x) = (pullback.fst p r).obj z :=
      congrArg (fun t : A ⟶ exInfinityEnrichment.obj A ↦ t.obj x) hi₁
    have h₂ : (pullback.snd p r).obj (i.obj x) = (pullback.snd p r).obj z := by
      apply (show Function.Injective r.obj from Function.injective_id)
      have commute (v : Q) :
          p.obj ((pullback.fst p r).obj v) = r.obj ((pullback.snd p r).obj v) :=
        congrArg (fun t : Q ⟶ exInfinityEnrichment.obj B ↦ t.obj v) pullback.condition
      rw [← commute (i.obj x), ← commute z, h₁]
    exact ⟨x, pullback_obj_ext p r h₁ h₂⟩
  have hiHom (x y : A) : WeakEquivalence (i.map x y) := by
    let : WeakEquivalence ((pullback.fst p r).map (i.obj x) (i.obj y)) :=
      pullback_fst_weakEquivalence_on_homs p r (localFibration_exInfinityEnrichment P hP).1
        (exInfinityEnrichmentUnit_hom_weakEquivalence B) _ _
    have hcomp : WeakEquivalence (i.map x y ≫ (pullback.fst p r).map (i.obj x) (i.obj y)) := by
      change WeakEquivalence ((i ≫ pullback.fst p r).map x y)
      rw [hi₁]
      exact exInfinityEnrichmentUnit_hom_weakEquivalence A x y
    exact weakEquivalence_of_postcomp (i.map x y) ((pullback.fst p r).map (i.obj x) (i.obj y))
  let : IsLocallyPresentable.{u} SC.{u} := isLocallyPresentable_smallSimplicialCategory
  let : IsLocallyPresentable.{u} SSet.{u} := kanExcellent.isLocallyPresentable
  obtain ⟨I, S, T, g, J, hJs, hI, _, _, hJ⟩ := kanExcellent.exists_generators
  obtain ⟨J', K, L, j, rfl⟩ := (isSmall_iff_eq_ofHoms.{u} J).1 hJs
  have hE : cofibrations SC.{u} = weakSaturation.{u} (ObjectFirst.mixedGenerators g) :=
    kanExcellent.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations g hI).symm
  have hW := kanExcellent.enrichedModel_weakEquivalences
  have hWalk : ObjectFirst.homCells j ≤ trivialCofibrations SC.{u} := by
    rintro X Y f ⟨t⟩
    refine trivialCofibration_walkingArrowMap hI hE hW (j t) ?_
    rw [← fibrations_llp, ← hJ]
    exact le_llp_rlp _ _ ⟨t⟩
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y k hk
  let : Cofibration k := ((mem_trivialCofibrations_iff _).1 hk).1
  let : WeakEquivalence k := ((mem_trivialCofibrations_iff _).1 hk).2
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq (a ≫ i) k q b := ⟨by rw [Category.assoc, hi₂, sq.w]⟩
  obtain ⟨α⟩ := ((inferInstance : HasLiftingProperty k q).sq_hasLift sq').exists_lift
  have hiP : HasHomFibrations (i ≫ q) := hi₂.symm ▸ hP.1
  obtain ⟨β, hβ, hβP⟩ := liftWithOriginalObjectLabels g j hE hJ hI hW hWalk
    k i q hsurj hiHom hiP a α.l α.fac_left
  exact CommSq.HasLift.mk' ⟨β, hβ, by simpa only [hi₂, α.fac_right] using hβP⟩

/-- HTT Remark A.3.2.25. For small simplicial categories, the fibrations of the
Bergner model structure are exactly the local fibrations of HTT Definition A.3.2.9. -/
theorem bergner_fibration_iff_isLocalFibration [M : ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    {A B : SmallSimplicialCategory.{u}} (P : A ⟶ B) :
    Fibration P ↔ IsLocalFibration (homotopyBase SSet.{u}) P := by
  refine ⟨fun h ↦ isLocalFibration_of_bergner_fibration hC hW P, fun h ↦ ?_⟩
  have eq := fibrations_eq_kanExcellent M hC hW
  have hP : letI := kanExcellent.enrichedModel; Fibration P :=
    fibration_of_localFibration P h
  have hP' : letI := kanExcellent.enrichedModel; fibrations SmallSimplicialCategory.{u} P := by
    let _ : ModelCategory SmallSimplicialCategory.{u} := kanExcellent.enrichedModel
    exact (fibration_iff P).1 hP
  exact (fibration_iff P).2
    (congrArg (fun T : MorphismProperty SmallSimplicialCategory.{u} ↦ T P) eq.symm ▸ hP')

/-- The fibrant objects of the Bergner model structure are the locally Kan simplicial
categories. This is the fibration characterization applied to the terminal functor. -/
theorem bergner_isFibrant_iff_isLocallyFibrant [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (A : SmallSimplicialCategory.{u}) :
    IsFibrant A ↔ IsLocallyFibrant SSet.{u} A := by
  let : IsCofibrant (𝟙_ SSet.{u}) := kanExcellent.allCofibrant _
  let hT : IsTerminal (𝟙_ SSet.{u}) := CartesianMonoidalCategory.isTerminalTensorUnit
  rw [isFibrant_iff_of_isTerminal (terminalCollapse hT A) (terminalEnrichedCat_isTerminal hT),
    bergner_fibration_iff_isLocalFibration hC hW,
    isLocallyFibrant_iff_isLocalFibration_terminalCollapse]

end

end HigherToposTheory.EnrichedModel
