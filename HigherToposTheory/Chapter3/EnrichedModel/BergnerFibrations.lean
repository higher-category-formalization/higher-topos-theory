module

public import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations
import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter1.KanModelStructure
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Bergner fibrations over arbitrary targets

[HTT Remark A.3.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=883).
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
  let d := diagramIsoCospan (limitHomDiagram _ (coneObject c' x) (coneObject c' y)
    |> (e.functor ⋙ ·))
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

end

end HigherToposTheory.EnrichedModel
