module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRecognitionAssembly
public import HigherToposTheory.Chapter1.WeakSaturationMinimality

/-!
# Enriched model categories over an all-weak base

An all-weak monoidal base has a contractible ordinary localization.
The original enriched weak equivalences preserve whether the object category is inhabited.
This permits an explicit second generating family and a direct model construction.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory
open HigherToposTheory

namespace HigherToposTheory.EnrichedModel

universe w u

attribute [local instance] enrichedCategory

noncomputable section

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

/-- Tensor respects the weak class when every base morphism is weak. -/
theorem allWeak_isMonoidal (hW : weakEquivalences V = ⊤) :
    (weakEquivalences V).IsMonoidal := by
  rw [hW]
  exact IsMonoidal.mk' _ fun _ _ _ _ ↦ trivial

private def initialToLocalization (hW : weakEquivalences V = ⊤) :
    (Functor.const ((weakEquivalences V).Localization)).obj
      ((weakEquivalences V).Q.obj (⊥_ V)) ≅ 𝟭 _ := by
  let W := weakEquivalences V
  let η : W.Q ⋙ (Functor.const W.Localization).obj (W.Q.obj (⊥_ V)) ⟶ W.Q ⋙ 𝟭 _ :=
    { app X := W.Q.map (initial.to X)
      naturality X Y f := by
        change 𝟙 _ ≫ W.Q.map (initial.to Y) =
          W.Q.map (initial.to X) ≫ W.Q.map f
        rw [Category.id_comp, ← W.Q.map_comp]
        exact congrArg W.Q.map (initialIsInitial.hom_ext _ _) }
  let ν := Localization.Construction.natTransExtension η
  have (Y : W.Localization) : IsIso (ν.app Y) := by
    obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
    change IsIso ((Localization.Construction.NatTransExtension.app η) (W.Q.obj X))
    rw [Localization.Construction.NatTransExtension.app_eq]
    apply Localization.inverts W.Q W
    change weakEquivalences V (initial.to X)
    rw [hW]
    trivial
  exact NatIso.ofComponents (fun Y ↦ asIso (ν.app Y)) (fun f ↦ ν.naturality f)

/-- Every Hom of the actual localization has exactly one element. -/
@[instance_reducible] def allWeakLocalizationHom (hW : weakEquivalences V = ⊤)
    (X Y : (weakEquivalences V).Localization) : Unique (X ⟶ Y) where
  default := (initialToLocalization hW).inv.app X ≫ (initialToLocalization hW).hom.app Y
  uniq f := by
    let e := initialToLocalization hW
    change f = e.inv.app X ≫ e.hom.app Y
    have h := e.hom.naturality f
    change 𝟙 _ ≫ e.hom.app Y = e.hom.app X ≫ f at h
    rw [Category.id_comp] at h
    rw [← cancel_epi (e.hom.app X), ← Category.assoc, e.hom_inv_id_app, Category.id_comp, h]

/-- The actual localization of the base is equivalent to the terminal category. -/
def allWeakLocalizationEquivalence (hW : weakEquivalences V = ⊤) :
    (weakEquivalences V).Localization ≌ Discrete PUnit.{1} := by
  let F := (Functor.const (weakEquivalences V).Localization).obj (Discrete.mk PUnit.unit)
  let : F.Faithful :=
    ⟨fun {X Y} f g _ ↦ (allWeakLocalizationHom hW X Y).uniq f |>.trans
      ((allWeakLocalizationHom hW X Y).uniq g).symm⟩
  let : F.Full :=
    ⟨fun {X Y} f ↦ ⟨(allWeakLocalizationHom hW X Y).default, Subsingleton.elim ..⟩⟩
  let : F.EssSurj := ⟨fun ⟨⟨⟩⟩ ↦ ⟨(weakEquivalences V).Q.obj (⊥_ V), ⟨Iso.refl _⟩⟩⟩
  let : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

section WeakClass

variable [(weakEquivalences V).IsMonoidal]

/-- In the all-weak case the original enriched weak class is preservation of
whether the object set is inhabited. -/
theorem enrichedWeakEquivalences_iff_nonempty (hW : weakEquivalences V = ⊤)
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) :
    enrichedWeakEquivalences V F ↔ (Nonempty C ↔ Nonempty D) := by
  constructor
  · intro h
    refine ⟨fun ⟨x⟩ ↦ ⟨F.obj x⟩, fun ⟨y⟩ ↦ ?_⟩
    obtain ⟨x, _⟩ := h.2.mem_essImage
      (ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) D) y)
    exact ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) C) x⟩
  · intro h
    refine ⟨fun x y ↦ (weakEquivalence_iff _).2 (by rw [hW]; trivial),
      ⟨fun y ↦ ?_⟩⟩
    obtain ⟨x⟩ := h.2 ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) D) y⟩
    let L := LocalizedMonoidal (weakEquivalences V).Q (weakEquivalences V) (Iso.refl _)
    let x' := ForgetEnrichment.of L (C := TransportEnrichment (homotopyBase V) C) x
    let z := ForgetEnrichment.of L (C := TransportEnrichment (homotopyBase V) D) (F.obj x)
    refine ⟨x', ⟨?_⟩⟩
    change z ≅ y
    have homs (a b : ForgetEnrichment L (TransportEnrichment (homotopyBase V) D)) :
        Unique (a ⟶ b) :=
      allWeakLocalizationHom hW _ _
    exact {
      hom := (homs z y).default
      inv := (homs y z).default
      hom_inv_id := (homs z z).uniq _ |>.trans ((homs z z).uniq _).symm
      inv_hom_id := (homs y y).uniq _ |>.trans ((homs y y).uniq _).symm }

private abbrev SmallEnriched (V : Type u) [Category.{w} V] [MonoidalCategory V] :=
  EnrichedCat.{w,u,w} V

private theorem weakClass_twoOutOfThree (hW : weakEquivalences V = ⊤) :
    (enrichedWeakEquivalences.{w,w,u} V).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg :=
    (enrichedWeakEquivalences_iff_nonempty hW (f ≫ g)).2
      (((enrichedWeakEquivalences_iff_nonempty hW f).1 hf).trans
        ((enrichedWeakEquivalences_iff_nonempty hW g).1 hg))
  of_postcomp f g hg hfg :=
    (enrichedWeakEquivalences_iff_nonempty hW f).2
      (((enrichedWeakEquivalences_iff_nonempty hW (f ≫ g)).1 hfg).trans
        ((enrichedWeakEquivalences_iff_nonempty hW g).1 hg).symm)
  of_precomp f g hf hfg :=
    (enrichedWeakEquivalences_iff_nonempty hW g).2
      (((enrichedWeakEquivalences_iff_nonempty hW f).1 hf).symm.trans
        ((enrichedWeakEquivalences_iff_nonempty hW (f ≫ g)).1 hfg))

private def toEmpty {C : SmallEnriched.{w,u} V} (hC : ¬ Nonempty C) :
    C ⟶ empty V where
  obj x := (hC ⟨x⟩).elim
  map x _ := (hC ⟨x⟩).elim
  map_id x := (hC ⟨x⟩).elim
  map_comp x _ _ := (hC ⟨x⟩).elim

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
private theorem emptySource_hom_ext {C D : SmallEnriched.{w,u} V} (hC : ¬ Nonempty C)
    (f g : C ⟶ D) : f = g :=
  EnrichedFunctor.ext _ (fun x ↦ (hC ⟨x⟩).elim) (fun x _ ↦ (hC ⟨x⟩).elim)

/-- The single right-hand test from the empty category to the terminal one detects the
original weak class. This expresses cobase-change stability using ordinary liftings. -/
private theorem weakClass_eq_llp_emptyToTerminal [HasTerminal (SmallEnriched.{w,u} V)]
    (hW : weakEquivalences V = ⊤) :
    enrichedWeakEquivalences.{w,w,u} V =
      (ofHoms fun _ : Unit ↦ fromEmpty V (⊤_ (SmallEnriched.{w,u} V))).llp := by
  ext C D F
  rw [enrichedWeakEquivalences_iff_nonempty hW F]
  constructor
  · intro h X Y p hp
    obtain ⟨⟨⟩⟩ := hp
    constructor
    intro a b sq
    have hC : ¬ Nonempty C := fun ⟨x⟩ ↦ (a.obj x).elim
    have hD : ¬ Nonempty D := fun y ↦ hC (h.2 y)
    exact CommSq.HasLift.mk'
      { l := toEmpty hD
        fac_left := emptySource_hom_ext hC _ _
        fac_right := terminalIsTerminal.hom_ext _ _ }
  · intro h
    refine ⟨fun ⟨x⟩ ↦ ⟨F.obj x⟩, fun hD ↦ ?_⟩
    by_contra hC
    let sq : CommSq (toEmpty hC) F (fromEmpty V (⊤_ (SmallEnriched.{w,u} V)))
        (terminal.from D) := ⟨terminalIsTerminal.hom_ext _ _⟩
    have hh := h _ (ofHoms.mk ())
    obtain ⟨l⟩ := (hh.sq_hasLift sq).exists_lift
    obtain ⟨y⟩ := hD
    exact (l.l.obj y).elim

end WeakClass

section Generators

open WalkingArrow

omit [ModelCategory V] in
private theorem eq_fromPoint {C : SmallEnriched.{w,u} V} {f g : point V ⟶ C}
    (h : f.obj PUnit.unit = g.obj PUnit.unit) : f = g := by
  exact point_ext' h

omit [ModelCategory V] in
private theorem lifts_addObject_iff_surjective {C D : SmallEnriched.{w,u} V} (F : C ⟶ D) :
    HasLiftingProperty (addObject V) F ↔ Function.Surjective F.obj := by
  constructor
  · exact surjective_of_lifts_addObject V F
  · intro hs
    constructor
    intro a b sq
    obtain ⟨x, hx⟩ := hs (b.obj PUnit.unit)
    exact CommSq.HasLift.mk'
      { l := selectObject V x
        fac_left := emptySource_hom_ext (fun ⟨p⟩ ↦ p.elim) _ _
        fac_right := eq_fromPoint hx }

variable
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorRight X)]

abbrev allWeakTwoPoints (V : Type u) [Category.{w} V] [MonoidalCategory V] :
    ULift.{w} Bool → EnrichedCat.{w,u,w} V := fun _ ↦ point V

/-- The inclusion of the first enriched point into the coproduct of two points. -/
@[expose] def addSecondPoint : point V ⟶ EnrichedCoproducts.obj (allWeakTwoPoints V) :=
  EnrichedCoproducts.ι (allWeakTwoPoints V) ⟨false⟩

private theorem lifts_addSecondPoint_iff {C D : SmallEnriched.{w,u} V} (F : C ⟶ D) :
    HasLiftingProperty (addSecondPoint (V := V)) F ↔
      (Nonempty C → Function.Surjective F.obj) := by
  constructor
  · intro h ⟨x⟩ y
    let top := selectObject V x
    let bottomLeg (i : ULift.{w} Bool) : point V ⟶ D :=
      if i.down then selectObject V y else top ≫ F
    let bottom := EnrichedCoproducts.desc (allWeakTwoPoints V) bottomLeg
    let sq : CommSq top (addSecondPoint (V := V)) F bottom := ⟨by
      rw [addSecondPoint, EnrichedCoproducts.ι_desc]
      rfl⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    let t : EnrichedCoproducts.obj (allWeakTwoPoints V) := ⟨⟨true⟩, PUnit.unit⟩
    exact ⟨lift.l.obj t, congrArg (fun H ↦ H.obj t) lift.fac_right⟩
  · intro h
    constructor
    intro top bottom sq
    let t : EnrichedCoproducts.obj (allWeakTwoPoints V) := ⟨⟨true⟩, PUnit.unit⟩
    obtain ⟨x, hx⟩ := h ⟨top.obj PUnit.unit⟩ (bottom.obj t)
    let leg (i : ULift.{w} Bool) : point V ⟶ C := if i.down then selectObject V x else top
    refine CommSq.HasLift.mk'
      { l := EnrichedCoproducts.desc (allWeakTwoPoints V) leg
        fac_left := by
          rw [addSecondPoint, EnrichedCoproducts.ι_desc]
          rfl
        fac_right := ?_ }
    apply EnrichedCoproducts.hom_ext
    rintro ⟨_ | _⟩
    · rw [← Category.assoc, EnrichedCoproducts.ι_desc]
      exact sq.w
    · rw [← Category.assoc, EnrichedCoproducts.ι_desc]
      exact eq_fromPoint hx

variable {I : Type w} {A B : I → V} (i : ∀ k, A k ⟶ B k)

/-- The all-weak model's trivial generators attach a second object to a given point
or apply one of the original walking Hom generators. -/
@[expose] def allWeakTrivialGenerators : MorphismProperty (EnrichedCat.{w,u,w} V) :=
  ofHoms (X := fun k : Option I ↦ match k with
    | none => point V
    | some k => walkingArrow (A k))
    (Y := fun k : Option I ↦ match k with
    | none => EnrichedCoproducts.obj (allWeakTwoPoints V)
    | some k => walkingArrow (B k))
    (fun k ↦ match k with
    | none => addSecondPoint
    | some k => walkingArrowMap (i k))

private theorem allWeakTrivialGenerators_small : IsSmall.{w} (allWeakTrivialGenerators i) :=
  isSmall_ofHoms _

/-- The right test for the all-weak trivial generators retains the original walking
tests and asks for object surjectivity when the source has an object. -/
theorem allWeakTrivialGenerators_rlp_iff {C D : EnrichedCat.{w,u,w} V}
    (F : C ⟶ D) :
    (allWeakTrivialGenerators i).rlp F ↔ (Nonempty C → Function.Surjective F.obj) ∧
      ∀ k, HasLiftingProperty (walkingArrowMap (i k)) F := by
  constructor
  · intro h
    exact ⟨(lifts_addSecondPoint_iff F).1 (h _ ⟨none⟩), fun k ↦ h _ ⟨some k⟩⟩
  · intro h X Y f hf
    obtain ⟨(_ | k)⟩ := hf
    · exact (lifts_addSecondPoint_iff F).2 h.1
    · exact h.2 k

variable [IsLocallyPresentable.{w} V] [(weakEquivalences V).IsMonoidal]

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
private theorem sourceCofibrationGenerators_rlp_iff {C D : SmallEnriched.{w,u} V}
    (F : C ⟶ D) :
    (sourceCofibrationGenerators i).rlp F ↔ Function.Surjective F.obj ∧
      ∀ k, HasLiftingProperty (walkingArrowMap (i k)) F := by
  constructor
  · intro h
    exact ⟨(lifts_addObject_iff_surjective F).1 (h _ ⟨none⟩), fun k ↦ h _ ⟨some k⟩⟩
  · intro h X Y f hf
    obtain ⟨(_ | k)⟩ := hf
    · exact (lifts_addObject_iff_surjective F).2 h.1
    · exact h.2 k


private theorem allWeakTrivialGenerators_rlp_inf_weak (hW : weakEquivalences V = ⊤) :
    (allWeakTrivialGenerators i).rlp ⊓ enrichedWeakEquivalences V =
      (sourceCofibrationGenerators i).rlp := by
  ext C D F
  change ((allWeakTrivialGenerators i).rlp F ∧ enrichedWeakEquivalences V F) ↔ _
  rw [sourceCofibrationGenerators_rlp_iff i F,
    allWeakTrivialGenerators_rlp_iff i F, enrichedWeakEquivalences_iff_nonempty hW F]
  constructor
  · rintro ⟨⟨h, hHom⟩, hW⟩
    exact ⟨fun y ↦ h (hW.2 ⟨y⟩) y, hHom⟩
  · rintro ⟨h, hHom⟩
    exact ⟨⟨fun _ ↦ h, hHom⟩, ⟨fun ⟨x⟩ ↦ ⟨F.obj x⟩, fun ⟨y⟩ ↦
      let ⟨x, _⟩ := h y
      ⟨x⟩⟩⟩

omit [IsLocallyPresentable.{w} V] in
private theorem allWeakTrivialGenerators_le_weak (hW : weakEquivalences V = ⊤) :
    allWeakTrivialGenerators i ≤ enrichedWeakEquivalences V := by
  intro X Y f hf
  obtain ⟨(_ | k)⟩ := hf
  · exact (enrichedWeakEquivalences_iff_nonempty hW addSecondPoint).2
      ⟨fun _ ↦ ⟨⟨⟨false⟩, PUnit.unit⟩⟩, fun _ ↦ ⟨PUnit.unit⟩⟩
  · exact (enrichedWeakEquivalences_iff_nonempty hW (walkingArrowMap (i k))).2
      ⟨fun _ ↦ ⟨Obj.source⟩, fun _ ↦ ⟨Obj.source⟩⟩


end Generators

section Model

variable [IsLocallyPresentable.{w} V]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorRight X)]
  {I : Type w} {A B : I → V} (i : ∀ k, A k ⟶ B k)

/-- The all-weak case of enriched model construction. For a chosen family of base
generating cofibrations, the specified cofibrations are the original object and walking
Hom cofibrations. The model has the original localized weak class. Attaching a second
point, together with the same walking Hom maps, generates the trivial cofibrations. -/
theorem exists_allWeak_enrichedModelCategory (hW : weakEquivalences V = ⊤) :
    letI := allWeak_isMonoidal hW
    IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) ∧
      IsSmall.{w} (sourceCofibrationGenerators i) ∧ IsSmall.{w} (allWeakTrivialGenerators i) ∧
      HasFunctorialFactorization (weakSaturation.{w} (sourceCofibrationGenerators i))
        (sourceCofibrationGenerators i).rlp ∧
      HasFunctorialFactorization (weakSaturation.{w} (allWeakTrivialGenerators i))
        (allWeakTrivialGenerators i).rlp ∧
      ∃ M : ModelCategory (EnrichedCat.{w,u,w} V), letI := M
        IsLeftProper (EnrichedCat.{w,u,w} V) ∧
        cofibrations _ = weakSaturation.{w} (sourceCofibrationGenerators i) ∧
        weakEquivalences _ = enrichedWeakEquivalences V ∧
        trivialCofibrations _ = weakSaturation.{w} (allWeakTrivialGenerators i) ∧
        fibrations _ = (allWeakTrivialGenerators i).rlp ∧
        trivialFibrations _ = (sourceCofibrationGenerators i).rlp := by
  let : (weakEquivalences V).IsMonoidal := allWeak_isMonoidal hW
  let C := EnrichedCat.{w,u,w} V
  let S := sourceCofibrationGenerators i
  let T := allWeakTrivialGenerators i
  let W := enrichedWeakEquivalences.{w,w,u} V
  let : IsLocallyPresentable.{w} C := EnrichedCocompleteness.locallyPresentable
  let : HasLimitsOfSize.{w,w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w,w} C
  let : IsSmall.{w} S := enrichedGenerators_small.{w,w,u,w} A B i
  let : IsSmall.{w} T := allWeakTrivialGenerators_small i
  let : W.HasTwoOutOfThreeProperty := weakClass_twoOutOfThree hW
  have hTest := weakClass_eq_llp_emptyToTerminal hW
  have hR : T.rlp ⊓ W = S.rlp := allWeakTrivialGenerators_rlp_inf_weak i hW
  have hT : T ≤ W := allWeakTrivialGenerators_le_weak i hW
  have hSatT : weakSaturation.{w} T ≤ W := by
    change W = _ at hTest
    rw [hTest] at hT ⊢
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    exact antitone_llp ((le_llp_iff_le_rlp _ _).1 hT)
  have hSatTS : weakSaturation.{w} T ≤ weakSaturation.{w} S := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
      weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← hR]
    exact antitone_llp inf_le_left
  let : HasFunctorialFactorization (weakSaturation.{w} S) S.rlp :=
    hasFunctorialFactorization_smallObject S
  let : HasFunctorialFactorization (weakSaturation.{w} T) T.rlp :=
    hasFunctorialFactorization_smallObject T
  have hTC : weakSaturation.{w} S ⊓ W = weakSaturation.{w} T := by
    refine le_antisymm ?_ (le_inf hSatTS hSatT)
    intro X Y f hf
    let d := factorizationData (weakSaturation.{w} T) T.rlp f
    have hWf := hf.2
    rw [← d.fac] at hWf
    have hWp : W d.p := W.of_precomp d.i d.p (hSatT _ d.hi) hWf
    have hSp : S.rlp d.p := hR ▸ ⟨d.hp, hWp⟩
    have : HasLiftingProperty f d.p := weakSaturation_le_llp_rlp S f hf.1 d.p hSp
    exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
  let : IsWeakFactorizationSystem (weakSaturation.{w} S) S.rlp :=
    .mk' _ _ (fun f p hf hp ↦ weakSaturation_le_llp_rlp S f hf p hp)
  let : IsWeakFactorizationSystem (weakSaturation.{w} T) T.rlp :=
    .mk' _ _ (fun f p hf hp ↦ weakSaturation_le_llp_rlp T f hf p hp)
  let : CategoryWithCofibrations C := ⟨weakSaturation.{w} S⟩
  let : CategoryWithFibrations C := ⟨T.rlp⟩
  let : CategoryWithWeakEquivalences C := ⟨W⟩
  let : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem (weakSaturation.{w} S) (T.rlp ⊓ W)
    rw [hR]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    change IsWeakFactorizationSystem (weakSaturation.{w} S ⊓ W) T.rlp
    rw [hTC]
    infer_instance
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := inferInstanceAs W.HasTwoOutOfThreeProperty
  let M : ModelCategory C := ModelCategory.mk' C
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    M, ?_, rfl, rfl, hTC, rfl, hR⟩
  let : W.IsStableUnderCobaseChange := by
    change W = _ at hTest
    rw [hTest]
    infer_instance
  change W.IsStableUnderCobaseChangeAgainst (weakSaturation.{w} S)
  constructor
  intro X Y f _
  constructor
  intro X' Y' g f' g' sq h
  exact W.of_isPushout sq h

end Model

end

end HigherToposTheory.EnrichedModel
