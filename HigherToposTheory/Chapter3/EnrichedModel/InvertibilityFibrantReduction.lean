module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalization
public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# The invertibility hypothesis can be tested on fibrant categories

[HTT Remark A.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=880),
April 2017, printed p. 862. Let `i : [1]_S → C` classify a morphism `f` and let
`F : C → C'` be a trivial cofibration. The induced map `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` of strict
pushouts along `[1]_S → [1]^~_S` is a pushout of `F`, hence a trivial cofibration and in
particular a weak equivalence. So condition (∗) of Definition A.3.2.12 holds for `(C, f)`
exactly when it holds for `(C', F(f))`. Factoring `C → ∗` as a trivial cofibration followed
by a fibration gives a fibrant `C'`, so the invertibility hypothesis only needs to be checked
on fibrant enriched categories.

The source deduces that the comparison is a weak equivalence from left properness of `Cat_S`.
The cobase change of a trivial cofibration is used here instead, so these statements hold for
every model structure on enriched categories, with no properness hypothesis.

The second part of the file treats HTT Remark A.3.2.15: the factorization of
Remark A.3.2.14 gives a cylinder through which the two ends of an equivalence in a fibrant
enriched category are homotopic.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]

local notation "w₁" => walkingArrowToIsomorphism V

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. The comparison `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` of the strict pushouts along
`[1]_S → [1]^~_S` is a pushout of `F`. -/
theorem isPushout_derivedInversionMap {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') :
    IsPushout F (pushout.inr w₁ f) (pushout.inr w₁ (f ≫ F)) (derivedInversionMap w₁ f F) :=
  ((IsPushout.of_hasPushout w₁ (f ≫ F)).flip).of_left' ((IsPushout.of_hasPushout w₁ f).flip)

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the comparison
`C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is a trivial cofibration. -/
theorem trivialCofibrations_derivedInversionMap {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    trivialCofibrations _ (derivedInversionMap w₁ f F) :=
  (trivialCofibrations _).of_isPushout (isPushout_derivedInversionMap f F).flip
    (mem_trivialCofibrations F)

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the comparison
`C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is a weak equivalence. -/
theorem weakEquivalence_derivedInversionMap_of_trivialCofibration
    {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    WeakEquivalence (derivedInversionMap w₁ f F) :=
  ((mem_trivialCofibrations_iff _).1 (trivialCofibrations_derivedInversionMap f F)).2

/-- HTT Remark A.3.2.13, for the weak equivalences of A.3.2.1: along a trivial cofibration
`F : C → C'`, the comparison `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is an equivalence of enriched
categories. -/
theorem enrichedWeakEquivalences_derivedInversionMap
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    enrichedWeakEquivalences V (derivedInversionMap w₁ f F) := by
  rw [← hW, ← weakEquivalence_iff]
  exact weakEquivalence_derivedInversionMap_of_trivialCofibration f F

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the conclusion of
condition (∗) holds for `f` exactly when it holds for `F(f)`. -/
theorem weakEquivalence_inr_iff_of_trivialCofibration {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    WeakEquivalence (pushout.inr w₁ f) ↔ WeakEquivalence (pushout.inr w₁ (f ≫ F)) := by
  let : WeakEquivalence (derivedInversionMap w₁ f F) :=
    weakEquivalence_derivedInversionMap_of_trivialCofibration f F
  have fac := inr_derivedInversionMap w₁ f F
  constructor
  · intro _
    let : WeakEquivalence (pushout.inr w₁ f ≫ derivedInversionMap w₁ f F) := inferInstance
    rw [fac] at this
    exact weakEquivalence_of_precomp_of_fac (f := F) rfl
  · intro _
    let : WeakEquivalence (F ≫ pushout.inr w₁ (f ≫ F)) := inferInstance
    rw [← fac] at this
    exact weakEquivalence_of_postcomp_of_fac (g := derivedInversionMap w₁ f F) rfl

/-- HTT Remark A.3.2.13. Let `f` be a cofibration classifying a morphism and `F : C → C'` a
trivial cofibration. Then `F(f)` is again a cofibration, it is invertible in the homotopy
category exactly when `f` is, and assertion (∗) holds for `(C, f)` if and only if it holds for
`(C', F(f))`. -/
theorem invertibilityCondition_iff_of_trivialCofibration
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {C C' : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C) [Cofibration f]
    (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    Cofibration (f ≫ F) ∧
      (IsIso (localizedClassifiedEdge (f ≫ F)) ↔ IsIso (localizedClassifiedEdge f)) ∧
      ((IsIso (localizedClassifiedEdge f) → WeakEquivalence (pushout.inr w₁ f)) ↔
        (IsIso (localizedClassifiedEdge (f ≫ F)) →
          WeakEquivalence (pushout.inr w₁ (f ≫ F)))) := by
  have hiso := isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f F
  refine ⟨inferInstance, hiso, ?_⟩
  rw [hiso, weakEquivalence_inr_iff_of_trivialCofibration f F]

/-- HTT Remark A.3.2.13: the strict invertibility condition holds as soon as it holds for
fibrant enriched categories. The fibrant category is obtained from the model factorization
of `C → ∗` into a trivial cofibration and a fibration. -/
theorem enrichedInvertibility_iff_fibrant
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) :
    EnrichedInvertibility (V := V) ↔
      ∀ {C : EnrichedCat.{w,u,w} V} [IsFibrant C] (f : walkingArrow (𝟙_ V) ⟶ C)
        [Cofibration f] [IsIso (localizedClassifiedEdge f)],
        WeakEquivalence (pushout.inr w₁ f) := by
  refine ⟨fun h _ _ f _ _ ↦ h f, fun h C f _ _ ↦ ?_⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from C)
  let : Cofibration d.i := ((mem_trivialCofibrations_iff _).1 d.hi).1
  let : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).1 d.hi).2
  let : Fibration d.p := (fibration_iff _).2 d.hp
  let : IsFibrant d.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from d.Z) d.p]
    infer_instance
  let : IsIso (localizedClassifiedEdge (f ≫ d.i)) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f d.i).2 inferInstance
  exact (weakEquivalence_inr_iff_of_trivialCofibration f d.i).2 (h (f ≫ d.i))

/-- HTT Remark A.3.2.13 for condition (∗) as stated in Definition A.3.2.12: to test the
invertibility hypothesis, only fibrant enriched categories need to be checked. -/
theorem invertibilityHypothesis_iff_fibrant
    (hC : cofibrations (EnrichedCat.{w,u,w} V) = enrichedCofibrations V)
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) :
    InvertibilityHypothesis V ↔
      ∀ ⦃C : EnrichedCat.{w,u,w} V⦄ [IsFibrant C] (f : walkingArrow (𝟙_ V) ⟶ C),
        enrichedCofibrations V f →
        IsEnrichedEquivalence (homotopyBase V)
          (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) →
        ∀ ⦃P : EnrichedCat.{w,u,w} V⦄ (h : walkingIsomorphism V ⟶ P) (j : C ⟶ P),
          IsPushout (walkingArrowToIsomorphism V) f h j → enrichedWeakEquivalences V j := by
  rw [← enrichedInvertibility_iff_invertibilityHypothesis hC hW,
    enrichedInvertibility_iff_fibrant hW]
  constructor
  · intro H C _ f hf he P h j sq
    have : Cofibration f := (cofibration_iff f).2 (hC ▸ hf)
    have : IsIso (localizedClassifiedEdge f) := he
    have := H f
    rw [← hW, ← weakEquivalence_iff, ← sq.inr_isoPushout_inv]
    infer_instance
  · intro H C _ f hf he
    rw [weakEquivalence_iff, hW]
    exact H f (hC ▸ (cofibration_iff f).1 hf) he _ _ (IsPushout.of_hasPushout _ _)

/-! ### HTT Remark A.3.2.15 -/

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- A functor out of the point is determined by its object. -/
theorem point_hom_ext {C : EnrichedCat.{w,u,w} V} {G G' : point.{w} V ⟶ C}
    (h : G.obj PUnit.unit = G'.obj PUnit.unit) : G = G' := by
  have hm (K : point.{w} V ⟶ C) : K.map PUnit.unit PUnit.unit = eId V (K.obj PUnit.unit) := by
    have := K.map_id PUnit.unit
    exact (Category.id_comp _).symm.trans this
  refine EnrichedFunctor.ext _ (fun ⟨⟩ ↦ h) ?_
  have key : ∀ (a b : C) (_ : a = b) (p : (a ⟶[V] a) = (b ⟶[V] b)),
      eId V a ≫ eqToHom p = eId V b := by
    rintro a _ rfl p
    simp
  rintro ⟨⟩ ⟨⟩
  rw [hm, hm]
  exact key _ _ h _

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
@[simp]
theorem selectObject_comp {C D : EnrichedCat.{w,u,w} V} (x : C) (G : C ⟶ D) :
    selectObject V x ≫ G = selectObject V (G.obj x) :=
  point_hom_ext rfl

variable (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
include hW

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- The collapse `[1]^~ → [0]` is a weak equivalence. -/
theorem weakEquivalence_walkingIsomorphismToPoint :
    WeakEquivalence (walkingIsomorphismToPoint V) := by
  rw [weakEquivalence_iff, hW]
  refine ⟨fun _ _ ↦ inferInstanceAs (WeakEquivalence (𝟙 (𝟙_ V))), ⟨fun _ ↦ ?_⟩⟩
  exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) (walkingIsomorphism V))
    WalkingIsomorphismObject.source, ⟨Iso.refl _⟩⟩

variable {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [WeakEquivalence e]

/-- HTT Remark A.3.2.15: the factorization `[1]_S → E → [1]^~_S` of Remark A.3.2.14 makes `E`
a cylinder for the point, with the two objects of `[1]_S` as its ends. It is a good cylinder
(`walkingCylinder_isGood`) when the cofibrations are those of A.3.2.4 and the unit is
cofibrant. -/
def walkingCylinder : Cylinder (point.{w} V) where
  I := E
  i₀ := selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.source) ≫ i
  i₁ := selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.target) ≫ i
  π := e ≫ walkingIsomorphismToPoint V
  i₀_π := point_hom_ext rfl
  i₁_π := point_hom_ext rfl
  weakEquivalence_π := by
    have := weakEquivalence_walkingIsomorphismToPoint hW
    infer_instance

omit hW [(weakEquivalences V).IsMonoidal] in
/-- With a cofibrant unit, the inclusion `[0] ⊔ [0] → [1]_S` of the two endpoints is a
cofibration of enriched categories in the sense of A.3.2.4. -/
theorem enrichedCofibrations_endpoints [IsCofibrant (𝟙_ V)] :
    enrichedCofibrations V (coprod.desc
      (selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.source))
      (selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.target))) := by
  intro C D p hp
  rw [enrichedCells_rlp_iff] at hp
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let x : C := (coprod.inl ≫ top).obj PUnit.unit
  let y : C := (coprod.inr ≫ top).obj PUnit.unit
  have hx : p.obj x = bot.obj WalkingArrow.Obj.source := by
    have h := coprod.inl ≫= sq.w
    rw [coprod.inl_desc_assoc] at h
    exact congrArg (fun G : point.{w} V ⟶ D ↦ G.obj PUnit.unit) h
  have hy : p.obj y = bot.obj WalkingArrow.Obj.target := by
    have h := coprod.inr ≫= sq.w
    rw [coprod.inr_desc_assoc] at h
    exact congrArg (fun G : point.{w} V ⟶ D ↦ G.obj PUnit.unit) h
  let ε : (p.obj x ⟶[V] p.obj y) ≅
      (bot.obj WalkingArrow.Obj.source ⟶[V] bot.obj WalkingArrow.Obj.target) :=
    eqToIso (by rw [hx, hy])
  have baseSq : CommSq (initial.to (x ⟶[V] y)) (initial.to (𝟙_ V)) (p.map x y)
      (bot.map WalkingArrow.Obj.source WalkingArrow.Obj.target ≫ ε.inv) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hl : HasLiftingProperty (initial.to (𝟙_ V)) (p.map x y) := by
    have h := hp.2 x y
    rw [← cofibrations_rlp] at h
    exact h _ (mem_cofibrations _)
  let l : walkingArrow (𝟙_ V) ⟶ C := WalkingArrow.desc (𝟙_ V) x y baseSq.lift
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, selectObject_comp]
      exact point_hom_ext rfl
    · rw [coprod.inr_desc_assoc, selectObject_comp]
      exact point_hom_ext rfl
  · refine WalkingArrow.ext (𝟙_ V) hx hy ?_
    change (baseSq.lift ≫ p.map x y) ≫ ε.hom = bot.map WalkingArrow.Obj.source WalkingArrow.Obj.target
    rw [baseSq.fac_right]
    exact (Category.assoc _ _ _).trans ((congrArg _ ε.inv_hom_id).trans (Category.comp_id _))

omit he in
/-- HTT Remark A.3.2.15: with the cofibrations of A.3.2.4 and a cofibrant unit, `E` is a good
cylinder, i.e. the inclusion `[0] ⊔ [0] → E` of its two ends is a cofibration. -/
theorem walkingCylinder_isGood [IsCofibrant (𝟙_ V)] [Cofibration i]
    (hC : cofibrations (EnrichedCat.{w,u,w} V) = enrichedCofibrations V) :
    (walkingCylinder hW i e).IsGood := by
  have : Cofibration (coprod.desc
      (selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.source))
      (selectObject V (show walkingArrow (𝟙_ V) from WalkingArrow.Obj.target))) := by
    rw [cofibration_iff, hC]
    exact enrichedCofibrations_endpoints
  refine ⟨?_⟩
  change Cofibration (coprod.desc (selectObject V _ ≫ i) (selectObject V _ ≫ i))
  rw [← coprod.desc_comp]
  infer_instance

omit he in
/-- The core of HTT Remark A.3.2.15. If `C → C[f⁻¹]` is a trivial cofibration and `F` is a
fibration under a map out of `C[f⁻¹]`, a retraction over the base gives a homotopy from `E`. -/
private theorem exists_homotopy {C D : EnrichedCat.{w,u,w} V} [Cofibration i]
    (φ : walkingArrow (𝟙_ V) ⟶ C) [WeakEquivalence (pushout.inr i φ)]
    (F : C ⟶ D) [Fibration F] (u : pushout i φ ⟶ D) (hu : pushout.inr i φ ≫ u = F) :
    ∃ H : E ⟶ C, (walkingCylinder hW i e).i₀ ≫ H = selectObject V (φ.obj .source) ∧
      (walkingCylinder hW i e).i₁ ≫ H = selectObject V (φ.obj .target) ∧
      H ≫ F = pushout.inl i φ ≫ u := by
  have sq : CommSq (𝟙 C) (pushout.inr i φ) F u := ⟨by rw [Category.id_comp, hu]⟩
  refine ⟨pushout.inl i φ ≫ sq.lift, ?_, ?_, by rw [Category.assoc, sq.fac_right]⟩
  · change (selectObject V _ ≫ i) ≫ pushout.inl i φ ≫ sq.lift = _
    rw [Category.assoc, pushout.condition_assoc, sq.fac_left, Category.comp_id,
      selectObject_comp]
  · change (selectObject V _ ≫ i) ≫ pushout.inl i φ ≫ sq.lift = _
    rw [Category.assoc, pushout.condition_assoc, sq.fac_left, Category.comp_id,
      selectObject_comp]

omit he in
/-- HTT Remark A.3.2.15. Assume condition (∗') of Remark A.3.2.14 for the factorization
`[1]_S → E → [1]^~_S`. For a fibrant enriched category `C` and an equivalence `f : X → Y`,
the functors `[0] → C` classifying `X` and `Y` are homotopic through the cylinder `E`. -/
theorem nonempty_leftHomotopy_of_isEnrichedEquivalence [Cofibration i]
    (hInv : EnrichedDerivedInvertibility i) {C : EnrichedCat.{w,u,w} V} [IsFibrant C] {X Y : C}
    (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (hf : IsEnrichedEquivalence (homotopyBase V) f) :
    Nonempty ((walkingCylinder hW i e).LeftHomotopy (selectObject V X) (selectObject V Y)) := by
  let φ : walkingArrow (𝟙_ V) ⟶ C := WalkingArrow.desc (𝟙_ V) X Y f
  let : IsIso (localizedClassifiedEdge φ) := hf
  let : WeakEquivalence (pushout.inr i φ) := hInv φ
  obtain ⟨H, h₀, h₁, -⟩ := exists_homotopy hW i e φ (terminal.from C) (terminal.from _)
    (Subsingleton.elim _ _)
  exact ⟨⟨H, h₀, h₁⟩⟩

omit he in
include e in
/-- HTT Remark A.3.2.15: the functors classifying the endpoints of an equivalence in a
fibrant enriched category are left homotopic. -/
theorem leftHomotopyRel_of_isEnrichedEquivalence [Cofibration i]
    (hInv : EnrichedDerivedInvertibility i) {C : EnrichedCat.{w,u,w} V} [IsFibrant C] {X Y : C}
    (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (hf : IsEnrichedEquivalence (homotopyBase V) f) :
    LeftHomotopyRel (selectObject V X) (selectObject V Y) :=
  (nonempty_leftHomotopy_of_isEnrichedEquivalence hW i e hInv f hf).some.leftHomotopyRel

/-- The cylinder `E` over a base object `d`, in the over category of `D`. -/
def walkingCylinderOver {D : EnrichedCat.{w,u,w} V} (d : D) :
    Cylinder (Over.mk (selectObject V d)) where
  I := Over.mk ((walkingCylinder hW i e).π ≫ selectObject V d)
  i₀ := Over.homMk (walkingCylinder hW i e).i₀ (by
    change (walkingCylinder hW i e).i₀ ≫ (walkingCylinder hW i e).π ≫ selectObject V d = _
    rw [← Category.assoc, (walkingCylinder hW i e).i₀_π, Category.id_comp]; rfl)
  i₁ := Over.homMk (walkingCylinder hW i e).i₁ (by
    change (walkingCylinder hW i e).i₁ ≫ (walkingCylinder hW i e).π ≫ selectObject V d = _
    rw [← Category.assoc, (walkingCylinder hW i e).i₁_π, Category.id_comp]; rfl)
  π := Over.homMk (walkingCylinder hW i e).π
  i₀_π := Over.OverMorphism.ext (walkingCylinder hW i e).i₀_π
  i₁_π := Over.OverMorphism.ext (walkingCylinder hW i e).i₁_π
  weakEquivalence_π := by
    rw [weakEquivalences_over_iff]
    exact (walkingCylinder hW i e).weakEquivalence_π

include he in
/-- HTT Remark A.3.2.15, relative form. Let `F : C → D` be a fibration and `f : X → Y` an
equivalence of `C` with `F(f) = id_d`. Then the functors `[0] → C` classifying `X` and `Y`
are homotopic in the over category of `D`, through the cylinder `E` over `d`. -/
theorem nonempty_leftHomotopy_over_of_isEnrichedEquivalence [Cofibration i]
    (hInv : EnrichedDerivedInvertibility i) {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    [Fibration F] {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y))
    (hf : IsEnrichedEquivalence (homotopyBase V) f) (d : D)
    (hFf : WalkingArrow.desc (𝟙_ V) X Y f ≫ F = identityEdge d) :
    ∃ (hX : selectObject V X ≫ F = selectObject V d) (hY : selectObject V Y ≫ F = selectObject V d),
      Nonempty ((walkingCylinderOver hW i e d).LeftHomotopy
        (Over.homMk (U := Over.mk (selectObject V d)) (V := Over.mk F) (selectObject V X) hX)
        (Over.homMk (U := Over.mk (selectObject V d)) (V := Over.mk F) (selectObject V Y) hY)) := by
  let φ : walkingArrow (𝟙_ V) ⟶ C := WalkingArrow.desc (𝟙_ V) X Y f
  let : IsIso (localizedClassifiedEdge φ) := hf
  let : WeakEquivalence (pushout.inr i φ) := hInv φ
  have hX : F.obj X = d := congrArg (fun G : walkingArrow (𝟙_ V) ⟶ D ↦ G.obj .source) hFf
  have hY : F.obj Y = d := congrArg (fun G : walkingArrow (𝟙_ V) ⟶ D ↦ G.obj .target) hFf
  let u : pushout i φ ⟶ D := pushout.desc (e ≫ walkingIsomorphismToPoint V ≫ selectObject V d) F
    (by rw [← Category.assoc, he, walkingArrowToIsomorphism_constant, hFf])
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy hW i e φ F u (pushout.inr_desc _ _ _)
  refine ⟨by rw [selectObject_comp, hX], by rw [selectObject_comp, hY],
    ⟨⟨Over.homMk H ?_, Over.OverMorphism.ext h₀, Over.OverMorphism.ext h₁⟩⟩⟩
  change H ≫ F = (e ≫ walkingIsomorphismToPoint V) ≫ selectObject V d
  rw [hH]
  exact (pushout.inl_desc _ _ _).trans (Category.assoc _ _ _).symm

end

end HigherToposTheory.EnrichedModel
