module

public import HigherToposTheory.Chapter1.TrivialModelStructure
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts
public import Mathlib.CategoryTheory.Generator.StrongGenerator
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import HigherToposTheory.Chapter1.PerfectModelRecognition

/-!
# Presentable closed symmetric monoidal categories are excellent

[HTT Example A.3.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881), April
2017, printed p. 863. A presentable category with a closed symmetric monoidal structure is an
excellent model category for the trivial model structure of HTT Example A.2.1.2, in which the
weak equivalences are the isomorphisms and every morphism is a cofibration and a fibration.

The two nontrivial axioms are handled as follows.

* (A1). Every morphism is in the weakly saturated class of the small set of maps `∅ → G` and
  `G ⊔ G → G`, for `G` in a small strong generator. A map with the right lifting property
  against these is bijective on maps out of every generator, so it is an isomorphism, and
  every map lifts against isomorphisms (`weakSaturation_genAllMaps`).
* (A5). If a classified morphism `f` is an equivalence, its class has an inverse in the
  homotopy category, which is the base itself up to equivalence. So `f` has a strict inverse
  and extends to the walking isomorphism. That extension is a retraction of the pushout onto
  the original category, and since a functor out of the walking isomorphism is determined by
  its forward arrow (`walkingIsomorphism_hom_ext`), the inclusion into the pushout is an
  isomorphism of enriched categories.

The trivial model structure of the Book is defined for categories with finite limits and
colimits. A presentable category is complete (`hasLimitsOfSize_of_isLocallyPresentable`), so
the finite limits are supplied by a local instance and the statement has exactly the printed
hypotheses.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w u

attribute [local instance] enrichedCategory

/-! ### Every morphism of a presentable category is small-generated -/

section AllMaps

variable {C : Type u} [Category.{w} C] [HasInitial C] [HasBinaryCoproducts C]
  (P : ObjectProperty C)

/-- The sources of the generating maps: `∅` and `G ⊔ G`. -/
noncomputable def genAllMapsSource : Subtype P ⊕ Subtype P → C
  | .inl _ => ⊥_ C
  | .inr G => G.1 ⨿ G.1

/-- The targets of the generating maps: `G` in both cases. -/
def genAllMapsTarget : Subtype P ⊕ Subtype P → C
  | .inl G => G.1
  | .inr G => G.1

/-- The maps `∅ → G` and the codiagonals `G ⊔ G → G` for objects `G` with `P G`. -/
noncomputable def genAllMapsHom : ∀ i, genAllMapsSource P i ⟶ genAllMapsTarget P i
  | .inl _ => initial.to _
  | .inr _ => coprod.desc (𝟙 _) (𝟙 _)

/-- The class of the maps `∅ → G` and `G ⊔ G → G`. -/
noncomputable def genAllMaps : MorphismProperty C := ofHoms (genAllMapsHom P)

instance [ObjectProperty.Small.{w} P] : IsSmall.{w} (genAllMaps P) := by
  unfold genAllMaps
  infer_instance

variable {P}

/-- A map with the right lifting property against `∅ → G` is surjective on maps out of `G`. -/
theorem surjective_of_rlp_genAllMaps {X Y : C} {p : X ⟶ Y} (hp : (genAllMaps P).rlp p)
    {G : C} (hG : P G) (g : G ⟶ Y) : ∃ l : G ⟶ X, l ≫ p = g := by
  have hl : HasLiftingProperty (initial.to G) p :=
    hp _ (ofHoms.mk (f := genAllMapsHom P) (Sum.inl ⟨G, hG⟩))
  have sq : CommSq (initial.to X) (initial.to G) p g := ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := hl.sq_hasLift sq
  exact ⟨l.l, l.fac_right⟩

/-- A map with the right lifting property against `G ⊔ G → G` is injective on maps out
of `G`. -/
theorem injective_of_rlp_genAllMaps {X Y : C} {p : X ⟶ Y} (hp : (genAllMaps P).rlp p)
    {G : C} (hG : P G) {a b : G ⟶ X} (hab : a ≫ p = b ≫ p) : a = b := by
  have hl : HasLiftingProperty (coprod.desc (𝟙 G) (𝟙 G)) p :=
    hp _ (ofHoms.mk (f := genAllMapsHom P) (Sum.inr ⟨G, hG⟩))
  have sq : CommSq (coprod.desc a b) (coprod.desc (𝟙 G) (𝟙 G)) p (a ≫ p) :=
    ⟨by ext <;> simp [hab]⟩
  obtain ⟨⟨l⟩⟩ := hl.sq_hasLift sq
  have h₁ := congrArg (coprod.inl ≫ ·) l.fac_left
  have h₂ := congrArg (coprod.inr ≫ ·) l.fac_left
  simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
    coprod.inl_desc, coprod.inr_desc] at h₁ h₂
  rw [← h₁, h₂]

/-- For a strong generator, the right lifting class of the generating maps consists of
isomorphisms. -/
theorem isIso_of_rlp_genAllMaps (hP : P.IsStrongGenerator) {X Y : C} {p : X ⟶ Y}
    (hp : (genAllMaps P).rlp p) : IsIso p := by
  have : Mono p := ⟨fun {Z} u v huv ↦ hP.isSeparating u v fun G hG h ↦
    injective_of_rlp_genAllMaps hp hG (by simp [huv])⟩
  exact hP.isIso_of_mono p fun G hG g ↦ surjective_of_rlp_genAllMaps hp hG g

/-- In a presentable category, every morphism is in the weakly saturated class of the maps
`∅ → G` and `G ⊔ G → G`, for `G` in a small strong generator. -/
theorem weakSaturation_genAllMaps [IsLocallyPresentable.{w} C] [ObjectProperty.Small.{w} P]
    (hP : P.IsStrongGenerator) : weakSaturation.{w} (genAllMaps P) = ⊤ := by
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  refine top_le_iff.1 fun A B i _ X Y p hp ↦ ?_
  have := isIso_of_rlp_genAllMaps hP hp
  infer_instance

variable (C) in
/-- In a presentable category, the class of all morphisms is the weakly saturated class of
a small set. -/
theorem exists_weakSaturation_eq_top [IsLocallyPresentable.{w} C] :
    ∃ (I : MorphismProperty C) (_ : IsSmall.{w} I), weakSaturation.{w} I = ⊤ := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨P, _, hP, -⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1
    inferInstance
  exact ⟨genAllMaps P, inferInstance, weakSaturation_genAllMaps hP⟩

end AllMaps

/-! ### Functors out of the walking isomorphism -/

section WalkingIsomorphismMaps

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

private theorem comp_eq_of_homOf {C : Type*} [EnrichedCategory V C] {x y z : C}
    {f : 𝟙_ V ⟶ (x ⟶[V] y)} {g : 𝟙_ V ⟶ (y ⟶[V] z)} {h : 𝟙_ V ⟶ (x ⟶[V] z)}
    (H : ForgetEnrichment.homOf V f ≫ ForgetEnrichment.homOf V g =
      ForgetEnrichment.homOf V h) :
    (λ_ (𝟙_ V)).hom ≫ h = (f ⊗ₘ g) ≫ eComp V x y z := by
  rw [← ForgetEnrichment.homOf_comp] at H
  have H' : (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y z = h := H
  rw [← H', Iso.hom_inv_id_assoc]

private theorem homOf_comp_eq_id {C : Type*} [EnrichedCategory V C] {x y : C}
    {f : 𝟙_ V ⟶ (x ⟶[V] y)} {g : 𝟙_ V ⟶ (y ⟶[V] x)}
    (h : (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y x = eId V x) :
    ForgetEnrichment.homOf V f ≫ ForgetEnrichment.homOf V g = 𝟙 _ := by
  rw [← ForgetEnrichment.homOf_comp, h, ForgetEnrichment.homOf_eId]

/-- A morphism with a strict two-sided inverse defines a functor out of the walking
isomorphism. -/
noncomputable def walkingIsomorphismDesc (C : EnrichedCat.{w,u,w} V) (a b : C)
    (φ : 𝟙_ V ⟶ (a ⟶[V] b)) (ψ : 𝟙_ V ⟶ (b ⟶[V] a))
    (hφψ : (λ_ (𝟙_ V)).inv ≫ (φ ⊗ₘ ψ) ≫ eComp V a b a = eId V a)
    (hψφ : (λ_ (𝟙_ V)).inv ≫ (ψ ⊗ₘ φ) ≫ eComp V b a b = eId V b) :
    EnrichedFunctor V (WalkingIsomorphismObject.{w} V) C where
  obj
    | .source => a
    | .target => b
  map
    | .source, .source => eId V a
    | .source, .target => φ
    | .target, .source => ψ
    | .target, .target => eId V b
  map_id := by
    rintro (_ | _) <;> exact Category.id_comp _
  map_comp := by
    have h₁ := homOf_comp_eq_id hφψ
    have h₂ := homOf_comp_eq_id hψφ
    rintro (_ | _) (_ | _) (_ | _) <;> refine comp_eq_of_homOf ?_ <;>
      simp only [ForgetEnrichment.homOf_eId, Category.id_comp, Category.comp_id, h₁, h₂]

private theorem map_self {D : EnrichedCat.{w,u,w} V} (G : walkingIsomorphism V ⟶ D)
    (x : walkingIsomorphism V) : G.map x x = eId V (G.obj x) := by
  have h := G.map_id x
  change 𝟙 _ ≫ G.map x x = _ at h
  rwa [Category.id_comp] at h

private theorem map_inverse {D : EnrichedCat.{w,u,w} V} (G : walkingIsomorphism V ⟶ D)
    (x y : walkingIsomorphism V) :
    ForgetEnrichment.homOf V (G.map x y : 𝟙_ V ⟶ _) ≫
      ForgetEnrichment.homOf V (G.map y x : 𝟙_ V ⟶ _) = 𝟙 _ := by
  refine homOf_comp_eq_id ?_
  have h := G.map_comp x y x
  rw [map_self] at h
  change (λ_ (𝟙_ V)).hom ≫ eId V _ = _ at h
  exact (congrArg ((λ_ (𝟙_ V)).inv ≫ ·) h).symm.trans (Iso.inv_hom_id_assoc _ _)

private theorem eId_transport {D : Type*} [EnrichedCategory V D] {a b : D} (h : a = b) :
    eId V a ≫ eqToHom (by rw [h]) = eId V b := by
  subst h
  exact Category.comp_id _

private theorem inverse_transport {D : Type*} [EnrichedCategory V D] {x y x' y' : D}
    (hx : x = x') (hy : y = y') {f : 𝟙_ V ⟶ (x ⟶[V] y)} {g : 𝟙_ V ⟶ (y ⟶[V] x)}
    {f' : 𝟙_ V ⟶ (x' ⟶[V] y')} {g' : 𝟙_ V ⟶ (y' ⟶[V] x')}
    (hf : f ≫ eqToHom (by rw [hx, hy]) = f')
    (hgf : ForgetEnrichment.homOf V g ≫ ForgetEnrichment.homOf V f = 𝟙 _)
    (hfg' : ForgetEnrichment.homOf V f' ≫ ForgetEnrichment.homOf V g' = 𝟙 _) :
    g ≫ eqToHom (by rw [hx, hy]) = g' := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id] at hf ⊢
  subst hf
  have h : ForgetEnrichment.homOf V g = ForgetEnrichment.homOf V g' := by
    rw [← Category.comp_id (ForgetEnrichment.homOf V g), ← hfg', ← Category.assoc, hgf,
      Category.id_comp]
  exact h

private theorem map_eq_of_eq {A D : EnrichedCat.{w,u,w} V} {F F' : A ⟶ D} (e : F = F')
    (x y : A) : F.map x y ≫ eqToHom (by rw [e]) = F'.map x y := by
  subst e
  exact Category.comp_id _

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

theorem walkingArrowToIsomorphism_walkingIsomorphismDesc (C : EnrichedCat.{w,u,w} V) (a b : C)
    (φ : 𝟙_ V ⟶ (a ⟶[V] b)) (ψ : 𝟙_ V ⟶ (b ⟶[V] a))
    (hφψ : (λ_ (𝟙_ V)).inv ≫ (φ ⊗ₘ ψ) ≫ eComp V a b a = eId V a)
    (hψφ : (λ_ (𝟙_ V)).inv ≫ (ψ ⊗ₘ φ) ≫ eComp V b a b = eId V b) :
    walkingArrowToIsomorphism V ≫
        (walkingIsomorphismDesc C a b φ ψ hφψ hψφ : walkingIsomorphism V ⟶ C) =
      WalkingArrow.desc (𝟙_ V) a b φ :=
  WalkingArrow.ext _ rfl rfl (by
    change (𝟙 _ ≫ φ) ≫ 𝟙 _ = φ
    simp)

/-- A functor out of the walking isomorphism is determined by its restriction to the walking
arrow. -/
theorem walkingIsomorphism_hom_ext {D : EnrichedCat.{w,u,w} V} {G G' : walkingIsomorphism V ⟶ D}
    (h : walkingArrowToIsomorphism V ≫ G = walkingArrowToIsomorphism V ≫ G') : G = G' := by
  have hs : G.obj .source = G'.obj .source :=
    congrArg (fun F : walkingArrow (𝟙_ V) ⟶ D ↦ F.obj WalkingArrow.Obj.source) h
  have ht : G.obj .target = G'.obj .target :=
    congrArg (fun F : walkingArrow (𝟙_ V) ⟶ D ↦ F.obj WalkingArrow.Obj.target) h
  have hst : G.map .source .target ≫ eqToHom (by rw [hs, ht]) = G'.map .source .target := by
    have h' := map_eq_of_eq h WalkingArrow.Obj.source WalkingArrow.Obj.target
    change (𝟙 _ ≫ G.map .source .target) ≫ _ = 𝟙 _ ≫ G'.map .source .target at h'
    simp only [Category.id_comp] at h'
    exact h'
  refine EnrichedFunctor.ext _ (fun a ↦ match a with | .source => hs | .target => ht) ?_
  rintro (_ | _) (_ | _)
  · exact (congrArg (fun m ↦ m ≫ eqToHom (by rw [hs])) (map_self G .source)).trans
      ((eId_transport hs).trans (map_self G' .source).symm)
  · exact hst
  · exact inverse_transport hs ht hst (map_inverse G _ _) (map_inverse G' _ _)
  · exact (congrArg (fun m ↦ m ≫ eqToHom (by rw [ht])) (map_self G .target)).trans
      ((eId_transport ht).trans (map_self G' .target).symm)

end WalkingIsomorphismMaps

/-! ### The trivial model structure -/

section Trivial

variable (V : Type u) [Category.{w} V] [HasFiniteLimits V] [HasFiniteColimits V]

attribute [local instance] trivialModelStructure

theorem trivialModelStructure_weakEquivalences : weakEquivalences V = isomorphisms V := by
  ext X Y f
  rw [← weakEquivalence_iff, trivialModelStructure_weakEquivalence_iff]

theorem trivialModelStructure_cofibrations : cofibrations V = ⊤ := by
  ext X Y f
  exact ⟨fun _ ↦ trivial, fun _ ↦ (cofibration_iff f).1 (trivialModelStructure_cofibration V f)⟩

theorem trivialModelStructure_trivialCofibrations : trivialCofibrations V = isomorphisms V := by
  ext X Y f
  rw [mem_trivialCofibrations_iff]
  exact ⟨fun h ↦ (trivialModelStructure_weakEquivalence_iff V f).1 h.2,
    fun (h : IsIso f) ↦ ⟨trivialModelStructure_cofibration V f,
      (trivialModelStructure_weakEquivalence_iff V f).2 h⟩⟩

private theorem faithful_of_isLocalization_isomorphisms {D : Type*} [Category* D] (L : V ⥤ D)
    [L.IsLocalization (weakEquivalences V)] : L.Faithful := by
  have := Functor.IsLocalization.for_id (weakEquivalences V)
    (trivialModelStructure_weakEquivalences V).le
  exact Functor.Faithful.of_iso (Localization.compUniqFunctor (𝟭 V) L (weakEquivalences V))

variable [MonoidalCategory V]

/-- The isomorphisms are stable under tensoring with an object. -/
theorem weakEquivalences_isMonoidal_trivial : (weakEquivalences V).IsMonoidal := by
  rw [trivialModelStructure_weakEquivalences]
  exact {
    whiskerLeft X _ _ f (hf : IsIso f) := by
      change IsIso (X ◁ f)
      infer_instance
    whiskerRight f (hf : IsIso f) X := by
      change IsIso (f ▷ X)
      infer_instance }

variable [(weakEquivalences V).IsMonoidal]

variable {V} in
/-- Over the trivial model structure, an equivalence of an enriched category has a strict
inverse. -/
theorem exists_strictInverse_of_isEnrichedEquivalence {C : Type*} [EnrichedCategory V C]
    {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) (hf : IsEnrichedEquivalence (homotopyBase V) f) :
    ∃ g : 𝟙_ V ⟶ (y ⟶[V] x),
      (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y x = eId V x ∧
      (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫ eComp V y x y = eId V y := by
  let L := homotopyBase V
  have : L.Faithful := faithful_of_isLocalization_isomorphisms V L
  have : IsCofibrant (𝟙_ V) := trivialModelStructure_cofibration V _
  have : IsFibrant (y ⟶[V] x) := trivialModelStructure_fibration V _
  have inj : ∀ {a b : C} (u v : 𝟙_ V ⟶ (a ⟶[V] b)), homotopyArrow L u = homotopyArrow L v →
      u = v := fun u v huv ↦ by
    have h : ε L ≫ L.map u = ε L ≫ L.map v := huv
    exact L.map_injective ((cancel_epi (ε L)).1 h)
  have : IsIso (homotopyArrow L f) := hf
  obtain ⟨g, -, hg⟩ := represents_homotopyIso L (asIso (homotopyArrow L f)).symm
  refine ⟨g, inj _ _ ?_, inj _ _ ?_⟩
  · rw [← homotopyArrow_comp, hg, homotopyArrow_eId]
    exact IsIso.hom_inv_id _
  · rw [← homotopyArrow_comp, hg, homotopyArrow_eId]
    exact IsIso.inv_hom_id _

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- HTT Example A.3.2.19, axiom (A5): the trivial model structure satisfies the invertibility
hypothesis. The map to the pushout is even an isomorphism of enriched categories. -/
theorem invertibilityHypothesis_trivial : InvertibilityHypothesis V := by
  intro C f _ hf P h j sq
  obtain ⟨g, hfg, hgf⟩ := exists_strictInverse_of_isEnrichedEquivalence _ hf
  let E : walkingIsomorphism V ⟶ C := walkingIsomorphismDesc C _ _ _ g hfg hgf
  have hE : walkingArrowToIsomorphism V ≫ E = f :=
    (walkingArrowToIsomorphism_walkingIsomorphismDesc C _ _ _ g hfg hgf).trans
      (WalkingArrow.ext _ rfl rfl (Category.comp_id _))
  let r : P ⟶ C := sq.desc E (𝟙 C) (by rw [hE, Category.comp_id])
  have hjr : j ≫ r = 𝟙 C := sq.inr_desc _ _ _
  have hrj : r ≫ j = 𝟙 P := by
    refine sq.hom_ext ?_ ?_
    · rw [sq.inl_desc_assoc, Category.comp_id]
      exact walkingIsomorphism_hom_ext (by rw [reassoc_of% hE, sq.w])
    · rw [reassoc_of% hjr]
      exact (Category.comp_id j).symm
  have : IsIso j := ⟨r, hjr, hrj⟩
  exact enrichedWeakEquivalences_containsIsomorphisms _ (isomorphisms.infer_property j)

end Trivial

/-! ### The example -/

section Example

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [IsLocallyPresentable.{w} V]

omit [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V] in
/-- A presentable category has finite limits, since it is complete. -/
theorem hasFiniteLimits_of_isLocallyPresentable : HasFiniteLimits V :=
  haveI := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{w} (C := V)
  hasFiniteLimits_of_hasLimitsOfSize V

attribute [local instance] hasFiniteLimits_of_isLocallyPresentable trivialModelStructure

omit [SymmetricCategory V] [IsLocallyPresentable.{w} V] in
theorem preservesColimits_tensorLeft_of_closed (X : V) :
    PreservesColimitsOfSize.{w, w} ((curriedTensor V).obj X) :=
  (MonoidalClosed.internalHomAdjunction₂.adj X).leftAdjoint_preservesColimits

omit [IsLocallyPresentable.{w} V] in
theorem preservesColimits_tensorRight_of_closed (Y : V) :
    PreservesColimitsOfSize.{w, w} ((curriedTensor V).flip.obj Y) :=
  ((MonoidalClosed.internalHomAdjunction₂.adj Y).ofNatIsoLeft
    ((BraidedCategory.curriedBraidingNatIso V).app Y)).leftAdjoint_preservesColimits

/-- In the trivial model structure, tensoring is a left Quillen bifunctor. -/
theorem isLeftQuillenBifunctor_tensor_trivial : IsLeftQuillenBifunctor (curriedTensor V) := by
  refine ⟨preservesColimits_tensorLeft_of_closed V, preservesColimits_tensorRight_of_closed V,
    fun X Y K L i j Q _ _ ↦ ⟨trivialModelStructure_cofibration V _, fun hw ↦ ?_⟩⟩
  rw [trivialModelStructure_trivialCofibrations]
  change IsIso Q.ι
  rcases hw with hi | hj
  · have : IsIso i := (trivialModelStructure_weakEquivalence_iff V i).1 hi
    have := Q.isPushout.isIso_inr_of_isIso
    have : IsIso (Q.inr ≫ Q.ι) := by rw [Q.inr_ι]; infer_instance
    exact IsIso.of_isIso_comp_left Q.inr Q.ι
  · have : IsIso j := (trivialModelStructure_weakEquivalence_iff V j).1 hj
    have := Q.isPushout.isIso_inl_of_isIso
    have : IsIso (Q.inl ≫ Q.ι) := by rw [Q.inl_ι]; infer_instance
    exact IsIso.of_isIso_comp_left Q.inl Q.ι

/-- **HTT Example A.3.2.19.** A presentable category with a closed symmetric monoidal
structure is an excellent model category for the trivial model structure of HTT Example
A.2.1.2. The finite limits that the trivial model structure needs come from the completeness
of presentable categories (`hasLimitsOfSize_of_isLocallyPresentable`). -/
theorem isExcellentModelCategory_trivial :
    letI := trivialModelStructure V
    IsExcellentModelCategory V where
  isLocallyPresentable := inferInstance
  exists_cofibrationGenerators := by
    obtain ⟨I, hI, h⟩ := exists_weakSaturation_eq_top V
    exact ⟨I, hI, (trivialModelStructure_cofibrations V).trans h.symm⟩
  exists_trivialCofibrationGenerators := by
    refine ⟨⊥, ?_, ?_⟩
    · exact (isSmall_iff_eq_ofHoms.{w} _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim,
        fun i ↦ i.elim, by ext _ _ f; exact ⟨fun h ↦ h.elim, fun ⟨i⟩ ↦ i.elim⟩⟩
    · have : IsSmall.{w} (⊥ : MorphismProperty V) :=
        (isSmall_iff_eq_ofHoms.{w} _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim,
          fun i ↦ i.elim, by ext _ _ f; exact ⟨fun h ↦ h.elim, fun ⟨i⟩ ↦ i.elim⟩⟩
      rw [trivialModelStructure_trivialCofibrations,
        weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
      ext X Y f
      refine ⟨fun (h : IsIso f) _ _ p _ ↦ inferInstance, fun h ↦ ?_⟩
      have := h f (fun _ _ _ hi ↦ hi.elim)
      have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  monomorphisms_le_cofibrations := by
    rw [trivialModelStructure_cofibrations]
    exact le_top
  cofibrations_isStableUnderProducts K := by
    rw [trivialModelStructure_cofibrations]
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩
  weakEquivalences_isStableUnderFilteredColimits := by
    rw [trivialModelStructure_weakEquivalences]
    infer_instance
  isLeftQuillenBifunctor_tensor := isLeftQuillenBifunctor_tensor_trivial V
  allCofibrant X := trivialModelStructure_cofibration V _
  invertibility := by
    have := weakEquivalences_isMonoidal_trivial V
    have hl (X : V) : PreservesColimitsOfSize.{w, w} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed V X
    have hr (X : V) : PreservesColimitsOfSize.{w, w} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed V X
    exact ⟨this, inferInstance, inferInstance, invertibilityHypothesis_trivial V⟩

end Example

end HigherToposTheory.EnrichedModel
