module

public import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.SquareZeroCofibrancyCounterexample

/-!
# HTT Lemma A.3.2.20 for excellent model categories

[HTT Lemma A.3.2.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882), April 2017,
printed p. 864: given a monoidal left Quillen functor `T : S → S'` between model categories
satisfying (A1)–(A4) of Definition A.3.2.16, if `S` satisfies (A5) then so does `S'`.

Definition A.3.2.12 states the invertibility hypothesis (A5) only for monoidal model
categories satisfying the hypotheses of Proposition A.3.2.4, one of which is that every
object is cofibrant. `IsExcellentModelCategory` therefore includes all-object cofibrancy
in (A5). Remark A.3.2.17 claims that (A1)–(A4) already force it, but this is refuted
(`SquareZeroCofibrancy.satisfiesAxioms_without_allObjectsCofibrant`).

* `isExcellentModelCategory_of_monoidal_isQuillenAdjunction` is the lemma with the
  hypothesis of A.3.2.4 that Definition A.3.2.12 presupposes for `S'`: if `S` is excellent,
  `S'` satisfies (A1)–(A4) and every object of `S'` is cofibrant, then `S'` is excellent.
* `isExcellentModelCategory_iff_allCofibrant_of_monoidal_isQuillenAdjunction`: under the
  printed hypotheses, `S'` satisfies (A5) exactly when every object of `S'` is cofibrant.
* `SquareZeroCofibrancy.not_isExcellentModelCategory_of_monoidal_isQuillenAdjunction`: the
  printed statement fails. Sets with injections, surjections and all maps as cofibrations,
  fibrations and weak equivalences form an excellent model category
  (`SquareZeroCofibrancy.isExcellentModelCategory_type`). The copower of the unit is a
  monoidal left Quillen functor from it to the square-zero model of Hub #3373, which
  satisfies (A1)–(A4) but has a noncofibrant object, so it does not satisfy (A5).
  Only the presupposition fails: condition (∗) of A.3.2.12 itself holds in the square-zero
  model (`SquareZeroCofibrancy.invertibilityHypothesis_counterexample`), since every map
  there is a weak equivalence (`invertibilityHypothesis_of_weakEquivalences_eq_top`).

The proof of the corrected lemma is
`MarkedCartesianExcellentModel.invertibilityHypothesis_of_monoidal_isQuillenAdjunction`,
which builds both enriched model structures of A.3.2.4.

The source erratum for Remark A.3.2.17 is
[Hub #3253](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3253).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w u u'

/-- Axioms (A1)–(A4) of HTT Definition A.3.2.16, with the same fields as
`IsExcellentModelCategory`. -/
structure SatisfiesAxiomsOneToFour (V : Type u) [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] [ModelCategory V] : Prop where
  /-- (A1): the category is presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{w} V
  /-- (A1): the cofibrations are the weakly saturated class of a set. -/
  exists_cofibrationGenerators :
    ∃ (I : MorphismProperty V) (_ : IsSmall.{w} I), cofibrations V = weakSaturation.{w} I
  /-- (A1): the trivial cofibrations are the weakly saturated class of a set. -/
  exists_trivialCofibrationGenerators :
    ∃ (J : MorphismProperty V) (_ : IsSmall.{w} J), trivialCofibrations V = weakSaturation.{w} J
  /-- (A2): every monomorphism is a cofibration. -/
  monomorphisms_le_cofibrations : monomorphisms V ≤ cofibrations V
  /-- (A2): the cofibrations are stable under products. -/
  cofibrations_isStableUnderProducts :
    ∀ K : Type w, (cofibrations V).IsStableUnderProductsOfShape K
  /-- (A3): the weak equivalences are stable under filtered colimits. -/
  weakEquivalences_isStableUnderFilteredColimits :
    (weakEquivalences V).IsStableUnderFilteredColimits.{w, w}
  /-- (A4): the tensor product is a left Quillen bifunctor. -/
  isLeftQuillenBifunctor_tensor : IsLeftQuillenBifunctor (curriedTensor V)

/-- An excellent model category satisfies (A1)–(A4). -/
theorem IsExcellentModelCategory.satisfiesAxiomsOneToFour {V : Type u} [Category.{w} V]
    [MonoidalCategory V] [SymmetricCategory V] [ModelCategory V]
    (h : IsExcellentModelCategory V) : SatisfiesAxiomsOneToFour V :=
  ⟨h.isLocallyPresentable, h.exists_cofibrationGenerators,
    h.exists_trivialCofibrationGenerators, h.monomorphisms_le_cofibrations,
    h.cofibrations_isStableUnderProducts, h.weakEquivalences_isStableUnderFilteredColimits,
    h.isLeftQuillenBifunctor_tensor⟩

namespace SatisfiesAxiomsOneToFour

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V] (h : SatisfiesAxiomsOneToFour V)

include h

/-- With all objects cofibrant, (A4) makes the localization monoidal. -/
theorem weakEquivalences_isMonoidal (hcof : ∀ X : V, IsCofibrant X) :
    (weakEquivalences V).IsMonoidal :=
  have : ∀ X : V, PreservesColimitsOfSize.{w, w} (tensorLeft X) :=
    h.isLeftQuillenBifunctor_tensor.1
  have : ∀ X : V, PreservesColimitsOfSize.{w, w} (tensorRight X) :=
    h.isLeftQuillenBifunctor_tensor.2.1
  weakEquivalences_isMonoidal_of_pushoutProduct hcof
    (fun P Q hP hQ hw ↦ (weakEquivalence_iff _).2
      ((h.isLeftQuillenBifunctor_tensor.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2
        (.inl hw)).2)
    (fun P Q hP hQ hw ↦ (weakEquivalence_iff _).2
      ((h.isLeftQuillenBifunctor_tensor.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2
        (.inr hw)).2)

/-- (A4) gives the preservation of the initial object used to state (A5). -/
theorem preservesColimit_empty_tensorLeft (X : V) :
    PreservesColimit (Functor.empty.{0} V) (tensorLeft X) :=
  have : PreservesColimitsOfSize.{w, w} (tensorLeft X) := h.isLeftQuillenBifunctor_tensor.1 X
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesColimitsOfSize_shrink _
  inferInstance

/-- (A4) gives the preservation of the initial object used to state (A5). -/
theorem preservesColimit_empty_tensorRight (X : V) :
    PreservesColimit (Functor.empty.{0} V) (tensorRight X) :=
  have : PreservesColimitsOfSize.{w, w} (tensorRight X) := h.isLeftQuillenBifunctor_tensor.2.1 X
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) := preservesColimitsOfSize_shrink _
  inferInstance

end SatisfiesAxiomsOneToFour

section Transfer

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W] [SymmetricCategory V] [SymmetricCategory W]
  [ModelCategory V] [ModelCategory W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {adj : F ⊣ G}

/-- **HTT Lemma A.3.2.20**, with the hypothesis of Proposition A.3.2.4 that
Definition A.3.2.12 presupposes for the target. Let `F` be a monoidal left Quillen functor
from an excellent model category `V` to a model category `W` satisfying (A1)–(A4) in which
every object is cofibrant. Then `W` satisfies (A5), so it is excellent. Without the
cofibrancy of the objects of `W` the conclusion fails, see
`SquareZeroCofibrancy.not_isExcellentModelCategory_of_monoidal_isQuillenAdjunction`. -/
theorem isExcellentModelCategory_of_monoidal_isQuillenAdjunction
    (hQ : IsQuillenAdjunction adj) (hV : IsExcellentModelCategory V)
    (hW : SatisfiesAxiomsOneToFour W) (hcofW : ∀ X : W, IsCofibrant X) :
    IsExcellentModelCategory W := by
  have := hV.isLocallyPresentable
  have := hW.isLocallyPresentable
  have := hV.weakEquivalences_isMonoidal
  have := hW.weakEquivalences_isMonoidal hcofW
  have := hV.satisfiesAxiomsOneToFour.preservesColimit_empty_tensorLeft
  have := hV.satisfiesAxiomsOneToFour.preservesColimit_empty_tensorRight
  have := hW.preservesColimit_empty_tensorLeft
  have := hW.preservesColimit_empty_tensorRight
  have hInv := MarkedCartesianExcellentModel.invertibilityHypothesis_of_monoidal_isQuillenAdjunction
    hV.exists_cofibrationGenerators hV.exists_trivialCofibrationGenerators
    hW.exists_cofibrationGenerators hW.exists_trivialCofibrationGenerators
    hV.weakEquivalences_isStableUnderFilteredColimits
    hW.weakEquivalences_isStableUnderFilteredColimits
    hV.isLeftQuillenBifunctor_tensor hW.isLeftQuillenBifunctor_tensor
    hV.allCofibrant hcofW hQ hV.invertibilityHypothesis
  exact ⟨hW.isLocallyPresentable, hW.exists_cofibrationGenerators,
    hW.exists_trivialCofibrationGenerators, hW.monomorphisms_le_cofibrations,
    hW.cofibrations_isStableUnderProducts, hW.weakEquivalences_isStableUnderFilteredColimits,
    hW.isLeftQuillenBifunctor_tensor, hcofW, ⟨inferInstance, inferInstance, inferInstance, hInv⟩⟩

/-- Under the printed hypotheses of HTT Lemma A.3.2.20, the target satisfies (A5) exactly
when every object of it is cofibrant, the hypothesis of A.3.2.4 needed to state (A5). -/
theorem isExcellentModelCategory_iff_allCofibrant_of_monoidal_isQuillenAdjunction
    (hQ : IsQuillenAdjunction adj) (hV : IsExcellentModelCategory V)
    (hW : SatisfiesAxiomsOneToFour W) :
    IsExcellentModelCategory W ↔ ∀ X : W, IsCofibrant X :=
  ⟨fun h ↦ h.allCofibrant, isExcellentModelCategory_of_monoidal_isQuillenAdjunction hQ hV hW⟩

end Transfer

section AllWeak

attribute [local instance] enrichedCategory

/-! ### Condition (∗) when every map is a weak equivalence -/

/-- In a localization at all maps of a category with an initial object, every hom set has
exactly one element. -/
private theorem localization_hom_unique {C : Type*} [Category* C] [HasInitial C]
    {D : Type*} [Category* D] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (hW : W = ⊤) (A B : D) : Nonempty (A ⟶ B) ∧ Subsingleton (A ⟶ B) := by
  let Z := L.obj (⊥_ C)
  have hinv {X Y : C} (f : X ⟶ Y) : IsIso (L.map f) :=
    Localization.inverts L W f (hW ▸ trivial)
  let e : L ≅ (Functor.const C).obj Z :=
    NatIso.ofComponents (fun X ↦ (asIso (L.map (initial.to X))).symm) fun {X Y} f ↦ by
      dsimp
      rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← L.map_comp, initial.to_comp]
  let : Localization.Lifting L W ((Functor.const C).obj Z) ((Functor.const D).obj Z) :=
    ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp)⟩
  let η := Localization.liftNatIso L W L ((Functor.const C).obj Z) (𝟭 D)
    ((Functor.const D).obj Z) e
  have key (a : A ⟶ B) : a = η.hom.app A ≫ η.inv.app B := by
    have h : a ≫ η.hom.app B = η.hom.app A := by simpa using η.hom.naturality a
    rw [← h, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id a).symm
  exact ⟨⟨η.hom.app A ≫ η.inv.app B⟩, ⟨fun a b ↦ (key a).trans (key b).symm⟩⟩

/-- If every hom set of the base has exactly one element, any two objects of the underlying
category of an enriched category are isomorphic. -/
private theorem forgetEnrichment_nonempty_iso {E : Type*} {_ : Category* E}
    {_ : MonoidalCategory E} (hE : ∀ A B : E, Nonempty (A ⟶ B) ∧ Subsingleton (A ⟶ B)) {D : Type*}
    {_ : EnrichedCategory E D} (a b : ForgetEnrichment E D) : Nonempty (a ≅ b) := by
  have h (a b : ForgetEnrichment E D) : Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) := by
    refine ⟨⟨ForgetEnrichment.homOf E (X := ForgetEnrichment.to E a)
      (Y := ForgetEnrichment.to E b) (hE _ _).1.some⟩, ⟨fun f g ↦ ?_⟩⟩
    have := (hE _ _).2.elim (ForgetEnrichment.homTo E f) (ForgetEnrichment.homTo E g)
    rw [← ForgetEnrichment.homOf_homTo E f, ← ForgetEnrichment.homOf_homTo E g, this]
  have := (h a a).2
  have := (h b b).2
  exact ⟨⟨(h a b).1.some, (h b a).1.some, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- If every map of the base is a weak equivalence, condition (∗) of HTT Definition A.3.2.12
holds: the homotopy category of every enriched category is indiscrete, so the map from a
nonempty enriched category to the pushout is a weak equivalence. This needs no cofibrancy. -/
theorem invertibilityHypothesis_of_weakEquivalences_eq_top {V : Type u} [Category.{w} V]
    [MonoidalCategory V] [ModelCategory V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal] (hW : weakEquivalences V = ⊤) :
    InvertibilityHypothesis V := by
  intro C f _ _ P h j _
  refine ⟨fun _ _ ↦ (weakEquivalence_iff _).2 (hW ▸ trivial), ⟨fun y ↦ ⟨ForgetEnrichment.of _
    (show TransportEnrichment (homotopyBase V) C from f.obj WalkingArrow.Obj.source),
    forgetEnrichment_nonempty_iso (E := localizedBase V) (fun A B ↦ localization_hom_unique
      (weakEquivalences V).Q (weakEquivalences V) hW A B) _ _⟩⟩⟩

end AllWeak

end HigherToposTheory.EnrichedModel

namespace HigherToposTheory.SquareZeroCofibrancy

open EnrichedModel MonoidalClosed

noncomputable section

universe u

attribute [local instance] enrichedCategory

/-! ### Sets with every map a weak equivalence are excellent -/

section TypeModel

local instance generatorIndexSmall' (ι : Type) : Small.{u} ι := small_lift.{0, u} ι

private theorem type_cofibrations_eq : cofibrations (Type u) = monomorphisms (Type u) := by
  ext X Y f
  exact (cofibration_iff f).symm.trans ((type_cofibration_iff f).trans (mono_iff_injective f).symm)

/-- The Cartesian pushout-product of two injections of sets is injective. -/
private theorem type_pushoutProduct_injective {X Y K L : Type u} {i : X ⟶ Y} {j : K ⟶ L}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (P : (curriedTensor (Type u)).PushoutObjObj i j) : Function.Injective P.ι := by
  have hl (p : Y ⊗ K) : P.ι (P.inl p) = (p.1, j p.2) :=
    ConcreteCategory.congr_hom P.inl_ι p
  have hr (p : X ⊗ L) : P.ι (P.inr p) = (i p.1, p.2) :=
    ConcreteCategory.congr_hom P.inr_ι p
  have hw (p : X ⊗ K) : P.inl (i p.1, p.2) = P.inr (p.1, j p.2) :=
    ConcreteCategory.congr_hom P.isPushout.w p
  intro a b hab
  rcases Types.eq_or_eq_of_isPushout P.isPushout a with ⟨⟨y, k⟩, rfl⟩ | ⟨⟨x, l⟩, rfl⟩ <;>
    rcases Types.eq_or_eq_of_isPushout P.isPushout b with ⟨⟨y', k'⟩, rfl⟩ | ⟨⟨x', l'⟩, rfl⟩
  · rw [hl, hl, Prod.mk.injEq] at hab
    dsimp only at hab
    obtain ⟨rfl, h⟩ := hab
    rw [hj h]
  · rw [hl, hr, Prod.mk.injEq] at hab
    dsimp only at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact hw (x', k)
  · rw [hr, hl, Prod.mk.injEq] at hab
    dsimp only at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact (hw (x, k')).symm
  · rw [hr, hr, Prod.mk.injEq] at hab
    dsimp only at hab
    obtain ⟨h, rfl⟩ := hab
    rw [hi h]

/-- Sets with injections, surjections and all maps as cofibrations, fibrations and weak
equivalences, and the Cartesian product, satisfy (A1)–(A4) of HTT Definition A.3.2.16. -/
theorem satisfiesAxiomsOneToFour_type : SatisfiesAxiomsOneToFour (Type u) where
  isLocallyPresentable := inferInstance
  exists_cofibrationGenerators := ⟨_, inferInstance, type_generated.1⟩
  exists_trivialCofibrationGenerators := ⟨_, inferInstance, type_generated.2⟩
  monomorphisms_le_cofibrations := type_cofibrations_eq.ge
  cofibrations_isStableUnderProducts K := by
    rw [type_cofibrations_eq]
    exact isStableUnderProductsOfShape_monomorphisms K
  weakEquivalences_isStableUnderFilteredColimits := by
    rw [type_weakEquivalences]
    exact ⟨fun _ ↦ ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩⟩
  isLeftQuillenBifunctor_tensor := by
    refine ⟨fun X ↦ (internalHomAdjunction₂.adj X).leftAdjoint_preservesColimits,
      fun Y ↦ ((internalHomAdjunction₂.adj Y).ofNatIsoLeft
        ((BraidedCategory.curriedBraidingNatIso (Type u)).app Y)).leftAdjoint_preservesColimits,
      fun X Y K L i j P hi hj ↦ ?_⟩
    have hP : Cofibration P.ι := (type_cofibration_iff _).2
      (type_pushoutProduct_injective ((type_cofibration_iff i).1 hi)
        ((type_cofibration_iff j).1 hj) P)
    exact ⟨hP, fun _ ↦ (mem_trivialCofibrations_iff _).2 ⟨hP, (weakEquivalence_iff _).2 trivial⟩⟩

/-- Every set is cofibrant. -/
theorem type_allCofibrant (X : Type u) : IsCofibrant X :=
  (isCofibrant_iff_of_isInitial (Types.isInitialPEmpty.to X) Types.isInitialPEmpty).2
    ((type_cofibration_iff _).2 fun a ↦ PEmpty.elim a)

/-- Every map is a weak equivalence, so the localization is monoidal. -/
scoped instance type_weakEquivalences_isMonoidal : (weakEquivalences (Type u)).IsMonoidal :=
  satisfiesAxiomsOneToFour_type.weakEquivalences_isMonoidal type_allCofibrant

/-- Sets with every map a weak equivalence satisfy the invertibility hypothesis (∗) of
HTT Definition A.3.2.12. -/
theorem invertibilityHypothesis_type : InvertibilityHypothesis (Type u) :=
  invertibilityHypothesis_of_weakEquivalences_eq_top type_weakEquivalences

/-- Sets with injections, surjections and all maps as cofibrations, fibrations and weak
equivalences, and the Cartesian product, form an excellent model category. -/
theorem isExcellentModelCategory_type : IsExcellentModelCategory (Type u) :=
  have h := satisfiesAxiomsOneToFour_type.{u}
  ⟨h.isLocallyPresentable, h.exists_cofibrationGenerators,
    h.exists_trivialCofibrationGenerators, h.monomorphisms_le_cofibrations,
    h.cofibrations_isStableUnderProducts, h.weakEquivalences_isStableUnderFilteredColimits,
    h.isLeftQuillenBifunctor_tensor, type_allCofibrant,
    ⟨inferInstance, h.preservesColimit_empty_tensorLeft, h.preservesColimit_empty_tensorRight,
      invertibilityHypothesis_type⟩⟩

end TypeModel

/-! ### The square-zero model satisfies (A1)–(A4) -/

private theorem counterexample_cofibrations_eq :
    cofibrations Counterexample.{u} = monomorphisms Counterexample.{u} := by
  ext X Y f
  exact (cofibration_iff f).symm.trans (cofibration_iff_mono f)

/-- The square-zero model of Hub #3373 satisfies (A1)–(A4) of HTT Definition A.3.2.16. -/
theorem satisfiesAxiomsOneToFour_counterexample :
    SatisfiesAxiomsOneToFour Counterexample.{u} := by
  obtain ⟨_, ⟨_, G, hG, hC, hT⟩, _, hF, ⟨hAdj, _, hPP⟩, _⟩ :=
    satisfiesAxioms_without_allObjectsCofibrant.{u}
  refine ⟨inferInstance, ⟨G, hG, hC⟩, ⟨G, hG, hT⟩, counterexample_cofibrations_eq.ge,
    fun K ↦ ?_, hF, fun X ↦ ?_, fun Y ↦ ?_, fun X Y K L i j P hi hj ↦ ?_⟩
  · rw [counterexample_cofibrations_eq]
    exact isStableUnderProductsOfShape_monomorphisms K
  · have := (hAdj X).1
    exact (Adjunction.ofIsLeftAdjoint (tensorLeft X)).leftAdjoint_preservesColimits
  · have := (hAdj Y).2
    exact (Adjunction.ofIsLeftAdjoint (tensorRight Y)).leftAdjoint_preservesColimits
  · obtain ⟨hc, hw⟩ := hPP i j P
    exact ⟨hc, fun _ ↦ (mem_trivialCofibrations_iff _).2 ⟨hc, hw⟩⟩

/-- Every map of the square-zero model is a weak equivalence, so its localization is
monoidal. -/
scoped instance counterexample_weakEquivalences_isMonoidal :
    (weakEquivalences Counterexample.{u}).IsMonoidal where
  whiskerLeft _ _ _ _ _ := trivial
  whiskerRight _ _ _ := trivial

/-- Condition (∗) of HTT Definition A.3.2.12 holds in the square-zero model, because every
map is a weak equivalence. What fails there is the presupposition of A.3.2.12 that every
object is cofibrant. -/
theorem invertibilityHypothesis_counterexample :
    letI := satisfiesAxiomsOneToFour_counterexample.{u}.preservesColimit_empty_tensorLeft
    letI := satisfiesAxiomsOneToFour_counterexample.{u}.preservesColimit_empty_tensorRight
    InvertibilityHypothesis Counterexample.{u} :=
  invertibilityHypothesis_of_weakEquivalences_eq_top product_weakEquivalences

/-! ### The copower of the unit -/

/-- The copower of the unit of the square-zero model: a set placed in degree zero. -/
abbrev copowerUnit : Type u ⥤ Counterexample.{u} := SquareZero.degreeZero (C := Base.{u})

/-- The copower of the unit is left adjoint to the degree-zero coordinate. -/
def copowerUnitAdjunction : copowerUnit.{u} ⊣ CategoryTheory.Prod.fst (Type u) Base.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := Prod.fst
          invFun := fun f ↦ (f, initial.to Y.2)
          left_inv := fun _ ↦ Prod.ext rfl (initialIsInitial.hom_ext _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.ext rfl (initialIsInitial.hom_ext _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The copower of the unit is a (strong) monoidal functor for the square-zero tensor. -/
scoped instance copowerUnitMonoidal : copowerUnit.{u}.Monoidal := SquareZero.degreeZeroMonoidal

/-- The copower of the unit is left Quillen: it preserves injections, and every map of the
square-zero model is a weak equivalence. -/
theorem copowerUnitAdjunction_isQuillenAdjunction :
    IsQuillenAdjunction copowerUnitAdjunction.{u} := by
  have hc ⦃X Y : Type u⦄ (f : X ⟶ Y) (hf : cofibrations (Type u) f) :
      cofibrations Counterexample.{u} (copowerUnit.map f) := by
    rw [← cofibration_iff, product_cofibration_iff]
    exact ⟨(type_cofibration_iff f).1 ((cofibration_iff f).2 hf), fun _ _ h ↦ h⟩
  exact ⟨hc, fun _ _ f hf ↦ (mem_trivialCofibrations_iff _).2
    ⟨(cofibration_iff _).2 (hc f ((cofibration_iff f).1 ((mem_trivialCofibrations_iff f).1 hf).1)),
      (weakEquivalence_iff (copowerUnit.map f)).2 trivial⟩⟩

/-- **HTT Lemma A.3.2.20 fails as printed.** The copower of the unit is a monoidal left
Quillen functor from an excellent model category of sets to the square-zero model, which
satisfies (A1)–(A4) of HTT Definition A.3.2.16. The square-zero model does not satisfy (A5),
because Definition A.3.2.12 is made only when every object is cofibrant, and the fold object
is not. Equivalently, the hypothesis of
`EnrichedModel.isExcellentModelCategory_of_monoidal_isQuillenAdjunction` that every object of
the target is cofibrant cannot be dropped. -/
theorem not_isExcellentModelCategory_of_monoidal_isQuillenAdjunction :
    IsExcellentModelCategory (Type u) ∧ SatisfiesAxiomsOneToFour Counterexample.{u} ∧
      Nonempty copowerUnit.{u}.Monoidal ∧ IsQuillenAdjunction copowerUnitAdjunction.{u} ∧
      ¬ IsExcellentModelCategory Counterexample.{u} :=
  ⟨isExcellentModelCategory_type, satisfiesAxiomsOneToFour_counterexample, ⟨inferInstance⟩,
    copowerUnitAdjunction_isQuillenAdjunction, fun h ↦ not_all_cofibrant h.allCofibrant⟩

end

end HigherToposTheory.SquareZeroCofibrancy
