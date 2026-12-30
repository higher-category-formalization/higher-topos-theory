module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter4.ModelStructureChange

import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherToposTheory.Chapter5.CoherentHomotopyFibers
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-!
# The projective and the injective model structure on enriched diagrams give the same nerve

Let `A` be a combinatorial simplicial model category and `C` a small simplicial category. The
category `A^C` of enriched functors has the projective and the injective model structure (HTT
Proposition A.3.3.2), and both are simplicial (HTT Remark A.3.3.4). HTT Proposition 4.2.4.4 compares
the nerve of the bifibrant objects of `A^C` with `Fun(S, N(A°))`, for an equivalence `ℭ[S] ⟶ C` or
the adjoint map `s : S ⟶ N(C)`.
[HTT Remark 4.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276) (April 9, 2017)
says that it makes no difference which of the two model structures one takes. This file proves the
remark for the whole model category `A`: the nerves of the projectively and of the injectively
bifibrant diagrams are categorically equivalent, and the equivalence is compatible with the
comparison maps up to homotopy. So one comparison map is a categorical equivalence if and only if
the other one is. The remark is not proved for chunks as HTT defines them; see below.

Proposition 4.2.4.4 is stated for a chunk `W` of `A` such that the diagrams with values in `W` are a
chunk of `A^C`. The comparison is proved here for every full subcategory `W` such that `W^C`
contains cofibrant replacements for the projective structure and fibrant replacements for the
injective one. By HTT Remark A.3.4.2, this holds if `W^C` is a chunk for both structures. HTT
Definition A.3.4.9 requires the chunk condition on `W^C` for the projective structure only, and this
does not give the injective fibrant replacements. For chunks in that sense the printed remark is
doubtful, by a paper argument which is not formalized (Hub #3965).

Proposition 4.2.4.4 is false as printed for chunks (Hub #3400) and is not used or claimed here. The
comparison holds for every `s : S ⟶ N(C)`, whether or not the comparison maps are equivalences.

## Method

The general result of `Chapter4/ModelStructureChange.lean` gives an equivalence
`f : N((A^C)°_P) ⟶ N((A^C)°_I)` and a weak equivalence from `F` to `f F` for each `F`. The
evaluation inverts pointwise weak equivalences, so it is compatible with `f`. For `W` the two nerves
are full subcategories of `N((A^C)°_I)`, one of them by means of `f`, and they have the same
essential image.

## Main definitions and results

- `evaluationMap`: the comparison map `N(D) ⟶ Fun(S, N(A'))` for full subcategories `D` of `A^C`
  and `A'` of `A`, and `chunkEvaluationMap` for the bifibrant objects in `W^C` and in `W`.
- `IsProjectiveDiagramModel`, `IsInjectiveDiagramModel`: the two model structures.
- `exists_nerve_equivalence_projective_injective` and
  `categoricalEquivalences_comparison_projective_iff_injective`: the remark for `W = A`.
- `exists_nerve_equivalence_projective_injective_chunk` and
  `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective`: the comparison for `W`,
  if `W^C` contains both kinds of replacements.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

universe u a h e b

namespace HigherToposTheory

open SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

section FullyFaithful

/-- Two maps into an ∞-category are homotopic if their composites with a fully faithful functor
are. -/
private theorem areHomotopic_of_comp_fullyFaithful {K X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {j : X ⟶ Y} (hj : SimplicialMap.IsFullyFaithful j) {f g : K ⟶ X}
    (h : AreHomotopic (f ≫ j) (g ≫ j)) : AreHomotopic f g := by
  have := fullSubcategory_quasicategory (essentialImageProperty j)
  obtain ⟨r, hr, -⟩ := (categoricalEquivalences_iff_exists_inverse (toEssentialImage j)).1
    (categoricalEquivalences_toEssentialImage hj)
  have hr' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have h₁ : AreHomotopic (f ≫ toEssentialImage j) (g ≫ toEssentialImage j) :=
    SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ (by simpa using h)
  have h₂ := h₁.comp_right r
  rw [Category.assoc, Category.assoc] at h₂
  simpa using (hr'.comp_left f).symm.trans (h₂.trans (hr'.comp_left g))

private theorem areHomotopic_of_comp_ihom_map {K S X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {j : X ⟶ Y} (hj : SimplicialMap.IsFullyFaithful j)
    {f g : K ⟶ (ihom S).obj X}
    (h : AreHomotopic (f ≫ (ihom S).map j) (g ≫ (ihom S).map j)) : AreHomotopic f g := by
  have := functorSimplicialSet_quasicategory S X
  have := functorSimplicialSet_quasicategory S Y
  have e {Z : SSet.{u}} [Z.Quasicategory] (a b : S ⊗ K ⟶ Z) :
      AreHomotopic (MonoidalClosed.curry a) (MonoidalClosed.curry b) ↔ AreHomotopic a b := by
    have := functorSimplicialSet_quasicategory S Z
    exact (areHomotopic_iff_areLeftHomotopic (C := (ihom S).obj Z) _ _).trans
      ((areLeftHomotopic_curry_iff a b).trans (areHomotopic_iff_areLeftHomotopic a b).symm)
  obtain ⟨f, rfl⟩ : ∃ f', MonoidalClosed.curry f' = f := ⟨_, MonoidalClosed.curry_uncurry f⟩
  obtain ⟨g, rfl⟩ : ∃ g', MonoidalClosed.curry g' = g := ⟨_, MonoidalClosed.curry_uncurry g⟩
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_right, e] at h
  exact (e f g).2 (areHomotopic_of_comp_fullyFaithful hj h)

/-- Two fully faithful functors with the same essential image have equivalent sources. -/
private theorem exists_equivalence_of_essentialImage_eq {X Y Z : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] [Z.Quasicategory] {a : X ⟶ Z} {b : Y ⟶ Z}
    (ha : SimplicialMap.IsFullyFaithful a) (hb : SimplicialMap.IsFullyFaithful b)
    (h : essentialImageProperty a = essentialImageProperty b) :
    ∃ g : X ⟶ Y, categoricalEquivalences g ∧ AreHomotopic a (g ≫ b) := by
  obtain ⟨e, he, rfl⟩ : ∃ e : X ⟶ (essentialImageSubcategory b : SSet.{u}),
      categoricalEquivalences e ∧ e ≫ (essentialImageSubcategory b).ι = a := by
    rw [essentialImageSubcategory, ← h]
    exact ⟨toEssentialImage a, categoricalEquivalences_toEssentialImage ha, toEssentialImage_ι a⟩
  have := fullSubcategory_quasicategory (essentialImageProperty b)
  obtain ⟨r, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse (toEssentialImage b)).1
    (categoricalEquivalences_toEssentialImage hb)
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨_, h₂, h₁⟩
  refine ⟨e ≫ r, categoricalEquivalences.comp_mem _ _ he hr, ?_⟩
  have h₃ := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).comp_left e).comp_right
    (essentialImageSubcategory b).ι
  simp only [Category.assoc, Category.comp_id, toEssentialImage_ι] at h₃
  simpa using h₃.symm
private theorem areHomotopic_of_restrict {X X' Y Y' S T T' : SSet.{u}} [T.Quasicategory]
    [T'.Quasicategory] {i : X ⟶ X'} {i' : Y ⟶ Y'} {f : X' ⟶ Y'} {g : X ⟶ Y}
    (hg : AreHomotopic (i ≫ f) (g ≫ i')) {j : T ⟶ T'} (hj : SimplicialMap.IsFullyFaithful j)
    {k : X ⟶ (ihom S).obj T} {l : Y ⟶ (ihom S).obj T} {k' : X' ⟶ (ihom S).obj T'}
    {l' : Y' ⟶ (ihom S).obj T'} (hk : k ≫ (ihom S).map j = i ≫ k')
    (hl : l ≫ (ihom S).map j = i' ≫ l') (h : AreHomotopic k' (f ≫ l')) :
    AreHomotopic k (g ≫ l) := by
  refine areHomotopic_of_comp_ihom_map hj ?_
  rw [Category.assoc, hk, hl]
  have h₁ := h.comp_left i
  have h₂ := hg.comp_right l'
  rw [Category.assoc, Category.assoc] at h₂
  exact h₁.trans h₂

end FullyFaithful

section Underlying

variable (B : Type b) [Category.{h} B] [EnrichedOrdinaryCategory V B]

/-- The model structure on the underlying category of `B` as an enriched category, which
corresponds to a given model structure on `B`. -/
@[expose, implicit_reducible] def underlyingModel [ModelCategory B] : ModelCategory (U B) :=
  let E : U B ≌ B := ForgetEnrichment.equiv V
  letI : CategoryWithCofibrations (U B) := ⟨(cofibrations B).inverseImage E.functor⟩
  letI : CategoryWithFibrations (U B) := ⟨(fibrations B).inverseImage E.functor⟩
  letI : CategoryWithWeakEquivalences (U B) := ⟨(weakEquivalences B).inverseImage E.functor⟩
  ModelCategory.transport E rfl rfl rfl

variable [ModelCategory B]

attribute [local instance] underlyingModel

theorem underlyingModel_isCofibrant_iff (x : B) :
    IsCofibrant (ForgetEnrichment.of V x) ↔ IsCofibrant x := by
  let E : U B ≌ B := ForgetEnrichment.equiv V
  let z : U B := ForgetEnrichment.of V x
  exact (isCofibrant_iff_of_isInitial (initial.to z) initialIsInitial).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isCofibrant_iff_of_isInitial (E.functor.map (initial.to z))
        (initialIsInitial.isInitialObj E.functor _)).symm)

theorem underlyingModel_isFibrant_iff (x : B) :
    IsFibrant (ForgetEnrichment.of V x) ↔ IsFibrant x := by
  let E : U B ≌ B := ForgetEnrichment.equiv V
  let z : U B := ForgetEnrichment.of V x
  exact (isFibrant_iff_of_isTerminal (terminal.from z) terminalIsTerminal).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isFibrant_iff_of_isTerminal (E.functor.map (terminal.from z))
        (terminalIsTerminal.isTerminalObj E.functor _)).symm)

variable {B} in
theorem underlying_isSimplicialModelCategory (hB : IsSimplicialModelCategory.{u} B) :
    IsSimplicialModelCategory.{u} (U B) := by
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  rw [← isEnrichedModelCategory_iff_isSimplicialModelCategory,
    isEnrichedModelCategory_iff_pullbackComparison] at hB ⊢
  obtain ⟨⟨T⟩, ⟨R⟩, hP⟩ := hB
  refine ⟨⟨⟨T.tensor, T.unit, T.represents⟩⟩, ⟨⟨R.cotensor, R.counit, R.represents⟩⟩, ?_⟩
  intro X Y A D i p P hi hp
  let E : U B ≌ B := ForgetEnrichment.equiv V
  have hr (Z : U B) : eHomWhiskerRight V (E.functor.map i) (E.functor.obj Z) =
      eHomWhiskerRight V i Z := by
    simp only [eHomWhiskerRight]
    exact congrArg (fun k ↦ (λ_ _).inv ≫ k ▷ _ ≫ eComp V _ _ _)
      ((eHomEquiv V).apply_symm_apply _)
  have hl (Z : U B) : eHomWhiskerLeft V (E.functor.obj Z) (E.functor.map p) =
      eHomWhiskerLeft V Z p := by
    simp only [eHomWhiskerLeft]
    exact congrArg (fun k ↦ (ρ_ _).inv ≫ _ ◁ k ≫ eComp V _ _ _)
      ((eHomEquiv V).apply_symm_apply _)
  let P' : (eHomFunctor V B).PullbackObjObj (E.functor.map i) (E.functor.map p) :=
    { pt := P.pt
      fst := P.fst
      snd := P.snd
      isPullback := by
        have hP := P.isPullback
        change IsPullback _ _ (eHomWhiskerLeft V X p) (eHomWhiskerRight V i D) at hP
        rw [← hl, ← hr] at hP
        exact hP
      π := P.π
      π_fst := P.π_fst.trans (hr _).symm
      π_snd := P.π_snd.trans (hl _).symm }
  exact hP _ _ P' ⟨hi.1⟩ ⟨hp.1⟩ |>.imp id fun h hw ↦ h (hw.imp (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩))

end Underlying

section Evaluation

open EnrichedFunctorCategory CartesianMonoidalCategory

variable {E : Type e} [EnrichedCategory V E] {C : Type u} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- Naturality of a simplex of the simplicial Hom of enriched functors, in terms of simplices. -/
private theorem diagramHom_naturality {F G : EnrichedFunctor V C A} {n : SimplexCategoryᵒᵖ}
    (t : (diagramEnrichedHom F G).obj n) {x y : C} (f : (x ⟶[V] y).obj n) :
    (eComp V _ _ _).app n ((F.map x y).app n f, (diagramEnrichedHomProjection F G y).app n t) =
      (eComp V _ _ _).app n
        ((diagramEnrichedHomProjection F G x).app n t, (G.map x y).app n f) := by
  have hn := (diagramEnrichedHomEquiv F G _ (𝟙 _)).naturality x y
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, Category.id_comp,
    Category.id_comp] at hn
  exact congr($(hn).app n (t, f))

private theorem comp_middle {W X Y Y' Z T : A} {n : SimplexCategoryᵒᵖ}
    (f : (W ⟶[V] X).obj n) {g : (X ⟶[V] Y).obj n} {g' : (X ⟶[V] Y').obj n}
    {h : (Y ⟶[V] Z).obj n} {h' : (Y' ⟶[V] Z).obj n} (k : (Z ⟶[V] T).obj n)
    (w : (eComp V _ _ _).app n (g, h) = (eComp V _ _ _).app n (g', h')) :
    (eComp V W Y T).app n ((eComp V _ _ _).app n (f, g), (eComp V _ _ _).app n (h, k)) =
      (eComp V W Y' T).app n ((eComp V _ _ _).app n (f, g'), (eComp V _ _ _).app n (h', k)) := by
  have key {Y : A} (g : (X ⟶[V] Y).obj n) (h : (Y ⟶[V] Z).obj n) :
      (eComp V W Y T).app n ((eComp V _ _ _).app n (f, g), (eComp V _ _ _).app n (h, k)) =
        (eComp V W Z T).app n ((eComp V W X Z).app n (f, (eComp V _ _ _).app n (g, h)), k) := by
    have h₁ := congr($(e_assoc V W X Y Z).app n (f, g, h))
    have h₂ := congr($(e_assoc V W Y Z T).app n ((eComp V W X Y).app n (f, g), h, k))
    exact h₂.symm.trans (congrArg (fun l ↦ (eComp V W Z T).app n (l, k)) h₁)
  rw [key, key, w]

/-- The projection of the simplicial Hom of diagrams to the simplicial Hom of the values at `c`. -/
@[expose] def evaluationHom (F G : EnrichedFunctorCategory V C A) (c : C) :
    (F ⟶[V] G) ⟶ (F.toEnrichedFunctor.obj c ⟶[V] G.toEnrichedFunctor.obj c) :=
  diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor c

/-- For enriched functors `σ : E ⟶ C` and `τ : E ⟶ A^C`, the enriched functor
`E ⟶ A`, `x ↦ τ(x)(σ(x))`. -/
@[expose] def evaluateAlong (σ : EnrichedFunctor V E C)
    (τ : EnrichedFunctor V E (EnrichedFunctorCategory V C A)) : EnrichedFunctor V E A where
  obj x := (τ.obj x).toEnrichedFunctor.obj (σ.obj x)
  map x y := lift (τ.map x y ≫ evaluationHom _ _ (σ.obj x))
    (σ.map x y ≫ (τ.obj y).toEnrichedFunctor.map _ _) ≫ eComp V _ _ _
  map_id x := by
    have h₁ : eId V x ≫ τ.map x x ≫ evaluationHom _ _ (σ.obj x) = eId V _ := by
      rw [EnrichedFunctor.map_id_assoc]
      exact diagram_eId_π _ _
    have h₂ : eId V x ≫ σ.map x x ≫ (τ.obj x).toEnrichedFunctor.map _ _ = eId V _ := by
      rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id]
    rw [comp_lift_assoc, h₁, h₂]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro t
    exact congr($(e_id_comp V _ _).app n ((eId V _).app n t))
  map_comp x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    have h₁ : (evaluationHom _ _ (σ.obj x)).app n ((τ.map x z).app n
        ((eComp V x y z).app n (f, g))) = (eComp V _ _ _).app n
          ((evaluationHom _ _ (σ.obj x)).app n ((τ.map x y).app n f),
            (evaluationHom _ _ (σ.obj x)).app n ((τ.map y z).app n g)) := by
      have hc := τ.map_comp x y z =≫ evaluationHom _ _ (σ.obj x)
      have hd := diagram_eComp_π (τ.obj x) (τ.obj y) (τ.obj z) (σ.obj x)
      exact congr($(hc).app n (f, g)).trans
        congr($(hd).app n ((τ.map x y).app n f, (τ.map y z).app n g))
    have h₂ : ((τ.obj z).toEnrichedFunctor.map _ _).app n ((σ.map x z).app n
        ((eComp V x y z).app n (f, g))) = (eComp V _ _ _).app n
          (((τ.obj z).toEnrichedFunctor.map _ _).app n ((σ.map x y).app n f),
            ((τ.obj z).toEnrichedFunctor.map _ _).app n ((σ.map y z).app n g)) := by
      have hc := σ.map_comp x y z =≫ (τ.obj z).toEnrichedFunctor.map _ _
      have hd := (τ.obj z).toEnrichedFunctor.map_comp (σ.obj x) (σ.obj y) (σ.obj z)
      exact congr($(hc).app n (f, g)).trans
        congr($(hd).app n ((σ.map x y).app n f, (σ.map y z).app n g))
    exact (congrArg₂ (fun k l ↦ (eComp V _ _ _).app n (k, l)) h₁ h₂).trans
      (comp_middle _ _ (diagramHom_naturality _ _).symm)

/-- The enriched inclusion of a full subcategory. -/
@[expose] def fullInclusion {T : Type b} [EnrichedCategory V T] (P : T → Prop) :
    EnrichedFunctor V (FullSubcategory P) T where
  obj := Subtype.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V T).map_comp x.val y.val z.val

/-- The enriched inclusion of one full subcategory into a larger one. -/
@[expose] def fullInclusionOfLE {T : Type b} [EnrichedCategory V T] {P P' : T → Prop}
    (h : ∀ x, P x → P' x) : EnrichedFunctor V (FullSubcategory P) (FullSubcategory P') where
  obj x := ⟨x.val, h _ x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V T).map_comp x.val y.val z.val

variable {P P' : EnrichedFunctorCategory V C A → Prop} {Q : A → Prop}

/-- The functor `evaluateAlong` for a diagram category restricted to the diagrams with property
`P`, if the values of these diagrams have property `Q`. -/
@[expose] def evaluateFull (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (σ : EnrichedFunctor V E C) (τ : EnrichedFunctor V E (FullSubcategory P)) :
    EnrichedFunctor V E (FullSubcategory Q) where
  obj x := ⟨(evaluateAlong σ (τ.comp V (fullInclusion P))).obj x, h _ (τ.obj x).property _⟩
  map := (evaluateAlong σ (τ.comp V (fullInclusion P))).map
  map_id := (evaluateAlong σ (τ.comp V (fullInclusion P))).map_id
  map_comp := (evaluateAlong σ (τ.comp V (fullInclusion P))).map_comp

private theorem evaluateFull_precomp {E' : Type e} [EnrichedCategory V E']
    (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) (R : EnrichedFunctor V E' E)
    (σ : EnrichedFunctor V E C) (τ : EnrichedFunctor V E (FullSubcategory P)) :
    evaluateFull h (R.comp V σ) (R.comp V τ) = R.comp V (evaluateFull h σ τ) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  rfl

private theorem evaluateFull_ofLE (h' : ∀ F, P' F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (hP : ∀ F, P F → P' F) (σ : EnrichedFunctor V E C)
    (τ : EnrichedFunctor V E (FullSubcategory P)) :
    evaluateFull h' σ (τ.comp V (fullInclusionOfLE hP)) =
      evaluateFull (fun F hF ↦ h' F (hP F hF)) σ τ := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  rfl

/-- The evaluation at an object of the index category, as an enriched functor. -/
@[expose] def evaluationAt (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) (c : C) :
    EnrichedFunctor V (FullSubcategory P) (FullSubcategory Q) where
  obj F := ⟨F.val.toEnrichedFunctor.obj c, h _ F.property c⟩
  map F G := evaluationHom F.val G.val c
  map_id F := diagram_eId_π F.val c
  map_comp F G H := diagram_eComp_π F.val G.val H.val c

private theorem evaluateFull_constant (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (c : U C) (τ : EnrichedFunctor V E (FullSubcategory P)) :
    evaluateFull h (LeanFormalizations.Quasicategories.EnrichedOver.constant V E c) τ =
      τ.comp V (evaluationAt h c) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  let F := (τ.obj y).val.toEnrichedFunctor
  have h₁ : eHomEquiv V (𝟙 c) ≫ F.map c c = eId V (F.obj c) :=
    (congrArg (· ≫ F.map c c) (eHomEquiv_id V c)).trans (F.map_id c)
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro t
  let r := (evaluationHom (τ.obj x).val (τ.obj y).val c).app n ((τ.map x y).app n t)
  exact (congrArg (fun k ↦ (eComp V _ _ _).app n (r, k)) congr($(h₁).app n PUnit.unit)).trans
    congr($(e_comp_id V _ _).app n r)

open LeanFormalizations.Quasicategories in
/-- The pairing `N(C) × N(D) ⟶ N(A')`, for a full subcategory `D` of `A^C` and a full subcategory
`A'` of `A` which contains the values of the diagrams in `D`. A pair of `n`-simplices
`σ : ℭ[Δⁿ] ⟶ C` and `τ : ℭ[Δⁿ] ⟶ D` goes to `x ↦ τ(x)(σ(x))`. -/
@[expose] def evaluationPairing (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) :
    (SSet.uliftFunctor.{a, u}).obj (nerve C) ⊗ nerve (FullSubcategory P) ⟶
      nerve (FullSubcategory Q) where
  app _ := ↾fun p ↦ evaluateFull h p.1.down p.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact evaluateFull_precomp h _ _ _

/-- The comparison map `N(D) ⟶ Fun(S, N(A'))` of HTT Proposition 4.2.4.4. -/
@[expose] def evaluationMap (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) {S : SSet.{u}}
    (s : S ⟶ nerve C) : nerve (FullSubcategory P) ⟶
      (ihom ((SSet.uliftFunctor.{a, u}).obj S)).obj (nerve (FullSubcategory Q)) :=
  MonoidalClosed.curry ((SSet.uliftFunctor.{a, u}).map s ▷ _ ≫ evaluationPairing h)

theorem enrichedNerveMap_evaluationMap (h' : ∀ F, P' F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (hP : ∀ F, P F → P' F) {S : SSet.{u}} (s : S ⟶ nerve C) :
    ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hP) ≫ evaluationMap h' s =
      evaluationMap (fun F hF ↦ h' F (hP F hF)) s := by
  rw [evaluationMap, ← MonoidalClosed.curry_natural_left, evaluationMap]
  congr 1

/-- The comparison map is natural in the full subcategory of `A`. -/
theorem evaluationMap_comp_enrichedNerveMap {Q' : A → Prop}
    (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) (hQ : ∀ x, Q x → Q' x) {S : SSet.{u}}
    (s : S ⟶ nerve C) :
    evaluationMap h s ≫ (ihom _).map
        (ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hQ)) =
      evaluationMap (fun F hF c ↦ hQ _ (h F hF c)) s := by
  rw [evaluationMap, ← MonoidalClosed.curry_natural_right, evaluationMap]
  congr 1

private theorem map_constant {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (c : U C) :
    (nerve C).map θ (LeanFormalizations.Quasicategories.EnrichedOver.constant V
      (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) c) =
    LeanFormalizations.Quasicategories.EnrichedOver.constant V
      (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1)))) c := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  exact Category.comp_id _

/-- The map of nerves given by the evaluation at `c`. -/
private def evaluationAtNerveMap (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c)) (c : C) :
    nerve (FullSubcategory P) ⟶ nerve (FullSubcategory Q) where
  app _ := ↾fun s ↦ s.comp V (evaluationAt h c)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

open LeanFormalizations.Quasicategories in
/-- The component of the comparison map at a vertex of `S` over the object `c` is the evaluation
at `c`. -/
private theorem evaluationMap_evaluation (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    {S : SSet.{u}} (s : S ⟶ nerve C) (a₀ : ((SSet.uliftFunctor.{a, u}).obj S) _⦋0⦌) :
    evaluationMap h s ≫ PointwiseIsomorphisms.evaluation _ _ a₀ =
      evaluationAtNerveMap h (simplicialNerveVertexEquiv (U C) (s.app _ a₀.down)) := by
  let c := simplicialNerveVertexEquiv (U C) (s.app _ a₀.down)
  have hc : s.app _ a₀.down = EnrichedOver.constant V _ c :=
    ((simplicialNerveVertexEquiv (U C)).symm_apply_apply _).symm
  have h₀ : evaluationMap h s ≫ PointwiseIsomorphisms.evaluation _ _ a₀ =
      lift (SSet.const a₀) (𝟙 _) ≫ (SSet.uliftFunctor.{a, u}).map s ▷ _ ≫
        evaluationPairing h := by
    have hu (G : (SSet.uliftFunctor.{a, u}).obj S ⊗ nerve (FullSubcategory P) ⟶
        nerve (FullSubcategory Q)) : MonoidalClosed.curry G ≫
          PointwiseIsomorphisms.evaluation _ _ a₀ = lift (SSet.const a₀) (𝟙 _) ≫ G := by
      have hG : _ ◁ MonoidalClosed.curry G ≫ (ihom.ev _).app _ = G :=
        (MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry G)
      conv_rhs => rw [← hG]
      rw [PointwiseIsomorphisms.evaluation, comp_lift_assoc, lift_whiskerLeft_assoc,
        SSet.comp_const, Category.comp_id, Category.id_comp]
    exact hu _
  rw [h₀, lift_whiskerRight_assoc, SSet.const_comp]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro t
  have h₁ : ((SSet.const (((SSet.uliftFunctor.{a, u}).map s).app _ a₀)).app n t).down =
      EnrichedOver.constant V _ c :=
    (congrArg ((nerve C).map (n.unop.const _ 0).op) hc).trans (map_constant _ c)
  exact (congrArg (fun k ↦ evaluateFull h k t) h₁).trans (evaluateFull_constant h c t)

end Evaluation

section Comparison

open EnrichedFunctorCategory

variable {C : Type u} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A] [ModelCategory A]

attribute [local instance] underlyingModel

private theorem isIso_homMk_of_weakEquivalence {A : Type a} [EnrichedCategory V A]
    [ModelCategory (U A)] (hA : IsSimplicialModelCategory.{u} (U A))
    {x y : (nerve (BifibrantCategory A)) _⦋0⦌} (e : Edge x y)
    (he : WeakEquivalence ((bifibrantInclusion A).forget.map (homOfNerveEdge e))) :
    IsIso (HomotopyCategory.homMk e) := by
  have h₁ : (bifibrantNerveToLocalization hA).map (HomotopyCategory.homMk e) =
      (weakEquivalences (U A)).Q.map ((bifibrantInclusion A).forget.map (homOfNerveEdge e)) :=
    nerveToLocalization_map_homMk _ _ _ e
  have h₂ := Localization.inverts (weakEquivalences (U A)).Q (weakEquivalences (U A)) _
    ((weakEquivalence_iff _).1 he)
  have : IsIso ((bifibrantNerveToLocalization hA).map (HomotopyCategory.homMk e)) :=
    h₁ ▸ h₂
  exact isIso_of_reflects_iso _ (bifibrantNerveToLocalization hA)

theorem quasicategory_nerve_bifibrantCategory {A : Type a} [EnrichedCategory V A]
    [ModelCategory (U A)] (hA : IsSimplicialModelCategory.{u} (U A)) :
    (nerve (BifibrantCategory A)).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (U (BifibrantCategory A)) _ _ fun x y ↦ by
    have : IsCofibrant (ForgetEnrichment.of V (ForgetEnrichment.to V x).val) := x.property.1
    have : IsFibrant (ForgetEnrichment.of V (ForgetEnrichment.to V y).val) := y.property.2
    exact IsSimplicialModelCategory.kanComplex_eHom hA
      (ForgetEnrichment.of V (ForgetEnrichment.to V x).val)
      (ForgetEnrichment.of V (ForgetEnrichment.to V y).val)

/-- The objects which are fibrant and cofibrant for a given model structure. -/
@[expose] def BifibrantFor {B : Type b} [Category.{h} B] (M : ModelCategory B) (x : B) : Prop :=
  letI := M
  IsCofibrant x ∧ IsFibrant x

private theorem bifibrantFor_eq {B : Type b} [Category.{h} B] [EnrichedOrdinaryCategory V B]
    [M : ModelCategory B] : BifibrantFor M = Bifibrant B :=
  funext fun x ↦ propext (and_congr (underlyingModel_isCofibrant_iff B x)
    (underlyingModel_isFibrant_iff B x)).symm

private theorem quasicategory_nerve_fullSubcategory {B : Type b} [Category.{h} B]
    [EnrichedOrdinaryCategory V B] {M : ModelCategory B}
    (hM : letI := M; IsSimplicialModelCategory.{u} B) {P : B → Prop}
    (hP : ∀ x, P x → BifibrantFor M x) : (nerve (FullSubcategory P)).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (U (FullSubcategory P)) _ _ fun x y ↦ by
    let := M
    have := (hP _ (ForgetEnrichment.to V x).property).1
    have := (hP _ (ForgetEnrichment.to V y).property).2
    exact IsSimplicialModelCategory.kanComplex_eHom hM
      (ForgetEnrichment.to V x).val (ForgetEnrichment.to V y).val

/-- The inclusion between two full subcategories of bifibrant objects gives a fully faithful map of
nerves. -/
private theorem isFullyFaithful_nerve_fullInclusionOfLE {B : Type b} [Category.{h} B]
    [EnrichedOrdinaryCategory V B] {M : ModelCategory B}
    (hM : letI := M; IsSimplicialModelCategory.{u} B) {P P' : B → Prop} (hP : ∀ x, P x → P' x)
    (hP' : ∀ x, P' x → BifibrantFor M x) :
    SimplicialMap.IsFullyFaithful (ModelStructureChange.enrichedNerveMap
      (fullInclusionOfLE hP)) := by
  let := M
  have k {R : B → Prop} (hR : ∀ x, R x → BifibrantFor M x) (x y : U (FullSubcategory R)) :
      (x ⟶[V] y).KanComplex := by
    have := (hR _ (ForgetEnrichment.to V x).property).1
    have := (hR _ (ForgetEnrichment.to V y).property).2
    exact IsSimplicialModelCategory.kanComplex_eHom hM
      (ForgetEnrichment.to V x).val (ForgetEnrichment.to V y).val
  have := k (fun x hx ↦ hP' x (hP x hx))
  have := k hP'
  exact (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve (C := U (FullSubcategory P))
    (D := U (FullSubcategory P')) (fullInclusionOfLE hP)).1 fun x y ↦
      inferInstanceAs (IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 _)))

/-- Two bifibrant objects are equivalent in the nerve if both receive a weak equivalence from the
same object. -/
private theorem nonempty_iso_of_weakEquivalences {B : Type b} [Category.{h} B]
    [EnrichedOrdinaryCategory V B] {M : ModelCategory B}
    (hM : letI := M; IsSimplicialModelCategory.{u} B)
    {x y : (nerve (FullSubcategory (BifibrantFor M))) _⦋0⦌} {z : B}
    (s : z ⟶ (simplicialNerveVertexEquiv (U (FullSubcategory (BifibrantFor M))) x).val)
    (t : z ⟶ (simplicialNerveVertexEquiv (U (FullSubcategory (BifibrantFor M))) y).val)
    (hs : letI := M; WeakEquivalence s) (ht : letI := M; WeakEquivalence t) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let := M
  have hB := underlying_isSimplicialModelCategory hM
  have key (R : B → Prop) (hR : R = Bifibrant B) {x y : (nerve (FullSubcategory R)) _⦋0⦌}
      (s : z ⟶ (simplicialNerveVertexEquiv (U (FullSubcategory R)) x).val)
      (t : z ⟶ (simplicialNerveVertexEquiv (U (FullSubcategory R)) y).val)
      (hs : WeakEquivalence s) (ht : WeakEquivalence t) :
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
    subst hR
    let L := (weakEquivalences (U B)).Q
    let i {w : B} (r : z ⟶ w) (hr : WeakEquivalence r) :
        L.obj (ForgetEnrichment.of V z) ≅ L.obj (ForgetEnrichment.of V w) :=
      Localization.isoOfHom L (weakEquivalences (U B)) ((ForgetEnrichment.equiv V).inverse.map r)
        (by
          change weakEquivalences B ((eHomEquiv V).symm ((eHomEquiv V) r))
          rw [Equiv.symm_apply_apply]
          exact hr.1)
    exact ⟨(bifibrantNerveToLocalization hB).preimageIso ((i s hs).symm ≪≫ i t ht)⟩
  exact key _ bifibrantFor_eq s t hs ht

local notation "𝒟" => EnrichedFunctorCategory V C A

/-- The comparison map sends an edge of the nerve whose underlying transformation consists of weak
equivalences to an equivalence. -/
private theorem isIso_homMk_map_evaluationMap (hA : IsSimplicialModelCategory.{u} A) {P : 𝒟 → Prop}
    (h : ∀ F, P F → ∀ c, Bifibrant A (F.toEnrichedFunctor.obj c)) {S : SSet.{u}} (s : S ⟶ nerve C)
    {x y : (nerve (FullSubcategory P)) _⦋0⦌} (e : Edge x y)
    (he : ∀ c, weakEquivalences A (component ((ForgetEnrichment.equiv V (D := 𝒟)).functor.map
      ((fullInclusion P).forget.map (homOfNerveEdge e))) c)) :
    IsIso (HomotopyCategory.homMk (e.map (evaluationMap h s))) := by
  have hA' := underlying_isSimplicialModelCategory hA
  have := quasicategory_nerve_bifibrantCategory hA'
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
    fun a₀ ↦ ?_
  let c := simplicialNerveVertexEquiv (U C) (s.app _ a₀.down)
  let e' := e.map (evaluationAtNerveMap h c)
  refine isIso_homMk_of_edge_eq e' _ ?_ ?_
  · exact congr($(evaluationMap_evaluation h s a₀).app _ e.edge).symm
  · refine isIso_homMk_of_weakEquivalence hA' e' ?_
    have h₁ : homOfNerveEdge e' = (evaluationAt h c).forget.map (homOfNerveEdge e) :=
      homOfNerveEdge_comp (evaluationAt h c) e e' rfl
    let g := homOfNerveEdge e
    let k := (ForgetEnrichment.equiv V (D := 𝒟)).functor.map ((fullInclusion P).forget.map g)
    have h₂ : (ForgetEnrichment.equiv V (D := A)).functor.map
        ((bifibrantInclusion A).forget.map ((evaluationAt h c).forget.map g)) = component k c := by
      apply (eHomEquiv V).injective
      refine ((eHomEquiv V).apply_symm_apply _).trans (Eq.trans ?_ (diagram_eHomEquiv_π k c))
      refine Eq.trans ?_ (congrArg (· ≫ evaluationHom _ _ c)
        ((eHomEquiv V).apply_symm_apply _)).symm
      exact (Category.comp_id (obj := V) _).trans
        (congrArg (· ≫ evaluationHom _ _ c) (Category.comp_id (obj := V) _)).symm
    rw [h₁]
    refine ⟨?_⟩
    change weakEquivalences A ((ForgetEnrichment.equiv V (D := A)).functor.map _)
    exact h₂ ▸ he c

/-- The two models of the underlying category of the diagram category have the weak equivalences
of one another, and every cofibration of `P` is a cofibration of `I`. -/
private theorem exists_nerve_equivalence_aux (hA : IsSimplicialModelCategory.{u} A)
    (P I : ModelCategory 𝒟) (hP : letI := P; IsSimplicialModelCategory.{u} 𝒟)
    (hI : letI := I; IsSimplicialModelCategory.{u} 𝒟)
    (hcof : (letI := P; cofibrations 𝒟) ≤ (letI := I; cofibrations 𝒟))
    (hPw : (letI := P; weakEquivalences 𝒟) =
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟))
    (hIw : (letI := I; weakEquivalences 𝒟) =
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟))
    (hP' : ∀ F, BifibrantFor P F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c))
    (hI' : ∀ F, BifibrantFor I F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c)) :
    ∃ f : nerve (FullSubcategory (BifibrantFor P)) ⟶ nerve (FullSubcategory (BifibrantFor I)),
      categoricalEquivalences f ∧
        (∀ x : (nerve (FullSubcategory (BifibrantFor P))) _⦋0⦌,
          ∃ s : (simplicialNerveVertexEquiv (U (FullSubcategory (BifibrantFor P))) x).val ⟶
            (simplicialNerveVertexEquiv (U (FullSubcategory (BifibrantFor I))) (f.app _ x)).val,
            (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s) ∧
        ∀ {S : SSet.{u}} (s : S ⟶ nerve C),
          AreHomotopic (evaluationMap hP' s) (f ≫ evaluationMap hI' s) := by
  have eP : BifibrantFor P = @Bifibrant 𝒟 _ (@underlyingModel 𝒟 _ _ P) :=
    @bifibrantFor_eq 𝒟 _ _ P
  have eI : BifibrantFor I = @Bifibrant 𝒟 _ (@underlyingModel 𝒟 _ _ I) :=
    @bifibrantFor_eq 𝒟 _ _ I
  have eA : BifibrantFor ‹ModelCategory A› = Bifibrant A := bifibrantFor_eq
  revert hP' hI'
  rw [eP, eI, eA]
  intro hP' hI'
  have hA' := underlying_isSimplicialModelCategory hA
  have := quasicategory_nerve_bifibrantCategory hA'
  obtain ⟨f, hf, hf', h⟩ :=
    @ModelStructureChange.exists_nerve_equivalence_and_weakEquivalence_of_modelStructures 𝒟 _
    (@underlyingModel 𝒟 _ _ I) (@underlyingModel 𝒟 _ _ P)
    (@underlying_isSimplicialModelCategory 𝒟 _ _ P hP)
    (@underlying_isSimplicialModelCategory 𝒟 _ _ I hI)
    (fun _ _ i hi ↦ hcof _ hi)
    (congrArg (fun W ↦ W.inverseImage (ForgetEnrichment.equiv V (D := 𝒟)).functor)
      (hPw.trans hIw.symm))
  refine ⟨f, hf, fun x ↦ ?_, fun {S} s ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hf' x
    exact ⟨(ForgetEnrichment.equiv V (D := 𝒟)).functor.map s,
      (iff_of_eq (congrFun (congrFun (congrFun hPw _) _) _)).1 hs.1⟩
  have hPI (F : 𝒟) (hF : @Bifibrant 𝒟 _ (@underlyingModel 𝒟 _ _ P) F ∨
      @Bifibrant 𝒟 _ (@underlyingModel 𝒟 _ _ I) F) (c : C) :
      Bifibrant A (F.toEnrichedFunctor.obj c) := hF.elim (hP' F · c) (hI' F · c)
  have key := h (evaluationMap hPI s) fun x y e he ↦
    isIso_homMk_map_evaluationMap hA hPI s e fun c ↦
      (iff_of_eq (congrFun (congrFun (congrFun hPw _) _) _)).1 he.1 c
  have h₁ := enrichedNerveMap_evaluationMap hPI (fun F hF ↦ Or.inl hF) s
  have h₂ := enrichedNerveMap_evaluationMap hPI (fun F hF ↦ Or.inr hF) s
  exact h₁ ▸ h₂ ▸ key

/-- Let `f : N(P') ⟶ N(I')` be a map between nerves of full subcategories of a model category such
that every `x` has a weak equivalence to `f x`. Then the images of two smaller full subcategories
`X` and `Y` have the same closure under equivalences if their objects are weakly equivalent. -/
private theorem essentialImageProperty_eq {B : Type b} [Category.{h} B]
    [EnrichedOrdinaryCategory V B] {I : ModelCategory B}
    (hI : letI := I; IsSimplicialModelCategory.{u} B) {X Y P : B → Prop}
    (hXP : ∀ F, X F → P F) (hYI : ∀ F, Y F → BifibrantFor I F)
    (f : nerve (FullSubcategory P) ⟶ nerve (FullSubcategory (BifibrantFor I)))
    (hf : ∀ x : (nerve (FullSubcategory P)) _⦋0⦌,
      ∃ s : (simplicialNerveVertexEquiv (U (FullSubcategory P)) x).val ⟶
        (simplicialNerveVertexEquiv (U (FullSubcategory (BifibrantFor I))) (f.app _ x)).val,
        letI := I; WeakEquivalence s)
    (hXY : ∀ F, X F → ∃ G, Y G ∧ ∃ s : F ⟶ G, letI := I; WeakEquivalence s)
    (hYX : ∀ G, Y G → ∃ F, X F ∧ ∃ s : F ⟶ G, letI := I; WeakEquivalence s) :
    essentialImageProperty (ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hXP) ≫ f) =
      essentialImageProperty (ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hYI)) := by
  let i := ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hXP)
  let j := ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hYI)
  funext z
  apply propext
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    induction x using HomotopyCategory.rec with | mk x
    obtain ⟨G, hG, s, hs⟩ := hXY _ (simplicialNerveVertexEquiv (U (FullSubcategory X)) x).property
    obtain ⟨t, ht⟩ := hf (i.app _ x)
    let y := (simplicialNerveVertexEquiv (U (FullSubcategory Y))).symm ⟨G, hG⟩
    obtain ⟨e'⟩ := nonempty_iso_of_weakEquivalences hI (x := j.app _ y)
          (y := f.app _ (i.app _ x)) s t hs ht
    exact ⟨HomotopyCategory.mk y, ⟨e' ≪≫ e⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    induction y using HomotopyCategory.rec with | mk y
    obtain ⟨F, hF, s, hs⟩ := hYX _ (simplicialNerveVertexEquiv (U (FullSubcategory Y)) y).property
    let x := (simplicialNerveVertexEquiv (U (FullSubcategory X))).symm ⟨F, hF⟩
    obtain ⟨t, ht⟩ := hf (i.app _ x)
    obtain ⟨e'⟩ := nonempty_iso_of_weakEquivalences hI (x := f.app _ (i.app _ x))
          (y := j.app _ y) t s ht hs
    exact ⟨HomotopyCategory.mk x, ⟨e' ≪≫ e⟩⟩


private theorem exists_nerve_equivalence_chunk_aux (hA : IsSimplicialModelCategory.{u} A)
    (P I : ModelCategory 𝒟) (hP : letI := P; IsSimplicialModelCategory.{u} 𝒟)
    (hI : letI := I; IsSimplicialModelCategory.{u} 𝒟)
    (hcof : (letI := P; cofibrations 𝒟) ≤ (letI := I; cofibrations 𝒟))
    (hPw : (letI := P; weakEquivalences 𝒟) =
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟))
    (hIw : (letI := I; weakEquivalences 𝒟) =
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟))
    (hP' : ∀ F, BifibrantFor P F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c))
    (hI' : ∀ F, BifibrantFor I F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c))
    {X Y : 𝒟 → Prop} (hXP : ∀ F, X F → BifibrantFor P F) (hYI : ∀ F, Y F → BifibrantFor I F)
    {Q : A → Prop} (hQ : ∀ x, Q x → BifibrantFor ‹_› x)
    (hXY : ∀ F, X F → ∃ G, Y G ∧ ∃ s : F ⟶ G,
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s)
    (hYX : ∀ G, Y G → ∃ F, X F ∧ ∃ s : F ⟶ G,
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s)
    (hX' : ∀ F, X F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (hY' : ∀ F, Y F → ∀ c, Q (F.toEnrichedFunctor.obj c)) :
    ∃ g : nerve (FullSubcategory X) ⟶ nerve (FullSubcategory Y),
      categoricalEquivalences g ∧ ∀ {S : SSet.{u}} (s : S ⟶ nerve C),
        AreHomotopic (evaluationMap hX' s) (g ≫ evaluationMap hY' s) := by
  obtain ⟨f, hf, hf', h⟩ := exists_nerve_equivalence_aux hA P I hP hI hcof hPw hIw hP' hI'
  have := quasicategory_nerve_fullSubcategory hP hXP
  have := quasicategory_nerve_fullSubcategory hI hYI
  have := quasicategory_nerve_fullSubcategory hP fun _ h ↦ h
  have := quasicategory_nerve_fullSubcategory hI fun _ h ↦ h
  let a := ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hXP) ≫ f
  let b := ModelStructureChange.enrichedNerveMap (fullInclusionOfLE hYI)
  have ha : SimplicialMap.IsFullyFaithful a :=
    (isFullyFaithful_nerve_fullInclusionOfLE hP hXP fun _ h ↦ h).comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1
  have hb : SimplicialMap.IsFullyFaithful b :=
    isFullyFaithful_nerve_fullInclusionOfLE hI hYI fun _ h ↦ h
  have hw {F G : 𝒟} {s : F ⟶ G}
      (hs : (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s) :
      letI := I; WeakEquivalence s := by
    let := I
    exact ⟨hIw ▸ hs⟩
  have hab : essentialImageProperty a = essentialImageProperty b := by
    exact essentialImageProperty_eq hI hXP hYI f (fun x ↦ let ⟨s, hs⟩ := hf' x; ⟨s, hw hs⟩)
      (fun F hF ↦ let ⟨G, hG, s, hs⟩ := hXY F hF; ⟨G, hG, s, hw hs⟩)
      (fun G hG ↦ let ⟨F, hF, s, hs⟩ := hYX G hG; ⟨F, hF, s, hw hs⟩)
  obtain ⟨g, hg, hg'⟩ := exists_equivalence_of_essentialImage_eq ha hb hab
  refine ⟨g, hg, fun {S} s ↦ ?_⟩
  have := quasicategory_nerve_fullSubcategory (B := A) (M := ‹_›) hA fun _ h ↦ h
  have := quasicategory_nerve_fullSubcategory (B := A) (M := ‹_›) hA hQ
  have h₁ := (evaluationMap_comp_enrichedNerveMap hX' hQ s).trans
    (enrichedNerveMap_evaluationMap hP' hXP s).symm
  have h₂ := (evaluationMap_comp_enrichedNerveMap hY' hQ s).trans
    (enrichedNerveMap_evaluationMap hI' hYI s).symm
  exact areHomotopic_of_restrict hg' (isFullyFaithful_nerve_fullInclusionOfLE hA hQ
    fun _ h ↦ h) h₁ h₂ (h s)

variable (C A) in
/-- A model structure on the enriched functors `C ⟶ A` is the projective one if its cofibrations
are the projective cofibrations and its weak equivalences are the pointwise ones. -/
structure IsProjectiveDiagramModel (M : ModelCategory 𝒟) : Prop where
  cofibrations_eq : (letI := M; cofibrations 𝒟) =
    (EnrichedFunctorCategory.projectiveCofibrations : MorphismProperty 𝒟)
  weakEquivalences_eq : (letI := M; weakEquivalences 𝒟) =
    (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟)

variable (C A) in
/-- A model structure on the enriched functors `C ⟶ A` is the injective one if its cofibrations
and its weak equivalences are the pointwise ones. -/
structure IsInjectiveDiagramModel (M : ModelCategory 𝒟) : Prop where
  cofibrations_eq : (letI := M; cofibrations 𝒟) =
    (EnrichedFunctorCategory.injectiveCofibrations : MorphismProperty 𝒟)
  weakEquivalences_eq : (letI := M; weakEquivalences 𝒟) =
    (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟)

private theorem fibrations_eq_of_eq {B : Type*} [Category* B] (M M' : ModelCategory B)
    (hc : (letI := M; cofibrations B) = (letI := M'; cofibrations B))
    (hw : (letI := M; weakEquivalences B) = (letI := M'; weakEquivalences B)) :
    (letI := M; fibrations B) = (letI := M'; fibrations B) := by
  have h₁ : (letI := M; (trivialCofibrations B).rlp) = (letI := M; fibrations B) :=
    letI := M; trivialCofibrations_rlp B
  have h₂ : (letI := M'; (trivialCofibrations B).rlp) = (letI := M'; fibrations B) :=
    letI := M'; trivialCofibrations_rlp B
  exact h₁.symm.trans ((congrArg MorphismProperty.rlp (congrArg₂ (· ⊓ ·) hc hw)).trans h₂)

/-- A model structure is determined by its cofibrations and weak equivalences. -/
private theorem modelCategory_eq {B : Type*} [Category* B] {M M' : ModelCategory B}
    (hc : (letI := M; cofibrations B) = (letI := M'; cofibrations B))
    (hw : (letI := M; weakEquivalences B) = (letI := M'; weakEquivalences B)) : M = M' := by
  have hf := fibrations_eq_of_eq M M' hc hw
  obtain ⟨⟨f⟩, ⟨c⟩, ⟨w⟩⟩ := M
  obtain ⟨⟨f'⟩, ⟨c'⟩, ⟨w'⟩⟩ := M'
  obtain rfl : f = f' := hf
  obtain rfl : c = c' := hc
  obtain rfl : w = w' := hw
  rfl

/-- If the cofibrations and the fibrations of a model structure on diagrams are pointwise
cofibrations and fibrations, then bifibrant diagrams have bifibrant values. -/
private theorem bifibrantFor_obj_of_le (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (M : ModelCategory 𝒟)
    (hcof : (letI := M; cofibrations 𝒟) ≤
      (EnrichedFunctorCategory.injectiveCofibrations : MorphismProperty 𝒟))
    (hfib : (letI := M; fibrations 𝒟) ≤
      (EnrichedFunctorCategory.projectiveFibrations : MorphismProperty 𝒟))
    (F : 𝒟) (hF : BifibrantFor M F) (c : C) :
    BifibrantFor ‹_› (F.toEnrichedFunctor.obj c) := by
  let := M
  have := hF.1
  have := hF.2
  let E : 𝒟 ⥤ A := evaluation c
  constructor
  · let (X : A) : ((eHomFunctor V A).flip.obj X).IsRightAdjoint :=
      (S.cotensorParameterAdjunction X).isRightAdjoint
    let : PreservesColimitsOfShape (Discrete PEmpty.{1}) E :=
      evaluation_preservesColimitsOfShape c
    have hi := IsInitial.isInitialObj E (⊥_ 𝒟) initialIsInitial
    exact (isCofibrant_iff_of_isInitial (E.map (initial.to F)) hi).2
      ((cofibration_iff _).2 (hcof _ ((cofibration_iff _).1 inferInstance) c))
  · let : E.IsRightAdjoint := (T.freeEvaluationAdjunction c).isRightAdjoint
    have ht := IsTerminal.isTerminalObj E (⊤_ 𝒟) terminalIsTerminal
    exact (isFibrant_iff_of_isTerminal (E.map (terminal.from F)) ht).2
      ((fibration_iff _).2 (hfib _ ((fibration_iff _).1 inferInstance) c))

/-- The full subcategory of `B` on the objects with property `R` contains cofibrant replacements:
every `x` in it has a trivial fibration `y ⟶ x` with `y` in it and cofibrant. This is part (b) of
HTT Definition A.3.4.1 for the empty family, without functoriality, so it holds for chunks (HTT
Remark A.3.4.2). -/
@[expose] def HasCofibrantReplacementsIn {B : Type b} [Category.{h} B] (M : ModelCategory B)
    (R : B → Prop) : Prop :=
  letI := M
  ∀ x, R x → ∃ y, R y ∧ IsCofibrant y ∧ ∃ s : y ⟶ x, trivialFibrations B s

/-- The full subcategory of `B` on the objects with property `R` contains fibrant replacements:
every `x` in it has a trivial cofibration `x ⟶ y` with `y` in it and fibrant. This is part (a) of
HTT Definition A.3.4.1 for the empty family, without functoriality, so it holds for chunks (HTT
Remark A.3.4.2). -/
@[expose] def HasFibrantReplacementsIn {B : Type b} [Category.{h} B] (M : ModelCategory B)
    (R : B → Prop) : Prop :=
  letI := M
  ∀ x, R x → ∃ y, R y ∧ IsFibrant y ∧ ∃ s : x ⟶ y, trivialCofibrations B s

/-- If `R` is closed under weak equivalences, the full subcategory contains cofibrant
replacements. -/
theorem hasCofibrantReplacementsIn_of_weakEquivalence {B : Type b} [Category.{h} B]
    (M : ModelCategory B) {R : B → Prop}
    (hR : ∀ ⦃x y⦄ (s : x ⟶ y), (letI := M; weakEquivalences B) s → R y → R x) :
    HasCofibrantReplacementsIn M R := by
  let := M
  intro x hx
  let f := (cofibrations B).factorizationData (trivialFibrations B) (initial.to x)
  exact ⟨f.Z, hR f.p f.hp.2 hx, (HomotopicalAlgebra.isCofibrant_iff_of_isInitial f.i
    initialIsInitial).2 ⟨f.hi⟩, f.p, f.hp⟩

/-- If `R` is closed under weak equivalences, the full subcategory contains fibrant
replacements. -/
theorem hasFibrantReplacementsIn_of_weakEquivalence {B : Type b} [Category.{h} B]
    (M : ModelCategory B) {R : B → Prop}
    (hR : ∀ ⦃x y⦄ (s : x ⟶ y), (letI := M; weakEquivalences B) s → R x → R y) :
    HasFibrantReplacementsIn M R := by
  let := M
  intro x hx
  let f := (trivialCofibrations B).factorizationData (fibrations B) (terminal.from x)
  exact ⟨f.Z, hR f.i f.hi.2 hx, (HomotopicalAlgebra.isFibrant_iff_of_isTerminal f.p
    terminalIsTerminal).2 ⟨f.hp⟩, f.i, f.hi⟩

/-- Let `P` and `I` have the same weak equivalences, and let every cofibration of `P` be a
cofibration of `I`. If `x` is bifibrant for `I`, then a cofibrant replacement of `x` for `P` is
bifibrant for `P`. -/
private theorem exists_bifibrant_replacement {B : Type b} [Category.{h} B] {P I : ModelCategory B}
    (hcof : (letI := P; cofibrations B) ≤ (letI := I; cofibrations B))
    (hw : (letI := P; weakEquivalences B) = (letI := I; weakEquivalences B)) {R : B → Prop}
    (hR : HasCofibrantReplacementsIn P R) {x : B} (hx : BifibrantFor I x) (hx' : R x) :
    ∃ y, (BifibrantFor P y ∧ R y) ∧ ∃ s : y ⟶ x, (letI := P; weakEquivalences B) s := by
  obtain ⟨y, hy, hc, s, hs⟩ := hR x hx'
  have hfib : (letI := I; fibrations B) ≤ (letI := P; fibrations B) := by
    have h₁ : (letI := I; (trivialCofibrations B).rlp) = (letI := I; fibrations B) :=
      letI := I; trivialCofibrations_rlp B
    have h₂ : (letI := P; (trivialCofibrations B).rlp) = (letI := P; fibrations B) :=
      letI := P; trivialCofibrations_rlp B
    rw [← h₁, ← h₂]
    exact MorphismProperty.antitone_rlp fun _ _ i hi ↦ ⟨hcof _ hi.1, hw ▸ hi.2⟩
  let := P
  have : Fibration s := ⟨hs.1⟩
  have hx₀ : Fibration (terminal.from x) :=
    ⟨hfib _ (letI := I; have := hx.2; (fibration_iff _).1 inferInstance)⟩
  have hy₀ : Fibration (terminal.from y) := terminal.comp_from s ▸ inferInstance
  exact ⟨y, ⟨⟨hc, (HomotopicalAlgebra.isFibrant_iff _).2 hy₀⟩, hy⟩, s, hs.2⟩

/-- If `x` is bifibrant for `P`, then a fibrant replacement of `x` for `I` is bifibrant for `I`. -/
private theorem exists_bifibrant_replacement' {B : Type b} [Category.{h} B] {P I : ModelCategory B}
    (hcof : (letI := P; cofibrations B) ≤ (letI := I; cofibrations B)) {R : B → Prop}
    (hR : HasFibrantReplacementsIn I R) {x : B} (hx : BifibrantFor P x) (hx' : R x) :
    ∃ y, (BifibrantFor I y ∧ R y) ∧ ∃ s : x ⟶ y, (letI := I; weakEquivalences B) s := by
  obtain ⟨y, hy, hf, s, hs⟩ := hR x hx'
  let := I
  have : Cofibration s := ⟨hs.1⟩
  have hx₀ : Cofibration (initial.to x) :=
    ⟨hcof _ (letI := P; have := hx.1; (cofibration_iff _).1 inferInstance)⟩
  have hy₀ : Cofibration (initial.to y) := initial.to_comp s ▸ inferInstance
  exact ⟨y, ⟨⟨(HomotopicalAlgebra.isCofibrant_iff _).2 hy₀, hf⟩, hy⟩, s, hs.2⟩

section Combinatorial

variable (hA : IsSimplicialModelCategory.{u} A) (hc : IsCombinatorialModelCategory.{u} A)

include hA hc

variable (C) in
private theorem exists_models : ∃ P I : ModelCategory 𝒟,
    IsProjectiveDiagramModel C A P ∧ IsInjectiveDiagramModel C A I ∧
      (letI := P; IsSimplicialModelCategory.{u} 𝒟) ∧ (letI := I; IsSimplicialModelCategory.{u} 𝒟) ∧
      ((letI := P; cofibrations 𝒟) ≤ (letI := I; cofibrations 𝒟)) ∧
      (∀ F, BifibrantFor P F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c)) ∧
      ∀ F, BifibrantFor I F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c) := by
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  have hV (K : V) : IsCofibrant K := by
    rw [HomotopicalAlgebra.isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  obtain ⟨⟨S⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA)
  have := hc.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI, hJ⟩ := hc.exists_generators
  obtain ⟨P, M, _, _, _, _, _, hP, hM⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := C) T S hV hT I₀ J₀ hI hJ
  have hg := enrichedDiagramCofibrationGeneration (C := C) T S hV hT P hP.1 I₀ hI
  have hPI : (letI := P; cofibrations 𝒟) ≤ (letI := M; cofibrations 𝒟) :=
    hP.1.trans_le (hg.2.1.trans hM.1.symm.le)
  exact ⟨P, M, ⟨hP.1, hP.2.1⟩, ⟨hM.1, hM.2.1⟩,
    letI := P; isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hP.2.2.2.2.2,
    letI := M; isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hM.2.2.2.2.2, hPI,
    fun F hF c ↦ bifibrantFor_obj_of_le T S P (hP.1.trans_le hg.2.1) hP.2.2.1.le F hF c,
    fun F hF c ↦ bifibrantFor_obj_of_le T S M hM.1.le (hM.2.2.1.trans_le hg.2.2) F hF c⟩

variable (C) in
/-- The projective and the injective model structure on `A^C` exist (HTT Proposition A.3.3.2). -/
theorem exists_projective_injective_diagramModels :
    ∃ P I : ModelCategory 𝒟, IsProjectiveDiagramModel C A P ∧ IsInjectiveDiagramModel C A I := by
  obtain ⟨P, I, hP, hI, -⟩ := exists_models C hA hc
  exact ⟨P, I, hP, hI⟩

/-- A projectively bifibrant diagram has bifibrant values. -/
theorem IsProjectiveDiagramModel.bifibrantFor_obj {P : ModelCategory 𝒟}
    (hP : IsProjectiveDiagramModel C A P) (F : 𝒟)
    (hF : BifibrantFor P F) (c : C) :
    BifibrantFor ‹_› (F.toEnrichedFunctor.obj c) := by
  obtain ⟨P', I', hP', hI', -, -, -, h, -⟩ := exists_models C hA hc
  obtain rfl : P' = P := modelCategory_eq (hP'.1.trans hP.1.symm) (hP'.2.trans hP.2.symm)
  exact h F hF c

/-- An injectively bifibrant diagram has bifibrant values. -/
theorem IsInjectiveDiagramModel.bifibrantFor_obj {I : ModelCategory 𝒟}
    (hI : IsInjectiveDiagramModel C A I) (F : 𝒟)
    (hF : BifibrantFor I F) (c : C) :
    BifibrantFor ‹_› (F.toEnrichedFunctor.obj c) := by
  obtain ⟨P', I', hP', hI', -, -, -, -, h⟩ := exists_models C hA hc
  obtain rfl : I' = I := modelCategory_eq (hI'.1.trans hI.1.symm) (hI'.2.trans hI.2.symm)
  exact h F hF c

/-- **HTT Remark 4.2.4.5**, for the whole model category `A`. The nerves of the projectively and of
the injectively bifibrant enriched diagrams `C ⟶ A` are equivalent, compatibly with the comparison
maps of HTT Proposition 4.2.4.4 to `Fun(S, N(A°))`, for every `s : S ⟶ N(C)`. -/
theorem exists_nerve_equivalence_projective_injective {P I : ModelCategory 𝒟}
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I) :
    ∃ f : nerve (FullSubcategory (BifibrantFor P)) ⟶ nerve (FullSubcategory (BifibrantFor I)),
      categoricalEquivalences f ∧ ∀ {S : SSet.{u}} (s : S ⟶ nerve C),
        AreHomotopic (evaluationMap (hP.bifibrantFor_obj hA hc) s)
          (f ≫ evaluationMap (hI.bifibrantFor_obj hA hc) s) := by
  obtain ⟨P', I', hP', hI', h₁, h₂, h₃, -, -⟩ := exists_models C hA hc
  obtain rfl : P' = P := modelCategory_eq (hP'.1.trans hP.1.symm) (hP'.2.trans hP.2.symm)
  obtain rfl : I' = I := modelCategory_eq (hI'.1.trans hI.1.symm) (hI'.2.trans hI.2.symm)
  obtain ⟨f, hf, -, h⟩ := exists_nerve_equivalence_aux hA _ _ h₁ h₂ h₃ hP.2 hI.2
    (hP.bifibrantFor_obj hA hc) (hI.bifibrantFor_obj hA hc)
  exact ⟨f, hf, h⟩

/-- **HTT Remark 4.2.4.5**, for the whole model category `A`. For every `s : S ⟶ N(C)`, the
comparison map to `Fun(S, N(A°))` is a categorical equivalence for the projective model structure
on `A^C` if and only if it is one for the injective model structure. -/
theorem categoricalEquivalences_evaluationMap_projective_iff_injective
    {P I : ModelCategory 𝒟}
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I)
    {S : SSet.{u}} (s : S ⟶ nerve C) :
    categoricalEquivalences (evaluationMap (hP.bifibrantFor_obj hA hc) s) ↔
      categoricalEquivalences (evaluationMap (hI.bifibrantFor_obj hA hc) s) := by
  have : (nerve (FullSubcategory (BifibrantFor ‹ModelCategory A›))).Quasicategory := by
    rw [bifibrantFor_eq]
    exact quasicategory_nerve_bifibrantCategory (underlying_isSimplicialModelCategory hA)
  obtain ⟨f, hf, h⟩ := exists_nerve_equivalence_projective_injective hA hc hP hI
  have h' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h s)
  exact ⟨fun k ↦ categoricalEquivalences.of_precomp f _ hf
      (categoricalEquivalences_of_isoClass_eq h' k),
    fun k ↦ categoricalEquivalences_of_isoClass_eq h'.symm
      (categoricalEquivalences.comp_mem _ _ hf k)⟩

/-- The comparison map of HTT Proposition 4.2.4.4 for a full subcategory `W` of `A` and a model
structure `M` on `A^C` whose bifibrant diagrams have bifibrant values. It goes from the nerve of the
bifibrant diagrams with values in `W` to `Fun(S, N(W°))`. -/
abbrev chunkEvaluationMap {M : ModelCategory 𝒟}
    (hM : ∀ F, BifibrantFor M F → ∀ c, BifibrantFor ‹_› (F.toEnrichedFunctor.obj c)) (W : A → Prop)
    {S : SSet.{u}} (s : S ⟶ nerve C) :
    nerve (FullSubcategory fun F : 𝒟 ↦ BifibrantFor M F ∧ ∀ c, W (F.toEnrichedFunctor.obj c)) ⟶
      (ihom ((SSet.uliftFunctor.{a, u}).obj S)).obj
        (nerve (FullSubcategory fun x : A ↦ BifibrantFor ‹_› x ∧ W x)) :=
  evaluationMap (fun F hF c ↦ ⟨hM F hF.1 c, hF.2 c⟩) s

/-- **HTT Remark 4.2.4.5** for a full subcategory `W` of `A` such that `W^C` contains cofibrant
replacements for the projective model structure and fibrant replacements for the injective one. This
holds if `W^C` is a chunk of `A^C` for both model structures. The nerves of the projectively and of
the injectively bifibrant diagrams in `W^C` are equivalent, compatibly with the comparison maps to
`Fun(S, N(W°))`, for every `s : S ⟶ N(C)`. -/
theorem exists_nerve_equivalence_projective_injective_chunk {P I : ModelCategory 𝒟}
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I) {W : A → Prop}
    (hWP : HasCofibrantReplacementsIn P fun F : 𝒟 ↦ ∀ c, W (F.toEnrichedFunctor.obj c))
    (hWI : HasFibrantReplacementsIn I fun F : 𝒟 ↦ ∀ c, W (F.toEnrichedFunctor.obj c)) :
    ∃ f : nerve (FullSubcategory fun F : 𝒟 ↦
          BifibrantFor P F ∧ ∀ c, W (F.toEnrichedFunctor.obj c)) ⟶
        nerve (FullSubcategory fun F : 𝒟 ↦
          BifibrantFor I F ∧ ∀ c, W (F.toEnrichedFunctor.obj c)),
      categoricalEquivalences f ∧ ∀ {S : SSet.{u}} (s : S ⟶ nerve C),
        AreHomotopic (chunkEvaluationMap (hP.bifibrantFor_obj hA hc) W s)
          (f ≫ chunkEvaluationMap (hI.bifibrantFor_obj hA hc) W s) := by
  obtain ⟨P', I', hP', hI', h₁, h₂, h₃, -, -⟩ := exists_models C hA hc
  obtain rfl : P' = P := modelCategory_eq (hP'.1.trans hP.1.symm) (hP'.2.trans hP.2.symm)
  obtain rfl : I' = I := modelCategory_eq (hI'.1.trans hI.1.symm) (hI'.2.trans hI.2.symm)
  let X : 𝒟 → Prop := fun F ↦ BifibrantFor P' F ∧ ∀ c, W (F.toEnrichedFunctor.obj c)
  let Y : 𝒟 → Prop := fun F ↦ BifibrantFor I' F ∧ ∀ c, W (F.toEnrichedFunctor.obj c)
  have hXY (F : 𝒟) (hF : X F) : ∃ G, Y G ∧ ∃ s : F ⟶ G,
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s := by
    obtain ⟨G, hG, s, hs⟩ := exists_bifibrant_replacement' h₃ hWI hF.1 hF.2
    exact ⟨G, hG, s, (iff_of_eq (congrFun (congrFun (congrFun hI.2 _) _) s)).1 hs⟩
  have hYX (G : 𝒟) (hG : Y G) : ∃ F, X F ∧ ∃ s : F ⟶ G,
      (EnrichedFunctorCategory.diagramWeakEquivalences : MorphismProperty 𝒟) s := by
    obtain ⟨F, hF, s, hs⟩ :=
      exists_bifibrant_replacement h₃ (hP.2.trans hI.2.symm) hWP hG.1 hG.2
    exact ⟨F, hF, s, (iff_of_eq (congrFun (congrFun (congrFun hP.2 _) _) s)).1 hs⟩
  have key := exists_nerve_equivalence_chunk_aux hA P' I' h₁ h₂ h₃ hP.2 hI.2
    (hP.bifibrantFor_obj hA hc) (hI.bifibrantFor_obj hA hc) (X := X) (Y := Y)
    (fun _ ↦ And.left) (fun _ ↦ And.left) (Q := fun x : A ↦ BifibrantFor ‹_› x ∧ W x)
    (fun _ ↦ And.left) hXY hYX (fun F hF c ↦ ⟨hP.bifibrantFor_obj hA hc F hF.1 c, hF.2 c⟩)
    (fun F hF c ↦ ⟨hI.bifibrantFor_obj hA hc F hF.1 c, hF.2 c⟩)
  obtain ⟨f, hf, h⟩ := key
  exact ⟨f, hf, fun s ↦ h s⟩

/-- **HTT Remark 4.2.4.5** under an extra hypothesis for chunks (HTT Definition A.3.4.9 does not ask
for the injective replacements). Let `W` be a full subcategory of `A` such that `W^C` contains
cofibrant replacements for the projective model structure and fibrant replacements for the injective
one. Then the comparison map to `Fun(S, N(W°))` is a categorical equivalence for the projective
model structure if and only if it is one for the injective model structure. -/
theorem categoricalEquivalences_chunkEvaluationMap_projective_iff_injective
    {P I : ModelCategory 𝒟} (hP : IsProjectiveDiagramModel C A P)
    (hI : IsInjectiveDiagramModel C A I) {W : A → Prop}
    (hWP : HasCofibrantReplacementsIn P fun F : 𝒟 ↦ ∀ c, W (F.toEnrichedFunctor.obj c))
    (hWI : HasFibrantReplacementsIn I fun F : 𝒟 ↦ ∀ c, W (F.toEnrichedFunctor.obj c))
    {S : SSet.{u}} (s : S ⟶ nerve C) :
    categoricalEquivalences (chunkEvaluationMap (hP.bifibrantFor_obj hA hc) W s) ↔
      categoricalEquivalences (chunkEvaluationMap (hI.bifibrantFor_obj hA hc) W s) := by
  have := quasicategory_nerve_fullSubcategory (B := A) (M := ‹_›) hA
    (P := fun x ↦ BifibrantFor ‹_› x ∧ W x) fun _ ↦ And.left
  obtain ⟨f, hf, h⟩ := exists_nerve_equivalence_projective_injective_chunk hA hc hP hI hWP hWI
  have h' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h s)
  exact ⟨fun k ↦ categoricalEquivalences.of_precomp f _ hf
      (categoricalEquivalences_of_isoClass_eq h' k),
    fun k ↦ categoricalEquivalences_of_isoClass_eq h'.symm
      (categoricalEquivalences.comp_mem _ _ hf k)⟩

/-- **HTT Remark 4.2.4.5** in the notation of Proposition 4.2.4.4, for `U = A`. Let
`t : ℭ[S] ⟶ C` be a simplicial functor and let `s : S ⟶ N(C)` be its adjoint. The induced map
`N((A^C)°) ⟶ Fun(S, N(A°))` is a categorical equivalence for the projective model structure if and
only if it is one for the injective model structure. The functor `t` need not be an equivalence. -/
theorem categoricalEquivalences_comparison_projective_iff_injective
    {C : SmallSimplicialCategory.{u}} {P I : ModelCategory (EnrichedFunctorCategory V C A)}
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I)
    {S : SSet.{u}} (t : coherentRealization.obj S ⟶ C) :
    categoricalEquivalences (evaluationMap (hP.bifibrantFor_obj hA hc)
        (coherentRealizationAdjunction.homEquiv S C t)) ↔
      categoricalEquivalences (evaluationMap (hI.bifibrantFor_obj hA hc)
        (coherentRealizationAdjunction.homEquiv S C t)) :=
  categoricalEquivalences_evaluationMap_projective_iff_injective hA hc hP hI _

end Combinatorial

end Comparison

end HigherToposTheory
