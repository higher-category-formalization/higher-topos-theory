module

public import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCoproducts
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomCofibrations
import all HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
import all HigherToposTheory.Chapter1.EnrichedDiagramFree

/-!
# Restriction along an equivalence of enriched categories

[HTT Proposition A.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=890)
(April 9, 2017, printed pp. 872–873). Let `V` be an excellent model category, let `A` be a
combinatorial `V`-enriched model category, and let `f : B ⟶ D` be an equivalence of small
`V`-enriched categories. Then the two adjunctions of A.3.3.7,

* enriched left Kan extension `extensionLeft` and restriction along `f` for the projective
  model structures (`isQuillenEquivalence_projective`), and
* restriction along `f` and enriched right Kan extension `extensionRight` for the injective
  model structures (`isQuillenEquivalence_injective`),

are Quillen equivalences. Restriction induces an equivalence of the localizations at the
componentwise weak equivalences (`restrictionLocalization_isEquivalence`). Both clauses are
also stated for `A` given by the predicates `IsEnrichedModelCategory` (A.3.1.5) and
`IsCombinatorialModelCategory` (A.2.6.1) (`isQuillenEquivalence_projective_of_isCombinatorial`,
`isQuillenEquivalence_injective_of_isCombinatorial`).

In the case `(∗)`, where `f` is a cofibration and a weak
equivalence on each mapping object and its target is locally fibrant, the unit is a
componentwise weak equivalence on projectively cofibrant diagrams
(`unit_mem_diagramWeakEquivalences`). Restriction reflects componentwise weak equivalences
between pointwise cofibrant diagrams (`weakEquivalence_component_of_essSurj`). A general
equivalence is reduced to the case `(∗)` by a fibrant replacement of the target and by
factoring through the product of the target with a replacement, with fibrant mapping objects,
of the coproduct of the source and the target. The injective clause follows from the
projective one because both derived functors of restriction are the functor it induces on
localizations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃ u v w c d a h

namespace HigherToposTheory

section QuillenEquivalenceAlgebra

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [ModelCategory C] [ModelCategory D] [ModelCategory E]

/-- Right cancellation for the Quillen weak-equivalence criterion: if `q₂` and the
composite satisfy it, then so does `q₁`. -/
theorem IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_right
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {adj₁ : F₁ ⊣ G₁}
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} {adj₂ : F₂ ⊣ G₂}
    (q₁ : IsQuillenAdjunction adj₁) (q₂ : IsQuillenAdjunction adj₂)
    (h₂ : q₂.WeakEquivalenceCriterion) (h₁₂ : (q₁.comp q₂).WeakEquivalenceCriterion) :
    q₁.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  let φ : F₁.obj X ⟶ Y := (adj₁.homEquiv X Y).symm f
  have hf : f = adj₁.homEquiv X Y φ := (Equiv.apply_symm_apply _ _).symm
  let : IsCofibrant (F₁.obj X) := isCofibrant_map_left q₁ X
  -- cofibrant replacement of `Y`
  let Y' := CofibrantObject.HoCat.resolutionObj Y
  let p : Y' ⟶ Y := CofibrantObject.HoCat.pResolutionObj Y
  let : IsFibrant Y' := isFibrant_of_fibration p
  have sq : CommSq (initial.to Y') (initial.to (F₁.obj X)) p φ := ⟨initialIsInitial.hom_ext _ _⟩
  let φ' : F₁.obj X ⟶ Y' := sq.lift
  have hφ : φ' ≫ p = φ := sq.fac_right
  -- fibrant replacement of `F₂ Y'`
  let Z := FibrantObject.HoCat.resolutionObj (F₂.obj Y')
  let k : F₂.obj Y' ⟶ Z := FibrantObject.HoCat.iResolutionObj (F₂.obj Y')
  let : IsFibrant (G₂.obj Z) := isFibrant_map_right q₂ Z
  let ψ : Y' ⟶ G₂.obj Z := adj₂.homEquiv Y' Z k
  have hψ : WeakEquivalence ψ := by
    rw [h₂ Y' Z ψ]
    change WeakEquivalence ((adj₂.homEquiv Y' Z).symm (adj₂.homEquiv Y' Z k))
    rw [Equiv.symm_apply_apply]
    infer_instance
  have hGp : WeakEquivalence (G₁.map p) := q₁.map_fibrant_weakEquivalence p
  have hGψ : WeakEquivalence (G₁.map ψ) := q₁.map_fibrant_weakEquivalence ψ
  have e1 : adj₁.homEquiv X Y φ = adj₁.homEquiv X Y' φ' ≫ G₁.map p := by
    rw [← hφ, Adjunction.homEquiv_naturality_right]
  have e2 : adj₁.homEquiv X (G₂.obj Z) (φ' ≫ ψ) = adj₁.homEquiv X Y' φ' ≫ G₁.map ψ := by
    rw [Adjunction.homEquiv_naturality_right]
  have e3 : (adj₂.homEquiv (F₁.obj X) Z).symm (φ' ≫ ψ) = F₂.map φ' ≫ k := by
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  have e4 : ((adj₁.comp adj₂).homEquiv X Z).symm (adj₁.homEquiv X (G₂.obj Z) (φ' ≫ ψ)) =
      F₂.map φ' ≫ k := by
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply, e3]
  have s1 : WeakEquivalence f ↔ WeakEquivalence (adj₁.homEquiv X Y' φ') := by
    rw [hf, e1]; exact weakEquivalence_postcomp_iff _ _
  have s2 : WeakEquivalence (adj₁.homEquiv X Y' φ') ↔
      WeakEquivalence (adj₁.homEquiv X (G₂.obj Z) (φ' ≫ ψ)) := by
    rw [e2]; exact (weakEquivalence_postcomp_iff _ _).symm
  have s3 : WeakEquivalence (adj₁.homEquiv X (G₂.obj Z) (φ' ≫ ψ)) ↔
      WeakEquivalence (F₂.map φ' ≫ k) := by
    rw [← e4]; exact h₁₂ X Z _
  have s4 : WeakEquivalence (F₂.map φ' ≫ k) ↔ WeakEquivalence (φ' ≫ ψ) := by
    rw [← e3]; exact (h₂ (F₁.obj X) Z _).symm
  have s5 : WeakEquivalence (φ' ≫ ψ) ↔ WeakEquivalence φ := by
    rw [← hφ, weakEquivalence_postcomp_iff, weakEquivalence_postcomp_iff]
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

end QuillenEquivalenceAlgebra

end HigherToposTheory

namespace HigherToposTheory.EnrichedTensors

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  (T : EnrichedTensors V A)

/-- The counit of the tensor with the monoidal unit. -/
noncomputable def unitCounit (X : A) : T.tensor X (𝟙_ V) ⟶ X :=
  (T.homEquiv X (𝟙_ V) X).symm (eHomEquiv V (𝟙 X))

theorem homEquiv_unitCounit_comp (X : A) {Y : A} (g : X ⟶ Y) :
    T.homEquiv X (𝟙_ V) Y (T.unitCounit X ≫ g) = eHomEquiv V g := by
  rw [homEquiv_naturality, unitCounit, Equiv.apply_symm_apply]
  change eHomEquiv V (𝟙 X) ≫ eHomWhiskerLeft V X g = _
  rw [← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp]

instance (X : A) : IsIso (T.unitCounit X) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  have : (fun g : X ⟶ Y ↦ T.unitCounit X ≫ g) =
      (T.homEquiv X (𝟙_ V) Y).symm ∘ (eHomEquiv V) := by
    funext g
    rw [Function.comp_apply, Equiv.eq_symm_apply, homEquiv_unitCounit_comp]
  rw [this]
  exact (T.homEquiv X (𝟙_ V) Y).symm.bijective.comp (eHomEquiv V).bijective


section Model

variable [ModelCategory V] [ModelCategory A]

/-- The tensor with a cofibrant object is left Quillen. -/
theorem tensorParameter_isQuillen (S : EnrichedCotensors V A) [HasInitial A]
    (hT : T.IsModelCompatible) (X : A) [IsCofibrant X] :
    IsQuillenAdjunction (T.tensorParameterAdjunction X) where
  map_cofibration _ _ j hj := (T.tensorParameter_model S hT X j hj).1
  map_trivialCofibration _ _ j hj :=
    ⟨(T.tensorParameter_model S hT X j hj.1).1, (T.tensorParameter_model S hT X j hj.1).2 hj.2⟩

end Model

end HigherToposTheory.EnrichedTensors

namespace HigherToposTheory.RestrictionEquivalence

open EnrichedFunctorCategory EnrichedModel

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {D : Type d} [EnrichedCategory V D]

/-- The map of values induced by a morphism `𝟙 ⟶ (a ⟶[V] b)` of the index. -/
noncomputable def pointMap (K : EnrichedFunctorCategory V D A) {a b : D}
    (w : 𝟙_ V ⟶ (a ⟶[V] b)) : K.toEnrichedFunctor.obj a ⟶ K.toEnrichedFunctor.obj b :=
  (eHomEquiv V).symm (w ≫ K.toEnrichedFunctor.map a b)

theorem eHomEquiv_pointMap (K : EnrichedFunctorCategory V D A) {a b : D}
    (w : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomEquiv V (pointMap K w) = w ≫ K.toEnrichedFunctor.map a b :=
  Equiv.apply_symm_apply _ _

theorem pointMap_eId (K : EnrichedFunctorCategory V D A) (a : D) :
    pointMap K (eId V a) = 𝟙 _ := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_pointMap, eHomEquiv_id, EnrichedFunctor.map_id]

theorem pointMap_comp (K : EnrichedFunctorCategory V D A) {a b c : D}
    (u : 𝟙_ V ⟶ (a ⟶[V] b)) (w : 𝟙_ V ⟶ (b ⟶[V] c)) :
    pointMap K ((λ_ _).inv ≫ (u ⊗ₘ w) ≫ eComp V a b c) = pointMap K u ≫ pointMap K w := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_pointMap, eHomEquiv_comp, eHomEquiv_pointMap, eHomEquiv_pointMap,
    Category.assoc, Category.assoc, EnrichedFunctor.map_comp, ← tensorHom_comp_tensorHom_assoc]

theorem pointMap_naturality {K K' : EnrichedFunctorCategory V D A} (α : K ⟶ K') {a b : D}
    (w : 𝟙_ V ⟶ (a ⟶[V] b)) :
    pointMap K w ≫ component α b = component α a ≫ pointMap K' w := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, eHomEquiv_pointMap,
    eHomEquiv_pointMap, Category.assoc, Category.assoc, component_naturality]

variable (T : EnrichedTensors V A)

theorem tensorParameter_map_diagramAction (K : EnrichedFunctorCategory V D A) {a b : D}
    (w : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (T.tensorParameter (K.toEnrichedFunctor.obj a)).map w ≫
      (T.diagramAction K a b : (T.tensorParameter _).obj (a ⟶[V] b) ⟶ _) =
      T.unitCounit _ ≫ pointMap K w := by
  apply (T.homEquiv _ (𝟙_ V) _).injective
  rw [T.homEquiv_unitCounit_comp, eHomEquiv_pointMap]
  erw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
    ← T.homEquiv_apply]
  rw [EnrichedTensors.diagramAction, Equiv.apply_symm_apply]

variable [ModelCategory V] [ModelCategory A] [(weakEquivalences V).IsMonoidal]

/-- Over a base whose objects are all cofibrant, the value of a diagram on a morphism
of the index depends, in the homotopy category of the target, only on its class in the
homotopy category of the base, provided the source value is cofibrant. -/
theorem localization_map_pointMap_eq (S : EnrichedCotensors V A) [HasInitial A]
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (K : EnrichedFunctorCategory V D A) {a b : D} [IsCofibrant (K.toEnrichedFunctor.obj a)]
    (w w' : 𝟙_ V ⟶ (a ⟶[V] b)) (hw : (homotopyBase V).map w = (homotopyBase V).map w') :
    (weakEquivalences A).Q.map (pointMap K w) = (weakEquivalences A).Q.map (pointMap K w') := by
  let X := K.toEnrichedFunctor.obj a
  let F : V ⥤ (weakEquivalences A).Localization := T.tensorParameter X ⋙ (weakEquivalences A).Q
  have q := T.tensorParameter_isQuillen S hT X
  have hF : (weakEquivalences V).IsInvertedBy F := by
    intro P Q f hf
    let := hV P
    let := hV Q
    have : WeakEquivalence f := (weakEquivalence_iff f).2 hf
    have : WeakEquivalence ((T.tensorParameter X).map f) := q.map_cofibrant_weakEquivalence f
    exact Localization.inverts (weakEquivalences A).Q (weakEquivalences A)
      ((T.tensorParameter X).map f)
      ((weakEquivalence_iff _).1 this)
  let L := homotopyBase V
  let G := Localization.lift F hF L
  let e : L ⋙ G ≅ F := Localization.fac F hF L
  have hFw : F.map w = F.map w' := by
    rw [← cancel_epi (e.hom.app _), ← e.hom.naturality, ← e.hom.naturality, Functor.comp_map,
      Functor.comp_map, hw]
  have h1 := congrArg (weakEquivalences A).Q.map (tensorParameter_map_diagramAction T K w)
  have h2 := congrArg (weakEquivalences A).Q.map (tensorParameter_map_diagramAction T K w')
  erw [Functor.map_comp, Functor.map_comp] at h1 h2
  apply (cancel_epi ((weakEquivalences A).Q.map (T.unitCounit X))).1
  exact h1.symm.trans ((congrArg (· ≫ _) hFw).trans h2)


/-- The localization of a pointwise cofibrant diagram inverts the value on a morphism
of the index that is invertible in the homotopy category. -/
theorem weakEquivalence_pointMap (S : EnrichedCotensors V A) [HasInitial A]
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (K : EnrichedFunctorCategory V D A) {a b : D} [IsCofibrant (K.toEnrichedFunctor.obj a)]
    [IsCofibrant (K.toEnrichedFunctor.obj b)] (u : 𝟙_ V ⟶ (a ⟶[V] b)) (w : 𝟙_ V ⟶ (b ⟶[V] a))
    (h₁ : (homotopyBase V).map ((λ_ _).inv ≫ (u ⊗ₘ w) ≫ eComp V a b a) =
      (homotopyBase V).map (eId V a))
    (h₂ : (homotopyBase V).map ((λ_ _).inv ≫ (w ⊗ₘ u) ≫ eComp V b a b) =
      (homotopyBase V).map (eId V b)) :
    WeakEquivalence (pointMap K u) := by
  rw [weakEquivalence_iff_localization_isIso]
  have e₁ := localization_map_pointMap_eq T S hV hT K _ _ h₁
  have e₂ := localization_map_pointMap_eq T S hV hT K _ _ h₂
  rw [pointMap_comp, pointMap_eId, Functor.map_comp, CategoryTheory.Functor.map_id] at e₁ e₂
  exact ⟨_, e₁, e₂⟩

/-- A morphism of the homotopy category between objects with fibrant mapping object is
the class of a morphism of the enriched category. -/
theorem exists_homotopyArrow_eq (hV : ∀ K : V, IsCofibrant K) {a b : D}
    [IsFibrant (a ⟶[V] b)]
    (φ : homotopyObject (homotopyBase V) a ⟶ homotopyObject (homotopyBase V) b) :
    ∃ u : 𝟙_ V ⟶ (a ⟶[V] b), homotopyArrow (homotopyBase V) u = φ := by
  let := hV (𝟙_ V)
  obtain ⟨u, hu⟩ := map_surjective_of_isLocalization (homotopyBase V) (X := 𝟙_ V)
    (Y := a ⟶[V] b) (inv (Functor.LaxMonoidal.ε (homotopyBase V)) ≫ ForgetEnrichment.homTo _ φ)
  refine ⟨u, ?_⟩
  have h : Functor.LaxMonoidal.ε (homotopyBase V) ≫ (homotopyBase V).map u =
      ForgetEnrichment.homTo _ φ := by
    rw [hu, IsIso.hom_inv_id_assoc]
  exact (congrArg (ForgetEnrichment.homOf _) h).trans (ForgetEnrichment.homOf_homTo _ φ)

theorem homotopyBase_map_eq_of_homotopyArrow_eq {a b : D} {u w : 𝟙_ V ⟶ (a ⟶[V] b)}
    (h : homotopyArrow (homotopyBase V) u = homotopyArrow (homotopyBase V) w) :
    (homotopyBase V).map u = (homotopyBase V).map w := by
  have h' : Functor.LaxMonoidal.ε (homotopyBase V) ≫ (homotopyBase V).map u =
      Functor.LaxMonoidal.ε (homotopyBase V) ≫ (homotopyBase V).map w := by
    have := congrArg (ForgetEnrichment.homTo _) h
    erw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf] at this
    exact this
  exact (cancel_epi _).1 h'

/-- Reflection of componentwise weak equivalences in the proof of HTT Proposition A.3.3.8.
Let `g` be essentially surjective on homotopy categories with locally fibrant target. A map
of pointwise cofibrant diagrams on the target whose components at the image of `g` are weak
equivalences is a pointwise weak equivalence. -/
theorem weakEquivalence_component_of_essSurj (S : EnrichedCotensors V A) [HasInitial A]
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    {C : Type c} [EnrichedCategory V C] (g : EnrichedFunctor V C D)
    (hess : ∀ y : D, ∃ x : C, Nonempty (homotopyObject (homotopyBase V) (g.obj x) ≅
      homotopyObject (homotopyBase V) y))
    (hD : IsLocallyFibrant V D) {K K' : EnrichedFunctorCategory V D A}
    (hK : ∀ y, IsCofibrant (K.toEnrichedFunctor.obj y))
    (hK' : ∀ y, IsCofibrant (K'.toEnrichedFunctor.obj y)) (α : K ⟶ K')
    (hα : ∀ x, WeakEquivalence (component α (g.obj x))) (y : D) :
    WeakEquivalence (component α y) := by
  obtain ⟨x, ⟨e⟩⟩ := hess y
  let a := g.obj x
  let := hD a y
  let := hD y a
  obtain ⟨u, hu⟩ := exists_homotopyArrow_eq hV (a := a) (b := y) e.hom
  obtain ⟨w, hw⟩ := exists_homotopyArrow_eq hV (a := y) (b := a) e.inv
  have h₁ : (homotopyBase V).map ((λ_ _).inv ≫ (u ⊗ₘ w) ≫ eComp V a y a) =
      (homotopyBase V).map (eId V a) := by
    apply homotopyBase_map_eq_of_homotopyArrow_eq
    rw [← homotopyArrow_comp, hu, hw, e.hom_inv_id, homotopyArrow_eId]
  have h₂ : (homotopyBase V).map ((λ_ _).inv ≫ (w ⊗ₘ u) ≫ eComp V y a y) =
      (homotopyBase V).map (eId V y) := by
    apply homotopyBase_map_eq_of_homotopyArrow_eq
    rw [← homotopyArrow_comp, hu, hw, e.inv_hom_id, homotopyArrow_eId]
  let := hK a
  let := hK y
  let := hK' a
  let := hK' y
  have hKu : WeakEquivalence (pointMap K u) := weakEquivalence_pointMap T S hV hT K u w h₁ h₂
  have hK'u : WeakEquivalence (pointMap K' u) := weakEquivalence_pointMap T S hV hT K' u w h₁ h₂
  have := hα x
  have hc : WeakEquivalence (pointMap K u ≫ component α y) := by
    rw [pointMap_naturality]
    infer_instance
  exact (weakEquivalence_precomp_iff _ _).1 hc

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

open EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)

/-- The comparison from a free diagram to the restriction of the free diagram at the
image of its generating object. -/
noncomputable def freeComparison (c : C) (X : A) :
    (T.freeEvaluation c).obj X ⟶ (restriction A f).obj ((T.freeEvaluation (f.obj c)).obj X) :=
  T.fromFree c (T.generator (f.obj c) X)

theorem component_freeComparison (c : C) (X : A) (d : C) :
    component (freeComparison T f c X) d = (T.tensorParameter X).map (f.map c d) := by
  apply (T.homEquiv X _ _).injective
  erw [T.homEquiv_apply (f := (T.tensorParameter X).map (f.map c d)), T.unit_tensorParameter_map]
  unfold freeComparison EnrichedTensors.fromFree
  erw [component_homOfOrdinaryComponents, Equiv.apply_symm_apply]
  change (f.map c d ≫ T.freeAction X (f.obj c) (f.obj c) (f.obj d)) ≫
    eHomWhiskerRight V (T.generator (f.obj c) X) _ = _
  rw [Category.assoc, T.freeAction_generator]

theorem freeComparison_naturality (c : C) {X X' : A} (j : X ⟶ X') :
    (T.freeEvaluation c).map j ≫ freeComparison T f c X' =
      freeComparison T f c X ≫ (restriction A f).map ((T.freeEvaluation (f.obj c)).map j) := by
  apply ordinaryComponent_ext
  intro d
  rw [component_comp, component_comp, T.freeEvaluation_map_component, restriction_map_component,
    T.freeEvaluation_map_component, component_freeComparison, component_freeComparison]
  exact ((T.tensorBifunctor.map j).naturality (f.map c d)).symm


variable [IsLocallyPresentable.{w} A]

/-- The left Kan extension of a free diagram compares with the free diagram at the image. -/
noncomputable def freeExtensionComparison (c : C) (X : A) :
    (extensionLeft T S f).obj ((T.freeEvaluation c).obj X) ⟶ (T.freeEvaluation (f.obj c)).obj X :=
  ((extensionLeftAdjunction T S f).homEquiv _ _).symm (freeComparison T f c X)

@[reassoc]
theorem unit_freeExtensionComparison (c : C) (X : A) :
    (extensionLeftAdjunction T S f).unit.app _ ≫
      (restriction A f).map (freeExtensionComparison T S f c X) = freeComparison T f c X := by
  have := (extensionLeftAdjunction T S f).homEquiv_unit _ _ (freeExtensionComparison T S f c X)
  rw [freeExtensionComparison, Equiv.apply_symm_apply] at this
  exact this.symm

theorem freeExtensionComparison_naturality (c : C) {X X' : A} (j : X ⟶ X') :
    (extensionLeft T S f).map ((T.freeEvaluation c).map j) ≫ freeExtensionComparison T S f c X' =
      freeExtensionComparison T S f c X ≫ (T.freeEvaluation (f.obj c)).map j := by
  apply ((extensionLeftAdjunction T S f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    freeExtensionComparison, freeExtensionComparison, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, freeComparison_naturality]

omit [IsLocallyPresentable.{w} A] in
theorem freeEvaluationAdjunction_homEquiv (c : C) (X : A) (F : EnrichedFunctorCategory V C A) :
    (T.freeEvaluationAdjunction c).homEquiv X F = T.freeHomEquiv c X F :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) F

theorem freeHomEquiv_homEquiv_freeExtensionComparison_comp (c : C) (X : A)
    {H : EnrichedFunctorCategory V D A} (g : (T.freeEvaluation (f.obj c)).obj X ⟶ H) :
    (T.freeEvaluationAdjunction c).homEquiv X ((restriction A f).obj H)
        ((extensionLeftAdjunction T S f).homEquiv _ _ (freeExtensionComparison T S f c X ≫ g)) =
      (T.freeEvaluationAdjunction (f.obj c)).homEquiv X H g := by
  rw [Adjunction.homEquiv_naturality_right, freeExtensionComparison, Equiv.apply_symm_apply,
    freeEvaluationAdjunction_homEquiv, freeEvaluationAdjunction_homEquiv]
  change T.generator c X ≫ component (freeComparison T f c X ≫ (restriction A f).map g) c =
    T.generator (f.obj c) X ≫ component g (f.obj c)
  rw [component_comp, restriction_map_component, freeComparison]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ component g (f.obj c)) (T.generator_fromFree c _))

instance (c : C) (X : A) : IsIso (freeExtensionComparison T S f c X) := by
  apply isIso_of_coyoneda_map_bijective
  intro H
  let e := (extensionLeftAdjunction T S f).homEquiv ((T.freeEvaluation c).obj X) H
  let e₁ := (T.freeEvaluationAdjunction c).homEquiv X ((restriction A f).obj H)
  let e₂ := (T.freeEvaluationAdjunction (f.obj c)).homEquiv X H
  have key := freeHomEquiv_homEquiv_freeExtensionComparison_comp T S f c X (H := H)
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun k ↦ ?_⟩
  · have h₁ := key g₁
    have h₂ := key g₂
    simp only at hg
    rw [hg] at h₁
    exact e₂.injective (h₁.symm.trans h₂)
  · refine ⟨e₂.symm (e₁ (e k)), ?_⟩
    apply e.injective
    apply e₁.injective
    exact (key _).trans (Equiv.apply_symm_apply _ _)


section Corner


variable [ModelCategory V] [ModelCategory A] [HasPushouts (EnrichedFunctorCategory V C A)]

set_option backward.isDefEq.respectTransparency false in
/-- The pushout corner of the unit in the proof of HTT Proposition A.3.3.8. When `f` is a
cofibration and a weak equivalence on each mapping object, the pushout corner of the unit on a
free generating cofibration is a componentwise trivial cofibration: at each object it is the
pushout product of the coefficient map with the map of mapping objects. -/
private theorem pushoutComparison_free_mem (hT : T.IsModelCompatible)
    (hcof : ∀ x y : C, cofibrations V (f.map x y)) (hwe : ∀ x y : C, weakEquivalences V (f.map x y))
    (c : C) {X X' : A} (j : X ⟶ X') (hj : cofibrations A j) :
    (EnrichedFunctorCategory.injectiveCofibrations (V := V) (C := C) (A := A) ⊓
      EnrichedFunctorCategory.diagramWeakEquivalences)
      (SimplicialPresheafDiagram.pushoutComparison (extensionLeftAdjunction T S f).unit
        ((T.freeEvaluation c).map j)) := by
  let α := (extensionLeftAdjunction T S f).unit
  let F₀ := (T.freeEvaluation c).obj X
  let i := (T.freeEvaluation c).map j
  let corner := SimplicialPresheafDiagram.pushoutComparison α i
  suffices key : ∀ d : C, cofibrations A (component corner d) ∧
      weakEquivalences A (component corner d) from
    ⟨fun d ↦ (key d).1, fun d ↦ (key d).2⟩
  intro d
  let E := evaluation (V := V) (A := A) d
  let : PreservesColimitsOfSize.{w, w} E := evaluation_preservesColimitsOfSize S d
  let : PreservesFiniteColimits E := PreservesColimitsOfSize.preservesFiniteColimits E
  have hpush := (IsPushout.of_hasPushout (α.app F₀) ((𝟭 _).map i)).map E
  let eX := E.map ((restriction A f).map (freeExtensionComparison T S f c X))
  let eX' := E.map ((restriction A f).map (freeExtensionComparison T S f c X'))
  have h0 : IsIso (freeExtensionComparison T S f c X) := inferInstance
  have h0' : IsIso (freeExtensionComparison T S f c X') := inferInstance
  have : IsIso eX := Functor.map_isIso E _
  have : IsIso eX' := Functor.map_isIso E _
  let K := c ⟶[V] d
  let L := f.obj c ⟶[V] f.obj d
  let k : K ⟶ L := f.map c d
  have hψ : E.map (α.app F₀) ≫ eX = (T.tensorParameter X).map k := by
    rw [← E.map_comp, unit_freeExtensionComparison]
    exact component_freeComparison T f c X d
  have hψ' : E.map (α.app ((T.freeEvaluation c).obj X')) ≫ eX' =
      (T.tensorParameter X').map k := by
    rw [← E.map_comp, unit_freeExtensionComparison]
    exact component_freeComparison T f c X' d
  have hnat : E.map ((extensionLeft T S f ⋙ restriction A f).map i) ≫ eX' =
      eX ≫ (T.tensorCoefficient L).map j := by
    rw [← E.map_comp, Functor.comp_map, ← Functor.map_comp, freeExtensionComparison_naturality,
      Functor.map_comp, E.map_comp]
    congr 1
    change component ((restriction A f).map ((T.freeEvaluation (f.obj c)).map j)) d = _
    rw [restriction_map_component, T.freeEvaluation_map_component]
  have hi : E.map ((𝟭 _).map i) = (T.tensorCoefficient K).map j :=
    T.freeEvaluation_map_component c j d
  have hinr : pushout.inr (α.app F₀) ((𝟭 _).map i) ≫ corner = α.app ((T.freeEvaluation c).obj X') :=
    pushout.inr_desc _ _ _
  have hinl : pushout.inl (α.app F₀) ((𝟭 _).map i) ≫ corner =
      (extensionLeft T S f ⋙ restriction A f).map i :=
    pushout.inl_desc _ _ _
  let P : T.tensorBifunctor.PushoutObjObj j k :=
    { pt := E.obj (pushout (α.app F₀) ((𝟭 _).map i))
      inl := E.map (pushout.inr (α.app F₀) ((𝟭 _).map i))
      inr := inv eX ≫ E.map (pushout.inl (α.app F₀) ((𝟭 _).map i))
      isPushout := IsPushout.of_iso hpush.flip (Iso.refl _) (Iso.refl _) (asIso eX) (Iso.refl _)
        (by rw [hi]; simp; rfl) (by rw [asIso_hom, hψ]; simp; rfl) (by simp) (by simp)
      ι := E.map corner ≫ eX'
      inl_ι := by rw [← E.map_comp_assoc, hinr, hψ']; rfl
      inr_ι := by
        rw [Category.assoc, ← E.map_comp_assoc, hinl, hnat, IsIso.inv_hom_id_assoc]; rfl }
  have hTP := hT j k P hj (hcof c d)
  have : Cofibration P.ι := (cofibration_iff _).2 hTP.1
  have : WeakEquivalence P.ι := (weakEquivalence_iff _).2 (hTP.2 (Or.inr (hwe c d)))
  have hc : E.map corner = P.ι ≫ inv eX' := by
    change E.map corner = (E.map corner ≫ eX') ≫ inv eX'
    simp
  change cofibrations A (E.map corner) ∧ weakEquivalences A (E.map corner)
  rw [hc, ← cofibration_iff, ← weakEquivalence_iff]
  exact ⟨inferInstance, inferInstance⟩



variable [HasPullbacks (EnrichedFunctorCategory V C A)] [HasInitial (EnrichedFunctorCategory V C A)]

/-- The unit in the case `(∗)` of HTT Proposition A.3.3.8. If `f` is a cofibration and a weak
equivalence on each mapping object, the unit of enriched left Kan extension and restriction is a
componentwise weak equivalence at every projectively cofibrant diagram. The maps whose pushout
corner of the unit is a componentwise trivial cofibration form a weakly saturated class that
contains the free generating cofibrations. -/
theorem unit_mem_diagramWeakEquivalences (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (hcof : ∀ x y : C, cofibrations V (f.map x y)) (hwe : ∀ x y : C, weakEquivalences V (f.map x y))
    {F : EnrichedFunctorCategory V C A}
    (hF : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)
      (initial.to F)) :
    EnrichedFunctorCategory.diagramWeakEquivalences
      ((extensionLeftAdjunction T S f).unit.app F) := by
  obtain ⟨Mi, _, _, _, _, _, hcM, hwM, hfM, _, _⟩ :=
    exists_injectiveEnrichedDiagramModel (C := C) T S hV hT I J hI hJ
  let := Mi
  let α := (extensionLeftAdjunction T S f).unit
  let adjB := (extensionLeftAdjunction T S f).comp (extensionRightAdjunction T S f)
  let adjA := Adjunction.id (C := EnrichedFunctorCategory V C A)
  have hllp : (EnrichedFunctorCategory.injectiveFibrations (V := V) (C := C) (A := A)).llp =
      EnrichedFunctorCategory.injectiveCofibrations ⊓
        EnrichedFunctorCategory.diagramWeakEquivalences := by
    rw [← hfM, fibrations_llp, trivialCofibrations, hcM, hwM]
  let Good : MorphismProperty (EnrichedFunctorCategory V C A) :=
    (ofHoms (fun p : {p : Arrow (EnrichedFunctorCategory V C A) //
        EnrichedFunctorCategory.injectiveFibrations p.hom} ↦
      SimplicialPresheafDiagram.pullbackCorner adjA adjB α p.1.hom)).llp
  have hgood : ∀ {X Y : EnrichedFunctorCategory V C A} (i : X ⟶ Y),
      Good i ↔ (EnrichedFunctorCategory.injectiveFibrations (V := V) (C := C) (A := A)).llp
        (SimplicialPresheafDiagram.pushoutComparison α i) := by
    intro X Y i
    constructor
    · intro h P Q p hp
      exact (SimplicialPresheafDiagram.pushoutComparison_hasLiftingProperty_iff adjA adjB α i p).2
        (h _ (ofHoms.mk (⟨Arrow.mk p, hp⟩ : {p : Arrow (EnrichedFunctorCategory V C A) //
          EnrichedFunctorCategory.injectiveFibrations p.hom})))
    · rintro h _ _ _ ⟨q⟩
      exact (SimplicialPresheafDiagram.pushoutComparison_hasLiftingProperty_iff adjA adjB α i
        q.1.hom).1 (h _ q.2)
  have hgen : evaluationGenerators (fun x ↦ T.freeEvaluation x) (cofibrations A) ≤ Good := by
    rintro _ _ _ ⟨⟨c, g⟩⟩
    rw [hgood, hllp]
    exact pushoutComparison_free_mem T S f hT hcof hwe c _ g.prop
  have hsat : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) ≤ Good := by
    rw [projectiveCofibrations_eq_weakSaturation_free T S I hI]
    exact weakSaturation_le hgen
  have hcorner := (hgood _).1 (hsat _ hF)
  rw [hllp] at hcorner
  let B' := extensionLeft T S f ⋙ restriction A f
  have := adjB.leftAdjoint_preservesColimits
  have : IsIso (α.app (⊥_ _)) :=
    isIso_of_isInitial initialIsInitial (initialIsInitial.isInitialObj B' _) _
  have hα : α.app F = pushout.inr (α.app (⊥_ _)) ((𝟭 _).map (initial.to F)) ≫
      SimplicialPresheafDiagram.pushoutComparison α (initial.to F) :=
    (pushout.inr_desc _ _ _).symm
  intro d
  rw [hα, component_comp]
  refine (weakEquivalences A).comp_mem _ _ ?_ (hcorner.2 d)
  have : IsIso (pushout.inr (α.app (⊥_ _)) ((𝟭 _).map (initial.to F))) := inferInstance
  have : IsIso (component (pushout.inr (α.app (⊥_ _)) ((𝟭 _).map (initial.to F))) d) :=
    Functor.map_isIso (evaluation (V := V) (A := A) d) _
  rw [← weakEquivalence_iff]
  infer_instance

end Corner

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

open EnrichedFunctorCategory EnrichedModel

section StarCase

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  [ModelCategory V] [ModelCategory A] [IsLocallyPresentable.{w} A]

include S in
/-- Projectively cofibrant diagrams are pointwise cofibrant when every object of the base is
cofibrant. -/
theorem isCofibrant_obj_of_projectiveCofibrations (hV : ∀ K : V, IsCofibrant K)
    (hT : T.IsModelCompatible) (I : MorphismProperty A) [IsSmall.{w} I]
    (hI : I.rlp = trivialFibrations A) [HasInitial (EnrichedFunctorCategory V C A)]
    {F : EnrichedFunctorCategory V C A}
    (hF : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)
      (initial.to F)) (x : C) :
    IsCofibrant (F.toEnrichedFunctor.obj x) := by
  have : IsWeaklySaturated.{w} (cofibrations A) := by
    rw [← trivialFibrations_llp]
    exact isWeaklySaturated_llp _
  have := componentwise_isWeaklySaturated (C := C) S (cofibrations A)
  have hle : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) ≤
      componentwise (cofibrations A) := by
    rw [projectiveCofibrations_eq_weakSaturation_free T S I hI]
    apply weakSaturation_le
    rintro _ _ _ ⟨⟨c, g⟩⟩ y
    let := hV (c ⟶[V] y)
    exact (freeEvaluation_map_component_cofibration T hT c y _ g.prop).1
  have hc := hle _ hF x
  let : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (C := C) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  let : PreservesFiniteColimits (evaluation (V := V) (C := C) (A := A) x) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hI0 : IsInitial ((⊥_ (EnrichedFunctorCategory V C A)).toEnrichedFunctor.obj x) :=
    initialIsInitial.isInitialObj (evaluation (V := V) (C := C) (A := A) x) _
  rw [isCofibrant_iff_of_isInitial (component (initial.to F) x) hI0]
  exact (cofibration_iff _).2 hc

variable [(weakEquivalences V).IsMonoidal]

local notation "Dᶜ" => EnrichedFunctorCategory V C A
local notation "Dᵈ" => EnrichedFunctorCategory V D A

/-- Case `(∗)` of HTT Proposition A.3.3.8. If `f` is a cofibration and a weak equivalence on each
mapping object, essentially surjective on homotopy categories, and its target is locally fibrant,
then enriched left Kan extension and restriction satisfy the Quillen equivalence criterion for the
projective model structures. -/
theorem extensionLeft_weakEquivalenceCriterion_of_hom (hV : ∀ K : V, IsCofibrant K)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) (f : EnrichedFunctor V C D)
    (hcof : ∀ x y : C, cofibrations V (f.map x y)) (hwe : ∀ x y : C, weakEquivalences V (f.map x y))
    (hess : ∀ y : D, ∃ x : C, Nonempty (homotopyObject (homotopyBase V) (f.obj x) ≅
      homotopyObject (homotopyBase V) y))
    (hD : IsLocallyFibrant V D) [ModelCategory Dᶜ] [ModelCategory Dᵈ]
    (hcc : cofibrations Dᶜ = EnrichedFunctorCategory.projectiveCofibrations)
    (hcd : cofibrations Dᵈ = EnrichedFunctorCategory.projectiveCofibrations)
    (hc : fibrations Dᶜ = EnrichedFunctorCategory.projectiveFibrations)
    (hd : fibrations Dᵈ = EnrichedFunctorCategory.projectiveFibrations)
    (wc : weakEquivalences Dᶜ = EnrichedFunctorCategory.diagramWeakEquivalences)
    (wd : weakEquivalences Dᵈ = EnrichedFunctorCategory.diagramWeakEquivalences) :
    (extensionLeft_isQuillen_projective T S f hc hd wc wd).WeakEquivalenceCriterion := by
  intro X Z _ _ ψ
  let adj := extensionLeftAdjunction T S f
  let q := extensionLeft_isQuillen_projective T S f hc hd wc wd
  let φ := (adj.homEquiv X Z).symm ψ
  have hψ : ψ = adj.unit.app X ≫ (restriction A f).map φ := by
    have h := Equiv.apply_symm_apply (adj.homEquiv X Z) ψ
    rw [Adjunction.homEquiv_unit] at h
    exact h.symm
  have hX : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)
      (initial.to X) := by
    rw [← hcc, ← cofibration_iff, ← isCofibrant_iff]
    infer_instance
  have hη : EnrichedFunctorCategory.diagramWeakEquivalences (adj.unit.app X) :=
    unit_mem_diagramWeakEquivalences T S f hV hT I J hI hJ hcof hwe hX
  change WeakEquivalence ψ ↔ WeakEquivalence φ
  rw [weakEquivalence_iff, weakEquivalence_iff, wc, wd, hψ]
  have hrefl : EnrichedFunctorCategory.diagramWeakEquivalences ((restriction A f).map φ) →
      EnrichedFunctorCategory.diagramWeakEquivalences φ := by
    intro h
    let QZ := CofibrantObject.HoCat.resolutionObj Z
    let p : QZ ⟶ Z := CofibrantObject.HoCat.pResolutionObj Z
    let : IsCofibrant ((extensionLeft T S f).obj X) := isCofibrant_map_left q X
    have sq : CommSq (initial.to QZ) (initial.to ((extensionLeft T S f).obj X)) p φ :=
      ⟨initialIsInitial.hom_ext _ _⟩
    let φ' := sq.lift
    have hφ : φ' ≫ p = φ := sq.fac_right
    have hp : EnrichedFunctorCategory.diagramWeakEquivalences p := by
      rw [← wd, ← weakEquivalence_iff]
      infer_instance
    have hφ' : EnrichedFunctorCategory.diagramWeakEquivalences ((restriction A f).map φ') := by
      intro x
      refine (weakEquivalences A).of_postcomp (W' := weakEquivalences A) _
        (component ((restriction A f).map p) x) ?_ ?_
      · rw [restriction_map_component]
        exact hp _
      · rw [← component_comp, ← Functor.map_comp, hφ]
        exact h x
    have hK : ∀ y, IsCofibrant (((extensionLeft T S f).obj X).toEnrichedFunctor.obj y) :=
      isCofibrant_obj_of_projectiveCofibrations T S hV hT I hI
        (by rw [← hcd, ← cofibration_iff, ← isCofibrant_iff]; infer_instance)
    have hK' : ∀ y, IsCofibrant (QZ.toEnrichedFunctor.obj y) :=
      isCofibrant_obj_of_projectiveCofibrations T S hV hT I hI
        (by rw [← hcd, ← cofibration_iff, ← isCofibrant_iff]; infer_instance)
    have hw : EnrichedFunctorCategory.diagramWeakEquivalences φ' := fun y ↦ by
      rw [← weakEquivalence_iff]
      refine weakEquivalence_component_of_essSurj T S hV hT f hess hD hK hK' φ' (fun x ↦ ?_) y
      rw [weakEquivalence_iff, ← restriction_map_component f φ' x]
      exact hφ' x
    rw [← hφ]
    intro y
    rw [component_comp]
    exact (weakEquivalences A).comp_mem _ _ (hw y) (hp y)
  constructor
  · intro h
    refine hrefl (fun x ↦ ?_)
    refine (weakEquivalences A).of_precomp (W' := weakEquivalences A)
      (component (adj.unit.app X) x) _ (hη x) ?_
    rw [← component_comp]
    exact h x
  · intro h x
    rw [component_comp]
    refine (weakEquivalences A).comp_mem _ _ (hη x) ?_
    rw [restriction_map_component]
    exact h _

end StarCase

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

section LocalizationTransfer

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]
  {H₁ H₁' H₂ H₂' : Type*} [Category* H₁] [Category* H₁'] [Category* H₂] [Category* H₂']

/-- A functor induced on localizations is an equivalence independently of the chosen
localizations. -/
theorem isEquivalence_of_localization_iso (F : C₁ ⥤ C₂) (W₁ : MorphismProperty C₁)
    (W₂ : MorphismProperty C₂) (L₁ : C₁ ⥤ H₁) (L₁' : C₁ ⥤ H₁') [L₁.IsLocalization W₁]
    [L₁'.IsLocalization W₁] (L₂ : C₂ ⥤ H₂) (L₂' : C₂ ⥤ H₂') [L₂.IsLocalization W₂]
    [L₂'.IsLocalization W₂] (Φ : H₁ ⥤ H₂) (Φ' : H₁' ⥤ H₂') (e : L₁ ⋙ Φ ≅ F ⋙ L₂)
    (e' : L₁' ⋙ Φ' ≅ F ⋙ L₂') [Φ.IsEquivalence] : Φ'.IsEquivalence := by
  let E₁ := Localization.uniq L₁ L₁' W₁
  let E₂ := Localization.uniq L₂ L₂' W₂
  let i : L₁ ⋙ (E₁.functor ⋙ Φ') ≅ L₁ ⋙ (Φ ⋙ E₂.functor) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.compUniqFunctor L₁ L₁' W₁) Φ' ≪≫ e' ≪≫
      Functor.isoWhiskerLeft F (Localization.compUniqFunctor L₂ L₂' W₂).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
      Functor.associator _ _ _
  let j : E₁.functor ⋙ Φ' ≅ Φ ⋙ E₂.functor :=
    (Localization.whiskeringLeftFunctor' L₁ W₁ H₂').preimageIso i
  have : (E₁.functor ⋙ Φ').IsEquivalence := Functor.isEquivalence_of_iso j.symm
  exact Functor.isEquivalence_of_comp_left E₁.functor Φ'

end LocalizationTransfer

section DerivedTransfer

variable {M₁ : Type u₁} {M₂ : Type u₂} [Category.{v₁} M₁] [Category.{v₂} M₂]
  [ModelCategory M₁] [ModelCategory M₂] {F : M₁ ⥤ M₂} {G : M₂ ⥤ M₁} {adj : F ⊣ G}
  {H₁ H₂ : Type*} [Category* H₁] [Category* H₂]

/-- When the right adjoint preserves all weak equivalences, its right derived functor is an
equivalence exactly when the functor it induces on any chosen localizations is one. -/
theorem rightDerived_isEquivalence_iff (h : IsQuillenAdjunction adj)
    (hG : ∀ ⦃X Y : M₂⦄ (g : X ⟶ Y), weakEquivalences M₂ g → weakEquivalences M₁ (G.map g))
    (L₁ : M₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences M₁)]
    (L₂ : M₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences M₂)]
    (Φ : H₂ ⥤ H₁) (e : L₂ ⋙ Φ ≅ G ⋙ L₁) :
    h.rightDerived.IsEquivalence ↔ Φ.IsEquivalence := by
  have hinv : (weakEquivalences M₂).IsInvertedBy (G ⋙ (weakEquivalences M₁).Q) :=
    fun _ _ g hg ↦ Localization.inverts (weakEquivalences M₁).Q (weakEquivalences M₁) _ (hG g hg)
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts h.rightDerived h.rightComparison hinv
  let e' : (weakEquivalences M₂).Q ⋙ h.rightDerived ≅ G ⋙ (weakEquivalences M₁).Q :=
    (asIso h.rightComparison).symm
  constructor
  · intro _
    exact isEquivalence_of_localization_iso G (weakEquivalences M₂) (weakEquivalences M₁) _ L₂ _ L₁
      h.rightDerived Φ e' e
  · intro _
    exact isEquivalence_of_localization_iso G (weakEquivalences M₂) (weakEquivalences M₁) L₂ _ L₁ _
      Φ h.rightDerived e e'

/-- When the left adjoint preserves all weak equivalences, its left derived functor is an
equivalence exactly when the functor it induces on any chosen localizations is one. -/
theorem leftDerived_isEquivalence_iff (h : IsQuillenAdjunction adj)
    (hF : ∀ ⦃X Y : M₁⦄ (g : X ⟶ Y), weakEquivalences M₁ g → weakEquivalences M₂ (F.map g))
    (L₁ : M₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences M₁)]
    (L₂ : M₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences M₂)]
    (Φ : H₁ ⥤ H₂) (e : L₁ ⋙ Φ ≅ F ⋙ L₂) :
    h.leftDerived.IsEquivalence ↔ Φ.IsEquivalence := by
  have hinv : (weakEquivalences M₁).IsInvertedBy (F ⋙ (weakEquivalences M₂).Q) :=
    fun _ _ g hg ↦ Localization.inverts (weakEquivalences M₂).Q (weakEquivalences M₂) _ (hF g hg)
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts h.leftDerived h.leftComparison hinv
  let e' : (weakEquivalences M₁).Q ⋙ h.leftDerived ≅ F ⋙ (weakEquivalences M₂).Q :=
    asIso h.leftComparison
  constructor
  · intro _
    exact isEquivalence_of_localization_iso F (weakEquivalences M₁) (weakEquivalences M₂) _ L₁ _ L₂
      h.leftDerived Φ e' e
  · intro _
    exact isEquivalence_of_localization_iso F (weakEquivalences M₁) (weakEquivalences M₂) L₁ _ L₂ _
      Φ h.leftDerived e e'

end DerivedTransfer

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

section Product

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasBinaryProducts V]

/-- The product of two enriched categories, with hom objects the binary products of the
hom objects. -/
abbrev EnrichedProd (X : Type c) (Y : Type d) : Type (max c d) := X × Y

variable {X : Type c} [EnrichedCategory V X] {Y : Type d} [EnrichedCategory V Y]

/-- The composition of the product enriched category. -/
def prodComp (p q r : X × Y) :
    ((p.1 ⟶[V] q.1) ⨯ (p.2 ⟶[V] q.2)) ⊗ ((q.1 ⟶[V] r.1) ⨯ (q.2 ⟶[V] r.2)) ⟶
      (p.1 ⟶[V] r.1) ⨯ (p.2 ⟶[V] r.2) :=
  prod.lift ((prod.fst ⊗ₘ prod.fst) ≫ eComp V p.1 q.1 r.1)
    ((prod.snd ⊗ₘ prod.snd) ≫ eComp V p.2 q.2 r.2)

@[reassoc (attr := simp)]
theorem prodComp_fst (p q r : X × Y) :
    prodComp (V := V) p q r ≫ prod.fst = (prod.fst ⊗ₘ prod.fst) ≫ eComp V p.1 q.1 r.1 :=
  prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem prodComp_snd (p q r : X × Y) :
    prodComp (V := V) p q r ≫ prod.snd = (prod.snd ⊗ₘ prod.snd) ≫ eComp V p.2 q.2 r.2 :=
  prod.lift_snd _ _

/-- The identity of the product enriched category. -/
abbrev prodId (p : X × Y) : 𝟙_ V ⟶ (p.1 ⟶[V] p.1) ⨯ (p.2 ⟶[V] p.2) :=
  prod.lift (eId V p.1) (eId V p.2)

theorem prod_id_comp (p q : X × Y) :
    (λ_ _).inv ≫ prodId p ▷ _ ≫ prodComp (V := V) p p q = 𝟙 _ := by
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prodComp_fst, tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc,
      prod.lift_fst, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, prodComp_snd, tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc,
      prod.lift_snd, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
      Category.comp_id, Category.id_comp]

theorem prod_comp_id (p q : X × Y) :
    (ρ_ _).inv ≫ _ ◁ prodId q ≫ prodComp (V := V) p q q = 𝟙 _ := by
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prodComp_fst, tensorHom_def', Category.assoc,
      ← whiskerLeft_comp_assoc,
      prod.lift_fst, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, prodComp_snd, tensorHom_def', Category.assoc,
      ← whiskerLeft_comp_assoc,
      prod.lift_snd, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
      Category.comp_id, Category.id_comp]

omit [HasBinaryProducts V] in
private theorem comp_tensorHom' {A B C D E : V} (a : A ⟶ B) (b : B ⟶ C) (c : D ⟶ E) :
    (a ≫ b) ⊗ₘ c = (a ⊗ₘ c) ≫ (b ▷ E) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

omit [HasBinaryProducts V] in
private theorem tensorHom_comp' {A B C D E : V} (c : D ⟶ E) (a : A ⟶ B) (b : B ⟶ C) :
    c ⊗ₘ (a ≫ b) = (c ⊗ₘ a) ≫ (E ◁ b) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

theorem prod_assoc (p q r s : X × Y) :
    (α_ _ _ _).inv ≫ prodComp (V := V) p q r ▷ _ ≫ prodComp p r s =
      _ ◁ prodComp q r s ≫ prodComp p q s := by
  apply prod.hom_ext
  · simp only [Category.assoc, prodComp_fst]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, prodComp_fst, Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, prodComp_fst, Category.id_comp,
      comp_tensorHom', tensorHom_comp', Category.assoc, Category.assoc,
      ← associator_inv_naturality_assoc, e_assoc]
  · simp only [Category.assoc, prodComp_snd]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, prodComp_snd, Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, prodComp_snd, Category.id_comp,
      comp_tensorHom', tensorHom_comp', Category.assoc, Category.assoc,
      ← associator_inv_naturality_assoc, e_assoc]

variable (V X Y) in
/-- The enrichment of the product enriched category. -/
@[instance_reducible] def prodEnrichment : EnrichedCategory V (EnrichedProd X Y) where
  Hom p q := (p.1 ⟶[V] q.1) ⨯ (p.2 ⟶[V] q.2)
  id p := prodId p
  comp p q r := prodComp p q r
  id_comp p q := prod_id_comp p q
  comp_id p q := prod_comp_id p q
  assoc p q r s := prod_assoc p q r s

attribute [local instance] prodEnrichment

variable (V X Y) in
/-- The first projection of the product enriched category. -/
def prodFst : EnrichedFunctor V (EnrichedProd X Y) X where
  obj p := p.1
  map _ _ := prod.fst
  map_id _ := prod.lift_fst _ _
  map_comp p q r := prodComp_fst (V := V) p q r

/-- The pairing of two enriched functors into the product enriched category. -/
def prodPair {Z : Type e} [EnrichedCategory V Z] (F : EnrichedFunctor V Z X)
    (G : EnrichedFunctor V Z Y) : EnrichedFunctor V Z (EnrichedProd X Y) where
  obj z := (F.obj z, G.obj z)
  map a b := prod.lift (F.map a b) (G.map a b)
  map_id a := by
    apply prod.hom_ext
    · change (eId V a ≫ prod.lift _ _) ≫ prod.fst = prod.lift _ _ ≫ prod.fst
      simp
    · change (eId V a ≫ prod.lift _ _) ≫ prod.snd = prod.lift _ _ ≫ prod.snd
      simp
  map_comp a b c := by
    apply prod.hom_ext
    · change (eComp V a b c ≫ prod.lift _ _) ≫ prod.fst =
        ((prod.lift _ _ ⊗ₘ prod.lift _ _) ≫ prodComp (V := V) (F.obj a, G.obj a) (F.obj b, G.obj b)
          (F.obj c, G.obj c)) ≫ prod.fst
      rw [Category.assoc, Category.assoc, prod.lift_fst, prodComp_fst,
        tensorHom_comp_tensorHom_assoc, prod.lift_fst, prod.lift_fst, F.map_comp]
    · change (eComp V a b c ≫ prod.lift _ _) ≫ prod.snd =
        ((prod.lift _ _ ⊗ₘ prod.lift _ _) ≫ prodComp (V := V) (F.obj a, G.obj a) (F.obj b, G.obj b)
          (F.obj c, G.obj c)) ≫ prod.snd
      rw [Category.assoc, Category.assoc, prod.lift_snd, prodComp_snd,
        tensorHom_comp_tensorHom_assoc, prod.lift_snd, prod.lift_snd, G.map_comp]

theorem prodPair_comp_prodFst {Z : Type e} [EnrichedCategory V Z] (F : EnrichedFunctor V Z X)
    (G : EnrichedFunctor V Z Y) : (prodPair F G).comp V (prodFst V X Y) = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ by
    change (prod.lift (F.map a b) (G.map a b) ≫ prod.fst) ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (prod.lift_fst _ _))

end Product

section Terminal

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasTerminal V]

/-- The enriched category with one object and terminal hom object. -/
@[instance_reducible] def topEnrichment : EnrichedCategory V PUnit.{w + 1} where
  Hom _ _ := ⊤_ V
  id _ := terminal.from _
  comp _ _ _ := terminal.from _
  id_comp _ _ := terminal.hom_ext _ _
  comp_id _ _ := terminal.hom_ext _ _
  assoc _ _ _ _ := terminal.hom_ext _ _

end Terminal

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

open EnrichedFunctorCategory

section RestrictionIso

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {B C D : Type w} [EnrichedCategory V B] [EnrichedCategory V C] [EnrichedCategory V D]

/-- Identity components between two diagrams with the same objects and equal action maps. -/
def isoOfMapEq {F G : EnrichedFunctorCategory V C A}
    (hobj : ∀ x, F.toEnrichedFunctor.obj x = G.toEnrichedFunctor.obj x)
    (hmap : ∀ x y, F.toEnrichedFunctor.map x y ≫ eqToHom (by rw [hobj, hobj]) =
      G.toEnrichedFunctor.map x y) : F ≅ G :=
  eqToIso (EnrichedFunctor.ext V hobj hmap :)

theorem component_isoOfMapEq_hom {F G : EnrichedFunctorCategory V C A}
    (hobj : ∀ x, F.toEnrichedFunctor.obj x = G.toEnrichedFunctor.obj x) (hmap) (x : C) :
    component (isoOfMapEq hobj hmap).hom x = eqToHom (hobj x) := by
  have e : F = G := EnrichedFunctor.ext V hobj hmap
  subst e
  exact component_id _ x

variable (A) in
/-- Restriction along a composite is the composite of the restrictions. -/
def restrictionCompIso (f : EnrichedFunctor V B C) (g : EnrichedFunctor V C D) :
    restriction A (f.comp V g) ≅ restriction A g ⋙ restriction A f :=
  NatIso.ofComponents
    (fun F ↦ isoOfMapEq (fun _ ↦ rfl) (fun x y ↦ by
      change ((f.map x y ≫ g.map _ _) ≫ F.toEnrichedFunctor.map _ _) ≫ 𝟙 _ =
        f.map x y ≫ g.map _ _ ≫ F.toEnrichedFunctor.map _ _
      rw [Category.comp_id, Category.assoc]))
    (fun α ↦ ordinaryComponent_ext fun x ↦ by
      rw [component_comp, component_comp]
      erw [component_isoOfMapEq_hom, component_isoOfMapEq_hom]
      simp only [Functor.comp_map, restriction_map_component]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable (A) in
/-- Restriction along the identity is the identity. -/
def restrictionIdIso : restriction A (EnrichedFunctor.id V C) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F ↦ isoOfMapEq (fun _ ↦ rfl) (fun x y ↦ by
      change (𝟙 _ ≫ F.toEnrichedFunctor.map _ _) ≫ 𝟙 _ = F.toEnrichedFunctor.map _ _
      rw [Category.comp_id, Category.id_comp]))
    (fun α ↦ ordinaryComponent_ext fun x ↦ by
      rw [component_comp, component_comp]
      erw [component_isoOfMapEq_hom, component_isoOfMapEq_hom]
      simp only [Functor.id_map, restriction_map_component]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

end RestrictionIso

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

section BinaryProducts

variable {V : Type u} [Category.{v} V] [HasBinaryProducts V]

private def boolFan (X Y : V) : Fan (fun b : ULift.{w} Bool ↦ cond b.down X Y) :=
  Fan.mk (X ⨯ Y) (fun b ↦ match b with
    | ⟨true⟩ => prod.fst
    | ⟨false⟩ => prod.snd)

private def boolFanIsLimit (X Y : V) : IsLimit (boolFan.{u, v, w} X Y) :=
  Fan.IsLimit.mk _ (fun s ↦ prod.lift (s.proj (ULift.up true)) (s.proj (ULift.up false)))
    (by rintro s ⟨_ | _⟩ <;> simp [boolFan])
    (fun s m hm ↦ by
      apply prod.hom_ext
      · simpa [boolFan] using hm (ULift.up true)
      · simpa [boolFan] using hm (ULift.up false))

/-- A class stable under products indexed by `ULift Bool` is stable under binary products. -/
theorem prodMap_mem {W : MorphismProperty V}
    (hW : W.IsStableUnderProductsOfShape (ULift.{w} Bool)) {X₁ X₂ Y₁ Y₂ : V}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : W f) (hg : W g) : W (prod.map f g) := by
  refine hW.condition _ _ _ _ (boolFanIsLimit.{u, v, w} X₁ X₂) (boolFanIsLimit.{u, v, w} Y₁ Y₂)
    (Discrete.natTrans (fun b ↦ match b with
      | ⟨⟨true⟩⟩ => f
      | ⟨⟨false⟩⟩ => g)) ?_ _ ?_
  · rintro ⟨⟨_ | _⟩⟩
    · exact hg
    · exact hf
  · rintro ⟨⟨_ | _⟩⟩
    · exact prod.map_snd f g
    · exact prod.map_fst f g

end BinaryProducts

end HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.RestrictionEquivalence

open EnrichedFunctorCategory EnrichedModel

attribute [local instance] EnrichedModel.enrichedCategory prodEnrichment

section GeneralCase

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

omit [SymmetricCategory V] in
/-- An equivalence of enriched categories is essentially surjective on homotopy categories in
the form used by the case `(∗)`. -/
theorem exists_homotopyObject_iso {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D)
    (hf : enrichedWeakEquivalences V f) (y : D) :
    ∃ x : C, Nonempty (homotopyObject (homotopyBase V) (f.obj x) ≅
      homotopyObject (homotopyBase V) y) := by
  obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage (homotopyObject (homotopyBase V) (C := D) y)
  exact ⟨ForgetEnrichment.to (C := TransportEnrichment (homotopyBase V) C) _ x, ⟨e⟩⟩

/-- The unique enriched functor to the enriched category with one object and terminal hom
object. -/
def toTop (C : EnrichedCat.{w, u, w} V) :
    C ⟶ @EnrichedCat.of V _ _ PUnit.{w + 1} (topEnrichment V) :=
  letI := topEnrichment V
  { obj _ := PUnit.unit
    map _ _ := terminal.from _
    map_id _ := terminal.hom_ext _ _
    map_comp _ _ _ := terminal.hom_ext _ _ }

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The reduction of HTT Proposition A.3.3.8 to the case `(∗)` when the target is fibrant:
factor through the product with a homwise fibrant replacement of the coproduct. -/
theorem extensionLeft_weakEquivalenceCriterion_of_isFibrant (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    (hD : letI := h.enrichedModel; IsFibrant D)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (hcB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (hcD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (fB : fibrations (EnrichedFunctorCategory V B A) = EnrichedFunctorCategory.projectiveFibrations)
    (fD : fibrations (EnrichedFunctorCategory V D A) = EnrichedFunctorCategory.projectiveFibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    (extensionLeft_isQuillen_projective T S f fB fD wB wD).WeakEquivalenceCriterion := by
  let M := h.enrichedModel
  have hCat : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V :=
    h.enrichedModel_cofibrations
  have hWCat : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V :=
    h.enrichedModel_weakEquivalences
  have hV := h.allCofibrant
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  obtain ⟨I₀, A₀, B₀, i₀, _, _, hI₀, _⟩ := h.exists_generators
  have hcofGen : cofibrations (EnrichedCat.{w, u, w} V) =
      weakSaturation.{w} (sourceCofibrationGenerators i₀) :=
    hCat.trans (weakSaturation_eq_enrichedCofibrations i₀ hI₀).symm
  have homCof : ∀ {X Y : EnrichedCat.{w, u, w} V} (g : X ⟶ Y) [Cofibration g] (x y : X),
      Cofibration (g.map x y) := fun g _ x y ↦
    cofibration_hom_of_enrichedCofibration h.allCofibrant h.cofibration_pushoutProduct i₀ hI₀
      hcofGen g x y
  have htf : trivialFibrations (EnrichedCat.{w, u, w} V) = (enrichedCells V).rlp := by
    rw [← cofibrations_rlp, hCat]
    exact rlp_llp_rlp _
  -- The coproduct of `D` and `B`, and a replacement `E` of it with fibrant hom objects.
  let Fam : ULift.{w} Bool → EnrichedCat.{w, u, w} V := fun b ↦ cond b.down D B
  let P := EnrichedCoproducts.obj Fam
  let ιD : D ⟶ P := EnrichedCoproducts.ι Fam (ULift.up true)
  let ιB : B ⟶ P := EnrichedCoproducts.ι Fam (ULift.up false)
  let fac := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) (toTop P)
  let E := fac.Z
  let j : P ⟶ E := fac.i
  have : Cofibration j := (cofibration_iff _).2 fac.hi
  obtain ⟨hsurj, hqmap⟩ := (enrichedCells_rlp_iff fac.p).1 (htf ▸ fac.hp)
  obtain ⟨e₀, -⟩ := hsurj PUnit.unit
  have hEfib : ∀ x y : E, IsFibrant (x ⟶[V] y) := fun x y ↦ by
    have : Fibration (fac.p.map x y) := (fibration_iff _).2 (hqmap x y).1
    have : IsFibrant (fac.p.obj x ⟶[V] fac.p.obj y) := by
      change IsFibrant (⊤_ V)
      rw [isFibrant_iff, fibration_iff]
      rw [show terminal.from (⊤_ V) = 𝟙 _ from terminal.hom_ext _ _]
      exact (fibrations V).id_mem _
    exact isFibrant_of_fibration (fac.p.map x y)
  have hEtriv : ∀ x y : E, trivialFibrations V (terminal.from (x ⟶[V] y)) := fun x y ↦ by
    have e : fac.p.map x y = (terminal.from (x ⟶[V] y) : _ ⟶ ⊤_ V) := terminal.hom_ext _ _
    exact e ▸ hqmap x y
  -- The product `D × E`, its first projection, and the two maps into it.
  let DE : EnrichedCat.{w, u, w} V := EnrichedCat.of V (EnrichedProd D E)
  let π₁ : DE ⟶ D := prodFst V D E
  let s : D ⟶ DE := prodPair (EnrichedFunctor.id V D) (ιD ≫ j)
  let f' : B ⟶ DE := prodPair f (ιB ≫ j)
  have hs : s ≫ π₁ = 𝟙 D := prodPair_comp_prodFst _ _
  have hf' : f' ≫ π₁ = f := prodPair_comp_prodFst _ _
  have hDloc : IsLocallyFibrant V D := h.isLocallyFibrant_of_isFibrant D hD
  have hDE : IsLocallyFibrant V DE := fun p q ↦ by
    have h2 := hEfib p.2 q.2
    have h1 := hDloc p.1 q.1
    rw [isFibrant_iff, fibration_iff] at h1 h2
    have hfst : fibrations V (prod.fst : (p.1 ⟶[V] q.1) ⨯ (p.2 ⟶[V] q.2) ⟶ _) :=
      (fibrations V).of_isPullback
        (IsPullback.of_isLimit_binaryFan_of_isTerminal
          (limit.isLimit (pair (p.1 ⟶[V] q.1) (p.2 ⟶[V] q.2))) terminalIsTerminal).flip h2
    change IsFibrant ((p.1 ⟶[V] q.1) ⨯ (p.2 ⟶[V] q.2))
    rw [isFibrant_iff, fibration_iff, show terminal.from ((p.1 ⟶[V] q.1) ⨯ (p.2 ⟶[V] q.2)) =
      prod.fst ≫ terminal.from _ from terminal.hom_ext _ _]
    exact (fibrations V).comp_mem _ _ hfst h1
  have hπ : enrichedWeakEquivalences V π₁ := by
    refine enrichedWeakEquivalences_of_surjective V π₁ (fun d ↦ ⟨(d, e₀), rfl⟩) (fun p q ↦ ?_)
    rw [weakEquivalence_iff]
    exact ((trivialFibrations V).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (limit.isLimit (pair (p.1 ⟶[V] q.1) (p.2 ⟶[V] q.2))) terminalIsTerminal).flip
      (hEtriv p.2 q.2)).2
  have hπW : weakEquivalences (EnrichedCat.{w, u, w} V) π₁ := hWCat ▸ hπ
  have hsW : enrichedWeakEquivalences V s := by
    rw [← hWCat]
    refine (weakEquivalences _).of_postcomp s π₁ hπW ?_
    rw [hs]
    exact (weakEquivalences _).id_mem _
  have hf'W : enrichedWeakEquivalences V f' := by
    rw [← hWCat]
    refine (weakEquivalences _).of_postcomp f' π₁ hπW ?_
    rw [hf', hWCat]
    exact hf
  have hscof : ∀ x y : D, cofibrations V (s.map x y) := fun x y ↦ by
    have : Mono (s.map x y) := mono_of_mono_fac (prod.lift_fst _ _ :
      prod.lift (𝟙 (x ⟶[V] y)) ((ιD ≫ j).map x y) ≫ prod.fst = 𝟙 _)
    exact h.monomorphisms_le_cofibrations _ (monomorphisms.infer_property _)
  have hf'cof : ∀ x y : B, cofibrations V (f'.map x y) := fun x y ↦ by
    have hk : cofibrations V ((ιB ≫ j).map x y) := by
      change cofibrations V (ιB.map x y ≫ j.map (ιB.obj x) (ιB.obj y))
      refine (cofibrations V).comp_mem _ _ ?_ ((cofibration_iff _).1 (homCof j _ _))
      have : IsIso (ιB.map x y) := by
        change IsIso (eqToHom (EnrichedCoproducts.hom_same Fam (ULift.up false) x y).symm)
        infer_instance
      exact (cofibrations V).of_isIso _
    have hfac : f'.map x y = prod.lift (f.map x y) (𝟙 _) ≫ prod.map (𝟙 _) ((ιB ≫ j).map x y) := by
      apply prod.hom_ext <;> simp [f', prodPair]
    rw [hfac]
    refine (cofibrations V).comp_mem _ _ ?_
      (prodMap_mem (h.cofibrations_isStableUnderProducts (ULift.{w} Bool)) _ _
        ((cofibrations V).id_mem _) hk)
    have : Mono (prod.lift (f.map x y) (𝟙 (x ⟶[V] y))) := mono_of_mono_fac (prod.lift_snd _ _)
    exact h.monomorphisms_le_cofibrations _ (monomorphisms.infer_property _)
  -- Apply the case `(∗)` to `s` and `f'`, cancel `s`, and compose with `f'`.
  obtain ⟨MDE, _, hcDE, wDE, fDE, _, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := DE) T S hV hT I J hI hJ
  let := MDE
  let qs := extensionLeft_isQuillen_projective T S s fD fDE wD wDE
  let qπ := extensionLeft_isQuillen_projective T S π₁ fDE fD wDE wD
  let qf' := extensionLeft_isQuillen_projective T S f' fB fDE wB wDE
  let qf := extensionLeft_isQuillen_projective T S f fB fD wB wD
  have hqs : qs.WeakEquivalenceCriterion :=
    extensionLeft_weakEquivalenceCriterion_of_hom T S hV hT I J hI hJ s hscof
      (fun x y ↦ (weakEquivalence_iff _).1 (hsW.1 x y)) (exists_homotopyObject_iso s hsW) hDE
      hcD hcDE fD fDE wD wDE
  have hqf' : qf'.WeakEquivalenceCriterion :=
    extensionLeft_weakEquivalenceCriterion_of_hom T S hV hT I J hI hJ f' hf'cof
      (fun x y ↦ (weakEquivalence_iff _).1 (hf'W.1 x y)) (exists_homotopyObject_iso f' hf'W) hDE
      hcB hcDE fB fDE wB wDE
  have hqid : (qs.comp qπ).WeakEquivalenceCriterion := by
    let qId : IsQuillenAdjunction (Adjunction.id (C := EnrichedFunctorCategory V D A)) :=
      ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
    have hId : qId.WeakEquivalenceCriterion := fun _ _ _ _ g ↦ by
      rw [Adjunction.homEquiv_counit]
      change WeakEquivalence g ↔ WeakEquivalence (g ≫ 𝟙 _)
      rw [Category.comp_id]
    have eR : restriction A π₁ ⋙ restriction A s ≅ 𝟭 (EnrichedFunctorCategory V D A) :=
      (restrictionCompIso A s π₁).symm ≪≫ eqToIso (congrArg (restriction A) hs) ≪≫
        restrictionIdIso A
    exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight (qs.comp qπ) qId eR).2 hId
  have hqπ : qπ.WeakEquivalenceCriterion :=
    IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_left qs qπ hqs hqid
  have hqcomp : (qf'.comp qπ).WeakEquivalenceCriterion :=
    IsQuillenAdjunction.weakEquivalenceCriterion_comp qf' qπ hqf' hqπ
  have eRf : restriction A π₁ ⋙ restriction A f' ≅ restriction A f :=
    (restrictionCompIso A f' π₁).symm ≪≫ eqToIso (congrArg (restriction A) hf')
  exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight (qf'.comp qπ) qf eRf).1 hqcomp

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- **HTT Proposition A.3.3.8 (1), weak-equivalence criterion.** Let `V` be excellent and let
`A` be a combinatorial `V`-enriched model category. If `f : B ⟶ D` is an equivalence of small
`V`-enriched categories, then enriched left Kan extension and restriction along `f` satisfy the
Quillen equivalence criterion for the projective model structures. -/
theorem extensionLeft_weakEquivalenceCriterion (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (hcB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (hcD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (fB : fibrations (EnrichedFunctorCategory V B A) = EnrichedFunctorCategory.projectiveFibrations)
    (fD : fibrations (EnrichedFunctorCategory V D A) = EnrichedFunctorCategory.projectiveFibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    (extensionLeft_isQuillen_projective T S f fB fD wB wD).WeakEquivalenceCriterion := by
  obtain ⟨_, _, _, _⟩ := h.invertibility
  let M := h.enrichedModel
  have hCat : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V :=
    h.enrichedModel_cofibrations
  have hWCat : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V :=
    h.enrichedModel_weakEquivalences
  have hV := h.allCofibrant
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  obtain ⟨I₀, A₀, B₀, i₀, _, _, hI₀, _⟩ := h.exists_generators
  have hcofGen : cofibrations (EnrichedCat.{w, u, w} V) =
      weakSaturation.{w} (sourceCofibrationGenerators i₀) :=
    hCat.trans (weakSaturation_eq_enrichedCofibrations i₀ hI₀).symm
  -- A fibrant replacement `g : D ⟶ D''` by a trivial cofibration.
  let fac := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from D)
  let D'' := fac.Z
  let g : D ⟶ D'' := fac.i
  have : Cofibration g := (cofibration_iff _).2 fac.hi.1
  have hgW : enrichedWeakEquivalences V g := hWCat ▸ fac.hi.2
  have hD'' : IsFibrant D'' := by
    rw [isFibrant_iff, show terminal.from D'' = fac.p from terminal.hom_ext _ _, fibration_iff]
    exact fac.hp
  have hgcof : ∀ x y : D, cofibrations V (g.map x y) := fun x y ↦
    (cofibration_iff _).1 (cofibration_hom_of_enrichedCofibration h.allCofibrant
      h.cofibration_pushoutProduct i₀ hI₀ hcofGen g x y)
  have hfgW : enrichedWeakEquivalences V (f ≫ g) := by
    rw [← hWCat] at hf hgW ⊢
    exact (weakEquivalences _).comp_mem _ _ hf hgW
  obtain ⟨MD'', _, hcD'', wD'', fD'', _, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := D'') T S hV hT I J hI hJ
  let := MD''
  let qg := extensionLeft_isQuillen_projective T S g fD fD'' wD wD''
  let qf := extensionLeft_isQuillen_projective T S f fB fD wB wD
  let qfg := extensionLeft_isQuillen_projective T S (f ≫ g) fB fD'' wB wD''
  have hqg : qg.WeakEquivalenceCriterion :=
    extensionLeft_weakEquivalenceCriterion_of_hom T S hV hT I J hI hJ g hgcof
      (fun x y ↦ (weakEquivalence_iff _).1 (hgW.1 x y)) (exists_homotopyObject_iso g hgW)
      (h.isLocallyFibrant_of_isFibrant D'' hD'') hcD hcD'' fD fD'' wD wD''
  have hqfg : qfg.WeakEquivalenceCriterion :=
    extensionLeft_weakEquivalenceCriterion_of_isFibrant T S h hT I J hI hJ (f ≫ g) hfgW hD''
      hcB hcD'' fB fD'' wB wD''
  have hcomp : (qf.comp qg).WeakEquivalenceCriterion :=
    (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight qfg (qf.comp qg)
      (restrictionCompIso A f g)).1 hqfg
  exact IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_right qf qg hqg hcomp

omit [SymmetricCategory V] [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [IsLocallyPresentable.{w} A]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- Restriction along any enriched functor preserves all componentwise weak equivalences. -/
theorem restriction_inverts {B D : Type w} [EnrichedCategory V B] [EnrichedCategory V D]
    (f : EnrichedFunctor V B D) :
    (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := D) (A := A)).IsInvertedBy
      (restriction A f ⋙ (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B)
        (A := A)).Q) := fun _ _ g hg ↦
  Localization.inverts (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B)
    (A := A)).Q (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B)
    (A := A)) ((restriction A f).map g) (fun x ↦ by rw [restriction_map_component]; exact hg _)

/-- The functor induced by restriction on the localizations at componentwise weak
equivalences. -/
noncomputable def restrictionLocalization {B D : Type w} [EnrichedCategory V B]
    [EnrichedCategory V D] (f : EnrichedFunctor V B D) :
    (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := D) (A := A)).Localization ⥤
      (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B) (A := A)).Localization :=
  Localization.lift _ (restriction_inverts f) (EnrichedFunctorCategory.diagramWeakEquivalences
    (V := V) (C := D) (A := A)).Q

include S in
omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- HTT Proposition A.3.3.8 in model-independent form: restriction along an equivalence of
enriched categories induces an equivalence of the localizations at componentwise weak
equivalences. -/
theorem restrictionLocalization_isEquivalence (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f) :
    (restrictionLocalization (A := A) f).IsEquivalence := by
  obtain ⟨PB, _, hcB, wB, fB, _, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := B) T S h.allCofibrant hT I J hI hJ
  obtain ⟨PD, _, hcD, wD, fD, _, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := D) T S h.allCofibrant hT I J hI hJ
  let := PB
  let := PD
  let q := extensionLeft_isQuillen_projective T S f fB fD wB wD
  have hq := q.right_isEquivalence_iff_criterion.2
    (extensionLeft_weakEquivalenceCriterion T S h hT I J hI hJ f hf hcB hcD fB fD wB wD)
  have : (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B)
      (A := A)).Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory V B A)) :=
    wB ▸ inferInstance
  have : (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := D)
      (A := A)).Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory V D A)) :=
    wD ▸ inferInstance
  refine (rightDerived_isEquivalence_iff q (fun _ _ g hg ↦ ?_) _ _ _
    (Localization.fac _ (restriction_inverts f) _)).1 hq
  rw [wB]
  rw [wD] at hg
  exact fun x ↦ by rw [restriction_map_component]; exact hg _

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- **HTT Proposition A.3.3.8 (2), weak-equivalence criterion.** Under the hypotheses of
`extensionLeft_weakEquivalenceCriterion`, restriction and enriched right Kan extension along an
equivalence `f` satisfy the Quillen equivalence criterion for the injective model structures. -/
theorem restriction_weakEquivalenceCriterion_injective (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (cB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (cD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    (extensionRight_isQuillen_injective T S f cB cD wB wD).WeakEquivalenceCriterion := by
  let q := extensionRight_isQuillen_injective T S f cB cD wB wD
  have := restrictionLocalization_isEquivalence (A := A) T S h hT I J hI hJ f hf
  have : (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := B)
      (A := A)).Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory V B A)) :=
    wB ▸ inferInstance
  have : (EnrichedFunctorCategory.diagramWeakEquivalences (V := V) (C := D)
      (A := A)).Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory V D A)) :=
    wD ▸ inferInstance
  refine q.left_isEquivalence_iff_criterion.1 ((leftDerived_isEquivalence_iff q
    (fun _ _ g hg ↦ ?_) _ _ (restrictionLocalization (A := A) f)
    (Localization.fac _ (restriction_inverts f) _)).2 inferInstance)
  rw [wB]
  rw [wD] at hg
  exact fun x ↦ by rw [restriction_map_component]; exact hg _

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- **HTT Proposition A.3.3.8 (1).** Enriched left Kan extension and restriction along an
equivalence of small enriched categories form a Quillen equivalence of the projective model
structures: both derived functors are equivalences. -/
theorem isQuillenEquivalence_projective (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (hcB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (hcD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (fB : fibrations (EnrichedFunctorCategory V B A) = EnrichedFunctorCategory.projectiveFibrations)
    (fD : fibrations (EnrichedFunctorCategory V D A) = EnrichedFunctorCategory.projectiveFibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    let q := extensionLeft_isQuillen_projective T S f fB fD wB wD
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let q := extensionLeft_isQuillen_projective T S f fB fD wB wD
  have hq := q.left_isEquivalence_iff_criterion.2
    (extensionLeft_weakEquivalenceCriterion T S h hT I J hI hJ f hf hcB hcD fB fD wB wD)
  exact ⟨hq, q.left_isEquivalence_iff_right.1 hq⟩

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- **HTT Proposition A.3.3.8 (2).** Restriction and enriched right Kan extension along an
equivalence of small enriched categories form a Quillen equivalence of the injective model
structures: both derived functors are equivalences. -/
theorem isQuillenEquivalence_injective (h : IsExcellentModelCategory V)
    (hT : T.IsModelCompatible) (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (cB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (cD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    let q := extensionRight_isQuillen_injective T S f cB cD wB wD
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let q := extensionRight_isQuillen_injective T S f cB cD wB wD
  have hq := q.left_isEquivalence_iff_criterion.2
    (restriction_weakEquivalenceCriterion_injective T S h hT I J hI hJ f hf cB cD wB wD)
  exact ⟨hq, q.left_isEquivalence_iff_right.1 hq⟩

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [IsLocallyPresentable.{w} A] in
/-- **HTT Proposition A.3.3.8 (1)** for a combinatorial `V`-enriched model category `A` in the
sense of HTT Definitions A.3.1.5 and A.2.6.1, with any choice of tensors and cotensors. -/
theorem isQuillenEquivalence_projective_of_isCombinatorial [IsMonoidalModelCategory V]
    (h : IsExcellentModelCategory V) (hA : IsEnrichedModelCategory V A)
    (hAc : IsCombinatorialModelCategory.{w} A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (hcB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (hcD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (fB : fibrations (EnrichedFunctorCategory V B A) = EnrichedFunctorCategory.projectiveFibrations)
    (fD : fibrations (EnrichedFunctorCategory V D A) = EnrichedFunctorCategory.projectiveFibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    haveI := hAc.isLocallyPresentable
    let q := extensionLeft_isQuillen_projective T S f fB fD wB wD
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  have := hAc.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hAc.exists_generators
  exact isQuillenEquivalence_projective T S h ((T.isLeftQuillenBifunctor_iff S).1 (hA.tensor T))
    I J hI hJ f hf hcB hcD fB fD wB wD

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [IsLocallyPresentable.{w} A] in
/-- **HTT Proposition A.3.3.8 (2)** for a combinatorial `V`-enriched model category `A` in the
sense of HTT Definitions A.3.1.5 and A.2.6.1, with any choice of tensors and cotensors. -/
theorem isQuillenEquivalence_injective_of_isCombinatorial [IsMonoidalModelCategory V]
    (h : IsExcellentModelCategory V) (hA : IsEnrichedModelCategory V A)
    (hAc : IsCombinatorialModelCategory.{w} A)
    {B D : EnrichedCat.{w, u, w} V} (f : B ⟶ D) (hf : enrichedWeakEquivalences V f)
    [ModelCategory (EnrichedFunctorCategory V B A)] [ModelCategory (EnrichedFunctorCategory V D A)]
    (cB : cofibrations (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (cD : cofibrations (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (wB : weakEquivalences (EnrichedFunctorCategory V B A) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (wD : weakEquivalences (EnrichedFunctorCategory V D A) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    haveI := hAc.isLocallyPresentable
    let q := extensionRight_isQuillen_injective T S f cB cD wB wD
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  have := hAc.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hAc.exists_generators
  exact isQuillenEquivalence_injective T S h ((T.isLeftQuillenBifunctor_iff S).1 (hA.tensor T))
    I J hI hJ f hf cB cD wB wD

end GeneralCase

end HigherToposTheory.RestrictionEquivalence
