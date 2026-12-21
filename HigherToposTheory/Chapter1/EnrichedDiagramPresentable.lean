module

public import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Presentability of the category of enriched diagrams

The free enriched diagrams on a small strong generator form a small strong
generator. Evaluation preserves the colimits used to test presentability.
-/

public section

open CategoryTheory Category Limits Opposite

universe u v w a h

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

/-- Enriched transformations are small because the family of ordinary components
determines each transformation. -/
instance [LocallySmall.{w} A] : LocallySmall.{w} (EnrichedFunctorCategory V C A) where
  hom_small F G := small_of_injective (f := fun f : F ⟶ G ↦ fun x : C ↦ component f x)
    (fun _ _ h ↦ ordinaryComponent_ext (congrFun h))

/-- An enriched natural transformation with invertible components is an isomorphism. -/
theorem isIso_of_components {F G : EnrichedFunctorCategory V C A} (f : F ⟶ G)
    [∀ x : C, IsIso (component f x)] : IsIso f := by
  let g : G ⟶ F := homOfOrdinaryComponents (fun x ↦ inv (component f x)) (by
    intro x y
    let R := eCoyoneda V (G.toEnrichedFunctor.obj x)
    let m := R.map (component f y)
    have : IsIso m := inferInstanceAs (IsIso (R.map (component f y)))
    apply (cancel_mono m).mp
    change (_ ≫ eHomWhiskerLeft V _ (inv (component f y))) ≫ eHomWhiskerLeft V _ (component f y) =
      (_ ≫ eHomWhiskerRight V (inv (component f x)) _) ≫ eHomWhiskerLeft V _ (component f y)
    rw [assoc, ← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id,
      comp_id, assoc, ← eHom_whisker_exchange, ← assoc, component_naturality,
      assoc, ← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id, comp_id])
  have hg (x : C) : component g x = inv (component f x) :=
    component_homOfOrdinaryComponents _ _ x
  exact ⟨⟨g, ordinaryComponent_ext (fun x ↦ by rw [component_comp, hg, IsIso.hom_inv_id, component_id]),
    ordinaryComponent_ext (fun x ↦ by rw [component_comp, hg, IsIso.inv_hom_id, component_id])⟩⟩

variable (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

include S in
/-- Small colimits of enriched diagrams are obtained pointwise using the cotensors. -/
theorem hasColimitsOfSize_of_cotensors [HasColimitsOfSize.{w, w} A] :
    HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C A) := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  exact ⟨fun _ _ ↦ hasColimitsOfShape_of_preservesLimit_op⟩

include S in
/-- Evaluation preserves all small colimits. -/
theorem evaluation_preservesColimitsOfSize [HasColimitsOfSize.{w, w} A] (x : C) :
    PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) x) := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  exact ⟨fun {_} [_] ↦ evaluation_preservesColimitsOfShape x⟩

include S in
set_option backward.isDefEq.respectTransparency false in
/-- The evaluations jointly reflect colimits of enriched diagrams when
the target has cotensors. -/
noncomputable def isColimit_of_components {J : Type*} [Category* J]
    {D : J ⥤ EnrichedFunctorCategory V C A} (c : Cocone D)
    (hc : ∀ x : C, IsColimit ((evaluation x).mapCocone c)) : IsColimit c := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  let L (x : C) := (evaluation x).mapCocone c
  let h := pointwiseColimitIsColimit D L hc
  let m := h.desc c
  have hm (x : C) : component m x = 𝟙 (L x).pt := by
    apply (hc x).hom_ext
    intro k
    have hfac := congrArg (fun f ↦ component f x) (h.fac c k)
    simp only [pointwiseColimitCocone, component_comp, component_homOfOrdinaryComponents] at hfac
    change (L x).ι.app k ≫ component m x = (L x).ι.app k at hfac
    exact hfac.trans (comp_id _).symm
  let (x : C) : IsIso (component m x) :=
    (hm x).symm ▸ (inferInstance : IsIso (𝟙 (c.pt.toEnrichedFunctor.obj x)))
  let : IsIso m := isIso_of_components m
  exact h.ofIsoColimit (Cocone.ext (asIso m) (h.fac c))

variable {S} (C)

private theorem freeDiagrams_strongGenerator (P : ObjectProperty A) (hP : P.IsStrongGenerator) :
    (ObjectProperty.ofObj
      (fun s : C × Subtype P ↦ (T.freeEvaluation s.1).obj s.2.val)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro F G f g h
    apply ordinaryComponent_ext
    intro x
    apply hP.isSeparating
    intro B hB b
    let adj := T.freeEvaluationAdjunction x
    have he := congrArg (adj.homEquiv B G)
      (h _ ⟨(x, ⟨B, hB⟩)⟩ ((adj.homEquiv B F).symm b))
    rw [adj.homEquiv_naturality_right _ f, adj.homEquiv_naturality_right _ g,
      Equiv.apply_symm_apply] at he
    exact he
  · intro F G f hf h
    have hi (x : C) : IsIso (component f x) := by
      let adj := T.freeEvaluationAdjunction x
      have : Mono (component f x) := ⟨fun {B} b₁ b₂ hbb ↦ by
        apply (adj.homEquiv B F).symm.injective
        apply (cancel_mono f).mp
        rw [← Adjunction.homEquiv_naturality_right_symm,
          ← Adjunction.homEquiv_naturality_right_symm]
        exact congrArg (adj.homEquiv B G).symm hbb⟩
      apply hP.isIso_of_mono
      intro B hB b
      obtain ⟨a, ha⟩ := h _ ⟨(x, ⟨B, hB⟩)⟩ ((adj.homEquiv B G).symm b)
      refine ⟨adj.homEquiv B F a, ?_⟩
      have he := congrArg (adj.homEquiv B G) ha
      rw [adj.homEquiv_naturality_right a f, Equiv.apply_symm_apply] at he
      exact he
    exact isIso_of_components f

include T in
/-- A small enriched diagram category is locally presentable at the same rank as
its locally presentable tensored and cotensored target. -/
theorem isCardinalLocallyPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable A κ] (S : EnrichedCotensors V A) :
    IsCardinalLocallyPresentable (EnrichedFunctorCategory V C A) κ := by
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C A) :=
    hasColimitsOfSize_of_cotensors S
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).mp
    inferInstance
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
    (EnrichedFunctorCategory V C A) κ).mpr ⟨_, inferInstance, freeDiagrams_strongGenerator C T P hP, ?_⟩
  rw [ObjectProperty.ofObj_le_iff]
  rintro ⟨x, B, hB⟩
  let : IsCardinalPresentable B κ := hpres B hB
  let : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  let : (evaluation (V := V) (A := A) x).IsCardinalAccessible κ :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact (T.freeEvaluationAdjunction x).isCardinalPresentable_leftAdjoint_obj κ B

include T in
/-- The underlying category of enriched diagrams is locally presentable. -/
theorem isLocallyPresentable [IsLocallyPresentable.{w} A] (S : EnrichedCotensors V A) :
    IsLocallyPresentable.{w} (EnrichedFunctorCategory V C A) := by
  obtain ⟨κ, hκ, hA⟩ := ‹IsLocallyPresentable.{w} A›
  exact ⟨κ, hκ, isCardinalLocallyPresentable C T κ S⟩

private theorem rightAdjoint_isCardinalAccessible {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} A] {L R : A ⥤ A} (adj : L ⊣ R)
    {P : ObjectProperty A} (hP : P.IsStrongGenerator)
    (h : ∀ X, P X → IsCardinalPresentable X κ ∧ IsCardinalPresentable (L.obj X) κ) :
    R.IsCardinalAccessible κ where
  preservesColimitOfShape J := ⟨fun {D} ↦ by
    let c := colimit.cocone D
    let d := colimit.cocone (D ⋙ R)
    let m := (colimit.isColimit (D ⋙ R)).desc (R.mapCocone c)
    have hbij (X : A) (hX : P X) :
        Function.Bijective (fun f : X ⟶ d.pt ↦ f ≫ m) := by
      let : IsCardinalPresentable X κ := (h X hX).1
      let : IsCardinalPresentable (L.obj X) κ := (h X hX).2
      let E := coyoneda.obj (op X)
      let : PreservesColimitsOfShape J E := preservesColimitsOfShape_of_isCardinalPresentable X κ J
      let : PreservesColimitsOfShape J ((L.op ⋙ coyoneda).obj (op X)) :=
        preservesColimitsOfShape_of_isCardinalPresentable (L.obj X) κ J
      let : PreservesColimitsOfShape J (R ⋙ E) :=
        preservesColimitsOfShape_of_natIso ((Adjunction.compCoyonedaIso adj).app (op X))
      let hc := isColimitOfPreserves (R ⋙ E) (colimit.isColimit D)
      let hd := isColimitOfPreserves E (colimit.isColimit (D ⋙ R))
      have hm : IsIso (E.map m) := by
        change IsIso (E.map m : (E.mapCocone d).pt ⟶ ((R ⋙ E).mapCocone c).pt)
        have he : E.map m = hd.desc ((R ⋙ E).mapCocone c) := by
          apply hd.hom_ext
          intro j
          rw [hd.fac]
          change E.map _ ≫ E.map m = E.map (R.map (c.ι.app j))
          rw [← E.map_comp, (colimit.isColimit (D ⋙ R)).fac (R.mapCocone c)]
          rfl
        rw [he, ← hd.nonempty_isColimit_iff_isIso_desc]
        exact ⟨hc⟩
      exact (isIso_iff_bijective (E.map m)).mp hm
    let : Mono m := (hP.isSeparating.mono_iff m).2
      (fun X hX _ _ eq ↦ (hbij X hX).1 eq)
    have hm : IsIso m := hP.isIso_of_mono m (fun X hX ↦ (hbij X hX).2)
    exact preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
      (((colimit.isColimit (D ⋙ R)).nonempty_isColimit_iff_isIso_desc).2 hm).some⟩

/-- Simultaneously bound the index objects, an auxiliary small family of target
objects, and all cotensors by the indexing hom objects. The auxiliary family can
contain the endpoints of the generators in HTT A.3.3.3. -/
theorem exists_enrichedPresentabilityRank [IsLocallyPresentable.{w} A]
    {I : Type w} (objects : I → A) (S : EnrichedCotensors V A) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      Cardinal.aleph0 < κ ∧ HasCardinalLT C κ ∧ IsCardinalLocallyPresentable A κ ∧
      (∀ i, IsCardinalPresentable (objects i) κ) ∧
      ∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} A
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ₀).mp
    inferInstance
  let family : I ⊕ (C × C × (Shrink.{w} (Subtype P))) → A :=
    Sum.elim objects (fun ⟨x, y, B⟩ ↦ T.tensor ((equivShrink _).symm B).val (x ⟶[V] y))
  obtain ⟨κ₁, _, h₁⟩ := (ObjectProperty.ofObj family).le_isCardinalPresentable.{w}
  obtain ⟨κ₂, _, h₂⟩ := HasCardinalLT.exists_regular_cardinal.{w} C
  let κ := Order.succ (max (max κ₀ κ₁) (max κ₂ Cardinal.aleph0))
  have hκ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ
    ((le_max_right _ _).trans (le_max_right _ _))⟩
  have h₀κ : κ₀ ≤ κ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have h₁κ : κ₁ ≤ κ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have h₂κ : κ₂ ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hω : Cardinal.aleph0 < κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  have hfamily (i) : IsCardinalPresentable (family i) κ :=
    isCardinalPresentable_monotone A h₁κ _ (h₁ _ ⟨i⟩)
  refine ⟨κ, hκ, hω, h₂.of_le h₂κ, IsCardinalLocallyPresentable.of_le A h₀κ,
    fun i ↦ hfamily (Sum.inl i), fun x y ↦ ?_⟩
  refine rightAdjoint_isCardinalAccessible (S.tensorCotensorAdjunction T (x ⟶[V] y)) hP
    (fun B hB ↦ ⟨isCardinalPresentable_monotone A h₀κ _ (hpres B hB), ?_⟩)
  change IsCardinalPresentable (T.tensor B (x ⟶[V] y)) κ
  simpa [family] using hfamily (Sum.inr (x, y, equivShrink _ ⟨B, hB⟩))

/-- The values of a presentable enriched diagram are presentable at any rank at
which the cotensors by the index hom objects preserve filtered colimits. -/
theorem isCardinalPresentable_evaluation (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable A κ] (S : EnrichedCotensors V A)
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x : C) (F : EnrichedFunctorCategory V C A) [IsCardinalPresentable F κ] :
    IsCardinalPresentable ((evaluation x).obj F) κ := by
  let : IsCardinalLocallyPresentable (EnrichedFunctorCategory V C A) κ :=
    isCardinalLocallyPresentable C T κ S
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).mp
    inferInstance
  let Q := ObjectProperty.ofObj
    (fun s : C × Subtype P ↦ (T.freeEvaluation s.1).obj s.2.val)
  let (y : C) : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) y) :=
    evaluation_preservesColimitsOfSize S y
  have hQ : Q ≤ isCardinalPresentable (EnrichedFunctorCategory V C A) κ := by
    rintro _ ⟨⟨y, B, hB⟩⟩
    let : IsCardinalPresentable B κ := hpres B hB
    let : (evaluation (V := V) (A := A) y).IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
    exact (T.freeEvaluationAdjunction y).isCardinalPresentable_leftAdjoint_obj κ B
  have h : Q.colimitsCardinalClosure κ ≤ (isCardinalPresentable A κ).inverseImage (evaluation x) := by
    refine Q.colimitsCardinalClosure_le κ ?_ ?_
    · intro J _ hJ
      let := isClosedUnderColimitsOfShape_isCardinalPresentable A hJ
      infer_instance
    · rintro _ ⟨⟨y, B, hB⟩⟩
      let : IsCardinalPresentable B κ := hpres B hB
      exact (S.tensorCotensorAdjunction T (y ⟶[V] x)).isCardinalPresentable_leftAdjoint_obj κ B
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (freeDiagrams_strongGenerator C T P hP) hQ] at h
  exact h F (show IsCardinalPresentable F κ from inferInstance)

private theorem exists_jointStage {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {I : Type w} [SmallCategory I] [IsCardinalFiltered I κ]
    {R : Type w} (hR : HasCardinalLT R κ) {i : I}
    (P : ∀ (_ : R) ⦃k : I⦄, (i ⟶ k) → Prop)
    (hP : ∀ r, ∃ (k : I) (a : i ⟶ k), P r a)
    (hcomp : ∀ r ⦃k l : I⦄ (a : i ⟶ k) (b : k ⟶ l), P r a → P r (a ≫ b)) :
    ∃ (k : I) (a : i ⟶ k), ∀ r, P r a := by
  choose k a ha using hP
  obtain ⟨l, b, c, hc⟩ := IsCardinalFiltered.wideSpan a hR
  exact ⟨l, c, fun r ↦ hc r ▸ hcomp r (a r) (b r) (ha r)⟩

/-- A diagram with presentable components is presentable when there are fewer
index objects than the rank and the cotensors by index hom objects preserve
filtered colimits of that rank. -/
theorem isCardinalPresentable_of_components (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} A] (S : EnrichedCotensors V A)
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (hC : HasCardinalLT C κ)
    (F : EnrichedFunctorCategory V C A)
    (hF : ∀ x : C, IsCardinalPresentable ((evaluation x).obj F) κ) :
    IsCardinalPresentable F κ := by
  classical
  let (x : C) : IsCardinalPresentable ((evaluation x).obj F) κ := hF x
  let (x y : C) : IsCardinalPresentable (T.tensor (F.toEnrichedFunctor.obj x) (x ⟶[V] y)) κ :=
    (S.tensorCotensorAdjunction T (x ⟶[V] y)).isCardinalPresentable_leftAdjoint_obj κ _
  let (x : C) : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  have hPairs : HasCardinalLT (C × C) κ := hasCardinalLT_prod' (Fact.out : κ.IsRegular).aleph0_le hC hC
  apply IsCardinalPresentable.mk
  intro I _ _ D c hc
  let ev (x : C) := evaluation (V := V) (C := C) (A := A) x
  have hc' (x : C) := isColimitOfPreserves (ev x) hc
  have w {i j : I} (f : i ⟶ j) (x : C) :
      component (D.map f) x ≫ component (c.ι.app j) x = component (c.ι.app i) x := by
    simpa only [component_comp] using congrArg (fun t ↦ component t x) (c.w f)
  constructor
  · intro f
    choose i g hg using fun x ↦ IsCardinalPresentable.exists_hom_of_isColimit κ (hc' x) (component f x)
    let i₀ := IsCardinalFiltered.max i hC
    let b (x : C) : (ev x).obj F ⟶ (ev x).obj (D.obj i₀) :=
      g x ≫ component (D.map (IsCardinalFiltered.toMax i hC x)) x
    have hb (x : C) : b x ≫ component (c.ι.app i₀) x = component f x := by
      dsimp only [b]
      erw [assoc, w]
      exact hg x
    let m {k : I} (a : i₀ ⟶ k) (x : C) := b x ≫ component (D.map a) x
    let P (p : C × C) {k : I} (a : i₀ ⟶ k) :=
      T.diagramAction F p.1 p.2 ≫ m a p.2 =
      (T.tensorCoefficient (p.1 ⟶[V] p.2)).map (m a p.1) ≫ T.diagramAction (D.obj k) p.1 p.2
    have hStage (p : C × C) : ∃ (k : I) (a : i₀ ⟶ k), P p a := by
      rcases p with ⟨x, y⟩
      let H := T.tensorCoefficient (x ⟶[V] y)
      obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ (hc' y)
        (T.diagramAction F x y ≫ b y) (H.map (b x) ≫ T.diagramAction (D.obj i₀) x y) (by
          change (_ ≫ _) ≫ component (c.ι.app i₀) y = (_ ≫ _) ≫ component (c.ι.app i₀) y
          erw [assoc (T.diagramAction F x y), hb, assoc (H.map (b x)),
            T.diagramAction_naturality (c.ι.app i₀) x y, ← assoc (H.map (b x)), ← H.map_comp, hb]
          exact T.diagramAction_naturality f x y)
      refine ⟨k, a, ?_⟩
      change T.diagramAction F x y ≫ m a y = H.map (m a x) ≫ T.diagramAction (D.obj k) x y
      change (_ ≫ _) ≫ component (D.map a) y = (_ ≫ _) ≫ component (D.map a) y at ha
      erw [assoc (T.diagramAction F x y), assoc (H.map (b x)), T.diagramAction_naturality (D.map a) x y,
        ← assoc (H.map (b x)), ← H.map_comp] at ha
      exact ha
    have hComp (p : C × C) {k l : I} (a : i₀ ⟶ k) (d : k ⟶ l) (ha : P p a) :
        P p (a ≫ d) := by
      rcases p with ⟨x, y⟩
      let H := T.tensorCoefficient (x ⟶[V] y)
      have hm (z : C) : m (a ≫ d) z = m a z ≫ component (D.map d) z := by
        dsimp only [m]
        erw [D.map_comp, component_comp, ← assoc]
      change T.diagramAction F x y ≫ m (a ≫ d) y =
        H.map (m (a ≫ d) x) ≫ T.diagramAction (D.obj l) x y
      erw [hm, hm, ← assoc, show T.diagramAction F x y ≫ m a y =
        H.map (m a x) ≫ T.diagramAction (D.obj k) x y from ha,
        assoc (H.map (m a x)), T.diagramAction_naturality (D.map d) x y,
        ← assoc (H.map (m a x)), ← H.map_comp]
      rfl
    obtain ⟨k, a, ha⟩ := exists_jointStage hPairs P hStage hComp
    let g' : F ⟶ D.obj k := homOfOrdinaryComponents (m a) (fun x y ↦
      (T.diagramAction_naturality_iff (m a) x y).1 (ha (x, y)))
    refine ⟨k, g', ordinaryComponent_ext fun x ↦ ?_⟩
    rw [component_comp, component_homOfOrdinaryComponents]
    dsimp only [m]
    erw [assoc, w, hb]
  · intro i f g h
    let P (x : C) {k : I} (a : i ⟶ k) :=
      component f x ≫ component (D.map a) x = component g x ≫ component (D.map a) x
    obtain ⟨k, a, ha⟩ := exists_jointStage hC P
      (fun x ↦ IsCardinalPresentable.exists_eq_of_isColimit' κ (hc' x)
        (component f x) (component g x) (by
          simpa only [component_comp] using! congrArg (fun t ↦ component t x) h))
      (fun x k l a d h ↦ by
        simpa only [P, D.map_comp, component_comp, assoc] using
          congrArg (fun t ↦ t ≫ component (D.map d) x) h)
    exact ⟨k, a, ordinaryComponent_ext fun x ↦ by simpa only [component_comp] using ha x⟩

end HigherToposTheory.EnrichedFunctorCategory
