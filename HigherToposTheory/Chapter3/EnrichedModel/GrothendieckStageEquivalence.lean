module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGrothendieck
public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalizationEquivalence
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# The localized stages of the Grothendieck construction

[HTT Lemma A.3.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896: for a diagram `p : A ⥤ Cat_S` indexed by a partially ordered set and every
`a ∈ A`, the map `π̄_a : Groth(p)≤a[W(p)_a⁻¹] ⟶ C_a` is a weak equivalence
(`IsExcellentModelCategory.weakEquivalence_grothProjLocalized`).

The source says that this is a special case of Lemma A.3.5.6. Here is the identification.
Let `C` be the full subcategory of `Groth(p)≤a` on the objects of rank strictly less than `a`
(`grothLow p a`) and `F : C ⟶ C_a` the restriction of `π_a` (`grothLowProj p a`). The mapping
cylinder `M` of `F` has the objects of `C` and of `C_a`, with Hom objects `Map(c, c')`,
`Map_{C_a}(F c, d)`, `∅` and `Map_{C_a}(d, d')`. These are the Hom objects of `Groth(p)≤a`
between the corresponding objects `c` and `(a, d)`. So there is a functor
`grothCylinderComparison p a : M ⟶ Groth(p)≤a`, bijective on objects, whose maps on Hom objects
are these identifications. Every object of `Groth(p)≤a` has rank `< a` or `= a`, and in the
second case it is `(a, d)`. So this functor is a weak equivalence
(`weakEquivalence_grothCylinderComparison`). It carries the retraction of `M` to `π_a`, the
inclusion of `C_a` to the section `d ↦ (a, d)` and the edge `c ⟶ F c` of `M` to the member
`c ⟶ (a, p_{b a} c)` of `W(p)_a`.

Lemma A.3.5.6 for `F`, in the form `IsExcellentModelCategory.toHoEnrichedCat_map_cylinderRetraction`,
then gives the criterion `weakEquivalence_grothProjLocalized_iff` after cancelling the image of
the comparison functor in `hCat_S`, which is an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

namespace GrothendieckCore

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem compCore_eq_mapCore {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {G : EnrichedFunctor V Y Z}
    {H : EnrichedFunctor V X Z} (e : F.comp V G = H) (c : X) (d : Y) (k : Z) :
    compCore e c d k = (mapCore e c d ▷ _) ≫ eComp V (H.obj c) (G.obj d) k := by
  subst e
  rw [compCore_rfl, mapCore_eq]
  erw [eqToHom_refl, Category.comp_id]
  rfl

theorem eComp_eq_compCore_of_id {X Y : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    {F : EnrichedFunctor V X Y} {G : EnrichedFunctor V Y Y} {H : EnrichedFunctor V X Y}
    (e₀ : EnrichedFunctor.id V Y = G) (e : F.comp V G = H) (c : X) (d k : Y)
    {H₁ H₂ H₃ : V} (E₁ : (F.obj c ⟶[V] d) = H₁) (E₂ : (d ⟶[V] k) = H₂)
    (G₁ : H₁ = (F.obj c ⟶[V] d)) (G₂ : H₂ = (G.obj d ⟶[V] k))
    (E₃ : (F.obj c ⟶[V] k) = H₃) (G₃ : (H.obj c ⟶[V] k) = H₃) :
    eComp V (F.obj c) d k ≫ eqToHom E₃ =
      (eqToHom E₁ ⊗ₘ eqToHom E₂) ≫ (eqToHom G₁ ⊗ₘ eqToHom G₂) ≫ compCore e c d k ≫
        eqToHom G₃ := by
  subst e₀ e E₁ E₂ E₃
  rw [compCore_rfl]
  repeat' erw [eqToHom_refl]
  erw [EnrichedFunctor.id_map, id_whiskerRight]
  have h : eComp V (F.obj c) d k ≫ 𝟙 _ = (𝟙 (F.obj c ⟶[V] d) ⊗ₘ 𝟙 (d ⟶[V] k)) ≫
      (𝟙 (F.obj c ⟶[V] d) ⊗ₘ 𝟙 (d ⟶[V] k)) ≫ (𝟙 _ ≫ eComp V (F.obj c) d k) ≫ 𝟙 _ := by simp
  exact h

theorem mapCore_of_id {X Y : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    {F : EnrichedFunctor V X Y} {K : EnrichedFunctor V Y Y} {L : EnrichedFunctor V X Y}
    (e₀ : EnrichedFunctor.id V Y = K) (e : F.comp V K = L) (c : X) (d : Y) {H₀ H : V}
    (E₀ : H₀ = H) (E : H = (F.obj c ⟶[V] d)) (E' : (L.obj c ⟶[V] K.obj d) = H₀) :
    (eqToHom E₀ ≫ eqToHom E ≫ mapCore e c d) ≫ eqToHom E' = 𝟙 H₀ := by
  subst e₀ e E E₀
  rw [mapCore_eq, eqToHom_refl, Category.id_comp, Category.id_comp, Category.assoc,
    eqToHom_trans]
  exact Category.comp_id _

end GrothendieckCore

open GrothendieckCore

section Low

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w,u,w} V) (a : A)

/-- The objects of `Groth(p)≤a` of rank strictly less than `a`. -/
def GrothLowObj : Type w := {x : (grothFiltration p).StageObj a // (grothStagePt a x).1 < a}

instance : EnrichedCategory V (GrothLowObj p a) where
  Hom x y := x.1 ⟶[V] y.1
  id x := eId V x.1
  comp x y z := eComp V x.1 y.1 z.1
  id_comp x y := e_id_comp V x.1 y.1
  comp_id x y := e_comp_id V x.1 y.1
  assoc x y z t := e_assoc V x.1 y.1 z.1 t.1

/-- The full subcategory of `Groth(p)≤a` on the objects of rank strictly less than `a`. -/
def grothLow : EnrichedCat.{w,u,w} V := EnrichedCat.of V (GrothLowObj p a)

/-- The inclusion of `grothLow p a` in `Groth(p)≤a`. -/
def grothLowInclusion : grothLow p a ⟶ (grothFiltration p).stage a :=
  show EnrichedFunctor V (GrothLowObj p a) ((grothFiltration p).StageObj a) from
  { obj x := x.1
    map _ _ := 𝟙 _
    map_id _ := Category.comp_id _
    map_comp _ _ _ := by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl }

/-- The restriction `F` of `π_a` to the objects of rank strictly less than `a`. -/
def grothLowProj : grothLow p a ⟶ p.obj a := grothLowInclusion p a ≫ grothProj p a

variable [BraidedCategory V] [MonoidalClosed V]

/-- The comparison functor on objects: `c ↦ c` and `d ↦ (a, d)`. -/
def grothCylinderObj : EnrichedMappingCylinder (grothLowProj p a) → (grothFiltration p).StageObj a
  | .inl x => x.1
  | .inr d => ⟨⟨a, d⟩, le_rfl⟩

/-- The comparison functor on Hom objects: the identifications of the Hom objects of the
mapping cylinder with those of `Groth(p)≤a`. -/
def grothCylinderMap : ∀ x y : EnrichedMappingCylinder (grothLowProj p a),
    (x ⟶[V] y) ⟶ (grothCylinderObj p a x ⟶[V] grothCylinderObj p a y)
  | .inl _, .inl _ => 𝟙 _
  | .inl x, .inr d => eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d⟩) x.1.2).symm
  | .inr _, .inl _ => initial.to _
  | .inr d, .inr d' => eqToHom (grothSection_hom_eq a d d')

/-- The comparison functor from the mapping cylinder of `F` to `Groth(p)≤a`. -/
def grothCylinderComparison : cylinder (grothLowProj p a) ⟶ (grothFiltration p).stage a :=
  show EnrichedFunctor V (EnrichedMappingCylinder (grothLowProj p a))
    ((grothFiltration p).StageObj a) from
  { obj := grothCylinderObj p a
    map := grothCylinderMap p a
    map_id := by
      rintro (x | d)
      · exact Category.comp_id _
      · exact (grothSection p a).map_id d
    map_comp := by
      rintro (x | d) (y | d') (z | d'')
      all_goals try first
        | exact (EnrichedMappingCylinder.zeroTensor _).hom_ext _ _
        | exact (EnrichedMappingCylinder.tensorZero _).hom_ext _ _
      · change eComp V x.1 y.1 z.1 ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V x.1 y.1 z.1
        rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
      · by_cases hxy : (grothStagePt a x.1).1 ≤ (grothStagePt a y.1).1
        · change ((grothLowProj p a).map x y ▷ _ ≫ eComp V _ _ d'') ≫
              eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d''⟩) x.1.2).symm =
            (𝟙 _ ⊗ₘ eqToHom (grothHom_of_le (x := grothStagePt a y.1) (y := ⟨a, d''⟩) y.1.2).symm) ≫
              grothComp p (grothStagePt a x.1) (grothStagePt a y.1) ⟨a, d''⟩
          have hF : (grothLowProj p a).map x y =
              eqToHom (grothHom_of_le hxy) ≫ mapCore (grothComp_eq hxy y.1.2) _ _ :=
            (Category.id_comp _).trans (grothProjMap_of_le a x.1 y.1 hxy)
          rw [hF, grothComp_of_le (z := ⟨a, d''⟩) hxy (show (grothStagePt a y.1).1 ≤ a from y.1.2), compCore_eq_mapCore, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, eqToHom_trans, eqToHom_refl, tensorHom_id]
          erw [comp_whiskerRight]
          simp only [Category.assoc]
          rfl
        · exact ((grothHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _
      · change eComp V _ d' d'' ≫
            eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d''⟩) x.1.2).symm =
          (eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d'⟩) x.1.2).symm ⊗ₘ
            eqToHom (grothSection_hom_eq a d' d'')) ≫
              grothComp p (grothStagePt a x.1) ⟨a, d'⟩ ⟨a, d''⟩
        rw [grothComp_of_le (y := ⟨a, d'⟩) (z := ⟨a, d''⟩)
          (show (grothStagePt a x.1).1 ≤ a from x.1.2) le_rfl]
        exact eComp_eq_compCore_of_id (grothId_eq a) _ _ _ _ _ _ _ _ _ _
      · exact (grothSection p a).map_comp d d' d'' }

/-- The comparison functor carries the retraction of the mapping cylinder to `π_a`. -/
theorem grothCylinderComparison_grothProj :
    grothCylinderComparison p a ≫ grothProj p a = cylinderRetraction (grothLowProj p a) := by
  refine EnrichedFunctor.ext _ ?_ ?_
  · rintro (x | d)
    · rfl
    · exact grothId_obj a d
  · rintro (x | d) (y | d')
    · change (𝟙 _ ≫ grothProjMap a x.1 y.1) ≫ eqToHom _ = 𝟙 _ ≫ grothProjMap a x.1 y.1
      erw [eqToHom_refl, Category.comp_id]
    · have key : (eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d'⟩) x.1.2).symm ≫
            grothProjMap a x.1 ⟨⟨a, d'⟩, le_rfl⟩) ≫
          eqToHom (congrArg (fun t ↦ (grothProjObj a x.1 ⟶[V] t)) (grothId_obj a d')) = 𝟙 _ := by
        rw [grothProjMap_of_le a x.1 ⟨⟨a, d'⟩, le_rfl⟩ x.1.2]
        exact mapCore_of_id (grothId_eq a) _ _ _ _ _ _
      exact key
    · exact initialIsInitial.hom_ext _ _
    · have key : (eqToHom (grothSection_hom_eq a d d') ≫
            grothProjMap a ⟨⟨a, d⟩, le_rfl⟩ ⟨⟨a, d'⟩, le_rfl⟩) ≫
          eqToHom (congrArg₂ (fun u v : p.obj a ↦ (u ⟶[V] v)) (grothId_obj a d)
            (grothId_obj a d')) = 𝟙 _ := by
        rw [grothProjMap_of_le a ⟨⟨a, d⟩, le_rfl⟩ ⟨⟨a, d'⟩, le_rfl⟩ le_rfl]
        exact mapCore_of_id (grothId_eq a) _ _ _ _ _ _
      exact key

/-- The comparison functor restricts on `C_a` to the section `d ↦ (a, d)`. -/
theorem cylinderSection_grothCylinderComparison :
    cylinderSection (grothLowProj p a) ≫ grothCylinderComparison p a = grothSection p a := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun d d' ↦ ?_
  have key : (𝟙 (d ⟶[V] d') ≫ eqToHom (grothSection_hom_eq a d d')) ≫ 𝟙 _ =
      eqToHom (grothSection_hom_eq a d d') := by simp
  exact key

/-- The member `c ⟶ (a, p_{b a} c)` of `W(p)_a` for an object `c` of rank `b < a`. -/
def grothLowW (x : grothLow p a) :
    {q : GrothWIndex p // (grothFiltration p).MemStage (grothW p) a q} :=
  ⟨⟨(grothStagePt a (show GrothLowObj p a from x).1, a), (show GrothLowObj p a from x).1.2⟩,
    by rintro (_ | _) <;> [exact (show GrothLowObj p a from x).1.2; exact le_rfl]⟩

/-- The comparison functor carries the edge `c ⟶ F c` of the mapping cylinder to the member
`c ⟶ (a, p_{b a} c)` of `W(p)_a`. -/
theorem cylinderEdge_grothCylinderComparison (x : grothLow p a) :
    cylinderEdge (grothLowProj p a) x ≫ grothCylinderComparison p a =
      (grothFiltration p).stageFamily (grothW p) a (grothLowW p a x) := by
  exact WalkingArrow.ext (𝟙_ V) rfl rfl (Category.comp_id _)

section Model

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- The comparison functor is a weak equivalence: it is bijective on objects and an
isomorphism on Hom objects. -/
theorem enrichedWeakEquivalences_grothCylinderComparison :
    enrichedWeakEquivalences V (grothCylinderComparison p a) := by
  refine enrichedWeakEquivalences_of_surjective (V := V) _ ?_ ?_
  · intro y
    change (grothFiltration p).StageObj a at y
    obtain ⟨⟨b, c⟩, hb⟩ := y
    change b ≤ a at hb
    rcases hb.lt_or_eq with h | rfl
    · exact ⟨Sum.inl ⟨⟨⟨b, c⟩, hb⟩, h⟩, rfl⟩
    · exact ⟨Sum.inr c, rfl⟩
  · rintro (x | d) (y | d')
    · change WeakEquivalence (𝟙 _)
      infer_instance
    · change WeakEquivalence
        (eqToHom (grothHom_of_le (x := grothStagePt a x.1) (y := ⟨a, d'⟩) x.1.2).symm)
      infer_instance
    · have hI := grothHomIsInitial (p := p) (x := ⟨a, d⟩) (y := grothStagePt a y.1)
        (not_le_of_gt y.2)
      have : IsIso (initial.to (grothHom p ⟨a, d⟩ (grothStagePt a y.1))) :=
        ⟨⟨hI.to _, initialIsInitial.hom_ext _ _, hI.hom_ext _ _⟩⟩
      change WeakEquivalence (initial.to (grothHom p ⟨a, d⟩ (grothStagePt a y.1)))
      infer_instance
    · change WeakEquivalence (eqToHom (grothSection_hom_eq a d d'))
      infer_instance

end Model

end Low

/-- HTT Lemma A.3.5.12. Let `S` be an excellent model category, `A` a partially ordered set and
`p : A ⥤ Cat_S` a diagram. For every `a ∈ A`, the extension
`π̄_a : Groth(p)≤a[W(p)_a⁻¹] ⟶ C_a` of `π_a` is a weak equivalence of `S`-enriched categories.
The localization is formed with any factorization of `[1] ⟶ [1]^≃` into a cofibration followed by
a weak equivalence, as in Notation A.3.5.1. -/
theorem IsExcellentModelCategory.weakEquivalence_grothProjLocalized {V : Type u}
    [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [SymmetricCategory V]
    [ModelCategory V] (h : IsExcellentModelCategory V)
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal] :
    letI := h.enrichedModel
    ∀ {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w, u, w} V)
      {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
      [Cofibration i] [WeakEquivalence e] (a : A),
      WeakEquivalence (grothProjLocalized p e he a) := by
  let := h.enrichedModel
  intro A _ p E i e he _ _ a
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := h.exists_generators
  have : IsCofibrant (walkingArrow.{w} (𝟙_ V)) := isCofibrant_walkingArrow_unit k hI
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm)
  refine (weakEquivalence_grothProjLocalized_iff h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility i e he a).2 ?_
  intro B g hg
  have hE : WeakEquivalence (grothCylinderComparison p a) :=
    (weakEquivalence_iff _).2 (h.enrichedModel_weakEquivalences ▸
      enrichedWeakEquivalences_grothCylinderComparison p a)
  have key := h.toHoEnrichedCat_map_cylinderRetraction (grothLowProj p a)
    (grothCylinderComparison p a ≫ g) fun x ↦ by
      rw [← Category.assoc, cylinderEdge_grothCylinderComparison]
      exact hg _
  rw [← Category.assoc (cylinderSection _), cylinderSection_grothCylinderComparison,
    ← grothCylinderComparison_grothProj, Category.assoc, Functor.map_comp,
    Functor.map_comp (toHoEnrichedCat V) (grothCylinderComparison p a) g] at key
  have : IsIso ((toHoEnrichedCat V).map (grothCylinderComparison p a)) :=
    (weakEquivalence_iff_localization_isIso _).1 hE
  exact (cancel_epi _).1 key

end

end HigherToposTheory.EnrichedModel
