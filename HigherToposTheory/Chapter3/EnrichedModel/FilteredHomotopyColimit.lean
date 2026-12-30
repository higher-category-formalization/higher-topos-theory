module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalization
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite

/-!
# Localizations of filtered enriched categories as homotopy colimits

[HTT Lemma A.3.5.9 and Proposition A.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912),
April 2017, printed pp. 894–895.

Lemma A.3.5.9 provides, for an `A`-filtered enriched category `C`, a functor `C' ⟶ C` that is
bijective on objects and a trivial fibration on Hom objects, such that the induced filtration of
`C'` has a projectively cofibrant diagram of stages. The structure `CofibrantResolution` records
exactly this conclusion. Its existence, which the source obtains from the small object argument,
is `FilteredResolution.cofibrantResolutionsExist` in the module `FilteredStageCofibrancy`. There
`FilteredResolution.isHomotopyColimit_localizedCocone` states Proposition A.3.5.10 with the
resolution supplied.

Given such a resolution, Proposition A.3.5.10 is proved: the cocone `χ_W ⟶ C[W⁻¹]` is a homotopy
colimit. The proof follows the source. We show that `χ_{W'}` is projectively cofibrant whenever
the diagram of stages is (`isProjectivelyCofibrant_localizedStageFunctor`), that `χ_{W'} ⟶ χ_W`
is a pointwise weak equivalence, and that the induced map of colimits `C'[W'⁻¹] ⟶ C[W⁻¹]` is a
weak equivalence (Remark A.3.5.2). The lift of the family to `C'` uses that the unit of `V` is
cofibrant, as it is for an excellent model category.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Reindex

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E C D : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W W' : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ D))
  (g : C ⟶ D) (e : W ≃ W') (h : ∀ w, ψ w ≫ g = ψ' (e w))

/-- The functor `C[W⁻¹] ⟶ D[W'⁻¹]` induced by `g : C ⟶ D` and a bijection of the families
compatible with `g`. -/
def enrichedLocalizationEquivMap : enrichedLocalization i ψ ⟶ enrichedLocalization i ψ' :=
  enrichedLocalizationDesc (g ≫ toEnrichedLocalization i ψ')
    (fun w ↦ enrichedLocalizationCell i ψ' (e w))
    fun w ↦ by rw [enrichedLocalizationCell_condition, ← h, Category.assoc]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_equivMap :
    toEnrichedLocalization i ψ ≫ enrichedLocalizationEquivMap i ψ ψ' g e h =
      g ≫ toEnrichedLocalization i ψ' :=
  toEnrichedLocalization_desc _ _ _

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_equivMap (w : W) :
    enrichedLocalizationCell i ψ w ≫ enrichedLocalizationEquivMap i ψ ψ' g e h =
      enrichedLocalizationCell i ψ' (e w) :=
  enrichedLocalizationCell_desc _ _ _ w

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- The localization along a bijection of compatible families is a cobase change. -/
theorem isPushout_enrichedLocalizationEquivMap :
    IsPushout (toEnrichedLocalization i ψ) g (enrichedLocalizationEquivMap i ψ ψ' g e h)
      (toEnrichedLocalization i ψ') := by
  refine ⟨⟨toEnrichedLocalization_equivMap i ψ ψ' g e h⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ enrichedLocalizationDesc s.inr
      (fun w ↦ enrichedLocalizationCell i ψ (e.symm w) ≫ s.inl) fun w ↦ ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · rw [enrichedLocalizationCell_condition_assoc, s.condition, ← Category.assoc, h,
      e.apply_symm_apply]
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_equivMap_assoc, toEnrichedLocalization_desc, s.condition]
    · rw [enrichedLocalizationCell_equivMap_assoc, enrichedLocalizationCell_desc,
        e.symm_apply_apply]
  · exact toEnrichedLocalization_desc _ _ _
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_desc, h₂]
    · rw [enrichedLocalizationCell_desc, ← h₁, enrichedLocalizationCell_equivMap_assoc,
        e.apply_symm_apply]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Remark A.3.5.2 for compatible families: a weak equivalence `g` induces a weak
equivalence of localizations. -/
theorem weakEquivalence_enrichedLocalizationEquivMap [ModelCategory (EnrichedCat.{w,u,w} V)]
    [Cofibration i] (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) [WeakEquivalence g] :
    WeakEquivalence (enrichedLocalizationEquivMap i ψ ψ' g e h) :=
  (isLeftProper_iff _).1 hProper (isPushout_enrichedLocalizationEquivMap i ψ ψ' g e h)
    inferInstance inferInstance

end Reindex

namespace EnrichedFiltration

section Target

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} {F : EnrichedFiltration A C}
  {W : Type w} {ψ : W → (walkingArrow (𝟙_ V) ⟶ C)}

theorem MemStage.rank_target_le {a : A} {w : W} (hw : F.MemStage ψ a w) :
    F.rank ((ψ w).obj arrowTarget) ≤ a :=
  hw _

end Target

section Cofibrancy

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E) [Cofibration i]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- The natural transformation `a ↦ (C≤a ⟶ C≤a[W_a⁻¹])`. -/
def toLocalizedStage : F.stageFunctor ⟶ F.localizedStageFunctor i ψ where
  app a := toEnrichedLocalization i _
  naturality a b f := by
    erw [localizedStageFunctor_map, toEnrichedLocalization_localizedStageMap]
    rfl

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- The diagram `χ_W` is projectively cofibrant if the diagram of stages is, provided every
member of the family lies in the stage of its target. This is the cofibrancy of the
replacement `χ_{W'}` asserted in the proof of HTT Proposition A.3.5.10. -/
theorem isProjectivelyCofibrant_localizedStageFunctor
    (hψ : ∀ w, F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget))
    (hF : IsProjectivelyCofibrant F.stageFunctor) :
    IsProjectivelyCofibrant (F.localizedStageFunctor i ψ) := by
  unfold IsProjectivelyCofibrant at hF ⊢
  rw [projectiveCofibrations_iff] at hF ⊢
  intro X Y p hp hw
  have hp' := (projectiveFibrations_iff p).1 hp
  have hw' := (diagramWeakEquivalences_iff p).1 hw
  have hF' := hF p hp hw
  refine ⟨fun {top bot} _ ↦ ?_⟩
  let τ := F.toLocalizedStage i ψ
  let ini := Functor.isInitialConst A (initialIsInitial (C := EnrichedCat.{w,u,w} V))
  have sq0 : CommSq (ini.to X) (ini.to F.stageFunctor) p (τ ≫ bot) := ⟨ini.hom_ext _ _⟩
  let l0 := sq0.lift
  have hl0 : l0 ≫ p = τ ≫ bot := sq0.fac_right
  let t (w : W) : A := F.rank ((ψ w).obj arrowTarget)
  have mem (w : W) : F.MemStage ψ (t w) w := memStage_rank_target hψ w
  have key (w : W) : ∃ l : E ⟶ X.obj (t w),
      i ≫ l = F.stageFamily ψ (t w) ⟨w, mem w⟩ ≫ l0.app (t w) ∧
        l ≫ p.app (t w) = enrichedLocalizationCell i _ ⟨w, mem w⟩ ≫ bot.app (t w) := by
    have := hp' (t w)
    have := hw' (t w)
    have sq : CommSq (F.stageFamily ψ (t w) ⟨w, mem w⟩ ≫ l0.app (t w)) i (p.app (t w))
        (enrichedLocalizationCell i _ ⟨w, mem w⟩ ≫ bot.app (t w)) := ⟨by
      have h1 := congrArg (fun φ ↦ NatTrans.app φ (t w)) hl0
      simp only [NatTrans.comp_app] at h1
      erw [Category.assoc, h1, enrichedLocalizationCell_condition_assoc]
      rfl⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose lam hlam₁ hlam₂ using key
  let lapp (a : A) : (F.localizedStageFunctor i ψ).obj a ⟶ X.obj a :=
    enrichedLocalizationDesc (l0.app a)
      (fun w ↦ lam w.1 ≫ X.map (homOfLE w.2.rank_target_le)) fun w ↦ by
        erw [reassoc_of% (hlam₁ w.1), Category.assoc, ← l0.naturality, stageFunctor_map,
          stageFamily_stageInclusion_assoc]
  have lapp_to (a : A) : toEnrichedLocalization i _ ≫ lapp a = l0.app a :=
    toEnrichedLocalization_desc _ _ _
  have lapp_cell (a : A) (w : {w : W // F.MemStage ψ a w}) :
      enrichedLocalizationCell i _ w ≫ lapp a = lam w.1 ≫ X.map (homOfLE w.2.rank_target_le) :=
    enrichedLocalizationCell_desc _ _ _ w
  let l : F.localizedStageFunctor i ψ ⟶ X :=
    { app := lapp
      naturality a b f := by
        refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
        · change toEnrichedLocalization i (F.stageFamily ψ a) ≫ F.localizedStageMap i ψ f.le ≫
              lapp b = toEnrichedLocalization i (F.stageFamily ψ a) ≫ lapp a ≫ X.map f
          rw [toEnrichedLocalization_localizedStageMap_assoc, lapp_to,
            ← Category.assoc (toEnrichedLocalization i _), lapp_to]
          exact l0.naturality f
        · change enrichedLocalizationCell i (F.stageFamily ψ a) w ≫
              F.localizedStageMap i ψ f.le ≫ lapp b =
            enrichedLocalizationCell i (F.stageFamily ψ a) w ≫ lapp a ≫ X.map f
          rw [enrichedLocalizationCell_localizedStageMap_assoc, lapp_cell,
            ← Category.assoc (enrichedLocalizationCell i _ w), lapp_cell, Category.assoc,
            ← X.map_comp]
          rfl }
  refine ⟨⟨{ l := l, fac_left := ini.hom_ext _ _, fac_right := ?_ }⟩⟩
  refine NatTrans.ext (funext fun a ↦ ?_)
  refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
  · have h1 := congrArg (fun φ ↦ NatTrans.app φ a) hl0
    simp only [NatTrans.comp_app] at h1
    change toEnrichedLocalization i (F.stageFamily ψ a) ≫ lapp a ≫ p.app a =
      toEnrichedLocalization i (F.stageFamily ψ a) ≫ bot.app a
    rw [← Category.assoc, lapp_to]
    exact h1
  · change enrichedLocalizationCell i (F.stageFamily ψ a) w ≫ lapp a ≫ p.app a =
      enrichedLocalizationCell i (F.stageFamily ψ a) w ≫ bot.app a
    rw [← Category.assoc, lapp_cell, Category.assoc, p.naturality, ← Category.assoc,
      hlam₂ w.1]
    erw [Category.assoc, ← bot.naturality, localizedStageFunctor_map,
      enrichedLocalizationCell_localizedStageMap_assoc]

end Cofibrancy

section Resolution

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)

/-- The conclusion of HTT Lemma A.3.5.9 for the `A`-filtered enriched category `C`: a functor
`f : C' ⟶ C` that is bijective on objects and a trivial fibration on Hom objects (1), such that
`r ∘ f` is an `A`-filtration of `C'` (2) whose diagram of stages `a ↦ C'≤a` is projectively
cofibrant (3). -/
structure CofibrantResolution where
  /-- The enriched category `C'`. -/
  src : EnrichedCat.{w,u,w} V
  /-- The functor `f : C' ⟶ C`. -/
  hom : src ⟶ C
  bijective_obj : Function.Bijective hom.obj
  fibration_map : ∀ x y, Fibration (hom.map x y)
  weakEquivalence_map : ∀ x y, WeakEquivalence (hom.map x y)
  /-- The induced filtration of `C'`. -/
  filtration : EnrichedFiltration A src
  rank_eq : ∀ x, filtration.rank x = F.rank (hom.obj x)
  cofibrant : IsProjectivelyCofibrant filtration.stageFunctor

variable (V A) in
/-- The statement of HTT Lemma A.3.5.9: every `A`-filtered enriched category has a
`CofibrantResolution`. -/
def CofibrantResolutionsExist : Prop :=
  ∀ ⦃C : EnrichedCat.{w,u,w} V⦄ (F : EnrichedFiltration A C), Nonempty F.CofibrantResolution

variable {F} (R : F.CofibrantResolution)


/-- The functor `C'≤a ⟶ C≤a` induced by the resolution. -/
def CofibrantResolution.stageMap (a : A) : R.filtration.stage a ⟶ F.stage a :=
  F.stageLift (R.filtration.stageι a ≫ R.hom) fun x ↦
    (R.rank_eq (R.filtration.stageVal x)).symm.trans_le (R.filtration.rank_stageVal_le x)

@[reassoc (attr := simp)]
theorem CofibrantResolution.stageMap_stageι (a : A) :
    R.stageMap a ≫ F.stageι a = R.filtration.stageι a ≫ R.hom :=
  F.stageLift_stageι _ _

section Lift


/-- The source of a lift of an arrow along the resolution. -/
def CofibrantResolution.liftObj (c : C) : R.src := Function.surjInv R.bijective_obj.2 c

theorem CofibrantResolution.hom_liftObj (c : C) : R.hom.obj (R.liftObj c) = c :=
  Function.surjInv_eq R.bijective_obj.2 c

variable [IsCofibrant (𝟙_ V)]

theorem CofibrantResolution.exists_liftMap (c d : C) (f : 𝟙_ V ⟶ (c ⟶[V] d)) :
    ∃ l : 𝟙_ V ⟶ (R.liftObj c ⟶[V] R.liftObj d),
      l ≫ R.hom.map _ _ = f ≫ eqToHom (by rw [R.hom_liftObj, R.hom_liftObj]) := by
  have : Fibration (R.hom.map (R.liftObj c) (R.liftObj d)) := R.fibration_map _ _
  have : WeakEquivalence (R.hom.map (R.liftObj c) (R.liftObj d)) := R.weakEquivalence_map _ _
  have hl : HasLiftingProperty (initial.to (𝟙_ V)) (R.hom.map (R.liftObj c) (R.liftObj d)) :=
    inferInstance
  have sq : CommSq (initial.to _) (initial.to (𝟙_ V)) (R.hom.map (R.liftObj c) (R.liftObj d))
      (f ≫ eqToHom (by rw [R.hom_liftObj, R.hom_liftObj])) := ⟨initialIsInitial.hom_ext _ _⟩
  have := hl.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_right⟩

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- A lift of an arrow `[1] ⟶ C` along the resolution. -/
def CofibrantResolution.liftArrow (G : walkingArrow (𝟙_ V) ⟶ C) : walkingArrow (𝟙_ V) ⟶ R.src :=
  WalkingArrow.desc (𝟙_ V) (R.liftObj (G.obj arrowSource)) (R.liftObj (G.obj arrowTarget))
    (R.exists_liftMap _ _ (G.map arrowSource arrowTarget)).choose

theorem CofibrantResolution.liftArrow_hom (G : walkingArrow (𝟙_ V) ⟶ C) :
    R.liftArrow G ≫ R.hom = G := by
  refine WalkingArrow.ext (𝟙_ V) (R.hom_liftObj _) (R.hom_liftObj _) ?_
  change ((R.exists_liftMap _ _ (G.map arrowSource arrowTarget)).choose ≫ R.hom.map _ _) ≫ _ = _
  erw [(R.exists_liftMap _ _ (G.map arrowSource arrowTarget)).choose_spec, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem CofibrantResolution.rank_liftArrow (G : walkingArrow (𝟙_ V) ⟶ C)
    (x : walkingArrow (𝟙_ V)) :
    R.filtration.rank ((R.liftArrow G).obj x) = F.rank (G.obj x) := by
  rw [R.rank_eq]
  exact congrArg (fun H : walkingArrow (𝟙_ V) ⟶ C ↦ F.rank (H.obj x)) (R.liftArrow_hom G)

end Lift

variable [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)

include hW in
/-- HTT Lemma A.3.5.9 (1): the resolution is a weak equivalence of enriched categories. -/
theorem CofibrantResolution.weakEquivalence_hom : WeakEquivalence R.hom := by
  rw [weakEquivalence_iff, hW]
  exact enrichedWeakEquivalences_of_surjective V _ R.bijective_obj.2 R.weakEquivalence_map

include hW in
theorem CofibrantResolution.weakEquivalence_stageMap (a : A) : WeakEquivalence (R.stageMap a) := by
  rw [weakEquivalence_iff, hW]
  refine enrichedWeakEquivalences_of_surjective V _ (fun y ↦ ?_) fun x y ↦ ?_
  · obtain ⟨x, hx⟩ := R.bijective_obj.2 (F.stageVal y)
    have hle : R.filtration.rank x ≤ a := by
      rw [R.rank_eq, hx]
      exact F.rank_stageVal_le y
    exact ⟨R.filtration.stageMk x hle, Subtype.ext hx⟩
  · change WeakEquivalence (𝟙 _ ≫ R.hom.map _ _)
    rw [Category.id_comp]
    exact R.weakEquivalence_map _ _


end Resolution

section Proposition

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} {F : EnrichedFiltration A C}
  (R : F.CofibrantResolution)

omit [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)] in
theorem stageι_cancel {X : EnrichedCat.{w,u,w} V} {a : A} {G₁ G₂ : X ⟶ F.stage a}
    (h : G₁ ≫ F.stageι a = G₂ ≫ F.stageι a) : G₁ = G₂ := by
  refine EnrichedFunctor.ext _ (fun x ↦ Subtype.ext (congrArg (fun G ↦ G.obj x) h))
    fun x y ↦ ?_
  have e := EnrichedFunctor.map_eqToHom_of_eq h x y
  have h₁ : (G₁ ≫ F.stageι a).map x y = G₁.map x y := Category.comp_id _
  have h₂ : (G₂ ≫ F.stageι a).map x y = G₂.map x y := Category.comp_id _
  erw [h₁, h₂] at e
  exact e

theorem CofibrantResolution.stageInclusion_stageMap {a b : A} (h : a ≤ b) :
    R.filtration.stageInclusion h ≫ R.stageMap b = R.stageMap a ≫ F.stageInclusion h :=
  stageι_cancel (by
    rw [Category.assoc, CofibrantResolution.stageMap_stageι, stageInclusion_stageι_assoc,
      Category.assoc, stageInclusion_stageι, CofibrantResolution.stageMap_stageι])

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] [IsCofibrant (𝟙_ V)]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
  (hψ : ∀ w, F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget))

/-- The family `ψ` lifted along the resolution. -/
def CofibrantResolution.liftFamily (w : W) : walkingArrow (𝟙_ V) ⟶ R.src := R.liftArrow (ψ w)

theorem CofibrantResolution.liftFamily_hom (w : W) : R.liftFamily ψ w ≫ R.hom = ψ w :=
  R.liftArrow_hom _

theorem CofibrantResolution.memStage_liftFamily_iff (a : A) (w : W) :
    R.filtration.MemStage (R.liftFamily ψ) a w ↔ F.MemStage ψ a w :=
  forall_congr' fun x ↦ by rw [CofibrantResolution.liftFamily, R.rank_liftArrow]

/-- The bijection `W'_a ≃ W_a`. -/
def CofibrantResolution.stageEquiv (a : A) :
    {w // R.filtration.MemStage (R.liftFamily ψ) a w} ≃ {w // F.MemStage ψ a w} :=
  Equiv.subtypeEquivRight fun w ↦ R.memStage_liftFamily_iff ψ a w

theorem CofibrantResolution.stageFamily_stageMap (a : A)
    (w : {w // R.filtration.MemStage (R.liftFamily ψ) a w}) :
    R.filtration.stageFamily (R.liftFamily ψ) a w ≫ R.stageMap a =
      F.stageFamily ψ a (R.stageEquiv ψ a w) :=
  stageι_cancel (by
    rw [Category.assoc, CofibrantResolution.stageMap_stageι, stageFamily_stageι_assoc,
      stageFamily_stageι, R.liftFamily_hom]
    rfl)

include hψ in
theorem CofibrantResolution.rank_liftFamily (w : W) :
    R.filtration.rank ((R.liftFamily ψ w).obj arrowSource) ≤
      R.filtration.rank ((R.liftFamily ψ w).obj arrowTarget) := by
  rw [CofibrantResolution.liftFamily, R.rank_liftArrow, R.rank_liftArrow]
  exact hψ w

variable [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)

/-- The component `C'≤a[W'_a⁻¹] ⟶ C≤a[W_a⁻¹]` of the replacement map `χ_{W'} ⟶ χ_W`. -/
def CofibrantResolution.localizedStageMap (a : A) :
    R.filtration.localizedStage i (R.liftFamily ψ) a ⟶ F.localizedStage i ψ a :=
  enrichedLocalizationEquivMap i _ _ (R.stageMap a) (R.stageEquiv ψ a)
    (R.stageFamily_stageMap ψ a)

/-- The replacement map `χ_{W'} ⟶ χ_W` of the proof of HTT Proposition A.3.5.10. -/
def CofibrantResolution.localizedStageTrans :
    R.filtration.localizedStageFunctor i (R.liftFamily ψ) ⟶ F.localizedStageFunctor i ψ where
  app := R.localizedStageMap ψ i
  naturality a b f := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · change toEnrichedLocalization i _ ≫
          R.filtration.localizedStageMap i (R.liftFamily ψ) f.le ≫ R.localizedStageMap ψ i b =
        toEnrichedLocalization i _ ≫ R.localizedStageMap ψ i a ≫ F.localizedStageMap i ψ f.le
      rw [toEnrichedLocalization_localizedStageMap_assoc, CofibrantResolution.localizedStageMap,
        CofibrantResolution.localizedStageMap, toEnrichedLocalization_equivMap,
        toEnrichedLocalization_equivMap_assoc, toEnrichedLocalization_localizedStageMap,
        reassoc_of% (R.stageInclusion_stageMap f.le)]
    · change enrichedLocalizationCell i _ w ≫
          R.filtration.localizedStageMap i (R.liftFamily ψ) f.le ≫ R.localizedStageMap ψ i b =
        enrichedLocalizationCell i _ w ≫ R.localizedStageMap ψ i a ≫ F.localizedStageMap i ψ f.le
      rw [enrichedLocalizationCell_localizedStageMap_assoc,
        CofibrantResolution.localizedStageMap, CofibrantResolution.localizedStageMap,
        enrichedLocalizationCell_equivMap, enrichedLocalizationCell_equivMap_assoc,
        enrichedLocalizationCell_localizedStageMap]
      rfl

/-- The map `C'[W'⁻¹] ⟶ C[W⁻¹]` induced by the resolution. -/
def CofibrantResolution.localizationMap :
    enrichedLocalization i (R.liftFamily ψ) ⟶ enrichedLocalization i ψ :=
  enrichedLocalizationEquivMap i _ _ R.hom (Equiv.refl W) (R.liftFamily_hom ψ)

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
theorem CofibrantResolution.localizedStageLeg_localizationMap (a : A) :
    R.filtration.localizedStageLeg i (R.liftFamily ψ) a ≫ R.localizationMap ψ i =
      R.localizedStageMap ψ i a ≫ F.localizedStageLeg i ψ a := by
  refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
  · erw [toEnrichedLocalization_localizedStageLeg_assoc, CofibrantResolution.localizationMap,
      toEnrichedLocalization_equivMap, CofibrantResolution.localizedStageMap,
      toEnrichedLocalization_equivMap_assoc, toEnrichedLocalization_localizedStageLeg,
      CofibrantResolution.stageMap_stageι_assoc]
  · erw [enrichedLocalizationCell_localizedStageLeg_assoc, CofibrantResolution.localizationMap,
      enrichedLocalizationCell_equivMap, CofibrantResolution.localizedStageMap,
      enrichedLocalizationCell_equivMap_assoc, enrichedLocalizationCell_localizedStageLeg]
    rfl

variable [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) [Cofibration i]

include hW hProper hψ in
/-- The projectively cofibrant replacement `χ_{W'} ⟶ χ_W` of the proof of HTT
Proposition A.3.5.10. -/
def CofibrantResolution.replacement :
    ProjectiveCofibrantReplacement (F.localizedStageFunctor i ψ) where
  diagram := R.filtration.localizedStageFunctor i (R.liftFamily ψ)
  hom := R.localizedStageTrans ψ i
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun a ↦ by
    have := R.weakEquivalence_stageMap hW a
    exact weakEquivalence_enrichedLocalizationEquivMap i _ _ _ _ (R.stageFamily_stageMap ψ a)
      hProper
  cofibrant := isProjectivelyCofibrant_localizedStageFunctor R.filtration i (R.liftFamily ψ)
    (R.rank_liftFamily ψ hψ) R.cofibrant

variable [HasColimitsOfShape A (EnrichedCat.{w,u,w} V)]

include R hW hProper hψ in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Proposition A.3.5.10, given the conclusion of Lemma A.3.5.9 for `C`. The cocone
`χ_W ⟶ C[W⁻¹]` of Remark A.3.5.8 exhibits `C[W⁻¹]` as a homotopy colimit of `χ_W`. -/
theorem CofibrantResolution.isHomotopyColimit_localizedCocone :
    IsHomotopyColimit (F.localizedCocone i ψ) := by
  let Q := R.replacement ψ hψ i hW hProper
  let hc := R.filtration.isColimitLocalizedCocone i (R.liftFamily ψ) (R.rank_liftFamily ψ hψ)
  have h : Q.comparison (F.localizedCocone i ψ) =
      (colimit.isoColimitCocone ⟨_, hc⟩).hom ≫ R.localizationMap ψ i := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [ProjectiveCofibrantReplacement.ι_comparison, colimit.isoColimitCocone_ι_hom_assoc]
    exact (R.localizedStageLeg_localizationMap ψ i a).symm
  refine ⟨Q, ?_⟩
  rw [h]
  have := R.weakEquivalence_hom hW
  have h₂ : WeakEquivalence (R.localizationMap ψ i) :=
    weakEquivalence_enrichedLocalizationEquivMap i _ _ _ _ (R.liftFamily_hom ψ) hProper
  have h₁ : WeakEquivalence (colimit.isoColimitCocone ⟨_, hc⟩).hom := inferInstance
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ h₁.mem h₂.mem)

include hW hProper hψ in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Proposition A.3.5.10, assuming the statement of Lemma A.3.5.9. -/
theorem isHomotopyColimit_localizedCocone (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.localizedCocone i ψ) := by
  obtain ⟨R⟩ := h F
  exact R.isHomotopyColimit_localizedCocone ψ hψ i hW hProper

include hW hProper in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Proposition A.3.5.10, assuming the statement of Lemma A.3.5.9, when the unit of `V`
admits no map to an initial object: no condition on the family is needed. -/
theorem isHomotopyColimit_localizedCocone_of_unit
    (hUnit : ∀ X : V, IsInitial X → IsEmpty (𝟙_ V ⟶ X)) (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.localizedCocone i ψ) :=
  isHomotopyColimit_localizedCocone ψ
    (fun w ↦ F.rank_source_le_rank_target hUnit (ψ w)) i hW hProper h

end Proposition

end EnrichedFiltration

end

end HigherToposTheory.EnrichedModel
