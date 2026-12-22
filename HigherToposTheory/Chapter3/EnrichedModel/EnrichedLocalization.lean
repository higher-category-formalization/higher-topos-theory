module

public import HigherToposTheory.Chapter3.EnrichedModel.InvertibleEdgeExtension
import HigherToposTheory.Chapter1.ModelCategoryCobaseCodiagonal

/-!
# Localization of an enriched category at a set of morphisms

[HTT Notation A.3.5.1, Remark A.3.5.2, Lemmas A.3.5.3 and A.3.5.4]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=909), April 2017, printed pp. 891–892.

Fix a factorization `[1] ⟶ E ⟶ [1]~` of the inclusion of the enriched walking arrow in
the walking isomorphism into a cofibration `i` and a weak equivalence. For a family
`ψ : W → ([1] ⟶ C)` of morphisms of an enriched category `C`, the enriched category
`C[W⁻¹]` is the pushout of `∐ i : ∐ [1] ⟶ ∐ E` along the map `∐ [1] ⟶ C` given by `ψ`.

The construction is compatible with cobase change in `C`, so it preserves weak
equivalences when enriched categories form a left proper model category. A functor from
`C` to a fibrant `D` extends to `C[W⁻¹]` exactly when it carries every member of the
family to an equivalence. If all members of the family are already equivalences, then
`C ⟶ C[W⁻¹]` is a trivial cofibration.

Newer revisions of lean-formalizations than the one pinned here contain a version of the
attachment for an arbitrary model category and an abstract class of marks, in
`LeanFormalizations.CategoryTheory.BatchInversion`. The proofs here are independent of it.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Construction

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E C D : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W W' : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- HTT Notation A.3.5.1: the enriched category `C[W⁻¹]`, obtained from `C` by attaching
one copy of `E` along each member of the family `ψ`. -/
def enrichedLocalization : EnrichedCat.{w,u,w} V :=
  pushout (Limits.Sigma.map fun _ : W ↦ i) (Limits.Sigma.desc ψ)

/-- The canonical functor `C ⟶ C[W⁻¹]`. -/
def toEnrichedLocalization : C ⟶ enrichedLocalization i ψ := pushout.inr _ _

/-- The copy of `E` in `C[W⁻¹]` attached along `ψ w`. -/
def enrichedLocalizationCell (w : W) : E ⟶ enrichedLocalization i ψ :=
  Limits.Sigma.ι (fun _ : W ↦ E) w ≫ pushout.inl _ _

/-- The defining pushout square of HTT Notation A.3.5.1. -/
theorem isPushout_enrichedLocalization :
    IsPushout (Limits.Sigma.map fun _ : W ↦ i) (Limits.Sigma.desc ψ)
      (Limits.Sigma.desc (enrichedLocalizationCell i ψ)) (toEnrichedLocalization i ψ) := by
  have h : Limits.Sigma.desc (enrichedLocalizationCell i ψ) =
      pushout.inl (Limits.Sigma.map fun _ : W ↦ i) (Limits.Sigma.desc ψ) :=
    Limits.Sigma.hom_ext _ _ fun w ↦ Limits.Sigma.ι_comp_desc _ _
  rw [h]
  exact .of_hasPushout _ _

@[reassoc]
theorem enrichedLocalizationCell_condition (w : W) :
    i ≫ enrichedLocalizationCell i ψ w = ψ w ≫ toEnrichedLocalization i ψ := by
  have h := Limits.Sigma.ι (fun _ : W ↦ walkingArrow (𝟙_ V)) w ≫=
    (isPushout_enrichedLocalization i ψ).w
  simpa only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
        Limits.Sigma.ι_comp_desc_assoc] using h

variable {i ψ}

/-- Functors out of `C[W⁻¹]` are determined on `C` and on the attached copies of `E`. -/
theorem enrichedLocalization_hom_ext {f g : enrichedLocalization i ψ ⟶ D}
    (h : toEnrichedLocalization i ψ ≫ f = toEnrichedLocalization i ψ ≫ g)
    (hE : ∀ w, enrichedLocalizationCell i ψ w ≫ f = enrichedLocalizationCell i ψ w ≫ g) :
    f = g :=
  (isPushout_enrichedLocalization i ψ).hom_ext
    (Limits.Sigma.hom_ext _ _ fun w ↦ by
      simpa only [Limits.Sigma.ι_comp_desc_assoc] using hE w) h

/-- A functor out of `C` together with extensions over `E` of its values on the family
gives a functor out of `C[W⁻¹]`. -/
def enrichedLocalizationDesc (f : C ⟶ D) (e : W → (E ⟶ D)) (h : ∀ w, i ≫ e w = ψ w ≫ f) :
    enrichedLocalization i ψ ⟶ D :=
  (isPushout_enrichedLocalization i ψ).desc (Limits.Sigma.desc e) f
    (Limits.Sigma.hom_ext _ _ fun w ↦ by
      simpa only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
        Limits.Sigma.ι_comp_desc_assoc] using h w)

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_desc (f : C ⟶ D) (e : W → (E ⟶ D))
    (h : ∀ w, i ≫ e w = ψ w ≫ f) :
    toEnrichedLocalization i ψ ≫ enrichedLocalizationDesc f e h = f :=
  (isPushout_enrichedLocalization i ψ).inr_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_desc (f : C ⟶ D) (e : W → (E ⟶ D))
    (h : ∀ w, i ≫ e w = ψ w ≫ f) (w : W) :
    enrichedLocalizationCell i ψ w ≫ enrichedLocalizationDesc f e h = e w := by
  have h' := Limits.Sigma.ι (fun _ : W ↦ E) w ≫=
    (isPushout_enrichedLocalization i ψ).inl_desc (Limits.Sigma.desc e) f
      (Limits.Sigma.hom_ext _ _ fun w ↦ by
        simpa only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
        Limits.Sigma.ι_comp_desc_assoc] using h w)
  rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc] at h'
  exact h'

variable (i ψ)

/-- The functor `C[W⁻¹] ⟶ D[W⁻¹]` induced by `g : C ⟶ D`. -/
def enrichedLocalizationMap (g : C ⟶ D) :
    enrichedLocalization i ψ ⟶ enrichedLocalization i (fun w ↦ ψ w ≫ g) :=
  enrichedLocalizationDesc (g ≫ toEnrichedLocalization i _) (enrichedLocalizationCell i _)
    fun w ↦ by rw [enrichedLocalizationCell_condition, Category.assoc]

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_map (g : C ⟶ D) :
    toEnrichedLocalization i ψ ≫ enrichedLocalizationMap i ψ g =
      g ≫ toEnrichedLocalization i _ :=
  toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_map (g : C ⟶ D) (w : W) :
    enrichedLocalizationCell i ψ w ≫ enrichedLocalizationMap i ψ g =
      enrichedLocalizationCell i _ w :=
  enrichedLocalizationCell_desc _ _ _ w

/-- Localization commutes with cobase change: `D[W⁻¹]` is the pushout of `D` and
`C[W⁻¹]` over `C`. -/
theorem isPushout_enrichedLocalizationMap (g : C ⟶ D) :
    IsPushout (toEnrichedLocalization i ψ) g (enrichedLocalizationMap i ψ g)
      (toEnrichedLocalization i fun w ↦ ψ w ≫ g) := by
  refine ⟨⟨toEnrichedLocalization_map i ψ g⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ enrichedLocalizationDesc s.inr (fun w ↦ enrichedLocalizationCell i ψ w ≫ s.inl)
      fun w ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · rw [enrichedLocalizationCell_condition_assoc, s.condition, Category.assoc]
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_map_assoc, toEnrichedLocalization_desc, s.condition]
    · rw [enrichedLocalizationCell_map_assoc, enrichedLocalizationCell_desc]
  · exact toEnrichedLocalization_desc _ _ _
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_desc, h₂]
    · rw [enrichedLocalizationCell_desc, ← h₁, enrichedLocalizationCell_map_assoc]

variable {i ψ} in
/-- A reindexing `r : W → W'` with `ψ' ∘ r = ψ` induces a functor `C[W⁻¹] ⟶ C[W'⁻¹]`. -/
def enrichedLocalizationReindex (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ C)) (r : W → W')
    (h : ∀ w, ψ' (r w) = ψ w) : enrichedLocalization i ψ ⟶ enrichedLocalization i ψ' :=
  enrichedLocalizationDesc (toEnrichedLocalization i ψ')
    (fun w ↦ enrichedLocalizationCell i ψ' (r w))
    fun w ↦ (enrichedLocalizationCell_condition i ψ' (r w)).trans (by rw [h])

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_reindex (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ C)) (r : W → W')
    (h : ∀ w, ψ' (r w) = ψ w) :
    toEnrichedLocalization i ψ ≫ enrichedLocalizationReindex ψ' r h =
      toEnrichedLocalization i ψ' :=
  toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_reindex (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ C)) (r : W → W')
    (h : ∀ w, ψ' (r w) = ψ w) (w : W) :
    enrichedLocalizationCell i ψ w ≫ enrichedLocalizationReindex ψ' r h =
      enrichedLocalizationCell i ψ' (r w) :=
  enrichedLocalizationCell_desc _ _ _ w

/-- Localizing at two families at once is gluing the two localizations along `C`.
For `ψ = ψ'` this is the isomorphism `C[(W ⨿ W)⁻¹] ≃ C[W⁻¹] ⨿_C C[W⁻¹]` in the proof of
HTT Proposition A.3.5.5. -/
theorem isPushout_enrichedLocalization_sum (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ C)) :
    IsPushout (toEnrichedLocalization i ψ) (toEnrichedLocalization i ψ')
      (enrichedLocalizationReindex (Sum.elim ψ ψ') Sum.inl (Sum.elim_inl ψ ψ'))
      (enrichedLocalizationReindex (Sum.elim ψ ψ') Sum.inr (Sum.elim_inr ψ ψ')) := by
  refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ enrichedLocalizationDesc (toEnrichedLocalization i ψ ≫ s.inl)
      (Sum.elim (fun w ↦ enrichedLocalizationCell i ψ w ≫ s.inl)
        (fun w ↦ enrichedLocalizationCell i ψ' w ≫ s.inr))
      ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · rintro (w | w)
    · exact enrichedLocalizationCell_condition_assoc i ψ w _
    · exact (enrichedLocalizationCell_condition_assoc i ψ' w _).trans
        (congrArg (ψ' w ≫ ·) s.condition.symm)
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_desc]
    · rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_desc, Sum.elim_inl]
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_desc, s.condition]
    · rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_desc, Sum.elim_inr]
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_desc, ← h₁, toEnrichedLocalization_reindex_assoc]
    · rw [enrichedLocalizationCell_desc]
      rcases w with w | w
      · rw [Sum.elim_inl, ← h₁, enrichedLocalizationCell_reindex_assoc]
      · rw [Sum.elim_inr, ← h₂, enrichedLocalizationCell_reindex_assoc]

end Construction

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)] [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)]
  {E C D : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- A coproduct of cofibrations is a cofibration, and so is its cobase change. -/
instance cofibration_toEnrichedLocalization [Cofibration i] :
    Cofibration (toEnrichedLocalization i ψ) := by
  have : Cofibration (Limits.Sigma.map fun _ : W ↦ i) := by
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro P Q p hp
    have : Fibration p := (fibration_iff p).2 hp.1
    have : WeakEquivalence p := (weakEquivalence_iff p).2 hp.2
    have (_ : W) : HasLiftingProperty i p := inferInstance
    infer_instance
  exact inferInstanceAs (Cofibration (pushout.inr _ _))

/-- HTT Remark A.3.5.2. The construction `C ↦ C[W⁻¹]` preserves weak equivalences. -/
theorem weakEquivalence_enrichedLocalizationMap [Cofibration i]
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (g : C ⟶ D) [WeakEquivalence g] :
    WeakEquivalence (enrichedLocalizationMap i ψ g) :=
  (isLeftProper_iff _).1 hProper (isPushout_enrichedLocalizationMap i ψ g)
    inferInstance inferInstance

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [WeakEquivalence e]

include hW hProper hInvert he

/-- HTT Lemma A.3.5.4. A functor `f₀` from `C` to a fibrant enriched category extends to
`C[W⁻¹]` if and only if it carries each member of the family to an equivalence. -/
theorem exists_extension_enrichedLocalization_iff [Cofibration i] [IsFibrant D] (f₀ : C ⟶ D) :
    (∃ f : enrichedLocalization i ψ ⟶ D, toEnrichedLocalization i ψ ≫ f = f₀) ↔
      ∀ w, IsIso (localizedClassifiedEdge (ψ w ≫ f₀)) := by
  have h := fun w ↦ localizedClassifiedEdge_isIso_iff_exists_extension hW hProper hInvert
    i e he (ψ w ≫ f₀)
  simp only [h]
  constructor
  · rintro ⟨f, rfl⟩ w
    exact ⟨enrichedLocalizationCell i ψ w ≫ f, enrichedLocalizationCell_condition_assoc i ψ w f⟩
  · intro H
    choose j hj using H
    exact ⟨enrichedLocalizationDesc f₀ j hj, toEnrichedLocalization_desc _ _ _⟩

omit hProper hInvert in
/-- The members of the family become equivalences in `C[W⁻¹]`. -/
theorem isIso_localizedClassifiedEdge_toEnrichedLocalization (w : W) :
    IsIso (localizedClassifiedEdge (ψ w ≫ toEnrichedLocalization i ψ)) := by
  have h : IsIso (localizedClassifiedEdge (i ≫ e)) :=
    he.symm ▸ isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := V)
  have : IsIso (localizedClassifiedEdge i) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW i e).1 h
  rw [← enrichedLocalizationCell_condition, localizedClassifiedEdge_comp]
  exact (forgetHo (enrichedLocalizationCell i ψ w)).map_isIso _

/-- Inverting morphisms that are already equivalences does not change the homotopy type:
`C ⟶ C[W⁻¹]` is a weak equivalence if and only if every member of the family is an
equivalence in `C`. For one morphism this is condition (∗') of HTT Remark A.3.2.14. -/
theorem weakEquivalence_toEnrichedLocalization_iff [Cofibration i] :
    WeakEquivalence (toEnrichedLocalization i ψ) ↔
      ∀ w, IsIso (localizedClassifiedEdge (ψ w)) := by
  constructor
  · intro _ w
    exact (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW (ψ w)
      (toEnrichedLocalization i ψ)).1
        (isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he w)
  · intro h
    have hInvert' : EnrichedDerivedInvertibility i :=
      (enrichedInvertibility_iff_derived hW hProper i e he).1 hInvert
    refine weakEquivalence_of_lifting_fibrantFibrations _ fun P Q p _ _ _ ↦ ⟨fun {a b} sq ↦ ?_⟩
    have key (w : W) : ∃ l : E ⟶ P,
        i ≫ l = ψ w ≫ a ∧ l ≫ p = enrichedLocalizationCell i ψ w ≫ b := by
      have hiso : IsIso (localizedClassifiedEdge (ψ w ≫ a)) := by
        rw [localizedClassifiedEdge_comp]
        have := h w
        exact (forgetHo a).map_isIso _
      have : WeakEquivalence (pushout.inr i (ψ w ≫ a)) := hInvert' _
      have hc : i ≫ enrichedLocalizationCell i ψ w ≫ b = (ψ w ≫ a) ≫ p := by
        rw [enrichedLocalizationCell_condition_assoc, ← sq.w, Category.assoc]
      let t : CommSq (𝟙 P) (pushout.inr i (ψ w ≫ a)) p (pushout.desc _ p hc) :=
        ⟨by rw [Category.id_comp, pushout.inr_desc]⟩
      refine ⟨pushout.inl i (ψ w ≫ a) ≫ t.lift, ?_, ?_⟩
      · rw [pushout.condition_assoc, t.fac_left, Category.comp_id]
      · rw [Category.assoc, t.fac_right, pushout.inl_desc]
    choose l hl hl' using key
    exact .mk' ⟨enrichedLocalizationDesc a l hl, toEnrichedLocalization_desc _ _ _,
      enrichedLocalization_hom_ext (by rw [toEnrichedLocalization_desc_assoc, sq.w])
        fun w ↦ by rw [enrichedLocalizationCell_desc_assoc, hl']⟩

end

end HigherToposTheory.EnrichedModel
