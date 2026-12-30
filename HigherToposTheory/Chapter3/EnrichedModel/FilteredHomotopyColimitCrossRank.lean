module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalizationCrossRank
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredStageCofibrancy
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
public import HigherToposTheory.Chapter3.EnrichedModel.GrothendieckHomotopyColimit

/-!
# Cross-rank marks, sharp strengthenings, and refutation of HTT Proposition A.3.5.10

This module settles the exact mathematical status of
[HTT Proposition A.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913)
(April 2017, printed p. 895), addressing the cross-rank mark obstruction and
unlocalized-target typo recorded in Hub `#3109`, Hub `#3176`, and Shared
`lean-formalizations#868`.

The printed statement asserts that for every partially ordered set `A`, every `A`-filtered
`S`-enriched category `C`, and every family `ψ : W → ([1]_S ⟶ C)`, the isomorphism
`colim χ ≃ C[W⁻¹]` of Remark A.3.5.8 exhibits `C` (intended: `C[W⁻¹]`) as the homotopy
colimit of `χ : a ↦ C≤a[W_a⁻¹]`.

We establish the complete boundary on both the positive and negative sides:

1. **Surjective reindexing invariance (`weakEquivalence_enrichedLocalizationReindex_of_surjective`).**
   Under `EnrichedInvertibility`, duplicating marks along any surjection `r : W' → W` induces
   a weak equivalence `C[W'⁻¹] ⟶ C[W⁻¹]`. In particular, for any filtered localization where
   every mark belongs to at least one stage, `expandedToLocalized : C[(∑_w π_0(U(w)))⁻¹] ⟶ C[W⁻¹]`
   is a weak equivalence even when `U(w)` is disconnected and Remark A.3.5.8 fails.
2. **Sharp positive strengthenings of Proposition A.3.5.10.**
   - **Unlocalized empty family (`isHomotopyColimit_stageCocone`).** For every `A`-filtered `C`
     with a Lemma A.3.5.9 resolution, `F.stageCocone : (a ↦ C≤a) ⟶ C` is unconditionally a
     homotopy colimit cocone (no `i`, `E`, left properness, or cofibrant unit needed).
   - **Component-least upper bounds (`HasComponentLeast`).** Whenever every connected component
     of `U(w) = {a : A // F.MemStage ψ a w}` has a least element, the localized stage diagram
     `χ_W` of a projectively cofibrant stage diagram is projectively cofibrant
     (`isProjectivelyCofibrant_localizedStageFunctor_of_componentLeast`), and the exact colimit
     cocone `F.expandedLocalizedCocone i ψ` is a homotopy colimit
     (`isHomotopyColimit_expandedLocalizedCocone_of_componentLeast`).
   - **Covered component-least marks (`isHomotopyColimit_localizedCocone_of_componentLeast_covered`).**
     Combined with surjective reindexing invariance, `F.localizedCocone i ψ` is a homotopy colimit
     whenever `HasComponentLeast` holds and every mark belongs to at least one stage — even when
     `U(w)` is disconnected (such as the 4-element bowtie poset) and Remark A.3.5.8 fails.
   - **Least upper bounds, comparable-rank marks, and join-semilattices.** Without needing
     `EnrichedInvertibility`, `F.localizedCocone i ψ` is a homotopy colimit whenever each `U(w)`
     has a least element (`isHomotopyColimit_localizedCocone_of_isLeast`), in particular for
     comparable-rank marks in either direction (`isHomotopyColimit_localizedCocone_of_comparable`)
     and for arbitrary cross-rank marks over any join-semilattice `SemilatticeSup A`
     (`isHomotopyColimit_localizedCocone_of_semilatticeSup`, including all linear orders).
3. **Substantive formal refutation of Proposition A.3.5.10 (intended localized target `C[W⁻¹]`).**
   - Over the discrete 2-element poset `TwoRank`, `colimMap` preserves all pointwise weak
     equivalences in `Cat_V` (`weakEquivalence_colimMap_twoRank`).
   - Consequently, for every homotopically nontrivial monoidal model category `V` admitting a
     morphism `z : 𝟙_ V ⟶ ⊥_ V`, on `twoObjCat V` with `crossRankMark z`, for *every*
     Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~`, `localizedCocone` fails to be a
     homotopy colimit (`not_isHomotopyColimit_localizedCocone_crossRank`).
   - Over the nontrivial excellent model category `V = ModuleCat R` (`[Nontrivial R]`, e.g.
     `R = ℤ`) with the trivial model structure (`isExcellentModelCategory_moduleCat`), a
     Notation A.3.5.1 factorization and a projectively cofibrant replacement of `χ_W` both exist,
     `expandedLocalizedCocone` IS a homotopy colimit (with point `≅ twoObjCat V`), while for
     *every* Notation A.3.5.1 factorization and *every* projectively cofibrant replacement `Q`
     of `χ_W`, `localizedCocone` is not a homotopy colimit AND `colimit Q.diagram` is not even
     isomorphic to `C[W⁻¹]` in `HoEnrichedCat V` (`refute_proposition_A_3_5_10_moduleCat`).
4. **Refutation of the literal printed unlocalized target `C` (`UnlocalizedTargetCounterexample`).**
   Even over the one-element poset `PUnit` with `C = [1]_V` and `ψ _ = 𝟙 [1]_V` (where
   `localizedCocone` IS a homotopy colimit), for any homotopically nontrivial `V` and any
   Notation A.3.5.1 factorization, `C` is not even isomorphic to `hocolim χ_W` in
   `HoEnrichedCat V` (`isEmpty_hoIso_walkingArrow_hocolim`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

/-! ### Part 1: Homotopy-category equivalences and surjective reindexing invariance -/

section HoEquivalence

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

include hW in
/-- An isomorphism in `HoEnrichedCat V` induces an equivalence of enriched homotopy categories. -/
theorem equivalence_enrichedHo_of_hoIso {C D : EnrichedCat.{w, u, w} V}
    (e : (toHoEnrichedCat V).obj C ≅ (toHoEnrichedCat V).obj D) :
    Nonempty (enrichedHo C ≌ enrichedHo D) := by
  let F := inducedHoFunctor hW e.hom
  let G := inducedHoFunctor hW e.inv
  obtain ⟨c₁⟩ := inducedHoFunctor_comp hW e.hom e.inv
  obtain ⟨c₂⟩ := inducedHoFunctor_comp hW e.inv e.hom
  obtain ⟨m₁⟩ := inducedHoFunctor_map hW (𝟙 C)
  obtain ⟨m₂⟩ := inducedHoFunctor_map hW (𝟙 D)
  have h₁ : e.hom ≫ e.inv = (toHoEnrichedCat V).map (𝟙 C) := by
    rw [e.hom_inv_id, CategoryTheory.Functor.map_id]
  have h₂ : e.inv ≫ e.hom = (toHoEnrichedCat V).map (𝟙 D) := by
    rw [e.inv_hom_id, CategoryTheory.Functor.map_id]
  let idC : forgetHo (𝟙 C) ≅ 𝟭 (enrichedHo C) := eqToIso (forgetHo_id C)
  let idD : forgetHo (𝟙 D) ≅ 𝟭 (enrichedHo D) := eqToIso (forgetHo_id D)
  let uIso : 𝟭 (enrichedHo C) ≅ F ⋙ G :=
    idC.symm ≪≫ m₁.symm ≪≫ eqToIso (by rw [h₁]) ≪≫ c₁
  let counitIso : G ⋙ F ≅ 𝟭 (enrichedHo D) :=
    c₂.symm ≪≫ eqToIso (by rw [h₂]) ≪≫ m₂ ≪≫ idD
  exact ⟨CategoryTheory.Equivalence.mk F G uIso counitIso⟩

end HoEquivalence

section SurjectiveReindex

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w, u, w} V)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w, u, w} V)]

/-- A bijection of families on the same enriched category induces an isomorphism of
localizations. -/
def enrichedLocalizationIsoOfEquiv
    {E C : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    {W₁ W₂ : Type w} (ψ₁ : W₁ → (walkingArrow (𝟙_ V) ⟶ C))
    (ψ₂ : W₂ → (walkingArrow (𝟙_ V) ⟶ C))
    (e : W₁ ≃ W₂) (h : ∀ w, ψ₂ (e w) = ψ₁ w) :
    enrichedLocalization i ψ₁ ≅ enrichedLocalization i ψ₂ where
  hom := enrichedLocalizationReindex ψ₂ e h
  inv := enrichedLocalizationReindex ψ₁ e.symm fun w ↦ by
    have := h (e.symm w)
    rw [e.apply_symm_apply] at this
    exact this.symm
  hom_inv_id := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_reindex, Category.comp_id]
    · rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_reindex,
        e.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_reindex, Category.comp_id]
    · rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_reindex,
        e.apply_symm_apply, Category.comp_id]

/-- **Surjective reindexing invariance of enriched localization.**
If `r : W' → W` is surjective with `ψ ∘ r = ψ'`, then the canonical reindexing map
`C[W'⁻¹] ⟶ C[W⁻¹]` is a weak equivalence. -/
theorem weakEquivalence_enrichedLocalizationReindex_of_surjective
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w, u, w} V))
    (hInvert : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e]
    {W W' : Type w} (ψ' : W' → (walkingArrow (𝟙_ V) ⟶ C))
    (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
    (r : W' → W) (hr : ∀ w', ψ (r w') = ψ' w') (hsurj : Function.Surjective r) :
    WeakEquivalence (enrichedLocalizationReindex (i := i) (ψ := ψ') ψ r hr) := by
  classical
  let s : W → W' := Function.surjInv hsurj
  have hrs : ∀ w, r (s w) = w := Function.surjInv_eq hsurj
  have hs_inj : Function.Injective s := Function.LeftInverse.injective hrs
  have hs_compat : ∀ w, ψ' (s w) = ψ w := fun w ↦ (hr (s w)).symm.trans (by rw [hrs w])
  let S : Type w := {w' : W' // ∀ w, s w ≠ w'}
  let toW' : W ⊕ S → W' := Sum.elim s Subtype.val
  let fromW' : W' → W ⊕ S := fun w' ↦
    if h : ∃ w, s w = w' then Sum.inl h.choose else Sum.inr ⟨w', fun w hw ↦ h ⟨w, hw⟩⟩
  let eW : W ⊕ S ≃ W' :=
    { toFun := toW'
      invFun := fromW'
      left_inv := by
        rintro (w | ⟨w', hw'⟩)
        · dsimp only [toW', fromW', Sum.elim_inl]
          have h : ∃ w₀, s w₀ = s w := ⟨w, rfl⟩
          rw [dite_eq_left h]
          exact congrArg Sum.inl (hs_inj h.choose_spec)
        · dsimp only [toW', fromW', Sum.elim_inr]
          have h : ¬ ∃ w₀, s w₀ = w' := fun ⟨w₀, hw₀⟩ ↦ hw' w₀ hw₀
          rw [dite_eq_right h]
      right_inv := by
        intro w'
        dsimp only [toW', fromW']
        split_ifs with h
        · exact h.choose_spec
        · rfl }
  let ψS : S → (walkingArrow (𝟙_ V) ⟶ C) := fun x ↦ ψ' x.1
  have heW_compat : ∀ x : W ⊕ S, ψ' (eW x) = Sum.elim ψ ψS x := by
    rintro (w | x)
    · exact hs_compat w
    · rfl
  let j := toEnrichedLocalization i ψ
  have hwS : WeakEquivalence (toEnrichedLocalization i fun x : S ↦ ψS x ≫ j) :=
    (weakEquivalence_toEnrichedLocalization_iff i _ hW hProper hInvert e he).2 fun x ↦ by
      have hx : ψS x = ψ (r x.1) := (hr x.1).symm
      rw [hx]
      exact isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he (r x.1)
  let pSum := isPushout_enrichedLocalization_sum i ψ ψS
  let pMap := (isPushout_enrichedLocalizationMap i ψS j).flip
  have hinl_eq :
      (toEnrichedLocalization i fun x : S ↦ ψS x ≫ j) ≫ (pMap.isoIsPushout _ _ pSum).hom =
        enrichedLocalizationReindex (i := i) (ψ := ψ) (Sum.elim ψ ψS) Sum.inl (Sum.elim_inl ψ ψS) :=
    pMap.inl_isoIsPushout_hom _ _ pSum
  have hinl_we :
      WeakEquivalence
        (enrichedLocalizationReindex (i := i) (ψ := ψ) (Sum.elim ψ ψS) Sum.inl
          (Sum.elim_inl ψ ψS)) := by
    rw [← hinl_eq]
    infer_instance
  let isoW := enrichedLocalizationIsoOfEquiv i (Sum.elim ψ ψS) ψ' eW heW_compat
  let σ : enrichedLocalization i ψ ⟶ enrichedLocalization i ψ' :=
    enrichedLocalizationReindex ψ' s hs_compat
  have hσ_eq :
      enrichedLocalizationReindex (i := i) (ψ := ψ) (Sum.elim ψ ψS) Sum.inl (Sum.elim_inl ψ ψS) ≫
        isoW.hom = σ := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · dsimp only [isoW, enrichedLocalizationIsoOfEquiv, σ]
      rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_reindex,
        toEnrichedLocalization_reindex]
    · dsimp only [isoW, enrichedLocalizationIsoOfEquiv, σ]
      rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_reindex,
        enrichedLocalizationCell_reindex]
      rfl
  have hσ_we : WeakEquivalence σ := by
    rw [← hσ_eq]
    infer_instance
  have hcomp : σ ≫ enrichedLocalizationReindex (i := i) (ψ := ψ') ψ r hr =
      𝟙 (enrichedLocalization i ψ) := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · dsimp only [σ]
      rw [toEnrichedLocalization_reindex_assoc, toEnrichedLocalization_reindex, Category.comp_id]
    · dsimp only [σ]
      rw [enrichedLocalizationCell_reindex_assoc, enrichedLocalizationCell_reindex, hrs w,
        Category.comp_id]
  exact weakEquivalence_of_precomp_of_fac hcomp

end SurjectiveReindex

/-! ### Part 2: Sharp positive strengthenings of HTT Proposition A.3.5.10 -/

namespace EnrichedFiltration

section ComponentLeast

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- Every connected component of `U(w) = {a : A // F.MemStage ψ a w}` has a least element.
This holds vacuously whenever `U(w)` is empty, whenever `U(w)` has a global least element
(including comparable-rank marks and arbitrary marks on a join-semilattice), and also for
disconnected upper-bound sets whose components are principal (such as the bowtie poset). -/
def HasComponentLeast : Prop :=
  ∀ (w : W) (c : CategoryTheory.ConnectedComponents (F.StageUpperBounds ψ w)),
    ∃ a₀ : F.StageUpperBounds ψ w,
      CategoryTheory.ConnectedComponents.mk a₀ = c ∧
      ∀ a : F.StageUpperBounds ψ w,
        CategoryTheory.ConnectedComponents.mk a = c → a₀.1 ≤ a.1

variable {F ψ}

/-- If every `U(w)` has a least element, then `F.HasComponentLeast ψ`. -/
theorem hasComponentLeast_of_isLeast
    (h : ∀ w : W, ∃ a₀ : A, IsLeast {a : A | F.MemStage ψ a w} a₀) :
    F.HasComponentLeast ψ := by
  intro w c
  obtain ⟨a₀, ha₀_mem, ha₀_le⟩ := h w
  let x₀ : F.StageUpperBounds ψ w := ⟨a₀, ha₀_mem⟩
  refine ⟨x₀, ?_, fun a _ ↦ ha₀_le a.2⟩
  refine Quotient.inductionOn' c fun a ↦ ?_
  exact Quotient.sound (Zigzag.of_hom (homOfLE (x := x₀) (y := a) (ha₀_le a.2)))

/-- If every `U(w)` has a least element, then every `U(w)` is connected. -/
theorem isConnected_stageUpperBounds_of_isLeast
    (h : ∀ w : W, ∃ a₀ : A, IsLeast {a : A | F.MemStage ψ a w} a₀) (w : W) :
    IsConnected (F.StageUpperBounds ψ w) := by
  obtain ⟨a₀, ha₀_mem, ha₀_le⟩ := h w
  let x₀ : F.StageUpperBounds ψ w := ⟨a₀, ha₀_mem⟩
  have : Nonempty (F.StageUpperBounds ψ w) := ⟨x₀⟩
  refine zigzag_isConnected fun a b ↦ ?_
  exact (Zigzag.of_inv (homOfLE (x := x₀) (y := a) (ha₀_le a.2))).trans
    (Zigzag.of_hom (homOfLE (x := x₀) (y := b) (ha₀_le b.2)))

/-- Comparable-rank marks (in either direction) have a least element in `U(w)`. -/
theorem exists_isLeast_of_comparable
    (hcomp : ∀ w : W,
      F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget) ∨
      F.rank ((ψ w).obj arrowTarget) ≤ F.rank ((ψ w).obj arrowSource)) (w : W) :
    ∃ a₀ : A, IsLeast {a : A | F.MemStage ψ a w} a₀ := by
  rcases hcomp w with hst | hts
  · refine ⟨F.rank ((ψ w).obj arrowTarget), fun x ↦ ?_, fun a ha ↦ ha arrowTarget⟩
    change WalkingArrow.Obj (𝟙_ V) at x
    cases x
    exacts [hst, le_rfl]
  · refine ⟨F.rank ((ψ w).obj arrowSource), fun x ↦ ?_, fun a ha ↦ ha arrowSource⟩
    change WalkingArrow.Obj (𝟙_ V) at x
    cases x
    exacts [le_rfl, hts]

/-- On a join-semilattice `A`, every mark `ψ w` (even cross-rank!) has a least stage upper
bound `r(src) ⊔ r(tgt)`. -/
theorem exists_isLeast_of_semilatticeSup {A : Type w} [SemilatticeSup A]
    {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) (w : W) :
    ∃ a₀ : A, IsLeast {a : A | F.MemStage ψ a w} a₀ := by
  refine ⟨F.rank ((ψ w).obj arrowSource) ⊔ F.rank ((ψ w).obj arrowTarget), fun x ↦ ?_,
    fun a ha ↦ sup_le (ha arrowSource) (ha arrowTarget)⟩
  change WalkingArrow.Obj (𝟙_ V) at x
  cases x
  exacts [le_sup_left, le_sup_right]

end ComponentLeast

section ProjectiveCofibrancy

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w, u, w} V)]
  [ModelCategory (EnrichedCat.{w, u, w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
  {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E) [Cofibration i]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

attribute [local instance] EnrichedCoproducts.hasCoproducts

/-- **Generalized projective cofibrancy of `χ_W` (HTT Proposition A.3.5.10).**
Whenever every connected component of `U(w) = {a : A // F.MemStage ψ a w}` has a least
element, `F.localizedStageFunctor i ψ` is projectively cofibrant if `F.stageFunctor` is. -/
theorem isProjectivelyCofibrant_localizedStageFunctor_of_componentLeast
    (hleast : F.HasComponentLeast ψ)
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
  let ini := Functor.isInitialConst A (initialIsInitial (C := EnrichedCat.{w, u, w} V))
  have sq0 : CommSq (ini.to X) (ini.to F.stageFunctor) p (τ ≫ bot) := ⟨ini.hom_ext _ _⟩
  let l0 := sq0.lift
  have hl0 : l0 ≫ p = τ ≫ bot := sq0.fac_right
  let t (q : F.StageMarkComponent ψ) : F.StageUpperBounds ψ q.1 :=
    (hleast q.1 q.2).choose
  have ht_mk (q : F.StageMarkComponent ψ) :
      CategoryTheory.ConnectedComponents.mk (t q) = q.2 :=
    (hleast q.1 q.2).choose_spec.1
  have ht_le (q : F.StageMarkComponent ψ) (a : F.StageUpperBounds ψ q.1)
      (ha : CategoryTheory.ConnectedComponents.mk a = q.2) :
      (t q).1 ≤ a.1 :=
    (hleast q.1 q.2).choose_spec.2 a ha
  have key (q : F.StageMarkComponent ψ) : ∃ l : E ⟶ X.obj (t q).1,
      i ≫ l = F.stageFamily ψ (t q).1 ⟨q.1, (t q).2⟩ ≫ l0.app (t q).1 ∧
        l ≫ p.app (t q).1 =
          enrichedLocalizationCell i _ ⟨q.1, (t q).2⟩ ≫ bot.app (t q).1 := by
    have := hp' (t q).1
    have := hw' (t q).1
    have sq : CommSq (F.stageFamily ψ (t q).1 ⟨q.1, (t q).2⟩ ≫ l0.app (t q).1) i
        (p.app (t q).1)
        (enrichedLocalizationCell i _ ⟨q.1, (t q).2⟩ ≫ bot.app (t q).1) := ⟨by
      have h1 := congrArg (fun φ ↦ NatTrans.app φ (t q).1) hl0
      simp only [NatTrans.comp_app] at h1
      erw [Category.assoc, h1, enrichedLocalizationCell_condition_assoc]
      rfl⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose lam hlam₁ hlam₂ using key
  let compOf (a : A) (w : {w : W // F.MemStage ψ a w}) : F.StageMarkComponent ψ :=
    ⟨w.1, CategoryTheory.ConnectedComponents.mk (⟨a, w.2⟩ : F.StageUpperBounds ψ w.1)⟩
  have hle_comp (a : A) (w : {w : W // F.MemStage ψ a w}) :
      (t (compOf a w)).1 ≤ a :=
    ht_le (compOf a w) ⟨a, w.2⟩ rfl
  let lapp (a : A) : (F.localizedStageFunctor i ψ).obj a ⟶ X.obj a :=
    enrichedLocalizationDesc (l0.app a)
      (fun w ↦ lam (compOf a w) ≫ X.map (homOfLE (hle_comp a w))) fun w ↦ by
        erw [reassoc_of% (hlam₁ (compOf a w)), Category.assoc, ← l0.naturality, stageFunctor_map,
          stageFamily_stageInclusion_assoc]
  have lapp_to (a : A) : toEnrichedLocalization i _ ≫ lapp a = l0.app a :=
    toEnrichedLocalization_desc _ _ _
  have lapp_cell (a : A) (w : {w : W // F.MemStage ψ a w}) :
      enrichedLocalizationCell i _ w ≫ lapp a =
        lam (compOf a w) ≫ X.map (homOfLE (hle_comp a w)) :=
    enrichedLocalizationCell_desc _ _ _ w
  let l : F.localizedStageFunctor i ψ ⟶ X :=
    { app := lapp
      naturality a b f := by
        refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
        · change toEnrichedLocalization i (F.stageFamily ψ a) ≫
              F.localizedStageMap i ψ f.le ≫ lapp b =
            toEnrichedLocalization i (F.stageFamily ψ a) ≫ lapp a ≫ X.map f
          rw [toEnrichedLocalization_localizedStageMap_assoc, lapp_to,
            ← Category.assoc (toEnrichedLocalization i _), lapp_to]
          exact l0.naturality f
        · change enrichedLocalizationCell i (F.stageFamily ψ a) w ≫
              F.localizedStageMap i ψ f.le ≫ lapp b =
            enrichedLocalizationCell i (F.stageFamily ψ a) w ≫ lapp a ≫ X.map f
          rw [enrichedLocalizationCell_localizedStageMap_assoc, lapp_cell,
            ← Category.assoc (enrichedLocalizationCell i _ w), lapp_cell, Category.assoc,
            ← X.map_comp]
          have hq : compOf a w = compOf b ⟨w.1, w.2.mono f.le⟩ := by
            dsimp only [compOf]
            exact congrArg (Sigma.mk w.1)
              (Quotient.sound (Zigzag.of_hom (homOfLE f.le)))
          have htrans : ∀ (q₁ q₂ : F.StageMarkComponent ψ) (hq : q₁ = q₂)
              (h₁ : (t q₁).1 ≤ b) (h₂ : (t q₂).1 ≤ b),
              lam q₁ ≫ X.map (homOfLE h₁) = lam q₂ ≫ X.map (homOfLE h₂) := by
            rintro q _ rfl _ _
            rfl
          exact htrans _ _ hq.symm _ _ }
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
      hlam₂ (compOf a w)]
    erw [Category.assoc, ← bot.naturality, localizedStageFunctor_map,
      enrichedLocalizationCell_localizedStageMap_assoc]

end ProjectiveCofibrancy

section PositiveHomotopyColimits

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w, u, w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} {F : EnrichedFiltration A C}

omit [HasInitial V] in
/-- **HTT Proposition A.3.5.10 for the empty family / unlocalized target `C`.**
Given a Lemma A.3.5.9 cofibrant resolution `R`, `F.stageCocone` exhibits the unlocalized
category `C` as a homotopy colimit of its diagram of stages `a ↦ C≤a`. -/
theorem CofibrantResolution.isHomotopyColimit_stageCocone
    (R : F.CofibrantResolution)
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)] :
    IsHomotopyColimit F.stageCocone := by
  let trans : R.filtration.stageFunctor ⟶ F.stageFunctor :=
    { app := R.stageMap
      naturality _ _ f := R.stageInclusion_stageMap f.le }
  let Q : ProjectiveCofibrantReplacement F.stageFunctor :=
    { diagram := R.filtration.stageFunctor
      hom := trans
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun a ↦
        R.weakEquivalence_stageMap hW a
      cofibrant := R.cofibrant }
  let hc := R.filtration.isColimitStageCocone
  have h : Q.comparison F.stageCocone =
      (colimit.isoColimitCocone ⟨_, hc⟩).hom ≫ R.hom := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [ProjectiveCofibrantReplacement.ι_comparison, colimit.isoColimitCocone_ι_hom_assoc]
    exact R.stageMap_stageι a
  refine ⟨Q, ?_⟩
  rw [h]
  have h₂ : WeakEquivalence R.hom := R.weakEquivalence_hom hW
  have h₁ : WeakEquivalence (colimit.isoColimitCocone ⟨_, hc⟩).hom := inferInstance
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ h₁.mem h₂.mem)

omit [HasInitial V] in
/-- **HTT Proposition A.3.5.10 for the empty family / unlocalized target `C`**, assuming
Lemma A.3.5.9. -/
theorem isHomotopyColimit_stageCocone
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]
    (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit F.stageCocone := by
  obtain ⟨R⟩ := h F
  exact R.isHomotopyColimit_stageCocone hW

variable (R : F.CofibrantResolution) [IsCofibrant (𝟙_ V)]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- The order isomorphism `U'(w) ≃o U(w)` between stage upper bounds of a lifted family and
the original family. -/
def CofibrantResolution.stageUpperBoundsEquiv (w : W) :
    R.filtration.StageUpperBounds (R.liftFamily ψ) w ≃ F.StageUpperBounds ψ w :=
  Equiv.subtypeEquivRight fun a ↦ R.memStage_liftFamily_iff ψ a w

omit [(weakEquivalences V).IsMonoidal] in
theorem CofibrantResolution.zigzag_stageUpperBounds_iff (w : W)
    {a b : R.filtration.StageUpperBounds (R.liftFamily ψ) w} :
    Zigzag a b ↔
      Zigzag (R.stageUpperBoundsEquiv ψ w a) (R.stageUpperBoundsEquiv ψ w b) := by
  constructor
  · intro hz
    induction hz with
    | refl => exact Zigzag.refl _
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
      · exact Zigzag.of_hom (homOfLE h.le)
      · exact Zigzag.of_inv (homOfLE h.le)
  · intro hz
    have hback : ∀ {x y : F.StageUpperBounds ψ w}, Zigzag x y →
        Zigzag ((R.stageUpperBoundsEquiv ψ w).symm x)
          ((R.stageUpperBoundsEquiv ψ w).symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Zigzag.refl _
      | tail _ hstep ih =>
        refine ih.trans ?_
        rcases hstep with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
        · exact Zigzag.of_hom (homOfLE h.le)
        · exact Zigzag.of_inv (homOfLE h.le)
    simpa only [Equiv.symm_apply_apply] using hback hz

/-- The bijection `π_0(U'(w)) ≃ π_0(U(w))` induced by lifting a family along a cofibrant
resolution. -/
def CofibrantResolution.stageUpperBoundsComponentsEquiv (w : W) :
    CategoryTheory.ConnectedComponents (R.filtration.StageUpperBounds (R.liftFamily ψ) w) ≃
      CategoryTheory.ConnectedComponents (F.StageUpperBounds ψ w) where
  toFun c := Quotient.liftOn' c
    (fun a ↦ CategoryTheory.ConnectedComponents.mk (R.stageUpperBoundsEquiv ψ w a))
    fun _ _ h ↦ Quotient.sound ((R.zigzag_stageUpperBounds_iff ψ w).1 h)
  invFun c := Quotient.liftOn' c
    (fun a ↦ CategoryTheory.ConnectedComponents.mk ((R.stageUpperBoundsEquiv ψ w).symm a))
    fun x y h ↦ Quotient.sound ((R.zigzag_stageUpperBounds_iff ψ w).2 (by
      have h' : Zigzag x y := h
      simpa only [Equiv.apply_symm_apply] using h'))
  left_inv c := Quotient.inductionOn' c fun a ↦ by
    change CategoryTheory.ConnectedComponents.mk
      ((R.stageUpperBoundsEquiv ψ w).symm (R.stageUpperBoundsEquiv ψ w a)) =
      CategoryTheory.ConnectedComponents.mk a
    rw [Equiv.symm_apply_apply]
  right_inv c := Quotient.inductionOn' c fun a ↦ by
    change CategoryTheory.ConnectedComponents.mk
      (R.stageUpperBoundsEquiv ψ w ((R.stageUpperBoundsEquiv ψ w).symm a)) =
      CategoryTheory.ConnectedComponents.mk a
    rw [Equiv.apply_symm_apply]

/-- The bijection `∑_w π_0(U'(w)) ≃ ∑_w π_0(U(w))`. -/
def CofibrantResolution.stageMarkComponentEquiv :
    R.filtration.StageMarkComponent (R.liftFamily ψ) ≃ F.StageMarkComponent ψ :=
  Equiv.sigmaCongrRight fun w ↦ R.stageUpperBoundsComponentsEquiv ψ w

omit [(weakEquivalences V).IsMonoidal] in
theorem CofibrantResolution.hasComponentLeast_liftFamily
    (hleast : F.HasComponentLeast ψ) :
    R.filtration.HasComponentLeast (R.liftFamily ψ) := by
  intro w c
  let c' := R.stageUpperBoundsComponentsEquiv ψ w c
  obtain ⟨a₀, ha₀_mk, ha₀_le⟩ := hleast w c'
  refine ⟨(R.stageUpperBoundsEquiv ψ w).symm a₀, ?_, ?_⟩
  · apply (R.stageUpperBoundsComponentsEquiv ψ w).injective
    change CategoryTheory.ConnectedComponents.mk
      (R.stageUpperBoundsEquiv ψ w ((R.stageUpperBoundsEquiv ψ w).symm a₀)) = c'
    rw [Equiv.apply_symm_apply]
    exact ha₀_mk
  · intro a ha
    have ha' : CategoryTheory.ConnectedComponents.mk (R.stageUpperBoundsEquiv ψ w a) = c' :=
      congrArg (R.stageUpperBoundsComponentsEquiv ψ w) ha
    exact ha₀_le (R.stageUpperBoundsEquiv ψ w a) ha'

variable [HasPushouts (EnrichedCat.{w, u, w} V)]
  {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)

/-- The map `C'[(∑_w π_0(U'(w)))⁻¹] ⟶ C[(∑_w π_0(U(w)))⁻¹]` induced by a cofibrant
resolution. -/
def CofibrantResolution.expandedLocalizationMap :
    enrichedLocalization i (R.filtration.expandedFamily (R.liftFamily ψ)) ⟶
      enrichedLocalization i (F.expandedFamily ψ) :=
  enrichedLocalizationEquivMap i _ _ R.hom (R.stageMarkComponentEquiv ψ) fun p ↦
    R.liftFamily_hom ψ p.1

omit [(weakEquivalences V).IsMonoidal] in
theorem CofibrantResolution.expandedLocalizedStageLeg_expandedLocalizationMap (a : A) :
    R.filtration.expandedLocalizedStageLeg i (R.liftFamily ψ) a ≫
        R.expandedLocalizationMap ψ i =
      R.localizedStageMap ψ i a ≫ F.expandedLocalizedStageLeg i ψ a := by
  refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
  · erw [toEnrichedLocalization_expandedLocalizedStageLeg_assoc,
      CofibrantResolution.expandedLocalizationMap, toEnrichedLocalization_equivMap,
      CofibrantResolution.localizedStageMap, toEnrichedLocalization_equivMap_assoc,
      toEnrichedLocalization_expandedLocalizedStageLeg, CofibrantResolution.stageMap_stageι_assoc]
  · erw [enrichedLocalizationCell_expandedLocalizedStageLeg_assoc,
      CofibrantResolution.expandedLocalizationMap, enrichedLocalizationCell_equivMap,
      CofibrantResolution.localizedStageMap, enrichedLocalizationCell_equivMap_assoc,
      enrichedLocalizationCell_expandedLocalizedStageLeg]
    rfl

variable (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w, u, w} V)) [Cofibration i]

include hW hProper in
/-- The projectively cofibrant replacement `χ_{W'} ⟶ χ_W` under `HasComponentLeast`. -/
def CofibrantResolution.replacementOfComponentLeast
    (hleast : F.HasComponentLeast ψ) :
    ProjectiveCofibrantReplacement (F.localizedStageFunctor i ψ) where
  diagram := R.filtration.localizedStageFunctor i (R.liftFamily ψ)
  hom := R.localizedStageTrans ψ i
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun a ↦ by
    have := R.weakEquivalence_stageMap hW a
    exact weakEquivalence_enrichedLocalizationEquivMap i _ _ _ _ (R.stageFamily_stageMap ψ a)
      hProper
  cofibrant := isProjectivelyCofibrant_localizedStageFunctor_of_componentLeast
    R.filtration i (R.liftFamily ψ) (R.hasComponentLeast_liftFamily ψ hleast) R.cofibrant

variable [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]

include R hW hProper in
/-- **Exact homotopy colimit of `χ_W` under `HasComponentLeast`.**
Whenever every connected component of `U(w)` has a least element, the unconditional colimit
cocone `F.expandedLocalizedCocone i ψ : χ_W ⟶ C[(∑_w π_0(U(w)))⁻¹]` is a homotopy colimit. -/
theorem CofibrantResolution.isHomotopyColimit_expandedLocalizedCocone_of_componentLeast
    (hleast : F.HasComponentLeast ψ) :
    IsHomotopyColimit (F.expandedLocalizedCocone i ψ) := by
  let Q := R.replacementOfComponentLeast ψ i hW hProper hleast
  let hc := R.filtration.isColimitExpandedLocalizedCocone i (R.liftFamily ψ)
  have h : Q.comparison (F.expandedLocalizedCocone i ψ) =
      (colimit.isoColimitCocone ⟨_, hc⟩).hom ≫ R.expandedLocalizationMap ψ i := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [ProjectiveCofibrantReplacement.ι_comparison, colimit.isoColimitCocone_ι_hom_assoc]
    exact (R.expandedLocalizedStageLeg_expandedLocalizationMap ψ i a).symm
  refine ⟨Q, ?_⟩
  rw [h]
  have := R.weakEquivalence_hom hW
  have h₂ : WeakEquivalence (R.expandedLocalizationMap ψ i) :=
    weakEquivalence_enrichedLocalizationEquivMap i _ _ _ _
      (fun p ↦ R.liftFamily_hom ψ p.1) hProper
  have h₁ : WeakEquivalence (colimit.isoColimitCocone ⟨_, hc⟩).hom := inferInstance
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ h₁.mem h₂.mem)

include hW hProper in
/-- **HTT Proposition A.3.5.10 for the exact colimit cocone `expandedLocalizedCocone`**,
assuming Lemma A.3.5.9 and `HasComponentLeast`. -/
theorem isHomotopyColimit_expandedLocalizedCocone_of_componentLeast
    (hleast : F.HasComponentLeast ψ) (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.expandedLocalizedCocone i ψ) := by
  obtain ⟨R⟩ := h F
  exact R.isHomotopyColimit_expandedLocalizedCocone_of_componentLeast ψ i hW hProper hleast

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] [IsCofibrant (𝟙_ V)] [Cofibration i] in
/-- If `expandedLocalizedCocone` is a homotopy colimit and `expandedToLocalized` is a weak
equivalence, then `localizedCocone` is a homotopy colimit. -/
theorem isHomotopyColimit_localizedCocone_of_expanded
    (hexp : IsHomotopyColimit (F.expandedLocalizedCocone i ψ))
    (hwe : WeakEquivalence (F.expandedToLocalized i ψ)) :
    IsHomotopyColimit (F.localizedCocone i ψ) := by
  obtain ⟨Q, hQ⟩ := hexp
  have hcomp : Q.comparison (F.localizedCocone i ψ) =
      Q.comparison (F.expandedLocalizedCocone i ψ) ≫ F.expandedToLocalized i ψ := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [Q.ι_comparison, Q.ι_comparison_assoc]
    exact congrArg (Q.hom.app a ≫ ·) (F.expandedLocalizedStageLeg_expandedToLocalized i ψ a).symm
  refine ⟨Q, ?_⟩
  rw [hcomp]
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ hQ.mem hwe.mem)

include hW hProper in
/-- **HTT Proposition A.3.5.10 for covered component-least marks (even disconnected `U(w)`!).**
Whenever every connected component of `U(w)` has a least element and every mark lies in at
least one stage, `F.localizedCocone i ψ` is a homotopy colimit for every Notation A.3.5.1
factorization `[1]_V ⟶ E ⟶ [1]_V~`. Notably, this holds on posets such as the bowtie poset
where `U(w)` is disconnected and the strict colimit assertion of Remark A.3.5.8 fails. -/
theorem isHomotopyColimit_localizedCocone_of_componentLeast_covered
    (hInvert : EnrichedInvertibility (V := V))
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e]
    (hleast : F.HasComponentLeast ψ)
    (hcov : ∀ w : W, ∃ a : A, F.MemStage ψ a w)
    (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.localizedCocone i ψ) := by
  have hsurj : Function.Surjective (Sigma.fst : F.StageMarkComponent ψ → W) := fun w ↦ by
    obtain ⟨a, ha⟩ := hcov w
    exact ⟨⟨w, CategoryTheory.ConnectedComponents.mk ⟨a, ha⟩⟩, rfl⟩
  have hwe : WeakEquivalence (F.expandedToLocalized i ψ) :=
    weakEquivalence_enrichedLocalizationReindex_of_surjective hW hProper hInvert i e he
      (F.expandedFamily ψ) ψ Sigma.fst (fun _ ↦ rfl) hsurj
  exact isHomotopyColimit_localizedCocone_of_expanded ψ i
    (isHomotopyColimit_expandedLocalizedCocone_of_componentLeast ψ i hW hProper hleast h) hwe

include hW hProper in
/-- **HTT Proposition A.3.5.10 whenever every `U(w)` has a least element.**
No `EnrichedInvertibility` or factorization `e : E ⟶ [1]_V~` is needed, because
`expandedToLocalized` is already an isomorphism. -/
theorem isHomotopyColimit_localizedCocone_of_isLeast
    (hleast : ∀ w : W, ∃ a₀ : A, IsLeast {a : A | F.MemStage ψ a w} a₀)
    (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.localizedCocone i ψ) := by
  have : IsIso (F.expandedToLocalized i ψ) :=
    F.isIso_expandedToLocalized_of_connected i ψ
      (isConnected_stageUpperBounds_of_isLeast hleast)
  exact isHomotopyColimit_localizedCocone_of_expanded ψ i
    (isHomotopyColimit_expandedLocalizedCocone_of_componentLeast ψ i hW hProper
      (hasComponentLeast_of_isLeast hleast) h) inferInstance

include hW hProper in
/-- **HTT Proposition A.3.5.10 for comparable-rank marks** (either `r(src) ≤ r(tgt)` or
`r(tgt) ≤ r(src)` for each mark). Strictly generalizes `isHomotopyColimit_localizedCocone`
to include reverse-rank marks over pointed bases such as `ModuleCat ℤ`. -/
theorem isHomotopyColimit_localizedCocone_of_comparable
    (hcomp : ∀ w : W,
      F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget) ∨
      F.rank ((ψ w).obj arrowTarget) ≤ F.rank ((ψ w).obj arrowSource))
    (h : CofibrantResolutionsExist V A) :
    IsHomotopyColimit (F.localizedCocone i ψ) :=
  isHomotopyColimit_localizedCocone_of_isLeast ψ i hW hProper
    (exists_isLeast_of_comparable hcomp) h

include hW hProper in
/-- **HTT Proposition A.3.5.10 for join-semilattices (in particular all linear orders).**
When `A` is a join-semilattice (`SemilatticeSup A`), `F.localizedCocone i ψ` is a homotopy
colimit for *every* family `ψ`, including arbitrary cross-rank marks over pointed bases. -/
theorem isHomotopyColimit_localizedCocone_of_semilatticeSup
    {B : Type w} [SemilatticeSup B] {D : EnrichedCat.{w, u, w} V} (FB : EnrichedFiltration B D)
    [HasColimitsOfShape B (EnrichedCat.{w, u, w} V)]
    (ψB : W → (walkingArrow (𝟙_ V) ⟶ D))
    (h : CofibrantResolutionsExist V B) :
    IsHomotopyColimit (FB.localizedCocone i ψB) :=
  isHomotopyColimit_localizedCocone_of_isLeast ψB i hW hProper
    (exists_isLeast_of_semilatticeSup FB ψB) h

end PositiveHomotopyColimits

end EnrichedFiltration

namespace FilteredResolution

section Strengthenings

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w, u, w} V)]
  [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w, w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hC : cofibrations (EnrichedCat.{w, u, w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w, w, u} S T i)))
  [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

include hI hC hW in
/-- HTT Proposition A.3.5.10 for the empty family / unlocalized target `C`, supplying the
cofibrant resolution of Lemma A.3.5.9 via `cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_stageCocone
    {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)] :
    IsHomotopyColimit F.stageCocone :=
  EnrichedFiltration.isHomotopyColimit_stageCocone hW (cofibrantResolutionsExist i hC hI)

variable [IsCofibrant (𝟙_ V)] [HasPushouts (EnrichedCat.{w, u, w} V)]
  {E : EnrichedCat.{w, u, w} V} (j : walkingArrow (𝟙_ V) ⟶ E) [Cofibration j]
  (hProper : IsLeftProper (EnrichedCat.{w, u, w} V))

include hI hC hW hProper in
/-- HTT Proposition A.3.5.10 for `expandedLocalizedCocone` under `HasComponentLeast`,
supplying Lemma A.3.5.9 via `cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_expandedLocalizedCocone_of_componentLeast
    {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
    (hleast : F.HasComponentLeast ψ) :
    IsHomotopyColimit (F.expandedLocalizedCocone j ψ) :=
  EnrichedFiltration.isHomotopyColimit_expandedLocalizedCocone_of_componentLeast ψ j hW hProper
    hleast (cofibrantResolutionsExist i hC hI)

include hI hC hW hProper in
/-- HTT Proposition A.3.5.10 for covered component-least marks, supplying Lemma A.3.5.9 via
`cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_localizedCocone_of_componentLeast_covered
    (hInvert : EnrichedInvertibility (V := V))
    (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e]
    {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
    (hleast : F.HasComponentLeast ψ) (hcov : ∀ w, ∃ a, F.MemStage ψ a w) :
    IsHomotopyColimit (F.localizedCocone j ψ) :=
  EnrichedFiltration.isHomotopyColimit_localizedCocone_of_componentLeast_covered ψ j hW hProper
    hInvert e he hleast hcov (cofibrantResolutionsExist i hC hI)

include hI hC hW hProper in
/-- HTT Proposition A.3.5.10 for comparable-rank marks, supplying Lemma A.3.5.9 via
`cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_localizedCocone_of_comparable
    {A : Type w} [PartialOrder A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
    (hcomp : ∀ w,
      F.rank ((ψ w).obj EnrichedFiltration.arrowSource) ≤
        F.rank ((ψ w).obj EnrichedFiltration.arrowTarget) ∨
      F.rank ((ψ w).obj EnrichedFiltration.arrowTarget) ≤
        F.rank ((ψ w).obj EnrichedFiltration.arrowSource)) :
    IsHomotopyColimit (F.localizedCocone j ψ) :=
  EnrichedFiltration.isHomotopyColimit_localizedCocone_of_comparable ψ j hW hProper hcomp
    (cofibrantResolutionsExist i hC hI)

include hI hC hW hProper in
/-- HTT Proposition A.3.5.10 for join-semilattices (`SemilatticeSup A`) and arbitrary marks,
supplying Lemma A.3.5.9 via `cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_localizedCocone_of_semilatticeSup
    {A : Type w} [SemilatticeSup A] {C : EnrichedCat.{w, u, w} V} (F : EnrichedFiltration A C)
    [HasColimitsOfShape A (EnrichedCat.{w, u, w} V)]
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    IsHomotopyColimit (F.localizedCocone j ψ) :=
  EnrichedFiltration.isHomotopyColimit_localizedCocone_of_semilatticeSup j hW hProper F ψ
    (cofibrantResolutionsExist i hC hI)

end Strengthenings

end FilteredResolution

/-! ### Part 3: Universal cross-rank refutation of HTT Proposition A.3.5.10 -/

namespace CrossRankCounterexample

section TwoRankColimit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- Over the discrete 2-element poset `TwoRank`, the explicit enriched coproduct forms a
colimit cocone for every diagram `D : TwoRank ⥤ EnrichedCat V`. -/
def twoRankCoprodCocone (D : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V) : Cocone D where
  pt := EnrichedCoproducts.obj D.obj
  ι :=
    { app := EnrichedCoproducts.ι D.obj
      naturality a b f := by
        have hab : a = b := f.le
        subst hab
        have hf : f = 𝟙 a := Subsingleton.elim _ _
        rw [hf, D.map_id, Category.id_comp]
        erw [Category.comp_id] }

/-- `twoRankCoprodCocone D` is a colimit cocone. -/
def isColimitTwoRankCoprodCocone (D : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V) :
    IsColimit (twoRankCoprodCocone D) where
  desc s := EnrichedCoproducts.desc D.obj s.ι.app
  fac s a := EnrichedCoproducts.ι_desc D.obj s.ι.app a
  uniq s _ hm := EnrichedCoproducts.hom_ext D.obj fun a ↦
    (hm a).trans (EnrichedCoproducts.ι_desc D.obj s.ι.app a).symm

/-- The induced functor between explicit coproducts for a natural transformation over
`TwoRank`. -/
def twoRankCoprodMap {D₁ D₂ : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V} (α : D₁ ⟶ D₂) :
    EnrichedCoproducts.obj D₁.obj ⟶ EnrichedCoproducts.obj D₂.obj :=
  EnrichedCoproducts.desc D₁.obj fun a ↦ α.app a ≫ EnrichedCoproducts.ι D₂.obj a

theorem ι_twoRankCoprodMap {D₁ D₂ : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V} (α : D₁ ⟶ D₂)
    (a : TwoRank.{w}) :
    EnrichedCoproducts.ι D₁.obj a ≫ twoRankCoprodMap α =
      α.app a ≫ EnrichedCoproducts.ι D₂.obj a :=
  EnrichedCoproducts.ι_desc D₁.obj _ a

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- A pointwise enriched weak equivalence over `TwoRank` induces an enriched weak equivalence
between the explicit coproducts. -/
theorem enrichedWeakEquivalences_twoRankCoprodMap
    {D₁ D₂ : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V} (α : D₁ ⟶ D₂)
    (hα : ∀ a, enrichedWeakEquivalences V (α.app a)) :
    enrichedWeakEquivalences V (twoRankCoprodMap α) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩
    by_cases hab : a = b
    · subst hab
      change WeakEquivalence (EnrichedCoproducts.descMap D₁.obj
        (fun a ↦ α.app a ≫ EnrichedCoproducts.ι D₂.obj a) ⟨a, x⟩ ⟨a, y⟩)
      rw [EnrichedCoproducts.descMap_same]
      have hmap : (α.app a ≫ EnrichedCoproducts.ι D₂.obj a).map x y =
          (α.app a).map x y ≫ (EnrichedCoproducts.ι D₂.obj a).map _ _ := rfl
      rw [hmap]
      have h1 : WeakEquivalence (eqToHom (EnrichedCoproducts.hom_same D₁.obj a x y)) :=
        inferInstance
      have h2 : WeakEquivalence ((α.app a).map x y) := (hα a).1 x y
      have h3 : WeakEquivalence
          ((EnrichedCoproducts.ι D₂.obj a).map ((α.app a).obj x) ((α.app a).obj y)) := by
        change WeakEquivalence (eqToHom (EnrichedCoproducts.hom_same D₂.obj a _ _).symm)
        infer_instance
      exact (weakEquivalence_iff _).2
        ((weakEquivalences V).comp_mem _ _ h1.mem ((weakEquivalences V).comp_mem _ _ h2.mem h3.mem))
    · change WeakEquivalence (EnrichedCoproducts.descMap D₁.obj
        (fun a ↦ α.app a ≫ EnrichedCoproducts.ι D₂.obj a) ⟨a, x⟩ ⟨b, y⟩)
      have hsrc : IsInitial (EnrichedCoproducts.hom D₁.obj ⟨a, x⟩ ⟨b, y⟩) :=
        EnrichedCoproducts.homInitial D₁.obj x y hab
      have htgt : IsInitial (EnrichedCoproducts.hom D₂.obj
          ⟨a, (α.app a).obj x⟩ ⟨b, (α.app b).obj y⟩) :=
        EnrichedCoproducts.homInitial D₂.obj _ _ hab
      have : IsIso (EnrichedCoproducts.descMap D₁.obj
          (fun a ↦ α.app a ≫ EnrichedCoproducts.ι D₂.obj a) ⟨a, x⟩ ⟨b, y⟩) :=
        ⟨htgt.to _, hsrc.hom_ext _ _, htgt.hom_ext _ _⟩
      infer_instance
  · constructor
    intro Y
    let p : EnrichedCoproducts.Obj D₂.obj :=
      (show TransportEnrichment (homotopyBase V) (EnrichedCoproducts.obj D₂.obj) from
        ForgetEnrichment.to (localizedBase V) Y)
    have hEss := (hα p.1).2
    let y₀ : enrichedHo (D₂.obj p.1) :=
      ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment (homotopyBase V) (D₂.obj p.1) from p.2)
    let x₀ : enrichedHo (D₁.obj p.1) := (forgetHo (α.app p.1)).objPreimage y₀
    let e₀ : (forgetHo (α.app p.1)).obj x₀ ≅ y₀ := (forgetHo (α.app p.1)).objObjPreimageIso y₀
    let x : D₁.obj p.1 :=
      (show TransportEnrichment (homotopyBase V) (D₁.obj p.1) from
        ForgetEnrichment.to (localizedBase V) x₀)
    let X : enrichedHo (EnrichedCoproducts.obj D₁.obj) :=
      ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment (homotopyBase V) (EnrichedCoproducts.obj D₁.obj) from ⟨p.1, x⟩)
    refine ⟨X, ⟨?_⟩⟩
    have hcomp := forgetHo_comp (EnrichedCoproducts.ι D₁.obj p.1) (twoRankCoprodMap α)
    have hcomp' := forgetHo_comp (α.app p.1) (EnrichedCoproducts.ι D₂.obj p.1)
    have hnat : forgetHo (EnrichedCoproducts.ι D₁.obj p.1) ⋙ forgetHo (twoRankCoprodMap α) =
        forgetHo (α.app p.1) ⋙ forgetHo (EnrichedCoproducts.ι D₂.obj p.1) := by
      rw [← hcomp, ← hcomp', ι_twoRankCoprodMap]
    let e₁ : (forgetHo (twoRankCoprodMap α)).obj X ≅
        (forgetHo (EnrichedCoproducts.ι D₂.obj p.1)).obj ((forgetHo (α.app p.1)).obj x₀) :=
      eqToIso (congrArg (fun F : enrichedHo (D₁.obj p.1) ⥤ _ ↦ F.obj x₀) hnat)
    let e₂ : (forgetHo (EnrichedCoproducts.ι D₂.obj p.1)).obj y₀ ≅ Y := Iso.refl _
    exact e₁ ≪≫ (forgetHo (EnrichedCoproducts.ι D₂.obj p.1)).mapIso e₀ ≪≫ e₂

/-- Over the discrete 2-element poset `TwoRank`, `colimMap` preserves all pointwise weak
equivalences in `EnrichedCat V`. -/
theorem weakEquivalence_colimMap_twoRank
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    [HasColimitsOfShape TwoRank.{w} (EnrichedCat.{w, u, w} V)]
    {D₁ D₂ : TwoRank.{w} ⥤ EnrichedCat.{w, u, w} V} (α : D₁ ⟶ D₂)
    (hα : ∀ a, WeakEquivalence (α.app a)) :
    WeakEquivalence (colimMap α) := by
  let e₁ : colimit D₁ ≅ EnrichedCoproducts.obj D₁.obj :=
    colimit.isoColimitCocone ⟨_, isColimitTwoRankCoprodCocone D₁⟩
  let e₂ : colimit D₂ ≅ EnrichedCoproducts.obj D₂.obj :=
    colimit.isoColimitCocone ⟨_, isColimitTwoRankCoprodCocone D₂⟩
  have hsq : colimMap α ≫ e₂.hom = e₁.hom ≫ twoRankCoprodMap α := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [ι_colimMap_assoc, colimit.isoColimitCocone_ι_hom, colimit.isoColimitCocone_ι_hom_assoc]
    exact (ι_twoRankCoprodMap α a).symm
  have hcolim : colimMap α = e₁.hom ≫ twoRankCoprodMap α ≫ e₂.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, e₂.hom_inv_id, Category.comp_id]
  have hmap : WeakEquivalence (twoRankCoprodMap α) :=
    (weakEquivalence_iff _).2 (hW.symm ▸
      enrichedWeakEquivalences_twoRankCoprodMap α fun a ↦ hW ▸ (weakEquivalence_iff _).1 (hα a))
  have he₁ : WeakEquivalence e₁.hom := inferInstance
  have he₂ : WeakEquivalence e₂.inv := inferInstance
  rw [hcolim]
  exact (weakEquivalence_iff _).2
    ((weakEquivalences _).comp_mem _ _ he₁.mem ((weakEquivalences _).comp_mem _ _ hmap.mem he₂.mem))

/-- **Universal cross-rank refutation of HTT Proposition A.3.5.10 (homotopy colimit level).**
For any homotopically nontrivial monoidal model category `V` admitting a morphism
`z : 𝟙_ V ⟶ ⊥_ V`, any enriched model structure with `enrichedWeakEquivalences V`, and any
Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~` with `WeakEquivalence e`, the canonical
cocone `localizedCocone` on `twoObjCat V` with `crossRankMark z` is *not* a homotopy
colimit cocone. -/
theorem not_isHomotopyColimit_localizedCocone_crossRank
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    [HasPushouts (EnrichedCat.{w, u, w} V)]
    [HasColimitsOfShape TwoRank.{w} (EnrichedCat.{w, u, w} V)]
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) (z : 𝟙_ V ⟶ ⊥_ V)
    {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e] :
    ¬ IsHomotopyColimit ((twoObjFiltration V).localizedCocone i (crossRankMark z)) := by
  rintro ⟨Q, hQ⟩
  have hcol : WeakEquivalence (colimMap Q.hom) :=
    weakEquivalence_colimMap_twoRank hW Q.hom fun a ↦
      (diagramWeakEquivalences_iff _).1 Q.weakEquivalence a
  have hfac : colimMap Q.hom ≫
      colimit.desc _ ((twoObjFiltration V).localizedCocone i (crossRankMark z)) =
      Q.comparison ((twoObjFiltration V).localizedCocone i (crossRankMark z)) :=
    (Q.comparison_eq_colimMap_desc _).symm
  have hdesc : WeakEquivalence
      (colimit.desc _ ((twoObjFiltration V).localizedCocone i (crossRankMark z))) :=
    weakEquivalence_of_precomp_of_fac hfac
  let hc := (twoObjFiltration V).isColimitExpandedLocalizedCocone i (crossRankMark z)
  let isoExp :
      colimit ((twoObjFiltration V).localizedStageFunctor i (crossRankMark z)) ≅
        enrichedLocalization i ((twoObjFiltration V).expandedFamily (crossRankMark z)) :=
    colimit.isoColimitCocone ⟨_, hc⟩
  have hexp_eq :
      isoExp.hom ≫ (twoObjFiltration V).expandedToLocalized i (crossRankMark z) =
        colimit.desc _ ((twoObjFiltration V).localizedCocone i (crossRankMark z)) := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [colimit.isoColimitCocone_ι_hom_assoc, colimit.ι_desc]
    exact (twoObjFiltration V).expandedLocalizedStageLeg_expandedToLocalized i (crossRankMark z) a
  have hisoExp : WeakEquivalence isoExp.hom := inferInstance
  have hexp_we :
      WeakEquivalence ((twoObjFiltration V).expandedToLocalized i (crossRankMark z)) :=
    (weakEquivalence_iff _).2
      ((weakEquivalences _).of_precomp isoExp.hom _ hisoExp.mem (by rw [hexp_eq]; exact hdesc.mem))
  exact not_weakEquivalence_expandedToLocalized_crossRank hW hnt z i e he hexp_we

end TwoRankColimit

end CrossRankCounterexample

/-! ### Part 4: Formal refutation of HTT Proposition A.3.5.10 on `ModuleCat R` -/

section ModuleCatPropositionRefutation

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable (R : Type u) [CommRing R]

private theorem exists_subsingleton_end_of_crossRank_localized :
    haveI : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
      isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
    letI := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
    letI := trivialModelStructure (ModuleCat.{u} R)
    letI := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
    have hExc : IsExcellentModelCategory (ModuleCat.{u} R) := isExcellentModelCategory_moduleCat R
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    ∀ {E : EnrichedCat.{u, u + 1, u} (ModuleCat.{u} R)}
      (i : walkingArrow (𝟙_ (ModuleCat.{u} R)) ⟶ E)
      (e : E ⟶ walkingIsomorphism (ModuleCat.{u} R)),
      i ≫ e = walkingArrowToIsomorphism (ModuleCat.{u} R) →
      WeakEquivalence e →
    ∃ x : enrichedHo
        (enrichedLocalization i
          (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))),
      Subsingleton (x ⟶ x) := by
  let : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
    isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
  let := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
  let := trivialModelStructure (ModuleCat.{u} R)
  let := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
  have hExc : IsExcellentModelCategory (ModuleCat.{u} R) := isExcellentModelCategory_moduleCat R
  let := hExc.enrichedModel
  have := hExc.hasColimitsOfSize_enrichedCat
  dsimp only
  intro E i e he _
  let V := ModuleCat.{u} R
  let ψ := CrossRankCounterexample.crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V)
  let D : EnrichedCat.{u, u + 1, u} V := enrichedLocalization i ψ
  let j : CrossRankCounterexample.twoObjCat.{u} V ⟶ D := toEnrichedLocalization i ψ
  let x₀ : D := j.obj CrossRankCounterexample.TwoRank.zero
  let x₁ : D := j.obj CrossRankCounterexample.TwoRank.one
  let f : 𝟙_ V ⟶ (x₀ ⟶[V] x₁) :=
    (ψ PUnit.unit ≫ j).map EnrichedFiltration.arrowSource EnrichedFiltration.arrowTarget
  have hf_iso : IsEnrichedEquivalence (homotopyBase V) f :=
    isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hExc.enrichedModel_weakEquivalences
      e he PUnit.unit
  obtain ⟨g, hfg, _⟩ := exists_strictInverse_of_isEnrichedEquivalence f hf_iso
  have hf_zero : f = 0 := by
    change (0 : 𝟙_ V ⟶ ⊥_ V) ≫ j.map CrossRankCounterexample.TwoRank.zero
      CrossRankCounterexample.TwoRank.one = 0
    exact zero_comp
  have hid_zero : eId V x₀ = 0 := by
    rw [← hfg, hf_zero]
    have hinit : IsInitial ((⊥_ V) ⊗ (x₁ ⟶[V] x₀)) := WalkingArrow.initialTensor (x₁ ⟶[V] x₀)
    have hfg0 : (0 : 𝟙_ V ⟶ (x₀ ⟶[V] x₁)) ⊗ₘ g = 0 := by
      have h0 : (0 : 𝟙_ V ⟶ (x₀ ⟶[V] x₁)) = (0 : 𝟙_ V ⟶ ⊥_ V) ≫ initial.to _ := (zero_comp).symm
      rw [h0, ← Category.comp_id g, ← tensorHom_comp_tensorHom]
      have hterm : ((0 : 𝟙_ V ⟶ ⊥_ V) ⊗ₘ g) = 0 :=
        (IsZero.of_iso (Limits.isZero_zero V) (hinit.uniqueUpToIso (Limits.isZero_zero V).isInitial)).eq_of_tgt _ _
      rw [hterm, zero_comp]
    rw [hfg0, zero_comp, comp_zero]
  have hall_zero : ∀ h : 𝟙_ V ⟶ (x₀ ⟶[V] x₀), h = 0 := by
    intro h
    have hcomp : (ρ_ (𝟙_ V)).inv ≫ (h ⊗ₘ eId V x₀) ≫ eComp V x₀ x₀ x₀ = h := by
      have h1 := e_comp_id V x₀ x₀
      have h2 := congrArg (fun k : (x₀ ⟶[V] x₀) ⟶ (x₀ ⟶[V] x₀) ↦ h ≫ k) h1
      simp only [Category.comp_id] at h2
      have h3 : (ρ_ (𝟙_ V)).inv ≫ (h ⊗ₘ eId V x₀) =
          h ≫ (ρ_ (x₀ ⟶[V] x₀)).inv ≫ ((x₀ ⟶[V] x₀) ◁ eId V x₀) := by
        rw [tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
      calc
        (ρ_ (𝟙_ V)).inv ≫ (h ⊗ₘ eId V x₀) ≫ eComp V x₀ x₀ x₀
            = ((ρ_ (𝟙_ V)).inv ≫ (h ⊗ₘ eId V x₀)) ≫ eComp V x₀ x₀ x₀ := (Category.assoc _ _ _).symm
        _ = (h ≫ (ρ_ (x₀ ⟶[V] x₀)).inv ≫ ((x₀ ⟶[V] x₀) ◁ eId V x₀)) ≫ eComp V x₀ x₀ x₀ := by
              rw [h3]
        _ = h ≫ (ρ_ (x₀ ⟶[V] x₀)).inv ≫ ((x₀ ⟶[V] x₀) ◁ eId V x₀) ≫ eComp V x₀ x₀ x₀ := by
              simp only [Category.assoc]
        _ = h := h2
    rw [← hcomp, hid_zero]
    have hinit : IsInitial ((x₀ ⟶[V] x₀) ⊗ ⊥_ V) := WalkingArrow.tensorInitial (x₀ ⟶[V] x₀)
    have h0 : (0 : 𝟙_ V ⟶ (x₀ ⟶[V] x₀)) = (0 : 𝟙_ V ⟶ ⊥_ V) ≫ initial.to _ := (zero_comp).symm
    have ht : h ⊗ₘ (0 : 𝟙_ V ⟶ (x₀ ⟶[V] x₀)) = 0 := by
      rw [h0, ← Category.comp_id h, ← tensorHom_comp_tensorHom]
      have hterm : (h ⊗ₘ (0 : 𝟙_ V ⟶ ⊥_ V)) = 0 :=
        (IsZero.of_iso (Limits.isZero_zero V) (hinit.uniqueUpToIso (Limits.isZero_zero V).isInitial)).eq_of_tgt _ _
      rw [hterm, zero_comp]
    rw [ht, zero_comp, comp_zero]
  let X₀ : enrichedHo D :=
    ForgetEnrichment.of (localizedBase V) (show TransportEnrichment (homotopyBase V) D from x₀)
  refine ⟨X₀, ⟨fun a b ↦ ?_⟩⟩
  have : IsCofibrant (𝟙_ V) := trivialModelStructure_cofibration V _
  have : IsFibrant (x₀ ⟶[V] x₀) := trivialModelStructure_fibration V _
  let L := homotopyBase V
  obtain ⟨fa, hfa⟩ := map_surjective_of_isLocalization L (𝟙_ V) (x₀ ⟶[V] x₀)
    (inv (ε L) ≫ ForgetEnrichment.homTo (localizedBase V) a)
  obtain ⟨fb, hfb⟩ := map_surjective_of_isLocalization L (𝟙_ V) (x₀ ⟶[V] x₀)
    (inv (ε L) ≫ ForgetEnrichment.homTo (localizedBase V) b)
  rw [hall_zero fa] at hfa
  rw [hall_zero fb] at hfb
  have hEq : ForgetEnrichment.homTo (localizedBase V) a =
      ForgetEnrichment.homTo (localizedBase V) b := by
    have h1 := hfa.symm.trans hfb
    exact (cancel_epi (inv (ε L))).1 h1
  rw [← ForgetEnrichment.homOf_homTo (localizedBase V) a,
    ← ForgetEnrichment.homOf_homTo (localizedBase V) b, hEq]

private theorem not_subsingleton_end_twoObjCat [Nontrivial R] :
    haveI : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
      isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
    letI := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
    letI := trivialModelStructure (ModuleCat.{u} R)
    letI := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
    ∀ x : enrichedHo (CrossRankCounterexample.twoObjCat.{u} (ModuleCat.{u} R)),
      ¬ Subsingleton (x ⟶ x) := by
  let : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
    isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
  let := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
  let := trivialModelStructure (ModuleCat.{u} R)
  let := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
  let V := ModuleCat.{u} R
  let L := homotopyBase V
  have : L.Faithful := by
    have := Functor.IsLocalization.for_id (weakEquivalences V)
      (trivialModelStructure_weakEquivalences V).le
    exact Functor.Faithful.of_iso (Localization.compUniqFunctor (𝟭 V) L (weakEquivalences V))
  intro x hsub
  let c : TransportEnrichment L (CrossRankCounterexample.twoObjCat.{u} V) :=
    ForgetEnrichment.to (localizedBase V) x
  let c' : CrossRankCounterexample.TwoRank.{u} := c
  have hdiag : (c' ⟶[V] c') = 𝟙_ V := by
    change CrossRankCounterexample.twoObjHom V c' c' = 𝟙_ V
    cases c' <;> rfl
  let f₀ : 𝟙_ V ⟶ (c' ⟶[V] c') := 0
  let f₁ : 𝟙_ V ⟶ (c' ⟶[V] c') := eqToHom hdiag.symm
  let a₀ : x ⟶ x := ForgetEnrichment.homOf (localizedBase V) (X := c) (Y := c) (ε L ≫ L.map f₀)
  let a₁ : x ⟶ x := ForgetEnrichment.homOf (localizedBase V) (X := c) (Y := c) (ε L ≫ L.map f₁)
  have heq : a₀ = a₁ := hsub.elim a₀ a₁
  have heq' : ε L ≫ L.map f₀ = ε L ≫ L.map f₁ :=
    congrArg (ForgetEnrichment.homTo (localizedBase V)) heq
  have hf : f₀ = f₁ := L.map_injective ((cancel_epi (ε L)).1 heq')
  have h01 : (0 : 𝟙_ V ⟶ 𝟙_ V) = 𝟙 (𝟙_ V) := by
    have := congrArg (· ≫ eqToHom hdiag) hf
    simpa only [f₀, f₁, zero_comp, eqToHom_trans, eqToHom_refl] using this
  have h10 : (0 : R) = 1 :=
    congrArg (fun g : 𝟙_ V ⟶ 𝟙_ V ↦ g (1 : R)) h01
  exact zero_ne_one h10

/-- **Formal refutation of HTT Proposition A.3.5.10 on a nontrivial excellent base.**
Let `R` be a nontrivial commutative ring (for instance `R = ℤ`), and endow `V = ModuleCat R`
with the trivial model structure, which is an excellent model category (`hExc`). In the
HTT Proposition A.3.2.4 enriched model structure `hExc.enrichedModel` on `Cat_V`, for the
`TwoRank`-filtered enriched category `twoObjCat V` and the single cross-rank zero mark
`crossRankMark 0`:
1. There exists a Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~` with `Cofibration i`
   and `WeakEquivalence e`.
2. For *every* Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~`:
   - `expandedLocalizedCocone` IS a homotopy colimit of `χ_W` (in particular, a projectively
     cofibrant replacement of `χ_W` exists and computes `hocolim χ_W ≃ twoObjCat V`),
   - `localizedCocone` is **not** a homotopy colimit of `χ_W`, AND
   - for *every* projectively cofibrant replacement `Q` of `χ_W`, `colimit Q.diagram` is
     **not even isomorphic** to `C[W⁻¹]` in `HoEnrichedCat V`. -/
theorem refute_proposition_A_3_5_10_moduleCat [Nontrivial R] :
    haveI : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
      isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
    letI := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
    letI := trivialModelStructure (ModuleCat.{u} R)
    letI := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
    haveI (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
    have hExc : IsExcellentModelCategory (ModuleCat.{u} R) :=
      isExcellentModelCategory_moduleCat R
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    (∃ (E : EnrichedCat.{u, u + 1, u} (ModuleCat.{u} R))
      (i : walkingArrow (𝟙_ (ModuleCat.{u} R)) ⟶ E)
      (e : E ⟶ walkingIsomorphism (ModuleCat.{u} R)),
      i ≫ e = walkingArrowToIsomorphism (ModuleCat.{u} R) ∧
      Cofibration i ∧ WeakEquivalence e) ∧
    (∀ {E : EnrichedCat.{u, u + 1, u} (ModuleCat.{u} R)}
      (i : walkingArrow (𝟙_ (ModuleCat.{u} R)) ⟶ E)
      (e : E ⟶ walkingIsomorphism (ModuleCat.{u} R)),
      i ≫ e = walkingArrowToIsomorphism (ModuleCat.{u} R) →
      Cofibration i → WeakEquivalence e →
      IsHomotopyColimit
        ((CrossRankCounterexample.twoObjFiltration (ModuleCat.{u} R)).expandedLocalizedCocone i
          (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))) ∧
      ¬ IsHomotopyColimit
        ((CrossRankCounterexample.twoObjFiltration (ModuleCat.{u} R)).localizedCocone i
          (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))) ∧
      ∀ Q : ProjectiveCofibrantReplacement
          ((CrossRankCounterexample.twoObjFiltration (ModuleCat.{u} R)).localizedStageFunctor i
            (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))),
        IsEmpty
          ((toHoEnrichedCat (ModuleCat.{u} R)).obj (colimit Q.diagram) ≅
            (toHoEnrichedCat (ModuleCat.{u} R)).obj
              (enrichedLocalization i
                (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))))) := by
  let : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
    isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
  let := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
  let := trivialModelStructure (ModuleCat.{u} R)
  let := weakEquivalences_isMonoidal_trivial (ModuleCat.{u} R)
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed (ModuleCat.{u} R) X
  have (X : ModuleCat.{u} R) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed (ModuleCat.{u} R) X
  have hExc : IsExcellentModelCategory (ModuleCat.{u} R) :=
    isExcellentModelCategory_moduleCat R
  let := hExc.enrichedModel
  have := hExc.hasColimitsOfSize_enrichedCat
  let V := ModuleCat.{u} R
  let F := CrossRankCounterexample.twoObjFiltration V
  let ψ := CrossRankCounterexample.crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V)
  refine ⟨?_, ?_⟩
  · let fac := MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{u, u + 1, u} V))
      (trivialFibrations (EnrichedCat.{u, u + 1, u} V))
      (walkingArrowToIsomorphism V)
    refine ⟨fac.Z, fac.i, fac.p, fac.fac, (cofibration_iff _).2 fac.hi,
      ((mem_trivialFibrations_iff _).1 fac.hp).2⟩
  · intro E i e he hi he_we
    have hleast : F.HasComponentLeast ψ := fun w c ↦
      Quotient.inductionOn' c fun a ↦
        (CrossRankCounterexample.not_memStage_crossRank (0 : 𝟙_ V ⟶ ⊥_ V) a.1 w a.2).elim
    obtain ⟨I, S, T, k, _, _, hI, _⟩ := hExc.exists_generators
    have hC := hExc.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
    have := hExc.allCofibrant (𝟙_ V)
    have hexp : IsHomotopyColimit (F.expandedLocalizedCocone i ψ) :=
      FilteredResolution.isHomotopyColimit_expandedLocalizedCocone_of_componentLeast k hI hC
        hExc.enrichedModel_weakEquivalences i hExc.enrichedModel_isLeftProper F ψ hleast
    have hnt := not_weakEquivalence_initial_to_unit_moduleCat R
    have hnot : ¬ IsHomotopyColimit (F.localizedCocone i ψ) :=
      CrossRankCounterexample.not_isHomotopyColimit_localizedCocone_crossRank
        hExc.enrichedModel_weakEquivalences hnt 0 i e he
    refine ⟨hexp, hnot, fun Q ↦ ⟨fun isoHo ↦ ?_⟩⟩
    have hcol : WeakEquivalence (colimMap Q.hom) :=
      CrossRankCounterexample.weakEquivalence_colimMap_twoRank
        hExc.enrichedModel_weakEquivalences Q.hom fun a ↦
          (diagramWeakEquivalences_iff _).1 Q.weakEquivalence a
    have : IsIso ((toHoEnrichedCat V).map (colimMap Q.hom)) :=
      Localization.inverts (toHoEnrichedCat V) (weakEquivalences _) _
        ((weakEquivalence_iff _).1 hcol)
    let isoExp :
        colimit (F.localizedStageFunctor i ψ) ≅ enrichedLocalization i (F.expandedFamily ψ) :=
      colimit.isoColimitCocone ⟨_, F.isColimitExpandedLocalizedCocone i ψ⟩
    have : IsEmpty (F.StageMarkComponent ψ) :=
      CrossRankCounterexample.isEmpty_stageMarkComponent_crossRank (0 : 𝟙_ V ⟶ ⊥_ V)
    have : IsIso (toEnrichedLocalization i (F.expandedFamily ψ)) :=
      CrossRankCounterexample.isIso_toEnrichedLocalization_of_isEmpty i _
    let isoQToTwoObj :
        (toHoEnrichedCat V).obj (colimit Q.diagram) ≅
          (toHoEnrichedCat V).obj (CrossRankCounterexample.twoObjCat.{u} V) :=
      asIso ((toHoEnrichedCat V).map (colimMap Q.hom)) ≪≫
        (toHoEnrichedCat V).mapIso isoExp ≪≫
        ((toHoEnrichedCat V).mapIso (asIso (toEnrichedLocalization i (F.expandedFamily ψ)))).symm
    let isoTwoObjToLoc :
        (toHoEnrichedCat V).obj (CrossRankCounterexample.twoObjCat.{u} V) ≅
          (toHoEnrichedCat V).obj (enrichedLocalization i ψ) :=
      isoQToTwoObj.symm ≪≫ isoHo
    obtain ⟨eqv⟩ := equivalence_enrichedHo_of_hoIso hExc.enrichedModel_weakEquivalences
      isoTwoObjToLoc
    obtain ⟨x₀, hx₀⟩ := exists_subsingleton_end_of_crossRank_localized R i e he he_we
    let y₀ := eqv.inverse.obj x₀
    have hy₀ : Subsingleton (y₀ ⟶ y₀) :=
      (eqv.fullyFaithfulInverse.homEquiv (X := x₀) (Y := x₀)).symm.subsingleton
    exact not_subsingleton_end_twoObjCat R y₀ hy₀

end ModuleCatPropositionRefutation

/-! ### Part 5: Refutation of the literal printed unlocalized target `C` -/

namespace UnlocalizedTargetCounterexample

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The trivial `PUnit`-filtration on any enriched category `C`. -/
def punitFiltration (C : EnrichedCat.{w, u, w} V) : EnrichedFiltration PUnit.{w + 1} C where
  rank _ := PUnit.unit
  isInitial_hom _ _ h := (h le_rfl).elim

/-- The single identity mark on the walking arrow `[1]_V`. -/
def walkingArrowSelfMark :
    PUnit.{w + 1} → (walkingArrow (𝟙_ V) ⟶ walkingArrow (𝟙_ V)) :=
  fun _ ↦ 𝟙 (walkingArrow (𝟙_ V))

/-- Pushing out `i : [1]_V ⟶ E` along `𝟙 [1]_V` recovers `E`. -/
def enrichedLocalizationWalkingArrowSelfIso [HasPushouts (EnrichedCat.{w, u, w} V)]
    {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E) :
    enrichedLocalization i (walkingArrowSelfMark (V := V)) ≅ E where
  hom := enrichedLocalizationDesc i (fun _ ↦ 𝟙 E) fun _ ↦ by simp [walkingArrowSelfMark]
  inv := enrichedLocalizationCell i walkingArrowSelfMark PUnit.unit
  hom_inv_id := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · rw [toEnrichedLocalization_desc_assoc, Category.comp_id,
        enrichedLocalizationCell_condition]
      exact Category.id_comp _
    · rw [enrichedLocalizationCell_desc_assoc, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [enrichedLocalizationCell_desc]

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private def isInitial_homotopyBase_initial' :
    IsInitial ((homotopyBase V).obj (⊥_ V)) := by
  let L := homotopyBase V
  haveI : IsCofibrant (⊥_ V) := by
    rw [isCofibrant_iff]
    have : initial.to (⊥_ V) = 𝟙 (⊥_ V) := initialIsInitial.hom_ext _ _
    rw [this]
    infer_instance
  refine IsInitial.ofUnique (h := fun (Z : localizedBase V) ↦ ?_)
  haveI : L.EssSurj := Localization.essSurj L (weakEquivalences V)
  let Y : V := L.objPreimage Z
  let eY : L.obj Y ≅ Z := L.objObjPreimageIso Z
  let r : Y ⟶ FibrantObject.HoCat.resolutionObj Y := FibrantObject.HoCat.iResolutionObj Y
  haveI : IsIso (L.map r) :=
    Localization.inverts L (weakEquivalences V) r ((weakEquivalence_iff r).1 inferInstance)
  let eR : L.obj (FibrantObject.HoCat.resolutionObj Y) ≅ Z := (asIso (L.map r)).symm ≪≫ eY
  refine ⟨⟨L.map (initial.to _) ≫ eR.hom⟩, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L (⊥_ V)
    (FibrantObject.HoCat.resolutionObj Y) (f ≫ eR.inv)
  have hg' : g = initial.to (FibrantObject.HoCat.resolutionObj Y) := initialIsInitial.hom_ext _ _
  rw [hg'] at hg
  calc
    f = (f ≫ eR.inv) ≫ eR.hom := by simp
    _ = L.map (initial.to _) ≫ eR.hom := by rw [hg]

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem weakEquivalence_of_isIso_homotopyBase_map' {X Y : V} (f : X ⟶ Y)
    [IsIso ((homotopyBase V).map f)] : WeakEquivalence f := by
  let L := homotopyBase V
  let E := Localization.uniq (weakEquivalences V).Q L (weakEquivalences V)
  let α : (weakEquivalences V).Q ⋙ E.functor ≅ L :=
    Localization.compUniqFunctor (weakEquivalences V).Q L (weakEquivalences V)
  have : IsIso ((E.functor).map ((weakEquivalences V).Q.map f)) :=
    (NatIso.isIso_map_iff α f).2 inferInstance
  have : IsIso ((weakEquivalences V).Q.map f) := isIso_of_reflects_iso _ E.functor
  exact (weakEquivalence_iff_localization_isIso f).2 inferInstance

/-- In `enrichedHo (walkingArrow (𝟙_ V))`, `source` and `target` are not isomorphic whenever
`initial.to (𝟙_ V)` is not a weak equivalence. -/
theorem isEmpty_iso_walkingArrow_source_target
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) :
    IsEmpty
      ((ForgetEnrichment.of (localizedBase V)
          (show TransportEnrichment (homotopyBase V) (walkingArrow (𝟙_ V)) from
            EnrichedFiltration.arrowSource)) ≅
        (ForgetEnrichment.of (localizedBase V)
          (show TransportEnrichment (homotopyBase V) (walkingArrow (𝟙_ V)) from
            EnrichedFiltration.arrowTarget))) := by
  refine ⟨fun iso ↦ ?_⟩
  let L := homotopyBase V
  let x : TransportEnrichment L (walkingArrow (𝟙_ V)) := EnrichedFiltration.arrowSource
  let y : TransportEnrichment L (walkingArrow (𝟙_ V)) := EnrichedFiltration.arrowTarget
  let f : 𝟙_ (localizedBase V) ⟶ L.obj (𝟙_ V) :=
    ForgetEnrichment.homTo (localizedBase V) iso.hom
  let g : 𝟙_ (localizedBase V) ⟶ L.obj (⊥_ V) :=
    ForgetEnrichment.homTo (localizedBase V) iso.inv
  have hfg :
      ForgetEnrichment.homOf (localizedBase V) (X := x) (Y := y) f ≫
      ForgetEnrichment.homOf (localizedBase V) (X := y) (Y := x) g = 𝟙 _ := by
    rw [ForgetEnrichment.homOf_homTo, ForgetEnrichment.homOf_homTo]
    exact iso.hom_inv_id
  rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId] at hfg
  have hcomp :
      (λ_ (𝟙_ (localizedBase V))).inv ≫ (f ⊗ₘ g) ≫
        μ L (𝟙_ V) (⊥_ V) ≫ L.map (WalkingArrow.comp (𝟙_ V) .source .target .source) =
      ε L ≫ L.map (𝟙 (𝟙_ V)) :=
    congrArg (ForgetEnrichment.homTo (localizedBase V)) hfg
  have hfac :
      (WalkingArrow.comp (𝟙_ V) .source .target .source : (𝟙_ V) ⊗ (⊥_ V) ⟶ 𝟙_ V) =
        (WalkingArrow.tensorInitial (𝟙_ V)).to (⊥_ V) ≫ initial.to (𝟙_ V) :=
    (WalkingArrow.tensorInitial (𝟙_ V)).hom_ext _ _
  have hmap : L.map (WalkingArrow.comp (𝟙_ V) .source .target .source) =
      L.map ((WalkingArrow.tensorInitial (𝟙_ V)).to (⊥_ V)) ≫ L.map (initial.to (𝟙_ V)) := by
    rw [← L.map_comp]
    exact congrArg L.map hfac
  erw [hmap, L.map_id, Category.comp_id] at hcomp
  let s : L.obj (𝟙_ V) ⟶ L.obj (⊥_ V) :=
    inv (ε L) ≫ (λ_ (𝟙_ (localizedBase V))).inv ≫ (f ⊗ₘ g) ≫
      μ L (𝟙_ V) (⊥_ V) ≫ L.map ((WalkingArrow.tensorInitial (𝟙_ V)).to (⊥_ V))
  have hsec : s ≫ L.map (initial.to (𝟙_ V)) = 𝟙 (L.obj (𝟙_ V)) := by
    dsimp only [s]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    erw [hcomp]
    exact IsIso.inv_hom_id (ε L)
  have hret : L.map (initial.to (𝟙_ V)) ≫ s = 𝟙 (L.obj (⊥_ V)) :=
    isInitial_homotopyBase_initial'.hom_ext _ _
  have : IsIso (L.map (initial.to (𝟙_ V))) := ⟨s, hret, hsec⟩
  exact hnt (weakEquivalence_of_isIso_homotopyBase_map' (initial.to (𝟙_ V)))

/-- Every two objects of `enrichedHo (walkingIsomorphism V)` are isomorphic. -/
theorem nonempty_iso_walkingIsomorphism (x y : enrichedHo (walkingIsomorphism V)) :
    Nonempty (x ≅ y) := by
  have hiso : IsIso (localizedClassifiedEdge (walkingArrowToIsomorphism V)) :=
    isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  let e : (ForgetEnrichment.of (localizedBase V)
      (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from
        WalkingIsomorphismObject.source)) ≅
      (ForgetEnrichment.of (localizedBase V)
      (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from
        WalkingIsomorphismObject.target)) :=
    @asIso _ _ _ _ _ hiso
  let x' : WalkingIsomorphismObject V :=
    (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from
      ForgetEnrichment.to (localizedBase V) x)
  let y' : WalkingIsomorphismObject V :=
    (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from
      ForgetEnrichment.to (localizedBase V) y)
  have hx : x = ForgetEnrichment.of (localizedBase V)
      (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from x') := rfl
  have hy : y = ForgetEnrichment.of (localizedBase V)
      (show TransportEnrichment (homotopyBase V) (walkingIsomorphism V) from y') := rfl
  rw [hx, hy]
  cases x' <;> cases y'
  · exact ⟨Iso.refl _⟩
  · exact ⟨e⟩
  · exact ⟨e.symm⟩
  · exact ⟨Iso.refl _⟩

/-- **Refutation of the literal printed unlocalized target `C` in HTT Proposition A.3.5.10.**
Over the 1-element poset `PUnit` with `C = [1]_V` and single mark `ψ _ = 𝟙 [1]_V`, for any
homotopically nontrivial `V`, any Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~`
(`WeakEquivalence e`), and any projectively cofibrant replacement `Q` of `χ_W`:
1. `toEnrichedLocalization i walkingArrowSelfMark` is not a weak equivalence;
2. the unlocalized category `[1]_V` is not even isomorphic to `colimit Q.diagram` in
   `HoEnrichedCat V`. -/
theorem isEmpty_hoIso_walkingArrow_hocolim
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    [HasPushouts (EnrichedCat.{w, u, w} V)]
    [HasColimitsOfShape PUnit.{w + 1} (EnrichedCat.{w, u, w} V)]
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V)))
    {E : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e]
    (Q : ProjectiveCofibrantReplacement
      ((punitFiltration (walkingArrow (𝟙_ V))).localizedStageFunctor i walkingArrowSelfMark)) :
    ¬ WeakEquivalence (toEnrichedLocalization i (walkingArrowSelfMark (V := V))) ∧
    IsEmpty
      ((toHoEnrichedCat V).obj (walkingArrow (𝟙_ V)) ≅
        (toHoEnrichedCat V).obj (colimit Q.diagram)) := by
  have hnot_we : ¬ WeakEquivalence (toEnrichedLocalization i (walkingArrowSelfMark (V := V))) := by
    intro hw
    have h1 := isIso_localizedClassifiedEdge_toEnrichedLocalization i
      (walkingArrowSelfMark (V := V)) hW e he PUnit.unit
    have h2 : IsIso (localizedClassifiedEdge (walkingArrowSelfMark (V := V) PUnit.unit)) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW
        (walkingArrowSelfMark (V := V) PUnit.unit)
        (toEnrichedLocalization i (walkingArrowSelfMark (V := V)))).1 h1
    exact (isEmpty_iso_walkingArrow_source_target hnt).false (@asIso _ _ _ _ _ h2)
  refine ⟨hnot_we, ⟨fun isoHo ↦ ?_⟩⟩
  let D := (punitFiltration (walkingArrow (𝟙_ V))).localizedStageFunctor i walkingArrowSelfMark
  let ptCocone (G : PUnit.{w + 1} ⥤ EnrichedCat.{w, u, w} V) : Cocone G :=
    { pt := G.obj PUnit.unit
      ι :=
        { app _ := 𝟙 _
          naturality _ _ f := by
            have hf : f = 𝟙 PUnit.unit := Subsingleton.elim _ _
            rw [hf, G.map_id, Category.id_comp]
            erw [Category.comp_id] } }
  let isColPt (G : PUnit.{w + 1} ⥤ EnrichedCat.{w, u, w} V) : IsColimit (ptCocone G) :=
    { desc s := s.ι.app PUnit.unit
      fac s _ := Category.id_comp _
      uniq s m hm := (Category.id_comp m).symm.trans (hm PUnit.unit) }
  let isoQ : colimit Q.diagram ≅ Q.diagram.obj PUnit.unit :=
    colimit.isoColimitCocone ⟨_, isColPt Q.diagram⟩
  let isoD : colimit D ≅ D.obj PUnit.unit :=
    colimit.isoColimitCocone ⟨_, isColPt D⟩
  have hQapp : WeakEquivalence (Q.hom.app PUnit.unit) :=
    (diagramWeakEquivalences_iff _).1 Q.weakEquivalence PUnit.unit
  have : IsIso ((toHoEnrichedCat V).map (Q.hom.app PUnit.unit)) :=
    Localization.inverts (toHoEnrichedCat V) (weakEquivalences _) _
      ((weakEquivalence_iff _).1 hQapp)
  have : IsIso ((toHoEnrichedCat V).map e) :=
    Localization.inverts (toHoEnrichedCat V) (weakEquivalences _) _
      ((weakEquivalence_iff _).1 inferInstance)
  let hcLoc := (punitFiltration (walkingArrow (𝟙_ V))).isColimitLocalizedCocone i
    walkingArrowSelfMark fun _ ↦ le_rfl
  let isoColLoc : colimit D ≅ enrichedLocalization i (walkingArrowSelfMark (V := V)) :=
    colimit.isoColimitCocone ⟨_, hcLoc⟩
  let isoToWalkIso :
      (toHoEnrichedCat V).obj (walkingArrow (𝟙_ V)) ≅
        (toHoEnrichedCat V).obj (walkingIsomorphism V) :=
    isoHo ≪≫ (toHoEnrichedCat V).mapIso isoQ ≪≫
      asIso ((toHoEnrichedCat V).map (Q.hom.app PUnit.unit)) ≪≫
      ((toHoEnrichedCat V).mapIso isoD).symm ≪≫
      (toHoEnrichedCat V).mapIso isoColLoc ≪≫
      (toHoEnrichedCat V).mapIso (enrichedLocalizationWalkingArrowSelfIso i) ≪≫
      asIso ((toHoEnrichedCat V).map e)
  obtain ⟨eqv⟩ := equivalence_enrichedHo_of_hoIso hW isoToWalkIso
  let s : enrichedHo (walkingArrow (𝟙_ V)) :=
    ForgetEnrichment.of (localizedBase V) EnrichedFiltration.arrowSource
  let t : enrichedHo (walkingArrow (𝟙_ V)) :=
    ForgetEnrichment.of (localizedBase V) EnrichedFiltration.arrowTarget
  obtain ⟨eWalk⟩ := nonempty_iso_walkingIsomorphism (eqv.functor.obj s) (eqv.functor.obj t)
  exact (isEmpty_iso_walkingArrow_source_target hnt).false
    ((eqv.unitIso.app s) ≪≫ eqv.inverse.mapIso eWalk ≪≫ (eqv.unitIso.app t).symm)

end UnlocalizedTargetCounterexample

end

end HigherToposTheory.EnrichedModel
