module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter7.GrothendieckAbelianPresentability
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.ConnectedComponents

/-!
# Cross-rank marks and exact colimits in filtered enriched localization

This module settles the arbitrary-mark behavior of
[HTT Remark A.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912)
(April 2017, printed p. 894).

Given an `A`-filtered `V`-enriched category `C` and an arbitrary family of marks
`ψ : W → ([1]_V ⟶ C)`, let `U(w) = {a : A // F.MemStage ψ a w}` be the subposet of
stages containing `ψ w`.

1. **Exact unconditional colimit (`isColimitExpandedLocalizedCocone`).** For every
   `V`, `A`, `C`, `i : [1]_V ⟶ E` and `ψ`, the colimit of the diagram
   `χ_W : a ↦ C≤a[W_a⁻¹]` is canonically isomorphic to `C[(∑_w π_0(U(w)))⁻¹]`,
   attaching one copy of `E` along `ψ w` for each connected component of `U(w)`.
   The canonical cocone `F.localizedCocone i ψ` is a colimit cocone if and only if
   the reindexing map `expandedToLocalized : C[(∑_w π_0(U(w)))⁻¹] ⟶ C[W⁻¹]` is an
   isomorphism.
2. **Sharp positive strengthenings.** Consequently, `F.localizedCocone i ψ` is a
   colimit cocone whenever:
   - every `U(w)` is connected (in particular nonempty), `isColimitLocalizedCoconeOfConnected`;
   - `A` is a directed poset (`IsDirectedOrder A`, e.g. a linear order or join-semilattice),
     even for arbitrary cross-rank marks over bases where `𝟙_ V ⟶ ⊥_ V` exists,
     `isColimitLocalizedCoconeOfDirected`;
   - every mark has comparable source and target ranks in either direction,
     `isColimitLocalizedCoconeOfComparable`;
   - `i` is an epimorphism and every mark belongs to at least one stage,
     `isColimitLocalizedCoconeOfEpi`.
3. **Obstructions and formal refutation on nontrivial excellent bases.**
   - If some `U(w)` is disconnected and `ψ w` admits two distinct extensions along `i`,
     `localizedCocone` fails to be a colimit cocone
     (`isEmpty_isColimit_localizedCocone_of_disconnected`).
   - If `V` is any homotopically nontrivial monoidal model category with
     `(weakEquivalences V).IsMonoidal`, initial-preserving tensor product, and a morphism
     `z : 𝟙_ V ⟶ ⊥_ V`, then on the 2-element discrete poset `TwoRank`, the discrete
     2-object enriched category `twoObjCat V` with single cross-rank mark `crossRankMark z`
     has every `W_a = ∅`, so `colim χ_W ≅ twoObjCat V`, while for *every* HTT Notation
     A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~` the canonical map
     `colim χ_W ⟶ C[W⁻¹]` is not even a weak equivalence (a fortiori not an isomorphism),
     refuting the printed assertion of HTT Remark A.3.5.8.
   - By `isExcellentModelCategory_trivial` (HTT Example A.3.2.19) and
     `isLocallyPresentable_of_isGrothendieckAbelian`, `ModuleCat.{u} R` with the trivial
     model structure is a nontrivial excellent model category for every nontrivial
     commutative ring `R` (in particular `R = ℤ`), yielding a concrete formal refutation
     of HTT Remark A.3.5.8 (`refute_remark_A_3_5_8_moduleCat`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

/-! ### Part 1: Exact unconditional colimit of `χ_W` -/

namespace EnrichedFiltration

section ExpandedColimit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- The subposet `U(w) = {a : A // F.MemStage ψ a w}` of stages containing the mark `ψ w`. -/
abbrev StageUpperBounds (w : W) : Type w := {a : A // F.MemStage ψ a w}

/-- The index set `∑ w : W, π_0(U(w))` of connected components of stage upper bounds for
each mark. -/
abbrev StageMarkComponent : Type w :=
  Σ w : W, CategoryTheory.ConnectedComponents (F.StageUpperBounds ψ w)

/-- The expanded family `ψ' : (∑ w, π_0(U(w))) → ([1]_V ⟶ C)` sending `⟨w, c⟩` to `ψ w`. -/
abbrev expandedFamily : F.StageMarkComponent ψ → (walkingArrow (𝟙_ V) ⟶ C) :=
  fun p ↦ ψ p.1

/-- The canonical cocone leg `C≤a[W_a⁻¹] ⟶ C[(∑_w π_0(U(w)))⁻¹]`. -/
def expandedLocalizedStageLeg (a : A) :
    F.localizedStage i ψ a ⟶ enrichedLocalization i (F.expandedFamily ψ) :=
  enrichedLocalizationDesc (F.stageι a ≫ toEnrichedLocalization i (F.expandedFamily ψ))
    (fun w ↦ enrichedLocalizationCell i (F.expandedFamily ψ)
      ⟨w.1, CategoryTheory.ConnectedComponents.mk (⟨a, w.2⟩ : F.StageUpperBounds ψ w.1)⟩)
    fun w ↦ by
      rw [enrichedLocalizationCell_condition, expandedFamily, stageFamily_stageι_assoc]

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_expandedLocalizedStageLeg (a : A) :
    toEnrichedLocalization i _ ≫ F.expandedLocalizedStageLeg i ψ a =
      F.stageι a ≫ toEnrichedLocalization i (F.expandedFamily ψ) :=
  toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_expandedLocalizedStageLeg (a : A)
    (w : {w : W // F.MemStage ψ a w}) :
    enrichedLocalizationCell i _ w ≫ F.expandedLocalizedStageLeg i ψ a =
      enrichedLocalizationCell i (F.expandedFamily ψ)
        ⟨w.1, CategoryTheory.ConnectedComponents.mk (⟨a, w.2⟩ : F.StageUpperBounds ψ w.1)⟩ :=
  enrichedLocalizationCell_desc _ _ _ w

/-- The canonical cocone `χ_W ⟶ C[(∑_w π_0(U(w)))⁻¹]`. -/
def expandedLocalizedCocone : Cocone (F.localizedStageFunctor i ψ) where
  pt := enrichedLocalization i (F.expandedFamily ψ)
  ι :=
    { app := F.expandedLocalizedStageLeg i ψ
      naturality a b f := by
        erw [Category.comp_id]
        refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
        · erw [localizedStageFunctor_map,
            toEnrichedLocalization_localizedStageMap_assoc,
            toEnrichedLocalization_expandedLocalizedStageLeg, stageInclusion_stageι_assoc,
            toEnrichedLocalization_expandedLocalizedStageLeg]
        · erw [localizedStageFunctor_map,
            enrichedLocalizationCell_localizedStageMap_assoc,
            enrichedLocalizationCell_expandedLocalizedStageLeg,
            enrichedLocalizationCell_expandedLocalizedStageLeg]
          have hcomp :
              (CategoryTheory.ConnectedComponents.mk (⟨a, w.2⟩ : F.StageUpperBounds ψ w.1)) =
                CategoryTheory.ConnectedComponents.mk
                  (⟨b, w.2.mono f.le⟩ : F.StageUpperBounds ψ w.1) :=
            Quotient.sound (Zigzag.of_hom (homOfLE f.le))
          rw [hcomp] }

theorem cell_app_eq_of_zigzag {s : Cocone (F.localizedStageFunctor i ψ)} {w : W}
    {a b : F.StageUpperBounds ψ w} (hz : Zigzag a b) :
    enrichedLocalizationCell i (F.stageFamily ψ a.1) ⟨w, a.2⟩ ≫ s.ι.app a.1 =
      enrichedLocalizationCell i (F.stageFamily ψ b.1) ⟨w, b.2⟩ ≫ s.ι.app b.1 := by
  induction hz with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
    · have hw := s.w (homOfLE h.le)
      erw [localizedStageFunctor_map] at hw
      erw [← hw, enrichedLocalizationCell_localizedStageMap_assoc]
    · have hw := s.w (homOfLE h.le)
      erw [localizedStageFunctor_map] at hw
      erw [← hw, enrichedLocalizationCell_localizedStageMap_assoc]

/-- The functor out of `E` attached to a connected component of `U(w)`, induced by a
cocone `s` on `χ_W`. -/
def expandedLocalizedDescCell (s : Cocone (F.localizedStageFunctor i ψ))
    (p : F.StageMarkComponent ψ) : E ⟶ s.pt :=
  Quotient.liftOn' p.2
    (fun a : F.StageUpperBounds ψ p.1 ↦
      enrichedLocalizationCell i (F.stageFamily ψ a.1) ⟨p.1, a.2⟩ ≫ s.ι.app a.1)
    (fun _ _ h ↦ F.cell_app_eq_of_zigzag i ψ h)

@[simp]
theorem expandedLocalizedDescCell_mk (s : Cocone (F.localizedStageFunctor i ψ))
    (w : W) (a : F.StageUpperBounds ψ w) :
    F.expandedLocalizedDescCell i ψ s ⟨w, CategoryTheory.ConnectedComponents.mk a⟩ =
      enrichedLocalizationCell i (F.stageFamily ψ a.1) ⟨w, a.2⟩ ≫ s.ι.app a.1 :=
  rfl

/-- The descended functor `C[(∑_w π_0(U(w)))⁻¹] ⟶ s.pt` for a cocone `s` on `χ_W`. -/
def expandedLocalizedDesc (s : Cocone (F.localizedStageFunctor i ψ)) :
    enrichedLocalization i (F.expandedFamily ψ) ⟶ s.pt :=
  enrichedLocalizationDesc (desc (stageCoconeOfLocalized s))
    (F.expandedLocalizedDescCell i ψ s) fun p ↦ by
      rcases p with ⟨w, c⟩
      refine Quotient.inductionOn' c fun a ↦ ?_
      change i ≫ enrichedLocalizationCell i (F.stageFamily ψ a.1) ⟨w, a.2⟩ ≫ s.ι.app a.1 =
        ψ w ≫ desc (stageCoconeOfLocalized s)
      erw [enrichedLocalizationCell_condition_assoc,
        ← stageFamily_stageι_assoc F ψ a.1 ⟨w, a.2⟩, stageι_desc]
      rfl

theorem toEnrichedLocalization_expandedLocalizedDesc
    (s : Cocone (F.localizedStageFunctor i ψ)) :
    toEnrichedLocalization i (F.expandedFamily ψ) ≫ F.expandedLocalizedDesc i ψ s =
      desc (stageCoconeOfLocalized s) :=
  toEnrichedLocalization_desc _ _ _

theorem enrichedLocalizationCell_expandedLocalizedDesc
    (s : Cocone (F.localizedStageFunctor i ψ)) (p : F.StageMarkComponent ψ) :
    enrichedLocalizationCell i (F.expandedFamily ψ) p ≫ F.expandedLocalizedDesc i ψ s =
      F.expandedLocalizedDescCell i ψ s p :=
  enrichedLocalizationCell_desc _ _ _ p

/-- **Exact unconditional colimit of `χ_W` (HTT Remark A.3.5.8).** For every poset `A`,
every `A`-filtered enriched category `C`, every `i : [1]_V ⟶ E` and every family `ψ`,
`C[(∑_w π_0(U(w)))⁻¹]` is the colimit of `χ_W : a ↦ C≤a[W_a⁻¹]`. -/
def isColimitExpandedLocalizedCocone : IsColimit (F.expandedLocalizedCocone i ψ) where
  desc s := F.expandedLocalizedDesc i ψ s
  fac s a := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · change toEnrichedLocalization i _ ≫ F.expandedLocalizedStageLeg i ψ a ≫ _ = _
      erw [toEnrichedLocalization_expandedLocalizedStageLeg_assoc,
        toEnrichedLocalization_expandedLocalizedDesc, stageι_desc]
      rfl
    · change enrichedLocalizationCell i _ w ≫ F.expandedLocalizedStageLeg i ψ a ≫ _ = _
      erw [enrichedLocalizationCell_expandedLocalizedStageLeg_assoc,
        enrichedLocalizationCell_expandedLocalizedDesc]
      rfl
  uniq s m hm := by
    refine enrichedLocalization_hom_ext ?_ fun p ↦ ?_
    · erw [toEnrichedLocalization_expandedLocalizedDesc]
      refine desc_uniq (stageCoconeOfLocalized s) _ fun a ↦ ?_
      change F.stageι a ≫ toEnrichedLocalization i (F.expandedFamily ψ) ≫ m =
        toEnrichedLocalization i _ ≫ s.ι.app a
      erw [← hm a, ← toEnrichedLocalization_expandedLocalizedStageLeg_assoc]
      rfl
    · rcases p with ⟨w, c⟩
      refine Quotient.inductionOn' c fun a ↦ ?_
      change enrichedLocalizationCell i (F.expandedFamily ψ)
          ⟨w, CategoryTheory.ConnectedComponents.mk a⟩ ≫ m =
        enrichedLocalizationCell i (F.expandedFamily ψ)
          ⟨w, CategoryTheory.ConnectedComponents.mk a⟩ ≫ F.expandedLocalizedDesc i ψ s
      erw [enrichedLocalizationCell_expandedLocalizedDesc, expandedLocalizedDescCell_mk,
        ← hm a.1, ← enrichedLocalizationCell_expandedLocalizedStageLeg_assoc F i ψ a.1 ⟨w, a.2⟩]
      rfl

/-- The canonical comparison map `C[(∑_w π_0(U(w)))⁻¹] ⟶ C[W⁻¹]` from the true colimit
of `χ_W` to `C[W⁻¹]`. -/
def expandedToLocalized :
    enrichedLocalization i (F.expandedFamily ψ) ⟶ enrichedLocalization i ψ :=
  enrichedLocalizationReindex ψ Sigma.fst fun _ ↦ rfl

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_expandedToLocalized :
    toEnrichedLocalization i (F.expandedFamily ψ) ≫ F.expandedToLocalized i ψ =
      toEnrichedLocalization i ψ :=
  toEnrichedLocalization_reindex i (F.expandedFamily ψ) ψ Sigma.fst fun _ ↦ rfl

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_expandedToLocalized (p : F.StageMarkComponent ψ) :
    enrichedLocalizationCell i (F.expandedFamily ψ) p ≫ F.expandedToLocalized i ψ =
      enrichedLocalizationCell i ψ p.1 :=
  enrichedLocalizationCell_reindex i (F.expandedFamily ψ) ψ Sigma.fst (fun _ ↦ rfl) p

@[reassoc (attr := simp)]
theorem expandedLocalizedStageLeg_expandedToLocalized (a : A) :
    F.expandedLocalizedStageLeg i ψ a ≫ F.expandedToLocalized i ψ =
      F.localizedStageLeg i ψ a := by
  refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
  · rw [toEnrichedLocalization_expandedLocalizedStageLeg_assoc,
      toEnrichedLocalization_expandedToLocalized, toEnrichedLocalization_localizedStageLeg]
  · rw [enrichedLocalizationCell_expandedLocalizedStageLeg_assoc,
      enrichedLocalizationCell_expandedToLocalized, enrichedLocalizationCell_localizedStageLeg]

/-- The cocone isomorphism induced when `expandedToLocalized` is an isomorphism. -/
def expandedLocalizedCoconeIsoOfIsIso (h : IsIso (F.expandedToLocalized i ψ)) :
    F.expandedLocalizedCocone i ψ ≅ F.localizedCocone i ψ where
  hom :=
    { hom := F.expandedToLocalized i ψ
      w a := F.expandedLocalizedStageLeg_expandedToLocalized i ψ a }
  inv :=
    { hom := @inv _ _ _ _ (F.expandedToLocalized i ψ) h
      w a := by
        have := h
        change F.localizedStageLeg i ψ a ≫ inv (F.expandedToLocalized i ψ) =
          F.expandedLocalizedStageLeg i ψ a
        rw [← F.expandedLocalizedStageLeg_expandedToLocalized i ψ a, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id] }
  hom_inv_id := by
    have := h
    exact CoconeMorphism.ext _ _ (IsIso.hom_inv_id (F.expandedToLocalized i ψ))
  inv_hom_id := by
    have := h
    exact CoconeMorphism.ext _ _ (IsIso.inv_hom_id (F.expandedToLocalized i ψ))

/-- The canonical cocone `F.localizedCocone i ψ` is a colimit cocone if and only if the
comparison map `F.expandedToLocalized i ψ : C[(∑_w π_0(U(w)))⁻¹] ⟶ C[W⁻¹]` is an
isomorphism. -/
theorem isColimit_localizedCocone_iff_isIso_expandedToLocalized :
    Nonempty (IsColimit (F.localizedCocone i ψ)) ↔ IsIso (F.expandedToLocalized i ψ) := by
  constructor
  · rintro ⟨hc⟩
    let e := (F.isColimitExpandedLocalizedCocone i ψ).coconePointUniqueUpToIso hc
    have heq : e.hom = F.expandedToLocalized i ψ := by
      refine (F.isColimitExpandedLocalizedCocone i ψ).hom_ext fun a ↦ ?_
      have h1 : (F.expandedLocalizedCocone i ψ).ι.app a ≫ e.hom = (F.localizedCocone i ψ).ι.app a :=
        (F.isColimitExpandedLocalizedCocone i ψ).comp_coconePointUniqueUpToIso_hom hc a
      exact h1.trans (F.expandedLocalizedStageLeg_expandedToLocalized i ψ a).symm
    rw [← heq]
    exact e.isIso_hom
  · intro h
    exact ⟨IsColimit.ofIsoColimit (F.isColimitExpandedLocalizedCocone i ψ)
      (F.expandedLocalizedCoconeIsoOfIsIso i ψ h)⟩

/-! ### Part 2: Sharp positive strengthenings of HTT Remark A.3.5.8 -/

/-- If every `U(w) = {a : A // F.MemStage ψ a w}` is nonempty and connected, then
`F.expandedToLocalized i ψ` is an isomorphism. -/
theorem isIso_expandedToLocalized_of_connected
    (hconn : ∀ w : W, IsConnected (F.StageUpperBounds ψ w)) :
    IsIso (F.expandedToLocalized i ψ) := by
  have hnonempty : ∀ w : W, Nonempty (F.StageUpperBounds ψ w) := fun w ↦ (hconn w).is_nonempty
  let inv : enrichedLocalization i ψ ⟶ enrichedLocalization i (F.expandedFamily ψ) :=
    enrichedLocalizationDesc (toEnrichedLocalization i (F.expandedFamily ψ))
      (fun w ↦ enrichedLocalizationCell i (F.expandedFamily ψ)
        ⟨w, CategoryTheory.ConnectedComponents.mk (Classical.choice (hnonempty w))⟩)
      fun w ↦ enrichedLocalizationCell_condition i (F.expandedFamily ψ) _
  refine ⟨inv, ?_, ?_⟩
  · refine enrichedLocalization_hom_ext ?_ fun p ↦ ?_
    · dsimp only [inv]
      rw [toEnrichedLocalization_expandedToLocalized_assoc, toEnrichedLocalization_desc,
        Category.comp_id]
    · dsimp only [inv]
      rw [enrichedLocalizationCell_expandedToLocalized_assoc, enrichedLocalizationCell_desc,
        Category.comp_id]
      rcases p with ⟨w, c⟩
      refine Quotient.inductionOn' c fun a ↦ ?_
      have hz : Zigzag (Classical.choice (hnonempty w)) a :=
        @isPreconnected_zigzag _ _ (hconn w).toIsPreconnected _ _
      have heq : CategoryTheory.ConnectedComponents.mk (Classical.choice (hnonempty w)) =
          CategoryTheory.ConnectedComponents.mk a := Quotient.sound hz
      rw [heq]
  · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · dsimp only [inv]
      rw [toEnrichedLocalization_desc_assoc, toEnrichedLocalization_expandedToLocalized,
        Category.comp_id]
    · dsimp only [inv]
      rw [enrichedLocalizationCell_desc_assoc, enrichedLocalizationCell_expandedToLocalized,
        Category.comp_id]

/-- **HTT Remark A.3.5.8 under connectedness of stage upper bounds.** `C[W⁻¹]` is the colimit
of `χ_W` whenever for every mark `w ∈ W` the subposet `{a : A // F.MemStage ψ a w}` is
nonempty and connected. This strictly generalizes `isColimitLocalizedCocone`. -/
def isColimitLocalizedCoconeOfConnected
    (hconn : ∀ w : W, IsConnected (F.StageUpperBounds ψ w)) :
    IsColimit (F.localizedCocone i ψ) :=
  IsColimit.ofIsoColimit (F.isColimitExpandedLocalizedCocone i ψ)
    (F.expandedLocalizedCoconeIsoOfIsIso i ψ
      (F.isIso_expandedToLocalized_of_connected i ψ hconn))

/-- **HTT Remark A.3.5.8 for directed posets.** When `A` is a directed poset
(`IsDirectedOrder A`, e.g. any linear order, join-semilattice, or poset with top), `C[W⁻¹]`
is the colimit of `χ_W` for *every* family `ψ`, including arbitrary cross-rank marks over
pointed bases such as `ModuleCat ℤ`. -/
def isColimitLocalizedCoconeOfDirected [IsDirectedOrder A] :
    IsColimit (F.localizedCocone i ψ) :=
  F.isColimitLocalizedCoconeOfConnected i ψ fun w ↦ by
    have : Nonempty (F.StageUpperBounds ψ w) := by
      obtain ⟨a, hs, ht⟩ := directed_of (· ≤ ·)
        (F.rank ((ψ w).obj arrowSource)) (F.rank ((ψ w).obj arrowTarget))
      refine ⟨⟨a, fun x ↦ ?_⟩⟩
      change WalkingArrow.Obj (𝟙_ V) at x
      cases x
      exacts [hs, ht]
    refine zigzag_isConnected fun a b ↦ ?_
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1
    let c' : F.StageUpperBounds ψ w := ⟨c, a.2.mono hac⟩
    exact (Zigzag.of_hom (homOfLE (x := a) (y := c') hac)).trans
      (Zigzag.of_inv (homOfLE (x := b) (y := c') hbc))

/-- **HTT Remark A.3.5.8 for comparable-rank marks.** `C[W⁻¹]` is the colimit of `χ_W`
whenever every mark has comparable source and target ranks (in either direction). -/
def isColimitLocalizedCoconeOfComparable
    (hcomp : ∀ w : W,
      F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget) ∨
      F.rank ((ψ w).obj arrowTarget) ≤ F.rank ((ψ w).obj arrowSource)) :
    IsColimit (F.localizedCocone i ψ) :=
  F.isColimitLocalizedCoconeOfConnected i ψ fun w ↦ by
    rcases hcomp w with hst | hts
    · let a₀ : F.StageUpperBounds ψ w :=
        ⟨F.rank ((ψ w).obj arrowTarget), fun x ↦ by
          change WalkingArrow.Obj (𝟙_ V) at x
          cases x
          exacts [hst, le_rfl]⟩
      have : Nonempty (F.StageUpperBounds ψ w) := ⟨a₀⟩
      refine zigzag_isConnected fun a b ↦ ?_
      have ha : a₀ ≤ a := a.2 arrowTarget
      have hb : a₀ ≤ b := b.2 arrowTarget
      exact (Zigzag.of_inv (homOfLE ha)).trans (Zigzag.of_hom (homOfLE hb))
    · let a₀ : F.StageUpperBounds ψ w :=
        ⟨F.rank ((ψ w).obj arrowSource), fun x ↦ by
          change WalkingArrow.Obj (𝟙_ V) at x
          cases x
          exacts [le_rfl, hts]⟩
      have : Nonempty (F.StageUpperBounds ψ w) := ⟨a₀⟩
      refine zigzag_isConnected fun a b ↦ ?_
      have ha : a₀ ≤ a := a.2 arrowSource
      have hb : a₀ ≤ b := b.2 arrowSource
      exact (Zigzag.of_inv (homOfLE ha)).trans (Zigzag.of_hom (homOfLE hb))

/-- **HTT Remark A.3.5.8 for epimorphic localization cells.** If `i : [1]_V ⟶ E` is an
epimorphism in `Cat_V` and every mark belongs to at least one stage, then `C[W⁻¹]` is the
colimit of `χ_W` (even when `U(w)` is disconnected). -/
def isColimitLocalizedCoconeOfEpi [Epi i]
    (hcov : ∀ w : W, ∃ a : A, F.MemStage ψ a w) :
    IsColimit (F.localizedCocone i ψ) := by
  have hiso : IsIso (F.expandedToLocalized i ψ) := by
    let inv : enrichedLocalization i ψ ⟶ enrichedLocalization i (F.expandedFamily ψ) :=
      enrichedLocalizationDesc (toEnrichedLocalization i (F.expandedFamily ψ))
        (fun w ↦ enrichedLocalizationCell i (F.expandedFamily ψ)
          ⟨w, CategoryTheory.ConnectedComponents.mk
            (⟨(hcov w).choose, (hcov w).choose_spec⟩ : F.StageUpperBounds ψ w)⟩)
        fun w ↦ enrichedLocalizationCell_condition i (F.expandedFamily ψ) _
    refine ⟨inv, ?_, ?_⟩
    · refine enrichedLocalization_hom_ext ?_ fun p ↦ ?_
      · dsimp only [inv]
        rw [toEnrichedLocalization_expandedToLocalized_assoc, toEnrichedLocalization_desc,
          Category.comp_id]
      · dsimp only [inv]
        rw [enrichedLocalizationCell_expandedToLocalized_assoc, enrichedLocalizationCell_desc,
          Category.comp_id]
        apply (cancel_epi i).1
        rw [enrichedLocalizationCell_condition, enrichedLocalizationCell_condition]
    · refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
      · dsimp only [inv]
        rw [toEnrichedLocalization_desc_assoc, toEnrichedLocalization_expandedToLocalized,
          Category.comp_id]
      · dsimp only [inv]
        rw [enrichedLocalizationCell_desc_assoc, enrichedLocalizationCell_expandedToLocalized,
          Category.comp_id]
  exact IsColimit.ofIsoColimit (F.isColimitExpandedLocalizedCocone i ψ)
    (F.expandedLocalizedCoconeIsoOfIsIso i ψ hiso)

/-! ### Part 3: Disconnected upper-bounds obstruction -/

/-- If a mark `w` has two stage upper bounds in different connected components of `U(w)`, and
some functor `f : C ⟶ D` extends to `C[W⁻¹]` with two distinct extensions `e₀ ≠ e₁ : E ⟶ D`
of `ψ w ≫ f` along `i`, then `F.localizedCocone i ψ` is not a colimit cocone. -/
theorem isEmpty_isColimit_localizedCocone_of_disconnected
    {w₀ : W} (a b : F.StageUpperBounds ψ w₀)
    (hneq : CategoryTheory.ConnectedComponents.mk a ≠ CategoryTheory.ConnectedComponents.mk b)
    {D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) (e : W → (E ⟶ D))
    (he : ∀ w, i ≫ e w = ψ w ≫ f) (e' : E ⟶ D) (he' : i ≫ e' = ψ w₀ ≫ f)
    (hdiff : e' ≠ e w₀) :
    IsEmpty (IsColimit (F.localizedCocone i ψ)) := by
  classical
  refine ⟨fun hc ↦ ?_⟩
  have : IsIso (F.expandedToLocalized i ψ) :=
    (F.isColimit_localizedCocone_iff_isIso_expandedToLocalized i ψ).1 ⟨hc⟩
  let pA : F.StageMarkComponent ψ := ⟨w₀, CategoryTheory.ConnectedComponents.mk a⟩
  let pB : F.StageMarkComponent ψ := ⟨w₀, CategoryTheory.ConnectedComponents.mk b⟩
  have hpneq : pB ≠ pA := by
    intro hp
    exact hneq.symm (eq_of_heq (Sigma.mk.inj_iff.1 hp).2)
  let g : enrichedLocalization i (F.expandedFamily ψ) ⟶ D :=
    enrichedLocalizationDesc f
      (fun p ↦ if p = pA then e' else e p.1)
      fun p ↦ by
        split_ifs with h
        · subst h
          exact he'
        · exact he p.1
  have hfac : ∀ p : F.StageMarkComponent ψ,
      enrichedLocalizationCell i (F.expandedFamily ψ) p ≫ g =
        enrichedLocalizationCell i ψ p.1 ≫ inv (F.expandedToLocalized i ψ) ≫ g := by
    intro p
    rw [← enrichedLocalizationCell_expandedToLocalized_assoc, IsIso.hom_inv_id_assoc]
  have heq : enrichedLocalizationCell i (F.expandedFamily ψ) pA ≫ g =
      enrichedLocalizationCell i (F.expandedFamily ψ) pB ≫ g :=
    (hfac pA).trans (hfac pB).symm
  dsimp only [g] at heq
  rw [enrichedLocalizationCell_desc, enrichedLocalizationCell_desc] at heq
  simp only [↓reduceIte, hpneq] at heq
  exact hdiff heq

end ExpandedColimit

end EnrichedFiltration

/-! ### Part 4: Universal cross-rank counterexample -/

namespace CrossRankCounterexample

/-- The 2-element discrete poset `{zero, one}` with `a ≤ b ↔ a = b`. -/
inductive TwoRank : Type w where
  | zero
  | one

instance : PartialOrder TwoRank.{w} where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

section General

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- Mapping objects of the discrete 2-object `V`-enriched category: `𝟙_ V` on the diagonal
and `⊥_ V` off the diagonal. -/
def twoObjHom : TwoRank.{w} → TwoRank.{w} → V
  | .zero, .zero => 𝟙_ V
  | .one, .one => 𝟙_ V
  | .zero, .one => ⊥_ V
  | .one, .zero => ⊥_ V

/-- Identity morphisms of the discrete 2-object `V`-enriched category. -/
def twoObjId : ∀ a : TwoRank.{w}, 𝟙_ V ⟶ twoObjHom V a a
  | .zero => 𝟙 (𝟙_ V)
  | .one => 𝟙 (𝟙_ V)

/-- Composition morphisms of the discrete 2-object `V`-enriched category. -/
def twoObjComp :
    ∀ a b c : TwoRank.{w}, (twoObjHom V a b ⊗ twoObjHom V b c) ⟶ twoObjHom V a c
  | .zero, .zero, .zero => (λ_ (𝟙_ V)).hom
  | .zero, .zero, .one => (λ_ (⊥_ V)).hom
  | .zero, .one, .zero => (WalkingArrow.initialTensor (⊥_ V)).to _
  | .zero, .one, .one => (ρ_ (⊥_ V)).hom
  | .one, .zero, .zero => (ρ_ (⊥_ V)).hom
  | .one, .zero, .one => (WalkingArrow.initialTensor (⊥_ V)).to _
  | .one, .one, .zero => (λ_ (⊥_ V)).hom
  | .one, .one, .one => (λ_ (𝟙_ V)).hom

/-- The `V`-enriched category structure on `TwoRank.{w}` with trivial off-diagonal homs. -/
instance twoObjEnrichment : EnrichedCategory V TwoRank.{w} where
  Hom := twoObjHom V
  id := twoObjId V
  comp := twoObjComp V
  id_comp := by
    rintro (_ | _) (_ | _) <;> simp [twoObjHom, twoObjId, twoObjComp]
  comp_id := by
    rintro (_ | _) (_ | _) <;> simp [twoObjHom, twoObjId, twoObjComp, unitors_equal]
  assoc := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _)
    all_goals simp only [twoObjHom, twoObjComp]
    all_goals first
      | apply (WalkingArrow.initialTensor _).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (WalkingArrow.initialTensor _)).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (WalkingArrow.tensorInitial _)).hom_ext
      | monoidal

/-- The discrete 2-object `V`-enriched category `twoObjCat V`. -/
def twoObjCat : EnrichedCat.{w, u, w} V :=
  EnrichedCat.of V TwoRank.{w}

/-- The identity `TwoRank`-filtration on `twoObjCat V`. -/
def twoObjFiltration : EnrichedFiltration TwoRank.{w} (twoObjCat V) where
  rank x := x
  isInitial_hom c d h := by
    change TwoRank.{w} at c d
    cases c <;> cases d
    · exact absurd rfl h
    · exact ⟨initialIsInitial⟩
    · exact ⟨initialIsInitial⟩
    · exact absurd rfl h

variable {V}

/-- A cross-rank mark `PUnit → ([1]_V ⟶ twoObjCat V)` constructed from a morphism
`z : 𝟙_ V ⟶ ⊥_ V`. -/
def crossRankMark (z : 𝟙_ V ⟶ ⊥_ V) :
    PUnit.{w + 1} → (walkingArrow (𝟙_ V) ⟶ twoObjCat V) :=
  fun _ ↦ WalkingArrow.desc (𝟙_ V) TwoRank.zero TwoRank.one z

/-- No stage of `twoObjFiltration V` contains `crossRankMark z`. -/
theorem not_memStage_crossRank (z : 𝟙_ V ⟶ ⊥_ V) (a : TwoRank.{w}) (w : PUnit.{w + 1}) :
    ¬ (twoObjFiltration V).MemStage (crossRankMark z) a w := by
  intro ha
  have h0 : TwoRank.zero = a := ha EnrichedFiltration.arrowSource
  have h1 : TwoRank.one = a := ha EnrichedFiltration.arrowTarget
  exact TwoRank.noConfusion (h0.trans h1.symm)

/-- The index set `∑ w, π_0(U(w))` of the expanded colimit is empty for `crossRankMark z`. -/
theorem isEmpty_stageMarkComponent_crossRank (z : 𝟙_ V ⟶ ⊥_ V) :
    IsEmpty ((twoObjFiltration V).StageMarkComponent (crossRankMark z)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases p with ⟨w, c⟩
  refine Quotient.inductionOn' c fun a ↦ ?_
  exact not_memStage_crossRank z a.1 w a.2

/-- Localizing at an empty family is an isomorphism. -/
theorem isIso_toEnrichedLocalization_of_isEmpty
    [HasPushouts (EnrichedCat.{w,u,w} V)]
    {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    {W : Type w} [IsEmpty W] (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    IsIso (toEnrichedLocalization i ψ) := by
  let inv : enrichedLocalization i ψ ⟶ C :=
    enrichedLocalizationDesc (𝟙 C) (fun w ↦ isEmptyElim w) (fun w ↦ isEmptyElim w)
  refine ⟨inv, toEnrichedLocalization_desc _ _ _, ?_⟩
  refine enrichedLocalization_hom_ext ?_ fun w ↦ isEmptyElim w
  rw [toEnrichedLocalization_desc_assoc, Category.id_comp, Category.comp_id]

/-- For `crossRankMark z`, `twoObjCat V` is canonically isomorphic to the true colimit of
`χ_W`, and `localizedCocone` is a colimit cocone if and only if
`toEnrichedLocalization i (crossRankMark z)` is an isomorphism. -/
theorem isColimit_localizedCocone_crossRank_iff
    [HasPushouts (EnrichedCat.{w,u,w} V)]
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E) (z : 𝟙_ V ⟶ ⊥_ V) :
    Nonempty (IsColimit ((twoObjFiltration V).localizedCocone i (crossRankMark z))) ↔
      IsIso (toEnrichedLocalization i (crossRankMark z)) := by
  have : IsEmpty ((twoObjFiltration V).StageMarkComponent (crossRankMark z)) :=
    isEmpty_stageMarkComponent_crossRank z
  have : IsIso (toEnrichedLocalization i ((twoObjFiltration V).expandedFamily (crossRankMark z))) :=
    isIso_toEnrichedLocalization_of_isEmpty i _
  rw [(twoObjFiltration V).isColimit_localizedCocone_iff_isIso_expandedToLocalized i
    (crossRankMark z)]
  rw [← (twoObjFiltration V).toEnrichedLocalization_expandedToLocalized i (crossRankMark z)]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    IsIso.of_isIso_comp_left
      (toEnrichedLocalization i ((twoObjFiltration V).expandedFamily (crossRankMark z)))
      ((twoObjFiltration V).expandedToLocalized i (crossRankMark z))⟩

end General

section ModelRefutation

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private def isInitial_homotopyBase_initial :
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
private theorem weakEquivalence_of_isIso_homotopyBase_map {X Y : V} (f : X ⟶ Y)
    [IsIso ((homotopyBase V).map f)] : WeakEquivalence f := by
  let L := homotopyBase V
  let E := Localization.uniq (weakEquivalences V).Q L (weakEquivalences V)
  let α : (weakEquivalences V).Q ⋙ E.functor ≅ L :=
    Localization.compUniqFunctor (weakEquivalences V).Q L (weakEquivalences V)
  have : IsIso ((E.functor).map ((weakEquivalences V).Q.map f)) :=
    (NatIso.isIso_map_iff α f).2 inferInstance
  have : IsIso ((weakEquivalences V).Q.map f) := isIso_of_reflects_iso _ E.functor
  exact (weakEquivalence_iff_localization_isIso f).2 inferInstance

/-- In any monoidal model category `V` with monoidal weak equivalences and initial-preserving
tensor, if `initial.to (𝟙_ V)` is not a weak equivalence (i.e. `V` is homotopically
nontrivial), then the cross-rank arrow `crossRankMark z PUnit.unit` is *not* an equivalence
in the homotopy category of `twoObjCat V`. -/
theorem not_isIso_localizedClassifiedEdge_crossRank
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) (z : 𝟙_ V ⟶ ⊥_ V) :
    ¬ IsIso (localizedClassifiedEdge (crossRankMark z PUnit.unit)) := by
  intro hiso
  let L := homotopyBase V
  let f : ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment L (twoObjCat V) from TwoRank.zero) ⟶
      ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment L (twoObjCat V) from TwoRank.one) :=
    localizedClassifiedEdge (crossRankMark z PUnit.unit)
  have : IsIso f := hiso
  let k : 𝟙_ (localizedBase V) ⟶ L.obj (⊥_ V) :=
    ForgetEnrichment.homTo (localizedBase V) (inv f)
  have hfk : ForgetEnrichment.homOf (localizedBase V)
      (X := (show TransportEnrichment L (twoObjCat V) from TwoRank.zero))
      (Y := (show TransportEnrichment L (twoObjCat V) from TwoRank.one))
      (ε L ≫ L.map z) ≫
    ForgetEnrichment.homOf (localizedBase V)
      (X := (show TransportEnrichment L (twoObjCat V) from TwoRank.one))
      (Y := (show TransportEnrichment L (twoObjCat V) from TwoRank.zero))
      k = 𝟙 _ := by
    change f ≫ inv f = 𝟙 _
    exact IsIso.hom_inv_id f
  rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId] at hfk
  have hcomp :
      (λ_ (𝟙_ (localizedBase V))).inv ≫ ((ε L ≫ L.map z) ⊗ₘ k) ≫
        μ L (⊥_ V) (⊥_ V) ≫ L.map (twoObjComp V .zero .one .zero) =
      ε L ≫ L.map (𝟙 (𝟙_ V)) :=
    congrArg (ForgetEnrichment.homTo (localizedBase V)) hfk
  have hfac : (twoObjComp V .zero .one .zero : (⊥_ V) ⊗ (⊥_ V) ⟶ 𝟙_ V) =
      (WalkingArrow.initialTensor (⊥_ V)).to (⊥_ V) ≫ initial.to (𝟙_ V) :=
    (WalkingArrow.initialTensor (⊥_ V)).hom_ext _ _
  have hmap : L.map (twoObjComp V .zero .one .zero) =
      L.map ((WalkingArrow.initialTensor (⊥_ V)).to (⊥_ V)) ≫ L.map (initial.to (𝟙_ V)) := by
    rw [← L.map_comp]
    exact congrArg L.map hfac
  erw [hmap, L.map_id, Category.comp_id] at hcomp
  let s : L.obj (𝟙_ V) ⟶ L.obj (⊥_ V) :=
    inv (ε L) ≫ (λ_ (𝟙_ (localizedBase V))).inv ≫ ((ε L ≫ L.map z) ⊗ₘ k) ≫
      μ L (⊥_ V) (⊥_ V) ≫ L.map ((WalkingArrow.initialTensor (⊥_ V)).to (⊥_ V))
  have hsec : s ≫ L.map (initial.to (𝟙_ V)) = 𝟙 (L.obj (𝟙_ V)) := by
    dsimp only [s]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    erw [hcomp]
    exact IsIso.inv_hom_id (ε L)
  have hret : L.map (initial.to (𝟙_ V)) ≫ s = 𝟙 (L.obj (⊥_ V)) :=
    isInitial_homotopyBase_initial.hom_ext _ _
  have : IsIso (L.map (initial.to (𝟙_ V))) := ⟨s, hret, hsec⟩
  exact hnt (weakEquivalence_of_isIso_homotopyBase_map (initial.to (𝟙_ V)))

/-- **Universal cross-rank refutation of HTT Remark A.3.5.8 (homotopy level).**
For any homotopically nontrivial monoidal model category `V` admitting a map
`z : 𝟙_ V ⟶ ⊥_ V`, any enriched model structure with `enrichedWeakEquivalences V`, and any
factorization `[1]_V ⟶ E ⟶ [1]_V~` with `WeakEquivalence e`, the localization map
`toEnrichedLocalization i (crossRankMark z)` is not even a weak equivalence. -/
theorem not_weakEquivalence_toEnrichedLocalization_crossRank
    [ModelCategory (EnrichedCat.{w,u,w} V)]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) (z : 𝟙_ V ⟶ ⊥_ V)
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e] :
    ¬ WeakEquivalence (toEnrichedLocalization i (crossRankMark z)) := by
  intro hw
  have h1 : IsIso (localizedClassifiedEdge
      (crossRankMark z PUnit.unit ≫ toEnrichedLocalization i (crossRankMark z))) :=
    isIso_localizedClassifiedEdge_toEnrichedLocalization i (crossRankMark z) hW e he PUnit.unit
  have h2 : IsIso (localizedClassifiedEdge (crossRankMark z PUnit.unit)) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW
      (crossRankMark z PUnit.unit) (toEnrichedLocalization i (crossRankMark z))).1 h1
  exact not_isIso_localizedClassifiedEdge_crossRank hnt z h2

/-- The canonical comparison map `colim χ_W ⟶ C[W⁻¹]` (`expandedToLocalized`) is not even
a weak equivalence in the cross-rank counterexample. -/
theorem not_weakEquivalence_expandedToLocalized_crossRank
    [ModelCategory (EnrichedCat.{w,u,w} V)]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) (z : 𝟙_ V ⟶ ⊥_ V)
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e] :
    ¬ WeakEquivalence ((twoObjFiltration V).expandedToLocalized i (crossRankMark z)) := by
  have : IsEmpty ((twoObjFiltration V).StageMarkComponent (crossRankMark z)) :=
    isEmpty_stageMarkComponent_crossRank z
  have : IsIso (toEnrichedLocalization i ((twoObjFiltration V).expandedFamily (crossRankMark z))) :=
    isIso_toEnrichedLocalization_of_isEmpty i _
  intro hw
  have hw' : WeakEquivalence (toEnrichedLocalization i (crossRankMark z)) := by
    rw [← (twoObjFiltration V).toEnrichedLocalization_expandedToLocalized i (crossRankMark z)]
    infer_instance
  exact not_weakEquivalence_toEnrichedLocalization_crossRank hW hnt z i e he hw'

/-- **Universal cross-rank refutation of HTT Remark A.3.5.8 (strict colimit level).**
Under the same hypotheses, `F.localizedCocone i (crossRankMark z)` is never a colimit
cocone. -/
theorem isEmpty_isColimit_localizedCocone_crossRank
    [ModelCategory (EnrichedCat.{w,u,w} V)]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hnt : ¬ WeakEquivalence (initial.to (𝟙_ V))) (z : 𝟙_ V ⟶ ⊥_ V)
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [WeakEquivalence e] :
    IsEmpty (IsColimit ((twoObjFiltration V).localizedCocone i (crossRankMark z))) := by
  refine ⟨fun hc ↦ ?_⟩
  have : IsIso (toEnrichedLocalization i (crossRankMark z)) :=
    (isColimit_localizedCocone_crossRank_iff i z).1 ⟨hc⟩
  exact not_weakEquivalence_toEnrichedLocalization_crossRank hW hnt z i e he inferInstance

end ModelRefutation

end CrossRankCounterexample

/-! ### Part 5: Concrete refutation on the nontrivial excellent base `ModuleCat R` -/

section ModuleCatRefutation

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable (R : Type u) [CommRing R]

/-- `ModuleCat.{u} R` with the trivial model structure (HTT Example A.2.1.2) is an
excellent model category (HTT Example A.3.2.19). -/
theorem isExcellentModelCategory_moduleCat :
    haveI : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
      isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
    letI := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
    letI := trivialModelStructure (ModuleCat.{u} R)
    IsExcellentModelCategory (ModuleCat.{u} R) := by
  let : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
    isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
  exact isExcellentModelCategory_trivial (ModuleCat.{u} R)

/-- Over a nontrivial commutative ring `R`, the map `0 ⟶ R` from the initial object to the
monoidal unit of `ModuleCat.{u} R` is not an isomorphism, hence not a weak equivalence in
the trivial model structure. -/
theorem not_weakEquivalence_initial_to_unit_moduleCat [Nontrivial R] :
    haveI : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
      isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
    letI := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
    letI := trivialModelStructure (ModuleCat.{u} R)
    ¬ WeakEquivalence (initial.to (𝟙_ (ModuleCat.{u} R))) := by
  let : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
    isLocallyPresentable_of_isGrothendieckAbelian (ModuleCat.{u} R)
  let := hasFiniteLimits_of_isLocallyPresentable (ModuleCat.{u} R)
  let := trivialModelStructure (ModuleCat.{u} R)
  intro hw
  have : IsIso (initial.to (𝟙_ (ModuleCat.{u} R))) :=
    (trivialModelStructure_weakEquivalence_iff _ _).1 hw
  have hzero : initial.to (𝟙_ (ModuleCat.{u} R)) = 0 := initialIsInitial.hom_ext _ _
  have hid : (𝟙 (𝟙_ (ModuleCat.{u} R))) = 0 := by
    calc
      𝟙 (𝟙_ (ModuleCat.{u} R)) =
          inv (initial.to (𝟙_ (ModuleCat.{u} R))) ≫ initial.to (𝟙_ (ModuleCat.{u} R)) :=
        (IsIso.inv_hom_id _).symm
      _ = inv (initial.to (𝟙_ (ModuleCat.{u} R))) ≫ 0 :=
        congrArg (inv (initial.to (𝟙_ (ModuleCat.{u} R))) ≫ ·) hzero
      _ = 0 := comp_zero
  have h10 : (1 : R) = 0 := by
    have := congrArg (fun f : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) ↦ f (1 : R)) hid
    exact this
  exact one_ne_zero h10

/-- **Formal refutation of HTT Remark A.3.5.8 on a nontrivial excellent base.**
Let `R` be a nontrivial commutative ring (for instance `R = ℤ`), and endow `V = ModuleCat R`
with the trivial model structure, which is an excellent model category (`hExc`). In the
HTT Proposition A.3.2.4 enriched model structure `hExc.enrichedModel` on `Cat_V`:
1. There exists a Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~` with `Cofibration i`
   and `WeakEquivalence e`.
2. For *every* Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~`, on the `TwoRank`-filtered
   enriched category `twoObjCat V` with the single cross-rank zero mark `crossRankMark 0`,
   the canonical comparison map `colim χ_W ⟶ C[W⁻¹]` is not even a weak equivalence, and
   `localizedCocone` is not a colimit cocone. -/
theorem refute_remark_A_3_5_8_moduleCat [Nontrivial R] :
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
      ¬ WeakEquivalence
          ((CrossRankCounterexample.twoObjFiltration (ModuleCat.{u} R)).expandedToLocalized
            i (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))) ∧
      IsEmpty (IsColimit
          ((CrossRankCounterexample.twoObjFiltration (ModuleCat.{u} R)).localizedCocone
            i (CrossRankCounterexample.crossRankMark (0 : 𝟙_ (ModuleCat.{u} R) ⟶ ⊥_ _))))) := by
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
  refine ⟨?_, ?_⟩
  · let fac := MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{u, u + 1, u} (ModuleCat.{u} R)))
      (trivialFibrations (EnrichedCat.{u, u + 1, u} (ModuleCat.{u} R)))
      (walkingArrowToIsomorphism (ModuleCat.{u} R))
    refine ⟨fac.Z, fac.i, fac.p, fac.fac, (cofibration_iff _).2 fac.hi,
      ((mem_trivialFibrations_iff _).1 fac.hp).2⟩
  · intro E i e he _ _
    have hnt := not_weakEquivalence_initial_to_unit_moduleCat R
    exact ⟨CrossRankCounterexample.not_weakEquivalence_expandedToLocalized_crossRank
        hExc.enrichedModel_weakEquivalences hnt 0 i e he,
      CrossRankCounterexample.isEmpty_isColimit_localizedCocone_crossRank
        hExc.enrichedModel_weakEquivalences hnt 0 i e he⟩

end ModuleCatRefutation

end

end HigherToposTheory.EnrichedModel
