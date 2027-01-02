/-
The specialization of terminal-cell replacement to a family of horns follows
LeanFormalizations/Quasicategories/FilteredColimitKanReplacement.lean at
add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The Lean Formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.TypesPushouts
import all LeanFormalizations.CategoryTheory.FilteredColimitCellAttachment
import all LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Filtered-colimit-preserving quasicategory replacement

[HTT Proposition 5.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=405),
printed pp. 387–388 (April 2017), uses a quasicategory replacement that preserves
inclusions and filtered colimits. Iterating simultaneous attachment of inner
horns gives such a replacement, with an inner-anodyne unit.

The proof opens the implementation of the pinned terminal-cell functor to
check the maps of its actual tower. At each attachment, simplices outside the
attaching boundary keep distinct labels in the pushout. Colimits of filtered
diagrams of monomorphisms are monomorphisms, so this also holds for the whole
tower. In `SSet.{u}` the separate colimit-preservation statement applies to
filtered index categories small in universe `u`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open HomotopicalAlgebra LeanFormalizations.CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev InnerHornIndex := ULift.{u}
  (Σ n : ℕ, {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)})

private abbrev innerHornCell (i : InnerHornIndex.{u}) :
    (Λ[i.down.1 + 2, i.down.2.1] : SSet.{u}) ⟶ Δ[i.down.1 + 2] :=
  Λ[i.down.1 + 2, i.down.2.1].ι

/-- The sequential attachment of all inner horns, with colimit taken at `ℕ`. -/
def filteredColimitQuasicategoryReplacement : SSet.{u} ⥤ SSet.{u} :=
  terminalCellReplacement innerHornCell.{u}

/-- The stage-zero inclusion into the sequential inner-horn replacement. -/
def filteredColimitQuasicategoryReplacementUnit :
    𝟭 SSet.{u} ⟶ filteredColimitQuasicategoryReplacement.{u} :=
  terminalCellReplacementUnit innerHornCell.{u}

instance quasicategory_filteredColimitQuasicategoryReplacement (X : SSet.{u}) :
    (filteredColimitQuasicategoryReplacement.obj X).Quasicategory := by
  apply quasicategory_of_hasLiftingProperty _ terminalIsTerminal
  intro n i hi₀ hi₁
  obtain _ | _ | n := n
  · grind
  · grind
  exact hasLiftingProperty_terminalCellReplacement innerHornCell.{u} X ⟨⟨n, ⟨i, hi₀, hi₁⟩⟩⟩

/-- The stage-zero inclusion into the sequential replacement is inner anodyne. -/
theorem innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit (X : SSet.{u}) :
    innerAnodyneExtensions (filteredColimitQuasicategoryReplacementUnit.app X) := by
  change innerHornInclusions.rlp.llp _
  apply innerHornInclusions.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ
  exact ⟨(terminalCellReplacementUnitCells innerHornCell.{u} X).transfiniteCompositionOfShape'
    (fun cell ↦ horn_ι_mem_innerHornInclusions cell.i.down.2.2.1 cell.i.down.2.2.2)⟩

/-- Each simplicial set is categorically equivalent to its sequential replacement. -/
theorem isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit (X : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (filteredColimitQuasicategoryReplacementUnit.app X) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit X)

/-- The sequential inner-horn replacement in `SSet.{u}` preserves colimits indexed by
`u`-small filtered categories. -/
theorem preservesColimitsOfShape_filteredColimitQuasicategoryReplacement
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J filteredColimitQuasicategoryReplacement.{u} :=
  preservesColimitsOfShape_terminalCellReplacement innerHornCell.{u}

private def evaluationCoproductIso {I : Type u} (A : I → SSet.{u})
    (d : SimplexCategoryᵒᵖ) : (∐ A).obj d ≅ (Σ i, (A i).obj d) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitOfHasCoproductOfPreservesColimit ((evaluation _ _).obj d) A)
    (Types.coproductColimitCocone (fun i ↦ (A i).obj d)).isColimit

@[reassoc (attr := simp)]
private theorem evaluationCoproductIso_ι {I : Type u} (A : I → SSet.{u})
    (d : SimplexCategoryᵒᵖ) (i : I) :
    (Limits.Sigma.ι A i).app d ≫ (evaluationCoproductIso A d).hom = ↾fun x ↦ ⟨i, x⟩ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCoproductOfPreservesColimit ((evaluation _ _).obj d) A)
    (Types.coproductColimitCocone (fun j ↦ (A j).obj d)).isColimit ⟨i⟩

-- The source and target coproducts of cells keep their tags under reindexing.
private theorem isPullback_coproduct_reindex {I J : Type u} (A B : J → SSet.{u})
    (f : ∀ j, A j ⟶ B j) (s : I → J) (hs : Function.Injective s) :
    IsPullback (Limits.Sigma.map' s (fun i ↦ 𝟙 (A (s i))))
      (Limits.Sigma.map (fun i ↦ f (s i))) (Limits.Sigma.map f)
      (Limits.Sigma.map' s (fun i ↦ 𝟙 (B (s i)))) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  let reindex (C : J → SSet.{u}) : (Σ i, (C (s i)).obj d) ⟶ (Σ j, (C j).obj d) :=
    ↾fun x ↦ ⟨s x.1, x.2⟩
  let cellMap : (Σ j, (A j).obj d) ⟶ (Σ j, (B j).obj d) :=
    ↾fun x ↦ ⟨x.1, (f x.1).app d x.2⟩
  let cellMap' : (Σ i, (A (s i)).obj d) ⟶ (Σ i, (B (s i)).obj d) :=
    ↾fun x ↦ ⟨x.1, (f (s x.1)).app d x.2⟩
  have h : IsPullback (reindex A) cellMap' cellMap (reindex B) := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, _⟩
      obtain rfl : i = j := hs (congrArg Sigma.fst h)
      obtain rfl : x = y := Sigma.mk.inj_iff.1 h |>.2 |> eq_of_heq
      rfl
    · rintro ⟨j, x⟩ ⟨i, y⟩ h
      obtain rfl : j = s i := congrArg Sigma.fst h
      refine ⟨⟨i, x⟩, rfl, ?_⟩
      exact congrArg (Sigma.mk i) (Sigma.mk.inj_iff.1 h |>.2 |> eq_of_heq)
  refine h.of_iso' (evaluationCoproductIso (fun i ↦ A (s i)) d) (evaluationCoproductIso A d)
    (evaluationCoproductIso (fun i ↦ B (s i)) d) (evaluationCoproductIso B d) ?_ ?_ ?_ ?_
  all_goals
    apply (isColimitOfHasCoproductOfPreservesColimit ((evaluation _ _).obj d) _).hom_ext
    rintro ⟨i⟩
    simp only [Cofan.mk_ι_app, evaluation_obj_map]
    rw [evaluationCoproductIso_ι_assoc, ← NatTrans.comp_app_assoc]
    first
    | rw [Limits.Sigma.ι_comp_map', Category.id_comp, evaluationCoproductIso_ι]
    | rw [Limits.Sigma.ι_map, NatTrans.comp_app, Category.assoc, evaluationCoproductIso_ι]
    rfl

private theorem isPullback_cancel_mono {P A X Y Z : SSet.{u}}
    {l : P ⟶ A} {t : P ⟶ X} {g : X ⟶ Y} {r : A ⟶ Z} {b : Y ⟶ Z} [Mono g]
    (h : IsPullback l (t ≫ g) r b) : IsPullback l t r (g ≫ b) := by
  have hm : IsPullback t (𝟙 P) g (t ≫ g) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  simpa only [Category.id_comp] using (hm.paste_vert h.flip).flip

-- Simplices outside the attaching boundary survive as distinct simplices.
private theorem injectiveOn_pushout_complement {A X B P : Type u}
    {t : A ⟶ X} {l : A ⟶ B} {r : X ⟶ P} {b : B ⟶ P} (h : IsPushout t l r b) :
    Set.InjOn b (Set.range l)ᶜ := by
  intro x hx y _hy eq
  change x ∉ Set.range l at hx
  exact eq_of_isPushout_of_notMem_range h.flip hx eq

open SmallObject in
-- The pushout of the old cells maps injectively into the new attachment. The
-- intersection with the old simplicial set is exactly the attached boundary.
private theorem mono_terminalCellAttachment_map {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i, A i ⟶ B i) [∀ i, Mono (f i)] {X Y : SSet.{u}} (g : X ⟶ Y) [Mono g] :
    Mono ((terminalCellAttachment f).map g) := by
  let tx := terminal.from X
  let ty := terminal.from Y
  let τ : Arrow.mk tx ⟶ Arrow.mk ty := terminalArrow.map g
  let : Mono τ.left := ‹Mono g›
  let tags (i : FunctorObjIndex f tx) : FunctorObjIndex f ty :=
    ⟨i.i, i.t ≫ τ.left, i.b ≫ τ.right, by simp⟩
  have injectiveTags : Function.Injective tags := by
    rintro ⟨i, t, b, ht⟩ ⟨j, s, c, hs⟩ e
    obtain rfl : i = j := congrArg FunctorObjIndex.i e
    simp only [tags, FunctorObjIndex.mk.injEq, true_and, heq_eq_eq] at e
    obtain rfl : t = s := (cancel_mono g).1 e.1
    obtain rfl : b = c := terminal.hom_ext _ _
    rfl
  have tagPullback : IsPullback (functorMapSrc f τ) (functorObjLeft f tx)
      (functorObjLeft f ty) (functorMapTgt f τ) :=
    isPullback_coproduct_reindex (functorObjSrcFamily f ty) (functorObjTgtFamily f ty)
      (functorObjLeftFamily f ty) tags injectiveTags
  let : Mono (functorObjLeft f ty) := inferInstanceAs (Mono (Limits.Sigma.map _))
  have targetPullback := Adhesive.isPullback_of_isPushout_of_mono_left (functorObj_isPushout f ty).flip
  have outerPullback := tagPullback.flip.paste_vert targetPullback
  rw [functorMapSrc_functorObjTop] at outerPullback
  have h := isPullback_cancel_mono outerPullback
  let : Mono (functorMapTgt f τ) :=
    MonoCoprod.mono_map'_of_injective (functorObjTgtFamily f ty) tags injectiveTags
  let : Mono (ιFunctorObj f ty) :=
    Adhesive.mono_of_isPushout_of_mono_right (functorObj_isPushout f ty)
  change Mono (functorMap f τ)
  rw [NatTrans.mono_iff_mono_app]
  intro d
  have facr := NatTrans.congr_app (ιFunctorObj_naturality f τ) d
  have facb : ρFunctorObj f tx ≫ functorMap f τ = functorMapTgt f τ ≫ ρFunctorObj f ty := by
    simp [functorMap, ρFunctorObj]
  have hp := h.flip.app d
  let : Mono ((τ.left ≫ ιFunctorObj f ty).app d) := inferInstance
  refine Types.mono_of_isPushout_of_isPullback ((functorObj_isPushout f tx).app d) hp facr
    (NatTrans.congr_app facb d) ?_
  have outside (x : (∐ functorObjTgtFamily f tx).obj d)
      (hx : x ∉ Set.range ((functorObjLeft f tx).app d)) :
      (functorMapTgt f τ).app d x ∉ Set.range ((functorObjLeft f ty).app d) := by
    rintro ⟨z, hz⟩
    obtain ⟨y, _, hy⟩ := Types.exists_of_isPullback (tagPullback.app d) z x hz
    exact hx ⟨y, hy⟩
  intro x y hx hy eq
  apply injective_of_mono ((functorMapTgt f τ).app d)
  exact injectiveOn_pushout_complement ((functorObj_isPushout f ty).app d)
    (outside x hx) (outside y hy) eq

instance filteredColimitQuasicategoryReplacement_preservesMonomorphisms :
    filteredColimitQuasicategoryReplacement.{u}.PreservesMonomorphisms where
  preserves {X Y} g hg := by
    have stagesMono (n : ℕ) : Mono ((terminalCellStage innerHornCell.{u} n).map g) := by
      induction n with
      | zero => exact hg
      | succ n ih =>
        exact mono_terminalCellAttachment_map innerHornCell.{u} _
    change Mono (colimMap ((terminalCellTower innerHornCell.{u}).flip.map g))
    let : (monomorphisms SSet.{u}).IsStableUnderColimitsOfShape ℕ := by
      change (monomorphisms (SimplexCategoryᵒᵖ ⥤ Type u)).IsStableUnderColimitsOfShape ℕ
      rw [← functorCategory_monomorphisms]
      infer_instance
    exact MorphismProperty.colimMap (W := monomorphisms SSet.{u}) _ stagesMono

end

end HigherToposTheory
