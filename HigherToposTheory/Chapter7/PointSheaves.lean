module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import LeanFormalizations.Quasicategories.CylinderMappingFiber

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationBaseChangeEquivalence
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Sheaves of spaces on a point

[HTT Remark 7.1.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733). Let `X` be a
topological space with exactly one point.

* `pointSheavesIso`: `Shv(X; C)` is the full subcategory `finalTargetArrows C` of `Fun(Δ¹, C)`
  spanned by the morphisms with final target, for every ∞-category `C`. The isomorphism is
  restriction along the isomorphism `Δ¹ ≅ N(U(X)ᵒᵖ)` given by `∅ ⊆ X`.
* `isCategoricalEquivalence_onePointTargetInclusion`: for `C = 𝒮` this ∞-category is equivalent to
  its full subcategory `onePointTargetArrows` spanned by the morphisms with target `Δ⁰`.
* `onePointTargetArrowsIso`: the latter is isomorphic to `𝒮`, by `(K ⟶ Δ⁰) ↦ K`.
* `isCategoricalEquivalence_sheafGlobalSections_point`: so the global sections functor
  `Shv(X) ⟶ 𝒮` is an equivalence. `spacesToPointSheaves` is a strict section.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.PointSheaves

noncomputable section

/-! ### Sheaves on a point as morphisms with final target -/

section Point

variable (X : Type u) [TopologicalSpace X] [Unique X]

private theorem opens_eq_top {U : Opens X} (h : U ≠ ⊥) : U = ⊤ := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun h' ↦ h (Opens.ext h')
  exact Opens.ext (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx)

private def intervalToOpens : ULift.{u} (Fin 2) ⥤ (Opens X)ᵒᵖ where
  obj i := op (if i.down = 0 then ⊤ else ⊥)
  map {i j} f := (homOfLE (by
    have h : i ≤ j := leOfHom f
    have h : i.down ≤ j.down := h
    by_cases h₁ : j.down = 0
    · rw [ite_eq_left h₁, ite_eq_left (le_antisymm (h₁ ▸ h) (Fin.zero_le _))]
    · rw [ite_eq_right h₁]
      exact bot_le)).op

open Classical in
private def opensToInterval : (Opens X)ᵒᵖ ⥤ ULift.{u} (Fin 2) where
  obj U := ⟨if U.unop = ⊥ then 1 else 0⟩
  map {U V} f := homOfLE (by
    change (if U.unop = ⊥ then 1 else 0 : Fin 2) ≤ if V.unop = ⊥ then 1 else 0
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (le_bot_iff.1 ((leOfHom f.unop).trans h₁.le)) h₂
    · exact Fin.zero_le _
    · exact le_rfl)

/-- The isomorphism from `Δ¹` to the nerve of the opposite of the poset of open subsets of a point.
It sends `0` to the whole space and `1` to the empty subset. -/
def intervalIsoOpens : (Δ[1] : SSet.{u}) ≅ nerve (Opens X)ᵒᵖ :=
  stdSimplex.isoNerve 1 ≪≫
    { hom := nerveMap (intervalToOpens X)
      inv := nerveMap (opensToInterval X)
      hom_inv_id := congrArg nerveMap (CategoryTheory.Functor.ext
        (F := intervalToOpens X ⋙ opensToInterval X) (G := 𝟭 _)
        (fun ⟨i⟩ ↦ by
          have : (⊤ : Opens X) ≠ ⊥ := top_ne_bot
          fin_cases i <;> simp [intervalToOpens, opensToInterval, this])
        fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := congrArg nerveMap (CategoryTheory.Functor.ext
        (F := opensToInterval X ⋙ intervalToOpens X) (G := 𝟭 _)
        (fun U ↦ by
          apply Opposite.unop_injective
          by_cases h : U.unop = ⊥
          · simp [intervalToOpens, opensToInterval, h]
          · simp [intervalToOpens, opensToInterval, opens_eq_top X h])
        fun _ _ _ ↦ Subsingleton.elim _ _) }

theorem intervalIsoOpens_zero :
    (intervalIsoOpens X).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = posetOpVertex ⊤ :=
  ComposableArrows.ext₀ rfl

theorem intervalIsoOpens_one :
    (intervalIsoOpens X).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = posetOpVertex ⊥ :=
  ComposableArrows.ext₀ rfl

variable {X} in
/-- A presheaf on a point is a sheaf if and only if its value on the empty subset is final. -/
theorem isSheaf_iff_isFinal_bot {C : SSet.{u}} [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔ IsFinal C (F.app (op ⦋0⦌) (posetOpVertex ⊥)) := by
  refine ⟨IsSheaf.isFinal_bot, fun h U S hS ↦ ?_⟩
  by_cases hU : U ∈ S
  · exact isLimitDiagram_posetCone_of_prop F hU
  · obtain rfl : U = ⊥ := by
      by_contra hne
      obtain rfl := opens_eq_top X hne
      obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.1 (hS.2.2 (Set.mem_univ (default : X)))
      exact hU (opens_eq_top X (U := V) (fun h ↦ by rw [h] at hx; exact hx) ▸ hV)
    have : IsEmpty (posetSubBelow (· ∈ S) (⊥ : Opens X)) :=
      ⟨fun V ↦ hU (le_bot_iff.1 V.2.1 ▸ V.2.2)⟩
    exact (isFinal_iff_isLimitDiagram_posetCone_empty _ F ⊥).1 h

end Point

/-- The full subcategory of `Fun(Δ¹, C)` spanned by the morphisms whose target is a final object of
`C`. -/
abbrev finalTargetArrows (C : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv x))

/-- A morphism of `C` is an object of `finalTargetArrows C` if and only if its target is final. -/
theorem mem_finalTargetArrows_vertex {C : SSet.{u}} (f : Δ[1] ⟶ C) :
    functionSpaceVertexEquiv Δ[1] C f ∈ (finalTargetArrows C).obj (op ⦋0⦌) ↔
      IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [mem_fullSubcategory_obj_zero]
  change IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[1] C f)) ↔ _
  rw [arrowEndpoint_eq_evalAtVertex, evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

section Point

variable (X : Type u) [TopologicalSpace X] [Unique X] (C : SSet.{u}) [C.Quasicategory]

/-- **HTT Remark 7.1.6.10.** Let `X` have exactly one point. Then `Shv(X; C)` is the full
subcategory of `Fun(Δ¹, C)` spanned by the morphisms with final target. -/
def pointSheavesIso :
    (sheavesOfSpace X C : SSet.{u}) ≅ (finalTargetArrows C : SSet.{u}) where
  hom := fullSubcategoryPre (intervalIsoOpens X).hom fun F hF ↦ by
    refine (mem_finalTargetArrows_vertex _).2 ?_
    have h := (isSheaf_iff_isFinal_bot F).1 ((mem_sheavesOfSpace_vertex F).1 hF)
    rwa [← intervalIsoOpens_one X] at h
  inv := fullSubcategoryPre (intervalIsoOpens X).inv fun f hf ↦ by
    refine (mem_sheavesOfSpace_vertex _).2 ((isSheaf_iff_isFinal_bot _).2 ?_)
    have h := (mem_finalTargetArrows_vertex f).1 hf
    rw [← intervalIsoOpens_one X]
    change IsFinal C (f.app _ (((intervalIsoOpens X).hom ≫ (intervalIsoOpens X).inv).app _ _))
    rwa [Iso.hom_inv_id]
  hom_inv_id := by
    apply (cancel_mono (sheavesOfSpace X C).ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (finalTargetArrows C).ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]

/-- The isomorphism `pointSheavesIso` is restriction along `Δ¹ ≅ N(U(X)ᵒᵖ)`. -/
@[reassoc]
theorem pointSheavesIso_hom_ι : (pointSheavesIso X C).hom ≫ (finalTargetArrows C).ι =
    (sheavesOfSpace X C).ι ≫ (pre (intervalIsoOpens X).hom).app C := by
  rw [pointSheavesIso]
  exact fullSubcategoryPre_ι _ _

/-- The source of the morphism which corresponds to a sheaf is the object of global sections. -/
theorem pointSheavesIso_hom_source :
    (pointSheavesIso X C).hom ≫ (finalTargetArrows C).ι ≫ arrowEndpoint C 0 =
      sheafGlobalSections X C := by
  rw [arrowEndpoint_eq_evalAtVertex, pointSheavesIso]
  refine (fullSubcategoryPre_evalAtVertex _ _ _).trans ?_
  rw [sheafGlobalSections, sheafEvaluation, ← intervalIsoOpens_zero X]
  rfl

/-- The target of the morphism which corresponds to a sheaf is the value on the empty subset. -/
theorem pointSheavesIso_hom_target :
    (pointSheavesIso X C).hom ≫ (finalTargetArrows C).ι ≫ arrowEndpoint C 1 =
      sheafEvaluation C ⊥ := by
  rw [arrowEndpoint_eq_evalAtVertex, pointSheavesIso]
  refine (fullSubcategoryPre_evalAtVertex _ _ _).trans ?_
  rw [sheafEvaluation, ← intervalIsoOpens_one X]
  rfl

end Point

/-! ### Morphisms with a fixed final target -/

section FixedTarget

private def finalTargetArrowsTarget (C : SSet.{u}) :
    (finalTargetArrows C : SSet.{u}) ⟶ (fullSubcategory C (stronglyFinal C) : SSet.{u}) :=
  Subcomplex.lift ((finalTargetArrows C).ι ≫ arrowEndpoint C 1)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (stronglyFinal_iff_isFinal _).2
      ((mem_fullSubcategory_obj_zero _ _).1 x.2))

private abbrev finalTargetArrowsSource (C : SSet.{u}) : (finalTargetArrows C : SSet.{u}) ⟶ C :=
  (finalTargetArrows C).ι ≫ arrowEndpoint C 0

private theorem isPullback_finalTargetArrows (C : SSet.{u}) :
    IsPullback (finalTargetArrows C).ι (finalTargetArrowsTarget C) (arrowEndpoint C 1)
      (fullSubcategory C (stronglyFinal C)).ι := by
  apply IsPullback.mk' (Subcomplex.lift_ι _ _).symm
  · exact fun _ _ _ h _ ↦ (cancel_mono (finalTargetArrows C).ι).1 h
  · intro U a b h
    refine ⟨Subcomplex.lift a (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_),
      Subcomplex.lift_ι _ _, ?_⟩
    · have hx := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
      have hb := (stronglyFinal_iff_isFinal _).1
        ((mem_fullSubcategory_obj_zero _ _).1 (b.app (op ⦋0⦌) x).2)
      exact (congrArg (IsFinal C) hx).mpr hb
    · apply (cancel_mono (fullSubcategory C (stronglyFinal C)).ι).1
      exact (Category.assoc _ _ _).trans ((congrArg _ (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι_assoc _ _ _).trans h))

private theorem sset_naturality_apply {X Y : SSet.{u}} (φ : X ⟶ Y)
    {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) (x : X.obj d) :
    φ.app e (X.map f x) = Y.map f (φ.app d x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

/-- The strict fiber of `Fun(Δ¹, C) ⟶ C` (target evaluation) over a chosen vertex `t : C _⦋0⦌`. -/
private abbrev fixedTargetArrows (C : SSet.{u}) (t : C _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoint C 1) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)

/-- Inclusion of `fixedTargetArrows C t` into `Fun(Δ¹, C)`. -/
private abbrev fixedTargetArrowsInclusion (C : SSet.{u}) (t : C _⦋0⦌) :
    fixedTargetArrows C t ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst (arrowEndpoint C 1) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)

/-- Source evaluation `fixedTargetArrows C t ⟶ C`. -/
private def fixedTargetArrowsSource (C : SSet.{u}) (t : C _⦋0⦌) :
    fixedTargetArrows C t ⟶ C :=
  fixedTargetArrowsInclusion C t ≫ arrowEndpoint C 0

/-- Inclusion of `fixedTargetArrows C t` into `finalTargetArrows C` when `t` is final in `C`. -/
private def fixedTargetArrowsToFinalTarget {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedTargetArrows C t ⟶ (finalTargetArrows C : SSet.{u}) :=
  (isPullback_finalTargetArrows C).lift (fixedTargetArrowsInclusion C t)
    (pullback.snd (arrowEndpoint C 1) (SSet.const t) ≫
      SSet.const ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩)
    (by
      change pullback.fst (arrowEndpoint C 1) (SSet.const t) ≫ arrowEndpoint C 1 =
        (pullback.snd _ _ ≫ SSet.const _) ≫ (fullSubcategory C (stronglyFinal C)).ι
      rw [Category.assoc, SSet.const_comp]
      exact pullback.condition)

@[reassoc (attr := simp)]
private theorem fixedTargetArrowsToFinalTarget_ι {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedTargetArrowsToFinalTarget ht ≫ (finalTargetArrows C).ι = fixedTargetArrowsInclusion C t :=
  (isPullback_finalTargetArrows C).lift_fst _ _ _

/-- For any final object `t` of an ∞-category `C`, the inclusion
`fixedTargetArrows C t ⟶ finalTargetArrows C` is an equivalence. -/
private theorem isCategoricalEquivalence_fixedTargetArrowsToFinalTarget {C : SSet.{u}}
    [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    SimplicialMap.IsCategoricalEquivalence (fixedTargetArrowsToFinalTarget ht) := by
  let F : SSet.{u} := fullSubcategory C (stronglyFinal C)
  let pt : (Δ[0] : SSet.{u}) ⟶ F :=
    SSet.const ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩
  have hPtCat : SimplicialMap.IsCategoricalEquivalence pt := by
    have hKan := (fullSubcategory_stronglyFinal_contractibleKan
      ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).2
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hKan
    have hF : categoricalEquivalences (terminal.from F) :=
      categoricalEquivalence_of_rlp_monomorphisms hKan
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.of_postcomp pt (terminal.from F) hF
    rw [show pt ≫ terminal.from F = terminal.from Δ[0] from terminal.hom_ext _ _]
    let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
    exact categoricalEquivalences.of_isIso e.hom
  have hBif : IsBifibration (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) :=
    isBifibration_arrowEndpoint C
  let pTarget := lift (finalTargetArrowsTarget C) (finalTargetArrowsSource C)
  have hPBBase : IsPullback (finalTargetArrows C).ι pTarget
      (lift (arrowEndpoint C 1) (arrowEndpoint C 0))
      ((fullSubcategory C (stronglyFinal C)).ι ⊗ₘ 𝟙 C) := by
    apply IsPullback.mk' (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        exact (isPullback_finalTargetArrows C).w.symm
      · simp only [pTarget, Category.assoc, tensorHom_snd, Category.comp_id, lift_snd,
          finalTargetArrowsSource])
    · intro U a b h₁ _
      exact (cancel_mono (finalTargetArrows C).ι).1 h₁
    · intro U a b h
      have h1 := congrArg (· ≫ fst C C) h
      simp only [Category.assoc, lift_fst, tensorHom_fst] at h1
      refine ⟨(isPullback_finalTargetArrows C).lift a (b ≫ fst F C) h1,
        (isPullback_finalTargetArrows C).lift_fst _ _ _, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, lift_fst]
        exact (isPullback_finalTargetArrows C).lift_snd _ _ _
      · simp only [pTarget, Category.assoc, lift_snd, finalTargetArrowsSource]
        rw [(isPullback_finalTargetArrows C).lift_fst_assoc]
        have h2 := congrArg (· ≫ snd C C) h
        simpa only [Category.assoc, lift_snd, tensorHom_snd, Category.comp_id] using h2
  have hBifFinal : IsBifibration pTarget := hBif.of_isPullback hPBBase
  have : F.Quasicategory := fullSubcategory_quasicategory _
  have hPB : IsPullback (fixedTargetArrowsToFinalTarget ht)
      (lift (pullback.snd (arrowEndpoint C 1) (SSet.const t)) (fixedTargetArrowsSource C t))
      pTarget (pt ⊗ₘ 𝟙 C) := by
    apply IsPullback.mk' (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, lift_fst, tensorHom_fst]
        exact (isPullback_finalTargetArrows C).lift_snd _ _ _
      · simp only [pTarget, Category.assoc, lift_snd, tensorHom_snd, Category.comp_id,
          finalTargetArrowsSource, fixedTargetArrowsSource, fixedTargetArrowsToFinalTarget_ι_assoc])
    · intro U a b h₁ _
      have : Mono (fixedTargetArrowsToFinalTarget ht) := by
        have : Mono (fixedTargetArrowsToFinalTarget ht ≫ (finalTargetArrows C).ι) := by
          rw [fixedTargetArrowsToFinalTarget_ι]
          have : Mono (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) := by
            rw [NatTrans.mono_iff_mono_app]
            intro d
            rw [mono_iff_injective]
            intro x y _
            exact stdSimplex.objEquiv.injective (by
              ext i
              exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
          exact pullback.fst_of_mono
        exact mono_of_mono (fixedTargetArrowsToFinalTarget ht) (finalTargetArrows C).ι
      exact (cancel_mono (fixedTargetArrowsToFinalTarget ht)).1 h₁
    · intro U a b h
      have h1 := congrArg (· ≫ fst F C) h
      simp only [pTarget, Category.assoc, lift_fst, tensorHom_fst] at h1
      have hCond : (a ≫ (finalTargetArrows C).ι) ≫ arrowEndpoint C 1 =
          (b ≫ fst (Δ[0] : SSet.{u}) C) ≫ SSet.const t := by
        rw [Category.assoc, (isPullback_finalTargetArrows C).w, ← Category.assoc, h1,
          ← Category.assoc, Category.assoc (b ≫ fst _ _)]
        congr 1
      let k := pullback.lift (a ≫ (finalTargetArrows C).ι) (b ≫ fst _ C) hCond
      refine ⟨k, ?_, ?_⟩
      · apply (cancel_mono (finalTargetArrows C).ι).1
        rw [Category.assoc, fixedTargetArrowsToFinalTarget_ι]
        exact pullback.lift_fst _ _ _
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          exact pullback.lift_snd _ _ _
        · simp only [Category.assoc, lift_snd, fixedTargetArrowsSource]
          rw [pullback.lift_fst_assoc]
          have h2 := congrArg (· ≫ snd F C) h
          dsimp only [pTarget] at h2
          rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, Category.comp_id] at h2
          exact h2
  have hMain := hBifFinal.isCategoricalEquivalence_pullback_fst_of_isIso_snd hPtCat (𝟙 C)
  rw [← hPB.isoPullback_hom_fst]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso hPB.isoPullback.hom).comp hMain

end FixedTarget

/-! ### Morphisms of spaces with target the one-point space -/

private def onePointKanTerminal : IsTerminal onePointSpace.{u}.obj :=
  Functor.isTerminalConst _ ((Types.isTerminalEquivUnique PUnit.{u + 1}).symm inferInstance)

private def sHomOnePointTerminal (X : KanCat.{u}) : IsTerminal (X ⟶[SSet.{u}] onePointSpace.{u}) :=
  onePointKanTerminal.isTerminalObj (ihom X.obj)

private theorem thickeningPathLe {n : ℕ}
    {x y : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (p : x ⟶ y) :
    x.as.down ≤ y.as.down := by
  have h : x.as ≤ y.as := SimplicialThickening.Path.le
    (show SimplicialThickening.Path x.as y.as from p)
  exact h

private theorem eId_eqToHom {a b : KanCat.{u}} (h : a = b) :
    eId SSet.{u} a ≫ eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) h h) =
      eId SSet.{u} b := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private theorem eComp_eqToHom {a b c a' b' c' : KanCat.{u}}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp SSet.{u} a b c ≫ eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) ha hc) =
      (eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) ha hb) ⊗ₘ
        eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) hb hc)) ≫
        eComp SSet.{u} a' b' c' := by
  subst ha hb hc
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, id_tensorHom_id, Category.id_comp]

private def spacesConeObj {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n)
    (k : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).obj k) :
    spaces.{u}.obj k :=
  let G' : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
  let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
  let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
  let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
  { obj := fun x ↦
      if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x) else onePointSpace.{u}
    map := fun x y ↦
      if hy : β.toOrderHom y.as.down = 0 then
        if hx : β.toOrderHom x.as.down = 0 then
          (Fα.map x y ≫ G'.map (Fα.obj x) (Fα.obj y)) ≫
            eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
              (ite_eq_left hx).symm (ite_eq_left hy).symm)
        else
          { app := fun m ↦ ↾fun c ↦
              False.elim (hx (le_antisymm
                (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
                  (le_of_eq hy)) (Fin.zero_le _)))
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro c
              exact False.elim (hx (le_antisymm
                (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
                  (le_of_eq hy)) (Fin.zero_le _))) }
      else
        (sHomOnePointTerminal
          (if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x)
            else onePointSpace.{u})).from _ ≫ eqToHom (by simp only [hy, ite_false])
    map_id := fun x ↦ by
      dsimp only
      by_cases hx : β.toOrderHom x.as.down = 0
      · simp only [dite_eq_left, hx]
        have h1 : eId SSet.{u} x ≫ Fα.map x x = eId SSet.{u} (Fα.obj x) := Fα.map_id x
        rw [← Category.assoc, ← Category.assoc, h1, G'.map_id]
        exact eId_eqToHom (ite_eq_left hx).symm
      · simp only [hx]
        apply ((sHomOnePointTerminal onePointSpace.{u}).ofIso
          (eqToIso (by simp only [hx, ite_false]))).hom_ext
    map_comp := fun x y z ↦ by
      dsimp only
      by_cases hz : β.toOrderHom z.as.down = 0
      · by_cases hy : β.toOrderHom y.as.down = 0
        · by_cases hx : β.toOrderHom x.as.down = 0
          · simp only [dite_eq_left, hz, hy, hx]
            have hF : eComp SSet.{u} x y z ≫ Fα.map x z =
                (Fα.map x y ⊗ₘ Fα.map y z) ≫ eComp SSet.{u} (Fα.obj x) (Fα.obj y) (Fα.obj z) :=
              Fα.map_comp x y z
            rw [← Category.assoc, ← Category.assoc, hF, Category.assoc, Category.assoc,
              ← Category.assoc (eComp _ _ _ _), G'.map_comp, Category.assoc,
              eComp_eqToHom (ite_eq_left hx).symm (ite_eq_left hy).symm (ite_eq_left hz).symm,
              ← Category.assoc, ← Category.assoc, ← tensorHom_comp_tensorHom,
              ← tensorHom_comp_tensorHom]
          · simp only [dite_eq_left, hz, hy, hx]
            apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
            exact False.elim (hx (le_antisymm
              (le_trans (β.toOrderHom.monotone (thickeningPathLe (s.1.obj 0)))
                (le_of_eq hy)) (Fin.zero_le _)))
        · simp only [dite_eq_left, hz, hy]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
          exact False.elim (hy (le_antisymm
            (le_trans (β.toOrderHom.monotone (thickeningPathLe (s.2.obj 0)))
              (le_of_eq hz)) (Fin.zero_le _)))
      · simp only [hz]
        apply ((sHomOnePointTerminal
          (if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x) else onePointSpace.{u})).ofIso
          (eqToIso (by simp only [hz, ite_false]))).hom_ext }

private theorem spacesConeObj_map_zero {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n)
    (k : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).obj k)
    (x y : SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1))))
    (hx : (stdSimplex.objEquiv p.1).toOrderHom x.as.down = 0)
    (hy : (stdSimplex.objEquiv p.1).toOrderHom y.as.down = 0) :
    (spacesConeObj G k p : EnrichedFunctor SSet.{u} _ KanCat.{u}).map x y =
      ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).map x y ≫
        (G : EnrichedFunctor SSet.{u} _ KanCat.{u}).map
          ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).obj x)
          ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).obj y)) ≫
        eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
          (ite_eq_left hx).symm (ite_eq_left hy).symm) := by
  dsimp only [spacesConeObj]
  simp only [hy, hx, ↓reduceDIte]

private theorem enrichedFunctor_map_eq {C : Type u} {D : Type v}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    {F G : EnrichedFunctor SSet.{u} C D} (h : F = G) (x y : C) :
    F.map x y = G.map x y ≫ eqToHom (by rw [h]) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private theorem thickeningFunctorMap_comp {I J K : Type u} [LinearOrder I] [LinearOrder J]
    [LinearOrder K] (f : I →o J) (g : J →o K) (x y : SimplicialThickening I) :
    (SimplicialThickening.functor (g.comp f)).map x y =
      (SimplicialThickening.functor f).map x y ≫
        (SimplicialThickening.functor g).map ((SimplicialThickening.functor f).obj x)
          ((SimplicialThickening.functor f).obj y) := by
  have h := enrichedFunctor_map_eq (SimplicialThickening.functor_comp f g) x y
  change (SimplicialThickening.functor (g.comp f)).map x y =
    ((SimplicialThickening.functor f).map x y ≫
      (SimplicialThickening.functor g).map ((SimplicialThickening.functor f).obj x)
        ((SimplicialThickening.functor f).obj y)) ≫ eqToHom rfl at h
  simpa only [eqToHom_refl, Category.comp_id] using h

private def spacesConeToOnePoint {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len] ⟶ spaces.{u} where
  app k := ↾spacesConeObj G k
  naturality k l f := by
    apply ConcreteCategory.hom_ext; intro p
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
    let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
    let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
    let Ff := SimplicialThickening.functor f.unop.toOrderHom.uliftMap
    let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
    let Ffα := SimplicialThickening.functor (f.unop ≫ α).toOrderHom.uliftMap
    change (spacesConeObj G l (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map f p) :
        EnrichedFunctor SSet.{u} _ KanCat.{u}) =
      Ff.comp SSet.{u} (spacesConeObj G k p)
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    change _ ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
    by_cases hy : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 ∧
        β.toOrderHom (f.unop.toOrderHom y.as.down) = 0
    · have hMapC : Ffα.map x y = Ff.map x y ≫ Fα.map (Ff.obj x) (Ff.obj y) :=
        thickeningFunctorMap_comp f.unop.toOrderHom.uliftMap α.toOrderHom.uliftMap x y
      change (if h2 : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then
          if h1 : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then
            (Ffα.map x y ≫ G'.map (Ffα.obj x) (Ffα.obj y)) ≫
              eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                (ite_eq_left h1).symm (ite_eq_left h2).symm)
          else _ else _) =
        Ff.map x y ≫ (if h2 : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then
          if h1 : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then
            (Fα.map (Ff.obj x) (Ff.obj y) ≫ G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫
              eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                (ite_eq_left h1).symm (ite_eq_left h2).symm)
          else _ else _)
      simp only [hy.2, hy.1, ↓reduceDIte, hMapC]
      change ((Ff.map x y ≫ Fα.map (Ff.obj x) (Ff.obj y)) ≫
          G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫ eqToHom _ =
        Ff.map x y ≫ (Fα.map (Ff.obj x) (Ff.obj y) ≫
          G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫ eqToHom _
      simp only [Category.assoc]
    · by_cases hy' : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0
      · have hx' : β.toOrderHom (f.unop.toOrderHom x.as.down) ≠ 0 := fun h ↦ hy ⟨h, hy'⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
        exact False.elim (hx' (le_antisymm
          (le_trans (β.toOrderHom.monotone (f.unop.toOrderHom.monotone
            (thickeningPathLe (c.obj 0)))) (le_of_eq hy')) (Fin.zero_le _)))
      · apply ((sHomOnePointTerminal
          (if β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then G'.obj (Ffα.obj x)
          else onePointSpace.{u})).ofIso (eqToIso (by
            have hEqY : onePointSpace.{u} =
                (if β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then G'.obj (Ffα.obj y)
                  else onePointSpace.{u}) := (ite_eq_right hy').symm
            exact congrArg (fun z : KanCat.{u} ↦
              (if β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then G'.obj (Ffα.obj x)
                else onePointSpace.{u}) ⟶[SSet.{u}] z) hEqY))).hom_ext

private def spacesToArrow :
    spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} where
  app n := ↾fun G ↦ SSet.yonedaEquiv (curry (spacesConeToOnePoint G))
  naturality m n f := by
    rcases m with ⟨⟨m⟩⟩
    rcases n with ⟨⟨n⟩⟩
    rcases f with ⟨f⟩
    apply ConcreteCategory.hom_ext; intro G
    apply SSet.yonedaEquiv.symm.injective
    let cG : (Δ[m] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      curry (spacesConeToOnePoint G)
    have hNat := SSet.yonedaEquiv_naturality f cG
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (curry (spacesConeToOnePoint (spaces.{u}.map f.op G)))) =
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).map f.op
        (SSet.yonedaEquiv cG))
    rw [hNat, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro p
    let mf : (Δ[n] : SSet.{u + 1}) ⟶ Δ[m] := stdSimplex.map f
    change (spacesConeObj (spaces.{u}.map f.op G) k p : EnrichedFunctor SSet.{u} _ KanCat.{u}) =
      (spacesConeObj G k (((Δ[1] : SSet.{u + 1}) ◁ mf).app k p) :
        EnrichedFunctor SSet.{u} _ KanCat.{u})
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    change _ ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (m + 1)))) KanCat.{u} := G
    let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
    let α : k.unop ⟶ ⦋n⦌ := stdSimplex.objEquiv p.2
    let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
    let Ff := SimplicialThickening.functor f.toOrderHom.uliftMap
    let Fαf := SimplicialThickening.functor (α ≫ f).toOrderHom.uliftMap
    by_cases hy : β.toOrderHom y.as.down = 0
    · by_cases hx : β.toOrderHom x.as.down = 0
      · have hMapC : Fαf.map x y = Fα.map x y ≫ Ff.map (Fα.obj x) (Fα.obj y) :=
          thickeningFunctorMap_comp α.toOrderHom.uliftMap f.toOrderHom.uliftMap x y
        change (if h2 : β.toOrderHom y.as.down = 0 then
            if h1 : β.toOrderHom x.as.down = 0 then
              (Fα.map x y ≫ (Ff.map (Fα.obj x) (Fα.obj y) ≫ G'.map (Fαf.obj x) (Fαf.obj y))) ≫
                eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                  (ite_eq_left h1).symm (ite_eq_left h2).symm)
            else _ else _) =
          (if h2 : β.toOrderHom y.as.down = 0 then
            if h1 : β.toOrderHom x.as.down = 0 then
              (Fαf.map x y ≫ G'.map (Fαf.obj x) (Fαf.obj y)) ≫
                eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                  (ite_eq_left h1).symm (ite_eq_left h2).symm)
            else _ else _)
        simp only [hy, hx, ↓reduceDIte, hMapC]
        change (Fα.map x y ≫ (Ff.map (Fα.obj x) (Fα.obj y) ≫
            G'.map (Ff.obj (Fα.obj x)) (Ff.obj (Fα.obj y)))) ≫ eqToHom _ =
          ((Fα.map x y ≫ Ff.map (Fα.obj x) (Fα.obj y)) ≫
            G'.map (Ff.obj (Fα.obj x)) (Ff.obj (Fα.obj y))) ≫ eqToHom _
        simp only [Category.assoc]
      · apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro c
        exact False.elim (hx (le_antisymm
          (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
            (le_of_eq hy)) (Fin.zero_le _)))
    · apply ((sHomOnePointTerminal
        (if β.toOrderHom x.as.down = 0 then G'.obj (Fαf.obj x)
        else onePointSpace.{u})).ofIso (eqToIso (by
          have hEqY : onePointSpace.{u} =
              (if β.toOrderHom y.as.down = 0 then G'.obj (Fαf.obj y)
                else onePointSpace.{u}) := (ite_eq_right hy).symm
          exact congrArg (fun z : KanCat.{u} ↦
            (if β.toOrderHom x.as.down = 0 then G'.obj (Fαf.obj x)
              else onePointSpace.{u}) ⟶[SSet.{u}] z) hEqY))).hom_ext

private theorem spacesToArrow_target :
    spacesToArrow.{u} ≫ arrowEndpoint spaces.{u} 1 =
      SSet.stdSimplex.isTerminalObj₀.from spaces.{u} ≫
        SSet.const (spaces.ofKan onePointSpace.{u}) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro G
  have h1 := curry_arrowEndpoint (1 : Fin 2) (spacesConeToOnePoint G)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp] at h2
  change (arrowEndpoint spaces.{u} 1).app n (SSet.yonedaEquiv (curry (spacesConeToOnePoint G))) = _
  rw [h2]
  change (SSet.yonedaEquiv (leftCylinderEndpoint 1 Δ[n.unop.len] ≫ spacesConeToOnePoint G) :
      EnrichedFunctor SSet.{u} _ KanCat.{u}) =
    ((SSet.stdSimplex.isTerminalObj₀.from spaces.{u} ≫
      SSet.const (spaces.ofKan onePointSpace.{u})).app n G :
      EnrichedFunctor SSet.{u} _ KanCat.{u})
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
  change _ ≫ eqToHom rfl = _
  rw [eqToHom_refl, Category.comp_id]
  apply (sHomOnePointTerminal _).hom_ext

/-- The source functor from the strict fiber of `Fun(Δ¹, 𝒮) ⟶ 𝒮` over the one-point space to `𝒮` is
an isomorphism. -/
private def fixedTargetArrowsSpacesIso :
    fixedTargetArrows spaces.{u} (spaces.ofKan onePointSpace.{u}) ≅ spaces.{u} where
  hom := fixedTargetArrowsSource spaces.{u} (spaces.ofKan onePointSpace.{u})
  inv := pullback.lift spacesToArrow.{u} (SSet.stdSimplex.isTerminalObj₀.from spaces.{u})
    spacesToArrow_target.{u}
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
      have hTarget : (fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u}) ≫
          arrowEndpoint spaces.{u} 1).app n s =
          (SSet.const (spaces.ofKan onePointSpace.{u}) :
            fixedTargetArrows spaces.{u} (spaces.ofKan onePointSpace.{u}) ⟶
              spaces.{u}).app n s := by
        have := pullback.condition (f := arrowEndpoint spaces.{u} 1)
          (g := (SSet.const (spaces.ofKan onePointSpace.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (this.trans (SSet.comp_const _ _)) n) s
      let fMap : (Δ[n.unop.len] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
        SSet.yonedaEquiv.symm
          ((fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s)
      let F : (Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len] ⟶ spaces.{u} := uncurry fMap
      let G : spaces.{u}.obj n :=
        (fixedTargetArrowsSource spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s
      let G' : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
      have hF0 : leftCylinderEndpoint 0 Δ[n.unop.len] ≫ F = SSet.yonedaEquiv.symm G := by
        dsimp only [F, G, fMap, fixedTargetArrowsSource]
        rw [← curry_arrowEndpoint (0 : Fin 2) (uncurry fMap), curry_uncurry]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl
      have hF1 : leftCylinderEndpoint 1 Δ[n.unop.len] ≫ F =
          SSet.const (spaces.ofKan onePointSpace.{u}) := by
        dsimp only [F, fMap]
        rw [← curry_arrowEndpoint (1 : Fin 2) (uncurry fMap), curry_uncurry]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hTarget
      change SSet.yonedaEquiv (curry (spacesConeToOnePoint G)) =
        (fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        ((fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s)]
      change SSet.yonedaEquiv (curry (spacesConeToOnePoint G)) = SSet.yonedaEquiv fMap
      congr 1
      apply uncurry_injective
      rw [uncurry_curry]
      change spacesConeToOnePoint G = F
      apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro p
      let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
      let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
      have hObj : ∀ x : SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1))),
          ((spacesConeToOnePoint G).app k p).obj x = (F.app k p).obj x := by
        intro x
        let vx : (⦋0⦌ : SimplexCategory) ⟶ k.unop := SimplexCategory.const ⦋0⦌ k.unop x.as.down
        have hNat := sset_naturality_apply F vx.op p
        have hEvalObj : (F.app k p).obj x =
            (F.app (op ⦋0⦌) (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p)).obj
              ⟨ULift.up 0⟩ := by
          have := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) hNat
          exact this.symm
        rw [hEvalObj]
        by_cases hx : β.toOrderHom x.as.down = 0
        · have hp0 : (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p) =
              (leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋0⦌)
                (stdSimplex.objEquiv.symm (vx ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; exact congrArg Fin.val hx
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          rw [hp0]
          have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hF0 (op ⦋0⦌))
            (stdSimplex.objEquiv.symm (vx ≫ α))
          have h0' := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) h0
          change (if β.toOrderHom x.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
            else onePointSpace.{u}) = _
          rw [ite_eq_left hx]
          exact h0'.symm
        · have hx1 : β.toOrderHom x.as.down = 1 := by
            match h : β.toOrderHom x.as.down with
            | ⟨0, _⟩ => exact (hx h).elim
            | ⟨1, _⟩ => rfl
          have hp1 : (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p) =
              (leftCylinderEndpoint 1 Δ[n.unop.len]).app (op ⦋0⦌)
                (stdSimplex.objEquiv.symm (vx ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; exact congrArg Fin.val hx1
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          rw [hp1]
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hF1 (op ⦋0⦌))
            (stdSimplex.objEquiv.symm (vx ≫ α))
          have h1' := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) h1
          change (if β.toOrderHom x.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
            else onePointSpace.{u}) = _
          rw [ite_eq_right hx]
          exact h1'.symm
      let Fp : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1)))) KanCat.{u} := F.app k p
      change (spacesConeObj G k p : EnrichedFunctor SSet.{u} _ KanCat.{u}) = Fp
      refine EnrichedFunctor.ext SSet.{u} hObj fun x y ↦ ?_
      by_cases hy : β.toOrderHom y.as.down = 0
      · by_cases hx : β.toOrderHom x.as.down = 0
        · let ι : (⦋y.as.down.val⦌ : SimplexCategory) ⟶ k.unop :=
            SimplexCategory.Hom.mk ⟨Fin.castLE (Nat.succ_le_of_lt y.as.down.isLt),
              fun _ _ h ↦ h⟩
          have hβι : ∀ z : Fin (y.as.down.val + 1), β.toOrderHom (ι.toOrderHom z) = 0 := fun z ↦
            le_antisymm (le_trans (β.toOrderHom.monotone (show z.val ≤ y.as.down.val from
              Nat.lt_succ_iff.1 z.isLt)) (le_of_eq hy)) (Fin.zero_le _)
          have hpι : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map ι.op p =
              (leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋y.as.down.val⦌)
                (stdSimplex.objEquiv.symm (ι ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext z; exact congrArg Fin.val (hβι z)
            · apply stdSimplex.objEquiv.injective; ext z; rfl
          have hNatF : F.app (op ⦋y.as.down.val⦌)
                (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map ι.op p) =
              spaces.{u}.map ι.op (F.app k p) :=
            sset_naturality_apply F ι.op p
          rw [hpι] at hNatF
          have h0 : F.app (op ⦋y.as.down.val⦌)
                ((leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋y.as.down.val⦌)
                  (stdSimplex.objEquiv.symm (ι ≫ α))) =
              spaces.{u}.map (ι ≫ α).op G := by
            have h0raw := ConcreteCategory.congr_hom (NatTrans.congr_app hF0 (op ⦋y.as.down.val⦌))
              (stdSimplex.objEquiv.symm (ι ≫ α))
            exact h0raw.trans rfl
          have hEqE :
              (SimplicialThickening.functor ι.toOrderHom.uliftMap).comp SSet.{u} (F.app k p) =
              (SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).comp SSet.{u} G' :=
            hNatF.symm.trans h0
          by_cases hxy : x.as.down ≤ y.as.down
          · let x' : SimplicialThickening (ULift.{u} (Fin (y.as.down.val + 1))) :=
              ⟨ULift.up ⟨x.as.down.val, Nat.lt_succ_of_le hxy⟩⟩
            let y' : SimplicialThickening (ULift.{u} (Fin (y.as.down.val + 1))) :=
              ⟨ULift.up (Fin.last y.as.down.val)⟩
            have hMapEq := enrichedFunctor_map_eq hEqE x' y'
            have hSurj : Epi ((SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y') := by
              refine (NatTrans.epi_iff_epi_app _).2 fun d ↦ (epi_iff_surjective _).2 fun c ↦ ?_
              let liftPath : ComposableArrows (SimplicialThickening.Path x'.as y'.as) d.unop.len :=
                { obj := fun i ↦
                    SimplicialThickening.Path.mk
                      (Set.preimage (fun z : ULift.{u} (Fin (y.as.down.val + 1)) ↦
                        ULift.up (ι.toOrderHom z.down)) (c.obj i).I)
                      ((c.obj i).left) ((c.obj i).right)
                      (fun z hz ↦ (c.obj i).left_le _ hz)
                      (fun z hz ↦ (c.obj i).le_right _ hz)
                  map := fun f ↦ ⟨⟨⟨fun z hz ↦ (c.map f).1.1.1 hz⟩⟩⟩
                  map_id := fun _ ↦ Subsingleton.elim _ _
                  map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
              refine ⟨liftPath, ?_⟩
              refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ rfl)
              apply SimplicialThickening.Path.ext
              ext z
              constructor
              · rintro ⟨w, hw, rfl⟩; exact hw
              · intro hz
                have hzy : z.down ≤ y.as.down := (c.obj i).le_right z hz
                refine ⟨ULift.up ⟨z.down.val, Nat.lt_succ_of_le hzy⟩, ?_, ?_⟩
                · exact hz
                · apply ULift.ext; apply Fin.ext; rfl
            apply (cancel_epi ((SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y')).1
            have hCompι : (SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).map x' y' =
                (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y' ≫
                  (SimplicialThickening.functor α.toOrderHom.uliftMap).map x y :=
              thickeningFunctorMap_comp ι.toOrderHom.uliftMap α.toOrderHom.uliftMap x' y'
            dsimp only [EnrichedFunctor.comp] at hMapEq
            rw [spacesConeObj_map_zero G k p x y hx hy]
            have hStep1 : (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y' ≫
                  (((SimplicialThickening.functor α.toOrderHom.uliftMap).map x y ≫
                      G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                        ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                    eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (ite_eq_left hx).symm (ite_eq_left hy).symm)) ≫
                  eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                    (hObj x) (hObj y)) =
                ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).map x' y' ≫
                  G'.map ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).obj x')
                    ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).obj y')) ≫
                  (eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (ite_eq_left hx).symm (ite_eq_left hy).symm) ≫
                    eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (hObj x) (hObj y))) := by
              rw [hCompι]
              let mι : (x' ⟶[SSet.{u}] y') ⟶ (x ⟶[SSet.{u}] y) :=
                (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y'
              change mι ≫ (((SimplicialThickening.functor α.toOrderHom.uliftMap).map x y ≫
                      G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                        ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                    eqToHom _) ≫ eqToHom _ =
                ((mι ≫ (SimplicialThickening.functor α.toOrderHom.uliftMap).map x y) ≫
                  G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                    ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                  (eqToHom _ ≫ eqToHom _)
              simp only [Category.assoc]
              rfl
            refine hStep1.trans ?_
            rw [eqToHom_trans]
            exact hMapEq.symm
          · apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
            exact False.elim (hxy (thickeningPathLe (c.obj 0)))
        · apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
          exact False.elim (hx (le_antisymm
            (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
              (le_of_eq hy)) (Fin.zero_le _)))
      · have hObjY : (F.app k p).obj y = onePointSpace.{u} := by
          rw [← hObj y]
          change (if β.toOrderHom y.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)
            else onePointSpace.{u}) = onePointSpace.{u}
          rw [ite_eq_right hy]
        apply ((sHomOnePointTerminal _).ofIso (eqToIso (by rw [hObjY]))).hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    dsimp only [fixedTargetArrowsSource]
    rw [← Category.assoc, pullback.lift_fst]
    apply SSet.hom_ext; intro n; rcases n with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro G
    have hApp := congrArg SSet.yonedaEquiv
      (curry_arrowEndpoint (0 : Fin 2) (spacesConeToOnePoint G))
    rw [SSet.yonedaEquiv_comp] at hApp
    change (arrowEndpoint spaces.{u} 0).app (op ⦋n⦌)
      (SSet.yonedaEquiv (curry (spacesConeToOnePoint G))) = G
    rw [hApp]
    have hEval : SSet.yonedaEquiv (leftCylinderEndpoint 0 Δ[n] ≫ spacesConeToOnePoint G) =
        spacesConeObj G (op ⦋n⦌)
          ((leftCylinderEndpoint 0 Δ[n]).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [hEval]
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u} := G
    change (spacesConeObj G (op ⦋n⦌)
        ((leftCylinderEndpoint 0 Δ[n]).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) :
        EnrichedFunctor SSet.{u} _ KanCat.{u}) = G'
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    let idN : (⦋n⦌ : SimplexCategory) ⟶ ⦋n⦌ := 𝟙 ⦋n⦌
    change (((SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y ≫
        G'.map x y) ≫ eqToHom rfl) ≫ eqToHom rfl = G'.map x y
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
    have hidMap : (SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y = 𝟙 _ := by
      have h := enrichedFunctor_map_eq
        (SimplicialThickening.functor_id (ULift.{u} (Fin (n + 1)))) x y
      change (SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y = 𝟙 _ ≫ eqToHom rfl at h
      simpa only [eqToHom_refl, Category.comp_id] using h
    rw [hidMap]
    change 𝟙 (x ⟶[SSet.{u}] y) ≫ G'.map x y = G'.map x y
    exact Category.id_comp _

/-- **HTT Remark 7.1.6.10.** The full subcategory of `Fun(Δ¹, 𝒮)` spanned by the morphisms whose
target is the one-point space `Δ⁰`. -/
abbrev onePointTargetArrows : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Subcomplex :=
  fullSubcategory _ fun x ↦
    (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
      spaces.ofKan onePointSpace.{u}

/-- A morphism of spaces is an object of `onePointTargetArrows` if and only if its target is the
one-point space. -/
theorem mem_onePointTargetArrows_vertex (f : Δ[1] ⟶ spaces.{u}) :
    functionSpaceVertexEquiv Δ[1] spaces.{u} f ∈ onePointTargetArrows.{u}.obj (op ⦋0⦌) ↔
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = spaces.ofKan onePointSpace.{u} := by
  rw [mem_fullSubcategory_obj_zero]
  change (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌)
    (functionSpaceVertexEquiv Δ[1] spaces.{u} f) = _ ↔ _
  rw [arrowEndpoint_eq_evalAtVertex, evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

/-- The one-point space is final in `𝒮`, so `onePointTargetArrows` is contained in
`finalTargetArrows 𝒮`. -/
theorem onePointTargetArrows_le : onePointTargetArrows.{u} ≤ finalTargetArrows spaces.{u} :=
  fun _ _ hx v ↦ (congrArg (IsFinal spaces.{u}) (hx v)).mpr isFinal_onePointSpace

/-- A map to `𝒮` which sends every vertex to the one-point space is constant, because the one-point
space has only one endomorphism in every simplicial degree. -/
private theorem eq_const_onePointSpace {K : SSet.{u + 1}} (f : K ⟶ spaces.{u})
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = spaces.ofKan onePointSpace.{u}) :
    f = SSet.const (spaces.ofKan onePointSpace.{u}) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
  have hobj (x : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) :
      (f.app n z : EnrichedFunctor SSet.{u} _ KanCat.{u}).obj x = onePointSpace.{u} := by
    let v : (⦋0⦌ : SimplexCategory) ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop x.as.down
    have hv := (sset_naturality_apply f v.op z).symm.trans (h _)
    exact congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) hv
  change (f.app n z : EnrichedFunctor SSet.{u} _ KanCat.{u}) =
    ((SSet.const (spaces.ofKan onePointSpace.{u}) : K ⟶ spaces.{u}).app n z :
      EnrichedFunctor SSet.{u} _ KanCat.{u})
  exact EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ (sHomOnePointTerminal _).hom_ext _ _

private theorem onePointTargetArrows_target :
    onePointTargetArrows.{u}.ι ≫ arrowEndpoint spaces.{u} 1 =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (spaces.ofKan onePointSpace.{u}) := by
  rw [SSet.comp_const]
  exact eq_const_onePointSpace _ fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 x.2

/-- The strict fiber over the one-point space is the full subcategory of `Fun(Δ¹, 𝒮)` spanned by the
morphisms with this target. -/
private def onePointTargetArrowsIsoFiber : (onePointTargetArrows.{u} : SSet.{u + 1}) ≅
    fixedTargetArrows spaces.{u} (spaces.ofKan onePointSpace.{u}) where
  hom := pullback.lift onePointTargetArrows.{u}.ι (stdSimplex.isTerminalObj₀.from _)
    onePointTargetArrows_target
  inv := Subcomplex.lift (fixedTargetArrowsInclusion _ _)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      ConcreteCategory.congr_hom (congr_app (pullback.condition.trans (SSet.comp_const _ _))
        (op ⦋0⦌)) x)
  hom_inv_id := by
    apply (cancel_mono onePointTargetArrows.{u}.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Remark 7.1.6.10.** The full subcategory of `Fun(Δ¹, 𝒮)` spanned by the morphisms `K ⟶ Δ⁰`
is isomorphic to `𝒮`. The isomorphism sends a morphism to its source. -/
def onePointTargetArrowsIso : (onePointTargetArrows.{u} : SSet.{u + 1}) ≅ spaces.{u} :=
  onePointTargetArrowsIsoFiber ≪≫ fixedTargetArrowsSpacesIso

theorem onePointTargetArrowsIso_hom : onePointTargetArrowsIso.{u}.hom =
    onePointTargetArrows.{u}.ι ≫ arrowEndpoint spaces.{u} 0 := by
  rw [onePointTargetArrowsIso]
  exact pullback.lift_fst_assoc _ _ _ _

/-- **HTT Remark 7.1.6.10.** The ∞-category of morphisms of spaces with final target is equivalent
to its full subcategory of morphisms with target `Δ⁰`. -/
theorem isCategoricalEquivalence_onePointTargetInclusion :
    SimplicialMap.IsCategoricalEquivalence (Subcomplex.homOfLE onePointTargetArrows_le.{u}) := by
  have h : Subcomplex.homOfLE onePointTargetArrows_le.{u} = onePointTargetArrowsIsoFiber.hom ≫
      fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u} := by
    apply (cancel_mono (finalTargetArrows spaces.{u}).ι).1
    rw [Category.assoc, fixedTargetArrowsToFinalTarget_ι, Subcomplex.homOfLE_ι]
    exact (pullback.lift_fst _ _ _).symm
  rw [h]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (isCategoricalEquivalence_fixedTargetArrowsToFinalTarget isFinal_onePointSpace)

/-! ### Sheaves of spaces on a point -/

section Spaces

variable (X : Type (u + 1)) [TopologicalSpace X] [Unique X]

/-- **HTT Remark 7.1.6.10.** The functor from `𝒮` to `Shv(X)`, for a space `X` with one point, which
sends `K` to the sheaf with values `K` on `X` and `Δ⁰` on the empty subset. -/
def spacesToPointSheaves : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  onePointTargetArrowsIso.inv ≫ Subcomplex.homOfLE onePointTargetArrows_le ≫
    (pointSheavesIso X spaces.{u}).inv

/-- The global sections of the sheaf given by a space `K` are `K`, strictly. -/
@[reassoc (attr := simp)]
theorem spacesToPointSheaves_globalSections :
    spacesToPointSheaves X ≫ sheafGlobalSections X spaces.{u} = 𝟙 spaces.{u} := by
  rw [← pointSheavesIso_hom_source, spacesToPointSheaves, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι_assoc, ← onePointTargetArrowsIso_hom,
    Iso.inv_hom_id]

/-- The sheaf given by a space has the value `Δ⁰` on the empty subset. -/
theorem spacesToPointSheaves_bot : spacesToPointSheaves X ≫ sheafEvaluation spaces.{u} ⊥ =
    SSet.const (spaces.ofKan onePointSpace.{u}) := by
  rw [← pointSheavesIso_hom_target, spacesToPointSheaves, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι_assoc, onePointTargetArrows_target,
    SSet.comp_const, SSet.comp_const]

/-- **HTT Remark 7.1.6.10.** The functor `𝒮 ⟶ Shv(X)` is an equivalence of ∞-categories if `X` has
exactly one point. -/
theorem isCategoricalEquivalence_spacesToPointSheaves :
    SimplicialMap.IsCategoricalEquivalence (spacesToPointSheaves X) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (isCategoricalEquivalence_onePointTargetInclusion.comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _))

/-- **HTT Remark 7.1.6.10.** The global sections functor `Shv(X) ⟶ 𝒮` is an equivalence of
∞-categories if `X` has exactly one point. -/
theorem isCategoricalEquivalence_sheafGlobalSections_point :
    SimplicialMap.IsCategoricalEquivalence (sheafGlobalSections X spaces.{u}) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_precomp (spacesToPointSheaves X) _
    (isCategoricalEquivalence_spacesToPointSheaves X).categoricalEquivalences
  rw [spacesToPointSheaves_globalSections]
  exact categoricalEquivalences.id_mem _

end Spaces

end

end HigherToposTheory.PointSheaves
