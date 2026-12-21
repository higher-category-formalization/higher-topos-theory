module

public import HigherToposTheory.Chapter1.WeakSaturationMinimality

import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Bounded morphisms in the componentwise weakly saturated class

Preparations for [HTT Lemma A.2.8.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=848),
using the rank conditions in the ordinary specialization of the proof of Lemma A.3.3.3
([PDF pp. 896–902](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=896)).
We obtain the small family of bounded arrows, its accessible factorization, and
the weak-saturation comparison on all bounded arrows. The comparison on
arbitrary arrows requires the good-tree presentation of the component maps
used in Corollary A.1.5.13 and the compatible-slice argument that follows it.
-/

open CategoryTheory Limits MorphismProperty

universe w u v

namespace HigherToposTheory

variable {A : Type u} [Category.{v} A]
variable (J : Type w) [SmallCategory J]

private theorem diagramStrongGenerator [HasColimitsOfSize.{w, w} A]
    (P : ObjectProperty A) (hP : P.IsStrongGenerator) :
    (ObjectProperty.ofObj
      (fun s : J × Subtype P ↦ (evaluationLeftAdjoint A s.1).obj s.2.val)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    ext j
    apply hP.isSeparating
    intro B hB b
    let adj := evaluationAdjunctionRight A j
    have he := congrArg (adj.homEquiv B Y)
      (h _ ⟨(j, ⟨B, hB⟩)⟩ ((adj.homEquiv B X).symm b))
    simpa only [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, evaluation_obj_map] using he
  · intro X Y f _ h
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    let adj := evaluationAdjunctionRight A j
    have : Mono (f.app j) := (NatTrans.mono_iff_mono_app' A f).1 inferInstance j
    apply hP.isIso_of_mono
    intro B hB b
    obtain ⟨a, ha⟩ := h _ ⟨(j, ⟨B, hB⟩)⟩ ((adj.homEquiv B Y).symm b)
    refine ⟨adj.homEquiv B X a, ?_⟩
    simpa only [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, evaluation_obj_map] using
      congrArg (adj.homEquiv B Y) ha

private theorem isCardinalAccessible_evaluation
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfSize.{w, w} A] (j : J) :
    ((evaluation J A).obj j).IsCardinalAccessible κ where
  preservesColimitOfShape _ _ _ := inferInstance

/-- A small ordinary functor category with values in a locally `κ`-presentable
category is itself locally `κ`-presentable. Evaluation has a free diagram
left adjoint, and these left adjoints take a strong generator to a strong generator. -/
public theorem isCardinalLocallyPresentable_functorCategory
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable A κ] :
    IsCardinalLocallyPresentable (J ⥤ A) κ := by
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).mp
    inferInstance
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (J ⥤ A) κ).mpr
    ⟨_, inferInstance, diagramStrongGenerator J P hP, ?_⟩
  rw [ObjectProperty.ofObj_le_iff]
  rintro ⟨j, B, hB⟩
  have : IsCardinalPresentable B κ := hpres B hB
  let := isCardinalAccessible_evaluation (A := A) J κ j
  exact (evaluationAdjunctionRight A j).isCardinalPresentable_leftAdjoint_obj κ B

/-- Evaluation preserves presentability at ranks larger than the hom sets of the
indexing category. The free diagrams generating the functor category evaluate
to coproducts of fewer than `κ` copies of a presentable object. -/
public theorem isCardinalPresentable_eval
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable A κ]
    (hJ : HasCardinalLT (Arrow J) κ) (j : J) (F : J ⥤ A)
    [IsCardinalPresentable F κ] : IsCardinalPresentable (F.obj j) κ := by
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).mp
    inferInstance
  let S := ObjectProperty.ofObj
    (fun s : J × Subtype P ↦ (evaluationLeftAdjoint A s.1).obj s.2.val)
  have hS : S ≤ isCardinalPresentable (J ⥤ A) κ := by
    rintro _ ⟨⟨i, B, hB⟩⟩
    have : IsCardinalPresentable B κ := hpres B hB
    let := isCardinalAccessible_evaluation (A := A) J κ i
    exact (evaluationAdjunctionRight A i).isCardinalPresentable_leftAdjoint_obj κ B
  let Q := (isCardinalPresentable A κ).inverseImage ((evaluation J A).obj j)
  have hQ : S.colimitsCardinalClosure κ ≤ Q := by
    refine S.colimitsCardinalClosure_le κ (Q := Q) ?_ ?_
    · intro K _ hK
      let := isClosedUnderColimitsOfShape_isCardinalPresentable A hK
      dsimp [Q]
      infer_instance
    · rintro _ ⟨⟨i, B, hB⟩⟩
      have hHom : HasCardinalLT (i ⟶ j) κ := hJ.of_injective Arrow.mk (by
        intro f g e
        cases e
        rfl)
      have : IsCardinalPresentable B κ := hpres B hB
      change IsCardinalPresentable (∐ fun _ : i ⟶ j ↦ B) κ
      have (k : Discrete (i ⟶ j)) :
          IsCardinalPresentable ((Discrete.functor (fun _ : i ⟶ j ↦ B)).obj k) κ :=
        inferInstanceAs (IsCardinalPresentable B κ)
      exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ
        ((hasCardinalLT_arrow_discrete_iff κ).2 hHom)
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (diagramStrongGenerator J P hP) hS] at hQ
  exact hQ F (show isCardinalPresentable (J ⥤ A) κ F from inferInstance)

private theorem exists_diagramStage {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {I : Type w} [SmallCategory I] [IsCardinalFiltered I κ]
    {S : Type w} (hS : HasCardinalLT S κ) {i : I}
    (P : ∀ (_ : S) ⦃k : I⦄, (i ⟶ k) → Prop)
    (hP : ∀ s, ∃ (k : I) (a : i ⟶ k), P s a)
    (hcomp : ∀ s ⦃k l : I⦄ (a : i ⟶ k) (b : k ⟶ l), P s a → P s (a ≫ b)) :
    ∃ (k : I) (a : i ⟶ k), ∀ s, P s a := by
  choose k a ha using hP
  obtain ⟨l, b, c, hc⟩ := IsCardinalFiltered.wideSpan a hS
  exact ⟨l, c, fun s ↦ hc s ▸ hcomp s (a s) (b s) (ha s)⟩

/-- Pointwise presentability implies presentability of a diagram when there are
fewer than `κ` arrows in its indexing category. Factor the components at a
common stage, then impose all the naturality equations at a later common stage. -/
public theorem isCardinalPresentable_of_eval [HasColimitsOfSize.{w, w} A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hJ : HasCardinalLT (Arrow J) κ)
    (F : J ⥤ A) (hF : ∀ j, IsCardinalPresentable (F.obj j) κ) :
    IsCardinalPresentable F κ := by
  classical
  have hObj := hasCardinalLT_of_hasCardinalLT_arrow hJ
  apply IsCardinalPresentable.mk
  intro I _ _ D c hc
  have hcj (j : J) := isColimitOfPreserves ((evaluation J A).obj j) hc
  constructor
  · intro f
    choose i g hg using fun j ↦ IsCardinalPresentable.exists_hom_of_isColimit κ (hcj j) (f.app j)
    let i₀ := IsCardinalFiltered.max i hObj
    let b (j : J) : F.obj j ⟶ (D.obj i₀).obj j :=
      g j ≫ (D.map (IsCardinalFiltered.toMax i hObj j)).app j
    have hb (j : J) : b j ≫ (c.ι.app i₀).app j = f.app j := by
      have he : (D.map (IsCardinalFiltered.toMax i hObj j)).app j ≫ (c.ι.app i₀).app j =
          (c.ι.app (i j)).app j := NatTrans.congr_app (c.w _) j
      dsimp only [b]
      rw [Category.assoc, he]
      exact hg j
    let P (m : Arrow J) {k : I} (a : i₀ ⟶ k) :=
      F.map m.hom ≫ b m.right ≫ (D.map a).app m.right =
        b m.left ≫ (D.map a).app m.left ≫ (D.obj k).map m.hom
    have hStage (m : Arrow J) : ∃ (k : I) (a : i₀ ⟶ k), P m a := by
      obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ (hcj m.right)
        (F.map m.hom ≫ b m.right) (b m.left ≫ (D.obj i₀).map m.hom) (by
          change (_ ≫ _) ≫ (c.ι.app i₀).app m.right = (_ ≫ _) ≫ (c.ι.app i₀).app m.right
          rw [Category.assoc, hb, Category.assoc, (c.ι.app i₀).naturality,
            ← Category.assoc, hb, f.naturality]
          rfl)
      refine ⟨k, a, ?_⟩
      dsimp [P]
      rw [← (D.map a).naturality]
      simpa only [Functor.comp_map, evaluation_obj_map, Category.assoc] using ha
    have hComp (m : Arrow J) {k l : I} (a : i₀ ⟶ k) (d : k ⟶ l) (h : P m a) :
        P m (a ≫ d) := by
      simpa only [P, D.map_comp, NatTrans.comp_app, Category.assoc, (D.map d).naturality]
        using congrArg (fun t ↦ t ≫ (D.map d).app m.right) h
    obtain ⟨k, a, ha⟩ := exists_diagramStage hJ P hStage hComp
    refine ⟨k, { app := fun j ↦ b j ≫ (D.map a).app j, naturality := ?_ }, ?_⟩
    · intro x y m
      simpa only [P, Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right, Category.assoc] using
        ha (Arrow.mk m)
    · ext j
      have he : (D.map a).app j ≫ (c.ι.app k).app j = (c.ι.app i₀).app j :=
        NatTrans.congr_app (c.w a) j
      rw [NatTrans.comp_app, Category.assoc, he]
      exact hb j
  · intro i f g h
    let P (j : J) {k : I} (a : i ⟶ k) :=
      f.app j ≫ (D.map a).app j = g.app j ≫ (D.map a).app j
    obtain ⟨k, a, ha⟩ := exists_diagramStage hObj P
      (fun j ↦ IsCardinalPresentable.exists_eq_of_isColimit' κ (hcj j) (f.app j) (g.app j)
        (NatTrans.congr_app h j)) (fun j k l a d h ↦ by
        simpa only [P, D.map_comp, NatTrans.comp_app, Category.assoc] using
          congrArg (fun t ↦ t ≫ (D.map d).app j) h)
    exact ⟨k, a, by ext j; exact ha j⟩

/-- At a common uncountable regular rank, both the target and diagram categories
are locally presentable at that rank, the indexing category has fewer than `κ`
arrows, and both endpoints of every generator are `κ)-presentable. The same
target small-object factorization preserves `κ)-filtered colimits. -/
public theorem exists_diagramSaturationRank [IsLocallyPresentable.{w} A]
    (G : MorphismProperty A) [IsSmall.{w} G] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      Cardinal.aleph0 < κ ∧ HasCardinalLT (Arrow J) κ ∧
      IsCardinalLocallyPresentable A κ ∧ IsCardinalLocallyPresentable (J ⥤ A) κ ∧
      (∀ a : G.toSet, IsCardinalPresentable a.1.left κ ∧ IsCardinalPresentable a.1.right κ) ∧
      ∃ data : FunctorialFactorizationData (weakSaturation.{w} G) G.rlp,
        (factorizationDiagram data).IsCardinalAccessible κ := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} A
  let endpoints : G.toSet ⊕ G.toSet → A :=
    Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨κ₁, _, h₁⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable.{w}
  obtain ⟨κ₂, _, h₂⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow J)
  let κ := Order.succ (max (max κ₀ κ₁) (max κ₂ Cardinal.aleph0))
  have hκ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _ |>.trans
    (le_max_right _ _))⟩
  have h₀κ : κ₀ ≤ κ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have h₁κ : κ₁ ≤ κ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have h₂κ : κ₂ ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hω : Cardinal.aleph0 < κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  have hA := IsCardinalLocallyPresentable.of_le A h₀κ
  have hG (a : G.toSet) : IsCardinalPresentable a.1.left κ ∧
      IsCardinalPresentable a.1.right κ :=
    ⟨isCardinalPresentable_monotone A h₁κ _ (h₁ _ ⟨Sum.inl a⟩),
     isCardinalPresentable_monotone A h₁κ _ (h₁ _ ⟨Sum.inr a⟩)⟩
  obtain ⟨data, hd⟩ := exists_smallObjectFactorization G
  exact ⟨κ, hκ, hω, h₂.of_le h₂κ, hA, isCardinalLocallyPresentable_functorCategory J κ,
    hG, data, hd κ (fun a ↦ (hG a).1) (fun a ↦ (hG a).2)⟩

/-- Weak saturation is inherited by the componentwise class because evaluation
preserves the colimits in the closure operations. -/
public theorem isWeaklySaturated_functorCategory [HasColimitsOfSize.{w, w} A]
    (W : MorphismProperty A) [IsWeaklySaturated.{w} W] :
    IsWeaklySaturated.{w} (W.functorCategory J) where

/-- A small family of representatives of the componentwise weakly saturated maps
between `κ`-presentable diagrams. Its closure under arrow isomorphisms describes
membership of the original map. -/
public theorem exists_boundedDiagramGenerators (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable (J ⥤ A) κ] (G : MorphismProperty A) :
    ∃ (K : MorphismProperty (J ⥤ A)) (_ : IsSmall.{w} K),
      ∀ ⦃F H : J ⥤ A⦄ (f : F ⟶ H),
        K.isoClosure f ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧
          ∀ j, weakSaturation.{w} G (f.app j) := by
  exact exists_boundedMorphismPropertyRepresentatives κ ((weakSaturation.{w} G).functorCategory J)

/-- The small-object factorization for the bounded family has its left factor
in the actual componentwise class. Its right factor lifts against every
componentwise map between `κ`-presentable diagrams. -/
public theorem exists_boundedDiagramFactorization [IsLocallyPresentable.{w} A]
    (G : MorphismProperty A) [IsSmall.{w} G] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (K : MorphismProperty (J ⥤ A))
      (_ : IsSmall.{w} K),
      HasCardinalLT (Arrow J) κ ∧
      weakSaturation.{w} K ≤ (weakSaturation.{w} G).functorCategory J ∧
      (∀ ⦃F H : J ⥤ A⦄ (f : F ⟶ H),
        K.isoClosure f ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧
          ∀ j, weakSaturation.{w} G (f.app j)) ∧
      (∀ ⦃F H : J ⥤ A⦄ (f : F ⟶ H), IsCardinalPresentable F κ →
        IsCardinalPresentable H κ →
          (weakSaturation.{w} K f ↔ ∀ j, weakSaturation.{w} G (f.app j))) ∧
      ∃ data : FunctorialFactorizationData (weakSaturation.{w} K) K.rlp,
        (factorizationDiagram data).IsCardinalAccessible κ := by
  obtain ⟨κ, _, _, hJ, _, _, _, _⟩ := exists_diagramSaturationRank J G
  have : IsLocallyPresentable.{w} (J ⥤ A) := ⟨κ, inferInstance, inferInstance⟩
  obtain ⟨K, _, hK⟩ := exists_boundedDiagramGenerators J κ G
  have hLeft (a : K.toSet) : IsCardinalPresentable a.1.left κ :=
    ((hK a.1.hom).mp (K.le_isoClosure _ a.2)).1
  have hRight (a : K.toSet) : IsCardinalPresentable a.1.right κ :=
    ((hK a.1.hom).mp (K.le_isoClosure _ a.2)).2.1
  obtain ⟨data, hdata⟩ := exists_smallObjectFactorization K
  let := isWeaklySaturated_functorCategory J (weakSaturation.{w} G)
  have hle : weakSaturation.{w} K ≤ (weakSaturation.{w} G).functorCategory J :=
    weakSaturation_le (fun _ _ f hf ↦ ((hK f).mp (K.le_isoClosure f hf)).2.2)
  refine ⟨κ, inferInstance, K, inferInstance, hJ, hle, hK, ?_, data, hdata κ hLeft hRight⟩
  intro F H f hF hH
  refine ⟨hle f, fun hf ↦ ?_⟩
  obtain ⟨_, _, g, hg, ⟨e⟩⟩ := (hK f).mpr ⟨hF, hH, hf⟩
  exact ((weakSaturation.{w} K).arrow_mk_iso_iff e).mp (le_weakSaturation K _ hg)

/-- For a small family contained in the componentwise class, the reverse inclusion
amounts to upgrading its right lifting property to lifting against all componentwise
maps. This tests lifts of whole diagrams. -/
public theorem weakSaturation_eq_functorCategory_iff_rlp [HasColimitsOfSize.{w, w} A]
    [IsLocallyPresentable.{w} (J ⥤ A)] (G : MorphismProperty A)
    (K : MorphismProperty (J ⥤ A)) [IsSmall.{w} K]
    (hK : K ≤ (weakSaturation.{w} G).functorCategory J) :
    weakSaturation.{w} K = (weakSaturation.{w} G).functorCategory J ↔
      K.rlp ≤ ((weakSaturation.{w} G).functorCategory J).rlp := by
  constructor
  · intro h
    rw [← h, rlp_weakSaturation]
  · intro h
    let := isWeaklySaturated_functorCategory J (weakSaturation.{w} G)
    refine le_antisymm (weakSaturation_le hK) ?_
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable K]
    exact (le_llp_rlp _).trans (antitone_llp h)

end HigherToposTheory
