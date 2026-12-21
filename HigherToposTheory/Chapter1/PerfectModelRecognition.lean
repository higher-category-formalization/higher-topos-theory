module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.PerfectIsomorphisms
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SmallObjectPreservation

import HigherToposTheory.Chapter3.MarkedCofibrations
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Recognition of combinatorial model structures

[HTT Proposition A.2.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=843),
April 9, 2017, printed pp. 825–827.

[HTT Proposition A.2.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=841),
April 9, 2017, printed pp. 823–824, uses an accessible class of weak
equivalences and weak saturation of the trivial cofibrations. Both
recognition results use the same solution-set argument.

A small presentation of the weak equivalences gives a solution set for squares from the generating
cofibrations. The construction replaces each directed presentation by a
filtered colimit over bounded directed subdiagrams. Pushing out the generating
cofibrations along the representative squares and factoring supplies the small
family of generating trivial cofibrations.

The two-pushout condition propagates through weak saturation. Pushouts of
trivial cofibrations along arbitrary morphisms then follow by factoring the
cobase change map and applying two-out-of-three. The two small object arguments
supply the factorization systems of the recognized model structure.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Presheaf
open Cardinal.SharplyLT

universe w v u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- A locally presentable category has small limits in its presentation universe. -/
theorem hasLimitsOfSize_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let D := (isCardinalPresentable C κ).FullSubcategory
  let A : SmallModel.{w} D ⥤ C := (equivSmallModel.{w} D).inverse ⋙ (isCardinalPresentable C κ).ι
  let : A.IsDense := inferInstanceAs (_ ⋙ _).IsDense
  let : (shrinkYoneda.{w}).HasPointwiseLeftKanExtension A := fun _ ↦ inferInstance
  let R := restrictedShrinkYoneda.{w} A
  let : Reflective R :=
    { L := shrinkYoneda.leftKanExtension A
      adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.leftKanExtensionUnit A) }
  exact hasLimits_of_reflective R

namespace IsPerfectMorphismClass

variable {W : MorphismProperty C} (hW : IsPerfectMorphismClass.{w} W)

include hW

/-- A perfect class is closed under colimits of small filtered arrow diagrams. -/
theorem of_isColimit_arrow {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ Arrow C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, W (D.obj j).hom) : W c.pt.hom := by
  obtain ⟨K, _, _, _, e, _⟩ := IsFiltered.exists_directed J
  exact hW.filteredColimits ((Functor.Final.isColimitWhiskerEquiv e _).symm hc)
    (fun k ↦ h (e.obj k))

/-- Filtered colimit closure of a perfect class in the morphism-property API. -/
theorem isStableUnderFilteredColimits : W.IsStableUnderFilteredColimits.{w, w} where
  isStableUnderColimitsOfShape J _ _ := by
    constructor
    intro X Y cX cY hX hY e he f hf
    let D : J ⥤ Arrow C :=
      { obj j := Arrow.mk (e.app j)
        map g := Arrow.homMk (X.map g) (Y.map g) (e.naturality g) }
    let c : Cocone D := ⟨Arrow.mk f, { app j := Arrow.homMk (cX.ι.app j) (cY.ι.app j) (hf j) }⟩
    exact hW.of_isColimit_arrow (Comma.fstSndJointlyReflectColimit hX hY : IsColimit c) he

omit hW in
private theorem of_retract_of_filteredColimits {P : MorphismProperty C}
    (hP : ∀ {J : Type w} [PartialOrder J] [IsFiltered J] {D : J ⥤ Arrow C}
      {c : Cocone D}, IsColimit c → (∀ j, P (D.obj j).hom) → P c.pt.hom) :
    P.IsStableUnderRetracts where
  of_retract {X Y Z T f g} r hg := by
    let e := r.r ≫ r.i
    have he : e ≫ e = e := by simp [e, Category.assoc]
    let D : ULift.{w} ℕ ⥤ Arrow C :=
      { obj _ := Arrow.mk g
        map {a b} _ := if a = b then 𝟙 _ else e
        map_id _ := by simp
        map_comp {a b c} p q := by
          have hab := leOfHom p
          have hbc := leOfHom q
          by_cases h₁ : a = b
          · subst b
            simp
          by_cases h₂ : b = c
          · subst c
            simp
          have h₃ : a ≠ c := fun h ↦ h₁ (le_antisymm hab (h ▸ hbc))
          simp [h₁, h₂, h₃, he] }
    let c : Cocone D :=
      ⟨Arrow.mk f, { app _ := r.r
                     naturality a b p := by
                       change (if a = b then 𝟙 _ else e) ≫ r.r = r.r ≫ 𝟙 _
                       split <;> simp [e, Category.assoc] }⟩
    have hc : IsColimit c := by
      refine
        { desc s := r.i ≫ s.ι.app ⟨0⟩
          fac s j := ?_
          uniq s m hm := ?_ }
      · have hj := s.w (homOfLE (show j ≤ ⟨j.down + 1⟩ from Nat.le_succ j.down) :
          j ⟶ ⟨j.down + 1⟩)
        have h0 := s.w (homOfLE (show (⟨0⟩ : ULift.{w} ℕ) ≤ ⟨j.down + 1⟩ from Nat.zero_le _) :
          (⟨0⟩ : ULift.{w} ℕ) ⟶ ⟨j.down + 1⟩)
        change (if j = ⟨j.down + 1⟩ then 𝟙 _ else e) ≫ _ = _ at hj
        change (if (⟨0⟩ : ULift.{w} ℕ) = ⟨j.down + 1⟩ then 𝟙 _ else e) ≫ _ = _ at h0
        have hj' : j ≠ ⟨j.down + 1⟩ := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg ULift.down h)
        have h0' : (⟨0⟩ : ULift.{w} ℕ) ≠ ⟨j.down + 1⟩ := fun h ↦ Nat.noConfusion (congrArg ULift.down h)
        rw [ite_eq_right hj'] at hj
        rw [ite_eq_right h0'] at h0
        change r.r ≫ r.i ≫ _ = _
        rw [← Category.assoc]
        change e ≫ _ = _
        rw [← h0, ← Category.assoc, he, hj]
      · have hm' : r.r ≫ m = s.ι.app ⟨0⟩ := hm ⟨0⟩
        rw [← hm', ← Category.assoc, r.retract, Category.id_comp]
    exact hP hc (fun _ ↦ hg)

/-- A retract is a filtered colimit of the repeated split idempotent. -/
theorem isStableUnderRetracts : W.IsStableUnderRetracts :=
  of_retract_of_filteredColimits.{w} hW.filteredColimits

end IsPerfectMorphismClass

section SolutionSet

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A filtered presentation is the colimit of its restrictions to all bounded
filtered subsets of stages. The singleton-and-pair construction adapts
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.isColimit` in
[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean)
to presentations with arbitrary stages. The adapted proof is copyright (c) 2026
Joël Riou and licensed under Apache-2.0, reproduced in `LICENSES/Mathlib-Apache-2.0.txt`. -/
private theorem exists_bounded_filtered_colimit [HasColimitsOfSize.{w, w} C]
    {σ κ : Cardinal.{w}} [Fact σ.IsRegular] [Fact κ.IsRegular]
    {J : Type w} [PartialOrder J] {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c) :
    ∃ (L : Subtype (IsCardinalFilteredAndHasCardinalLT σ κ J) ⥤ C)
      (s : Cocone L) (_ : IsColimit s), s.pt = c.pt ∧
      ∀ A, L.obj A = colimit (A.val.mono_coe.functor ⋙ D) := by
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT σ κ J)
  let E (A : K) := A.val.mono_coe.functor ⋙ D
  let ι (A : K) (j : A.val) := colimit.ι (E A) j
  have hι (A : K) {a b : A.val} (f : a ⟶ b) :
      D.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫ ι A b = ι A a := colimit.w (E A) f
  let m {A B : K} (e : A ⟶ B) : colimit (E A) ⟶ colimit (E B) :=
    colimit.desc _ ⟨_, { app a := ι B ⟨a.val, (leOfHom e) a.prop⟩
                         naturality a b f := by
                           change D.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫ _ = _ ≫ 𝟙 _
                           exact (hι B (homOfLE (leOfHom f) :
                             (⟨a.val, (leOfHom e) a.prop⟩ : B.val) ⟶ ⟨b.val, (leOfHom e) b.prop⟩)).trans
                               (Category.comp_id _).symm }⟩
  have hm {A B : K} (e : A ⟶ B) (a : A.val) :
      ι A a ≫ m e = ι B ⟨a.val, (leOfHom e) a.prop⟩ := colimit.ι_desc ..
  have hm_assoc {A B : K} {T : C} (e : A ⟶ B) (a : A.val) (f : colimit (E B) ⟶ T) :
      ι A a ≫ m e ≫ f = ι B ⟨a.val, (leOfHom e) a.prop⟩ ≫ f := by
    rw [← Category.assoc, hm e]
  let L : K ⥤ C :=
    { obj A := colimit (E A)
      map e := m e
      map_id A := colimit.hom_ext (fun a ↦ by simpa [ι] using hm (𝟙 A) a)
      map_comp f g := colimit.hom_ext (fun a ↦ by
        change ι _ a ≫ m (f ≫ g) = ι _ a ≫ m f ≫ m g
        rw [hm (f ≫ g), ← Category.assoc, hm f, hm g]) }
  let π (A : K) := colimit.desc (E A) (c.whisker A.val.mono_coe.functor)
  have hπ (A : K) (a : A.val) : ι A a ≫ π A = c.ι.app a.val := colimit.ι_desc ..
  let s : Cocone L :=
    ⟨c.pt, { app A := π A
             naturality A B e := colimit.hom_ext (fun a ↦ by
               change ι _ a ≫ m e ≫ π B = ι _ a ≫ π A ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, hm e, hπ, hπ]) }⟩
  let one (j : J) : K := ⟨{j}, by
    let : OrderTop ({j} : Set J) := { top := ⟨j, by simp⟩, le_top := by simp }
    exact ⟨isCardinalFiltered_of_hasTerminal _ _,
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩⟩
  let two {a b : J} (h : a ≤ b) : K := ⟨{a, b}, by
    let : OrderTop ({a, b} : Set J) := { top := ⟨b, by simp⟩, le_top := by aesop }
    exact ⟨isCardinalFiltered_of_hasTerminal _ _,
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩⟩
  let c' (t : Cocone L) : Cocone D :=
    ⟨t.pt, { app j := ι (one j) ⟨j, by simp [one]⟩ ≫ t.ι.app (one j)
             naturality a b f := by
               let B : K := two (leOfHom f)
               let ea : one a ⟶ B := homOfLE (by
                 change ({a} : Set J) ⊆ {a, b}
                 simp)
               let eb : one b ⟶ B := homOfLE (by
                 change ({b} : Set J) ⊆ {a, b}
                 simp)
               have ht {j : J} (e : one j ⟶ B) : m e ≫ t.ι.app B = t.ι.app (one j) := t.w e
               change D.map f ≫ ι (one b) ⟨b, by simp [one]⟩ ≫ t.ι.app (one b) =
                 (ι (one a) ⟨a, by simp [one]⟩ ≫ t.ι.app (one a)) ≫ 𝟙 _
               rw [← ht ea, ← ht eb, hm_assoc ea, hm_assoc eb, ← Category.assoc]
               exact (congrArg (· ≫ t.ι.app B) (hι B (homOfLE (leOfHom f) :
                 (⟨a, (leOfHom ea) (by simp [one])⟩ : B.val) ⟶
                   ⟨b, (leOfHom eb) (by simp [one])⟩))).trans (Category.comp_id _).symm }⟩
  have fac (t : Cocone L) (A : K) : π A ≫ hc.desc (c' t) = t.ι.app A := by
    apply colimit.hom_ext
    intro a
    change ι A a ≫ _ = _
    rw [← Category.assoc, hπ, hc.fac]
    let e : one a.val ⟶ A := homOfLE (by
      change ({a.val} : Set J) ⊆ A.val
      simp)
    have ht : m e ≫ t.ι.app A = t.ι.app (one a.val) := t.w e
    change ι (one a.val) ⟨a.val, by simp [one]⟩ ≫ _ = _
    rw [← ht, ← Category.assoc, hm e]
  refine ⟨L, s, ⟨fun t ↦ hc.desc (c' t), fac, fun t g hg ↦ ?_⟩, rfl, fun _ ↦ rfl⟩
  apply hc.hom_ext
  intro j
  rw [hc.fac]
  have h := congrArg (ι (one j) ⟨j, by simp [one]⟩ ≫ ·) (hg (one j))
  change ι (one j) _ ≫ π (one j) ≫ g = _ at h
  rw [← Category.assoc, hπ] at h
  exact h

private abbrev HasArrowSolutionSet (I W : MorphismProperty C) : Prop :=
  ∃ (B : ObjectProperty (Arrow C)) (_ : ObjectProperty.Small.{w} B),
    (∀ b, B b → W b.hom) ∧
    ∀ (i : I.toSet) (A : Arrow C), W A.hom → ∀ f : i.val ⟶ A,
      ∃ (b : Subtype B) (l : i.val ⟶ b.val) (r : b.val ⟶ A), l ≫ r = f

/-- Every square from a member of the small class `I` to a weak equivalence
factors through a weak equivalence in one small family. -/
private theorem exists_arrow_solutionSet_of_presentations [IsLocallyPresentable.{w} C]
    {σ : Cardinal.{w}} [Fact σ.IsRegular] {W : MorphismProperty C}
    (I : MorphismProperty C) [IsSmall.{w} I]
    (hW : ∀ (J : Type w) [PartialOrder J] [IsCardinalFiltered J σ]
      {D : J ⥤ Arrow C} {c : Cocone D}, IsColimit c →
        (∀ j, W (D.obj j).hom) → W c.pt.hom)
    (Q : ObjectProperty (Arrow C)) [ObjectProperty.Small.{w} Q]
    (hQW : Q ≤ fun b ↦ W b.hom)
    (hQ : ∀ A : Arrow C, W A.hom →
      ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J σ),
        Q.colimitsOfShape J A) :
    HasArrowSolutionSet.{w} I W := by
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  let P : ObjectProperty (Arrow C) := fun a ↦ a ∈ I.toSet
  let : ObjectProperty.Small.{w} P := inferInstanceAs (Small.{w} I.toSet)
  obtain ⟨κ₀, _, hκ₀⟩ := ObjectProperty.le_isCardinalPresentable.{w} (P ⊔ Q)
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} (Arrow C)
  obtain ⟨κ, _, hκ, hκ₀κ, hκ₁κ⟩ := Cardinal.SharplyLT.exists_of_triple σ κ₀ κ₁
  let : IsCardinalAccessibleCategory (Arrow C) κ := hκ₁κ.isCardinalAccessibleCategory _
  let S := isCardinalPresentable (Arrow C) κ ⊓ (fun a : Arrow C ↦ W a.hom)
  let : ObjectProperty.EssentiallySmall.{w} S := .of_le inf_le_left
  obtain ⟨B, hB, hBS, hSB⟩ := ObjectProperty.EssentiallySmall.exists_small_le S
  refine ⟨B, hB, fun b hb ↦ (hBS b hb).2, ?_⟩
  intro i A hA f
  obtain ⟨J, _, _, ⟨p⟩⟩ := hQ A hA
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT σ κ J)
  let : IsCardinalFiltered K κ :=
    IsCardinalFilteredAndHasCardinalLT.isCardinalFiltered_subtype (fun _ ↦ hκ.exists_isCardinalFiltered_set _)
  obtain ⟨L, s, hs, hpt, hL⟩ := exists_bounded_filtered_colimit (σ := σ) (κ := κ) p.isColimit
  let : IsCardinalPresentable i.val κ :=
    isCardinalPresentable_monotone _ hκ₀κ.le _ (hκ₀ i.val (Or.inl i.prop))
  obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hs (f ≫ eqToHom hpt.symm)
  have hk : S (L.obj k) := by
    rw [hL]
    let E := k.val.mono_coe.functor ⋙ p.diag
    let : IsCardinalFiltered k.val σ := k.prop.1
    refine ⟨?_, hW k.val (colimit.isColimit E) (fun j ↦ hQW _ (p.prop_diag_obj j.val))⟩
    let (j : k.val) : IsCardinalPresentable (E.obj j) κ :=
      isCardinalPresentable_monotone _ hκ₀κ.le _ (hκ₀ _ (Or.inr (p.prop_diag_obj j.val)))
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
      ((hasCardinalLT_arrow_iff_of_isThin _ _
        ((Cardinal.IsRegular.aleph0_le (Fact.out : σ.IsRegular)).trans hκ.le)).2 k.prop.2)
  obtain ⟨b, hb, ⟨e⟩⟩ := hSB _ hk
  exact ⟨⟨b, hb⟩, a ≫ e.hom, e.inv ≫ s.ι.app k ≫ eqToHom hpt, by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% ha, eqToHom_trans, eqToHom_refl,
      Category.comp_id]⟩

/-- Every square from a generator to a member of a perfect class factors
through one small family of weak equivalences. -/
theorem IsPerfectMorphismClass.exists_arrow_solutionSet [IsLocallyPresentable.{w} C]
    {W : MorphismProperty C} (hW : IsPerfectMorphismClass.{w} W)
    (I : MorphismProperty C) [IsSmall.{w} I] :
    ∃ (B : ObjectProperty (Arrow C)) (_ : ObjectProperty.Small.{w} B),
      (∀ b, B b → W b.hom) ∧
      ∀ (i : I.toSet) (A : Arrow C), W A.hom → ∀ f : i.val ⟶ A,
        ∃ (b : Subtype B) (l : i.val ⟶ b.val) (r : b.val ⟶ A), l ≫ r = f := by
  obtain ⟨Q, _, hQW, hQ⟩ := hW.smallGenerator
  refine exists_arrow_solutionSet_of_presentations (σ := Cardinal.aleph0.{w}) I
    (fun J _ _ _ _ hc h ↦ ?_) Q hQW (fun A hA ↦ ?_)
  · let : IsFiltered J := isFiltered_of_isCardinalFiltered _ Cardinal.aleph0.{w}
    exact hW.filteredColimits hc h
  · obtain ⟨J, _, _, h⟩ := hQ A hA
    exact ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).2 inferInstance, h⟩

/-- Every square from a generator to an accessible class of weak
equivalences factors through one small family of weak equivalences. -/
private theorem exists_arrow_solutionSet_of_accessible [IsLocallyPresentable.{w} C]
    {W : MorphismProperty C} (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (I : MorphismProperty C) [IsSmall.{w} I] :
    HasArrowSolutionSet.{w} I W := by
  let P : ObjectProperty (Arrow C) := fun a ↦ W a.hom
  obtain ⟨σ, _, hσ⟩ := hW
  obtain ⟨hClosed, Q, _, hQW, hQ⟩ := (isKappaAccessibleSubcategory_iff_posets P σ).1 hσ
  refine exists_arrow_solutionSet_of_presentations (σ := σ) I
    (fun J _ _ _ _ hc h ↦ ?_) Q hQW hQ
  let := hClosed J
  exact P.prop_of_isColimit hc h

end SolutionSet

/-- The two-pushout condition in HTT Proposition A.2.6.15 (2), imposed on a
single map. -/
@[expose] def preservesWeakEquivalencesAfterPushout (W : MorphismProperty C) : MorphismProperty C :=
  fun X Y f ↦ ∀ ⦃X' Y' X'' Y'' : C⦄ ⦃a : X ⟶ X'⦄ ⦃b : Y ⟶ Y'⦄ ⦃i : X' ⟶ Y'⦄
    ⦃g : X' ⟶ X''⦄ ⦃g' : Y' ⟶ Y''⦄ ⦃i' : X'' ⟶ Y''⦄,
    IsPushout f a b i → IsPushout i g g' i' → W g → W g'

private local instance (W : MorphismProperty C) :
    (preservesWeakEquivalencesAfterPushout W).IsStableUnderCobaseChange where
  of_isPushout s h := by
    intro _ _ _ _ _ _ _ _ _ _ t u hw
    exact h (s.flip.paste_vert t) u hw

private local instance [HasPushouts C] (W : MorphismProperty C) [W.RespectsIso] :
    (preservesWeakEquivalencesAfterPushout W).IsMultiplicative where
  id_mem _ := by
    intro _ _ _ _ a b i g g' i' s t hw
    let : IsIso i := s.isIso_inr_of_isIso
    let : IsIso i' := t.isIso_inr_of_isIso
    have hh := (W.cancel_right_of_respectsIso g i').2 hw
    rw [← t.w] at hh
    exact (W.cancel_left_of_respectsIso i g').1 hh
  comp_mem f h hf hh := by
    intro X' Y' X'' Y'' a b i g g' i' s t hw
    let s₁ := IsPushout.of_hasPushout f a
    let q := s₁.desc (h ≫ b) i (by rw [← Category.assoc, s.w])
    have s₂ : IsPushout h (pushout.inl f a) b q := s.of_left' s₁
    let t₁ := IsPushout.of_hasPushout (pushout.inr f a) g
    have ht : IsPushout (pushout.inr f a ≫ q) g g' i' := by simpa [q] using t
    exact hh s₂ (ht.of_left' t₁) (hf s₁ t₁ hw)

/- Over the fixed object `X'`, the pointwise pushouts form a colimit cocone.
Pushing out again along `g` preserves this colimit in the under category. -/
set_option backward.isDefEq.respectTransparency false in
private theorem preservesWeakEquivalencesAfterPushout_isStableUnderColimitsOfShape
    [HasPushouts C] {J : Type w} [SmallCategory J] [IsFiltered J]
    (W : MorphismProperty C) [W.RespectsIso] [W.IsStableUnderColimitsOfShape J] :
    (preservesWeakEquivalencesAfterPushout W).IsStableUnderColimitsOfShape J := by
  constructor
  intro X Y cX cY hX hY e he f hf X' Y' X'' Y'' a b i g g' i' s t hw
  let a₀ (j : J) := cX.ι.app j ≫ a
  let q (j : J) := pushout.inl (e.app j) (a₀ j)
  let i₀ (j : J) := pushout.inr (e.app j) (a₀ j)
  have hw₀ (j : J) : e.app j ≫ q j = a₀ j ≫ i₀ j := pushout.condition
  let m {j k : J} (l : j ⟶ k) : pushout (e.app j) (a₀ j) ⟶ pushout (e.app k) (a₀ k) :=
    pushout.desc (Y.map l ≫ q k) (i₀ k) (by
      rw [← Category.assoc, ← e.naturality, Category.assoc, hw₀, ← Category.assoc]
      simp [a₀])
  have hm₁ {j k : J} (l : j ⟶ k) : q j ≫ m l = Y.map l ≫ q k := pushout.inl_desc ..
  have hm₂ {j k : J} (l : j ⟶ k) : i₀ j ≫ m l = i₀ k := pushout.inr_desc ..
  let T : J ⥤ Under X' :=
    { obj j := Under.mk (i₀ j)
      map l := Under.homMk (m l) (hm₂ l)
      map_id j := by
        ext
        apply pushout.hom_ext
        · change q j ≫ m (𝟙 j) = q j ≫ 𝟙 _
          rw [hm₁, Y.map_id, Category.id_comp, Category.comp_id]
        · change i₀ j ≫ m (𝟙 j) = i₀ j ≫ 𝟙 _
          rw [hm₂, Category.comp_id]
      map_comp {j k l} f₁ f₂ := by
        ext
        apply pushout.hom_ext
        · change q j ≫ m (f₁ ≫ f₂) = q j ≫ m f₁ ≫ m f₂
          rw [reassoc_of% (hm₁ f₁), hm₁ f₂, hm₁ (f₁ ≫ f₂), Y.map_comp, Category.assoc]
        · change i₀ j ≫ m (f₁ ≫ f₂) = i₀ j ≫ m f₁ ≫ m f₂
          rw [reassoc_of% (hm₂ f₁), hm₂ f₂, hm₂ (f₁ ≫ f₂)] }
  let π (j : J) := pushout.desc (cY.ι.app j ≫ b) i (by
    rw [← Category.assoc, ← hf, Category.assoc, s.w, ← Category.assoc])
  have hπ₁ (j : J) : q j ≫ π j = cY.ι.app j ≫ b := pushout.inl_desc ..
  have hπ₂ (j : J) : i₀ j ≫ π j = i := pushout.inr_desc ..
  let S : Cocone T :=
    { pt := Under.mk i
      ι :=
        { app j := Under.homMk (π j) (hπ₂ j)
          naturality j k l := by
            ext
            apply pushout.hom_ext
            · change q j ≫ m l ≫ π k = q j ≫ π j ≫ 𝟙 _
              rw [reassoc_of% (hm₁ l), hπ₁, Category.comp_id, hπ₁, cY.w_assoc]
            · change i₀ j ≫ m l ≫ π k = i₀ j ≫ π j ≫ 𝟙 _
              rw [reassoc_of% (hm₂ l), hπ₂, Category.comp_id, hπ₂] } }
  let d (R : Cocone T) : Cocone Y :=
    { pt := R.pt.right
      ι :=
        { app j := q j ≫ (R.ι.app j).right
          naturality j k l := by
            have h : m l ≫ (R.ι.app k).right = (R.ι.app j).right :=
              congrArg (fun z ↦ z.right) (R.w l)
            change Y.map l ≫ q k ≫ (R.ι.app k).right = (q j ≫ (R.ι.app j).right) ≫ 𝟙 _
            rw [Category.comp_id, ← h, ← reassoc_of% (hm₁ l)] } }
  have hd (R : Cocone T) : f ≫ hY.desc (d R) = a ≫ R.pt.hom := by
    apply hX.hom_ext
    intro j
    rw [← Category.assoc, hf, Category.assoc, hY.fac]
    change e.app j ≫ q j ≫ (R.ι.app j).right = _
    rw [← Category.assoc, hw₀, Category.assoc]
    have h : i₀ j ≫ (R.ι.app j).right = R.pt.hom := Under.w (R.ι.app j)
    rw [h]
    exact Category.assoc _ _ _
  have hS : IsColimit S := by
    refine
      { desc R := Under.homMk (s.desc (hY.desc (d R)) R.pt.hom (hd R)) (s.inr_desc ..)
        fac R j := ?_
        uniq R l hl := ?_ }
    · ext
      apply pushout.hom_ext
      · change q j ≫ π j ≫ s.desc _ _ _ = _
        rw [reassoc_of% (hπ₁ j), s.inl_desc, hY.fac]
      · change i₀ j ≫ π j ≫ s.desc _ _ _ = _
        rw [reassoc_of% (hπ₂ j), s.inr_desc]
        exact (Under.w (R.ι.app j)).symm
    · ext
      apply s.hom_ext
      · change b ≫ l.right = b ≫ s.desc _ _ _
        rw [s.inl_desc]
        apply hY.hom_ext
        intro j
        have h := congrArg (fun z ↦ z.right) (hl j)
        change π j ≫ l.right = (R.ι.app j).right at h
        rw [hY.fac]
        change _ = q j ≫ (R.ι.app j).right
        rw [← h, reassoc_of% (hπ₁ j)]
      · change i ≫ l.right = i ≫ s.desc _ _ _
        rw [s.inr_desc]
        exact Under.w l
  let T' := Under.pushout g ⋙ Under.forget X''
  let η : T ⋙ Under.forget X' ⟶ T ⋙ T' :=
    { app j := pushout.inl (i₀ j) g
      naturality j k l := by
        change m l ≫ pushout.inl (i₀ k) g = pushout.inl (i₀ j) g ≫
          ((Under.pushout g).map (T.map l)).right
        exact (pushout.inl_desc ..).symm }
  let : IsConnected J := IsFiltered.isConnected _
  let : PreservesColimitsOfShape J (Under.pushout g) :=
    (Under.mapPushoutAdj g).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hs' := isColimitOfPreserves (Under.forget X') hS
  have ht' := isColimitOfPreserves T' hS
  have hW' : W (pushout.inl i g) :=
    IsStableUnderColimitsOfShape.condition _ _ _ _ hs' ht' η
      (fun j ↦ he j (IsPushout.of_hasPushout (e.app j) (a₀ j)) (IsPushout.of_hasPushout (i₀ j) g) hw)
      _ (fun j ↦ by
        change π j ≫ pushout.inl i g = pushout.inl (i₀ j) g ≫
          ((Under.pushout g).map (S.ι.app j)).right
        exact (pushout.inl_desc ..).symm)
  rw [← t.inl_isoPushout_inv]
  exact (W.cancel_right_of_respectsIso _ _).2 hW'

private theorem isStableUnderRetracts_of_stableUnderFilteredColimits [HasColimitsOfSize.{w, w} C]
    (P : MorphismProperty C)
    [P.IsStableUnderFilteredColimits.{w, w}] : P.IsStableUnderRetracts :=
  IsPerfectMorphismClass.of_retract_of_filteredColimits.{w} (by
    intro J _ _ D c hc h
    let α : D ⋙ Arrow.leftFunc ⟶ D ⋙ Arrow.rightFunc :=
      { app j := (D.obj j).hom, naturality _ _ f := Arrow.w (D.map f) }
    exact IsStableUnderColimitsOfShape.condition _ _ _ _
      (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
      α h _ (fun j ↦ Arrow.w (c.ι.app j)))

/-- The two-pushout hypothesis for generating cofibrations supplies left
properness along their weak saturation. -/
theorem IsPerfectMorphismClass.isStableUnderCobaseChangeAgainst_weakSaturation
    [IsLocallyPresentable.{w} C] {W I : MorphismProperty C}
    (hW : IsPerfectMorphismClass.{w} W) (hI : I ≤ preservesWeakEquivalencesAfterPushout W) :
    W.IsStableUnderCobaseChangeAgainst (weakSaturation.{w} I) := by
  let P := preservesWeakEquivalencesAfterPushout W
  let : W.HasTwoOutOfThreeProperty := hW.twoOutOfThree
  let : W.RespectsIso := respectsIso_of_isStableUnderComposition hW.containsIsomorphisms
  let : W.IsStableUnderFilteredColimits.{w, w} := hW.isStableUnderFilteredColimits
  let : P.IsStableUnderFilteredColimits.{w, w} :=
    ⟨fun _ _ _ ↦ preservesWeakEquivalencesAfterPushout_isStableUnderColimitsOfShape W⟩
  let : P.IsStableUnderRetracts := isStableUnderRetracts_of_stableUnderFilteredColimits.{w} P
  let : IsWeaklySaturated.{w} P := (isWeaklySaturated_iff_of_hasCoproducts P).2
    ⟨inferInstance, inferInstance, inferInstance⟩
  constructor
  intro X Y f hf
  constructor
  intro _ _ _ _ _ t hw
  exact (weakSaturation_le hI f hf) IsPushout.of_id_snd t hw

private theorem inf_weakSaturation_isWeaklySaturated [IsLocallyPresentable.{w} C]
    {W I : MorphismProperty C} (hW : IsPerfectMorphismClass.{w} W)
    [HasFactorization (weakSaturation.{w} I) I.rlp] (hIR : I.rlp ≤ W)
    (hP : W.IsStableUnderCobaseChangeAgainst (weakSaturation.{w} I)) :
    IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W) := by
  let cof := weakSaturation.{w} I
  let : W.HasTwoOutOfThreeProperty := hW.twoOutOfThree
  let : W.RespectsIso := respectsIso_of_isStableUnderComposition hW.containsIsomorphisms
  let : W.IsMultiplicative :=
    { id_mem X := hW.containsIsomorphisms _ (inferInstanceAs (IsIso (𝟙 X))) }
  let : W.IsStableUnderFilteredColimits.{w, w} := hW.isStableUnderFilteredColimits
  let : W.IsStableUnderRetracts := hW.isStableUnderRetracts
  let : (cof ⊓ W).IsStableUnderTransfiniteComposition.{w} := by
    refine ⟨fun J _ _ _ _ ↦ ⟨fun _ _ f h ↦ ?_⟩⟩
    exact ⟨cof.transfiniteCompositionsOfShape_le J f
      (transfiniteCompositionsOfShape_monotone J inf_le_left f h),
      W.transfiniteCompositionsOfShape_le J f
        (transfiniteCompositionsOfShape_monotone J inf_le_right f h)⟩
  refine (isWeaklySaturated_iff_of_hasCoproducts (cof ⊓ W)).2
    ⟨⟨?_⟩, inferInstance, inferInstance⟩
  intro A A' B B' f g f' g' s hf
  obtain ⟨hfc, hfw⟩ := hf
  refine ⟨cof.of_isPushout s hfc, ?_⟩
  let d := factorizationData cof I.rlp g
  let t := IsPushout.of_hasPushout d.i f
  have s' : IsPushout (d.i ≫ d.p) f f' g' := by rw [d.fac]; exact s
  let u := s'.of_left' t
  have hC : cof (pushout.inl d.i f) := cof.of_isPushout t hfc
  have hF : W (pushout.inl d.i f) := (hP.isStableUnderCobaseChangeAlong d.i d.hi).of_isPushout t hfw
  have hp := hIR _ d.hp
  have hQ := (hP.isStableUnderCobaseChangeAlong _ hC).of_isPushout u.flip hp
  have hcp := W.comp_mem _ _ hF hQ
  rw [← u.w] at hcp
  exact W.of_precomp _ _ hp hcp

/-- Push out each representative square and take the cofibration part of the
map from the pushout. A lift against this new generator yields a lift against
the original square. -/
private theorem exists_small_trivialGenerators [IsLocallyPresentable.{w} C]
    {W I : MorphismProperty C} [W.HasTwoOutOfThreeProperty] [IsSmall.{w} I]
    (hW : HasArrowSolutionSet.{w} I W)
    [HasFactorization (weakSaturation.{w} I) I.rlp] (hIR : I.rlp ≤ W)
    [IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W)] :
    ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
      weakSaturation.{w} J = weakSaturation.{w} I ⊓ W ∧ J.rlp ⊓ W ≤ I.rlp := by
  let cof := weakSaturation.{w} I
  obtain ⟨B, _, hBW, hB⟩ := hW
  let K := Σ (i : I.toSet) (b : Subtype B), i.val ⟶ b.val
  let p (k : K) : pushout k.1.val.hom k.2.2.left ⟶ k.2.1.val.right :=
    pushout.desc k.2.2.right k.2.1.val.hom (Arrow.w k.2.2).symm
  let d (k : K) := factorizationData cof I.rlp (p k)
  let j (k : K) : k.2.1.val.left ⟶ (d k).Z :=
    pushout.inr k.1.val.hom k.2.2.left ≫ (d k).i
  let J := ofHoms j
  let : Small.{w} K := inferInstance
  let : IsSmall.{w} J := isSmall_ofHoms _
  have hj (k : K) : j k ≫ (d k).p = k.2.1.val.hom := by
    simp [j, (d k).fac, p]
  have hcof : I.rlp.llp = cof :=
    llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts (weakSaturation_le_llp_rlp I)
  let : cof.IsStableUnderComposition := by rw [← hcof]; infer_instance
  have hJ : J ≤ cof ⊓ W := (ofHoms_le_iff _ _).2 (fun k ↦ by
    refine ⟨?_, ?_⟩
    · have h := cof.of_isPushout (IsPushout.of_hasPushout k.1.val.hom k.2.2.left).flip
        (le_weakSaturation I _ k.1.prop)
      exact cof.comp_mem _ _ h (d k).hi
    · exact W.of_postcomp _ _ (hIR _ (d k).hp) (by rw [hj]; exact hBW _ k.2.1.prop))
  have hJr : J.rlp ⊓ W ≤ I.rlp := by
    intro X Y g hg A D i hi
    refine ⟨fun {x y} s ↦ ?_⟩
    let a : I.toSet := ⟨Arrow.mk i, hi⟩
    let m : a.val ⟶ Arrow.mk g := Arrow.homMk x y s.w
    obtain ⟨b, l, r, hlr⟩ := hB a (Arrow.mk g) hg.2 m
    let k : K := ⟨a, b, l⟩
    have h₁ : l.left ≫ r.left = x := congrArg (fun z ↦ z.left) hlr
    have h₂ : l.right ≫ r.right = y := congrArg (fun z ↦ z.right) hlr
    let t : CommSq r.left (j k) g ((d k).p ≫ r.right) := ⟨by
      rw [← Category.assoc, hj]
      exact Arrow.w r⟩
    let : HasLiftingProperty (j k) g := hg.1 _ (ofHoms.mk k)
    let ι := pushout.inl i l.left
    apply CommSq.HasLift.mk'
    exact
      { l := ι ≫ (d k).i ≫ t.lift
        fac_left := by
          calc
            i ≫ ι ≫ (d k).i ≫ t.lift = l.left ≫ j k ≫ t.lift := by
              change i ≫ ι ≫ (d k).i ≫ t.lift =
                l.left ≫ (pushout.inr i l.left ≫ (d k).i) ≫ t.lift
              rw [Category.assoc (pushout.inr i l.left)]
              exact (reassoc_of% (pushout.condition (f := i) (g := l.left))) ((d k).i ≫ t.lift)
            _ = x := by rw [t.fac_left, h₁]
        fac_right := by
          rw [Category.assoc, Category.assoc, t.fac_right, ← Category.assoc (d k).i, (d k).fac]
          have hp : ι ≫ p k = l.right := pushout.inl_desc ..
          rw [reassoc_of% hp, h₂] }
  refine ⟨J, inferInstance, le_antisymm (weakSaturation_le hJ) (fun X Y f hf ↦ ?_), hJr⟩
  let : HasFunctorialFactorization (weakSaturation.{w} J) J.rlp :=
    hasFunctorialFactorization_smallObject J
  let d := factorizationData (weakSaturation.{w} J) J.rlp f
  have hW₁ := (weakSaturation_le hJ _ d.hi).2
  have hW₂ : W d.p := W.of_precomp _ _ hW₁ (by rw [d.fac]; exact hf.2)
  let : HasLiftingProperty f d.p := weakSaturation_le_llp_rlp I f hf.1 _ (hJr _ ⟨d.hp, hW₂⟩)
  exact (weakSaturation.{w} J).of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

private theorem exists_combinatorialModelCategory_of_solutionSet [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [IsSmall.{w} I] [W.HasTwoOutOfThreeProperty]
    [IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W)]
    (hW : HasArrowSolutionSet.{w} I W) (hIR : I.rlp ≤ W) :
    ∃ M : ModelCategory C, letI := M
      cofibrations C = weakSaturation.{w} I ∧ weakEquivalences C = W ∧
        fibrations C = (weakSaturation.{w} I ⊓ W).rlp ∧
        ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
          trivialCofibrations C = weakSaturation.{w} J := by
  let cof := weakSaturation.{w} I
  let ac := cof ⊓ W
  let fib := ac.rlp
  let : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w, w} C
  let : HasFunctorialFactorization cof I.rlp := hasFunctorialFactorization_smallObject I
  obtain ⟨J, _, hJ, hJR⟩ := exists_small_trivialGenerators hW hIR
  let : IsWeakFactorizationSystem cof I.rlp :=
    .mk' _ _ (fun i p hi hp ↦ weakSaturation_le_llp_rlp I i hi p hp)
  have hJ' : weakSaturation.{w} J = ac := hJ
  have hF : fib = J.rlp := by simp only [fib, ← hJ', rlp_weakSaturation]
  have hTF : fib ⊓ W = I.rlp := le_antisymm (by rw [hF]; exact hJR) (le_inf
    ((rlp_weakSaturation I).ge.trans (antitone_rlp inf_le_left)) hIR)
  let : HasFactorization ac fib := by
    rw [← hJ', hF]
    let : HasFunctorialFactorization (weakSaturation.{w} J) J.rlp :=
      hasFunctorialFactorization_smallObject J
    infer_instance
  let : IsWeakFactorizationSystem ac fib := .mk' _ _ (fun i p hi hp ↦ hp i hi)
  let : CategoryWithCofibrations C := ⟨cof⟩
  let : CategoryWithWeakEquivalences C := ⟨W⟩
  let : CategoryWithFibrations C := ⟨fib⟩
  let : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem cof (fib ⊓ W)
    rw [hTF]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) :=
    inferInstanceAs (IsWeakFactorizationSystem ac fib)
  let : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs W.HasTwoOutOfThreeProperty
  let M := ModelCategory.mk' C
  refine ⟨M, ?_⟩
  change cof = cof ∧ W = W ∧ fib = fib ∧ _
  exact ⟨rfl, rfl, rfl, J, inferInstance, hJ.symm⟩

/-- HTT Proposition A.2.6.10. In a locally presentable category, a small
family generating the cofibrations and accessibility of the weak
equivalences give a small family generating the trivial cofibrations, and
the stated classes form a combinatorial model structure. -/
theorem exists_combinatorialModelCategory_of_accessible [IsLocallyPresentable.{w} C]
    (cof W I : MorphismProperty C) [IsSmall.{w} I]
    (hcof : cof = weakSaturation.{w} I) [IsWeaklySaturated.{w} (cof ⊓ W)]
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    [W.HasTwoOutOfThreeProperty] (hR : cof.rlp ≤ W) :
    ∃ M : ModelCategory C, letI := M
      cofibrations C = cof ∧ weakEquivalences C = W ∧
        fibrations C = (cof ⊓ W).rlp ∧
        ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
          trivialCofibrations C = weakSaturation.{w} J := by
  subst cof
  exact exists_combinatorialModelCategory_of_solutionSet W I
    (exists_arrow_solutionSet_of_accessible hW I) (by simpa only [rlp_weakSaturation] using hR)

/-- HTT Proposition A.2.6.15. The displayed classes define a left proper
model structure. The two small generating families exhibit its combinatorial
structure in the locally presentable category `C`. -/
theorem exists_leftProper_combinatorialModelCategory_of_perfect [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [IsSmall.{w} I] (hW : IsPerfectMorphismClass.{w} W)
    (hI : I ≤ preservesWeakEquivalencesAfterPushout W) (hIR : I.rlp ≤ W) :
    ∃ M : ModelCategory C, letI := M
      IsLeftProper C ∧ cofibrations C = weakSaturation.{w} I ∧ weakEquivalences C = W ∧
        fibrations C = (weakSaturation.{w} I ⊓ W).rlp ∧
        ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
          trivialCofibrations C = weakSaturation.{w} J := by
  let : HasFunctorialFactorization (weakSaturation.{w} I) I.rlp :=
    hasFunctorialFactorization_smallObject I
  let : W.HasTwoOutOfThreeProperty := hW.twoOutOfThree
  have hP := hW.isStableUnderCobaseChangeAgainst_weakSaturation hI
  let : IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W) :=
    inf_weakSaturation_isWeaklySaturated hW hIR hP
  obtain ⟨M, hc, hw, hf, hJ⟩ :=
    exists_combinatorialModelCategory_of_solutionSet W I (hW.exists_arrow_solutionSet I) hIR
  refine ⟨M, ?_, hc, hw, hf, hJ⟩
  change (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)
  rwa [hw, hc]

end

end HigherToposTheory
