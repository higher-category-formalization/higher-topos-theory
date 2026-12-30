module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter4.FullKappaSmallColimits
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.CompactlyGeneratedLocalization

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Proof-text erratum for HTT Proposition 5.5.7.10 (Hub `#4504`)

Formalizes the proof-text `source:erratum` recorded in
[Hub #4504](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4504)
(work unit [Hub #4681](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4681))
for [HTT Proposition 5.5.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(Jacob Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed p. 504 / PDF p. 522,
final sentence of the proof; identical wording in
[arXiv:math/0608040v4](https://arxiv.org/pdf/math/0608040v4#page=408), printed p. 407 / PDF p. 408).

## Attribution

- **Keima Akasaka (`@Yonoha`)**,
  [Hub #4504](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4504):
  identified the textual erratum in the final sentence of Lurie's proof of Proposition 5.5.7.10
  ("Since `C` admits all small colimits (Theorem 5.5.1.1), we conclude that `C'` admits `κ`-small
  colimits"), noted that the subject must be `Ind_κ(C)` rather than `C`, and gave the `κ = ω`,
  `C = N(FinSet)` counterexample with `Hom(Q, {0, 1}) ≅ {0, 1}^ℕ`.
- The theorem statement of HTT Proposition 5.5.7.10 itself is **true** and already formalized in
  `HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits` and
  `HigherToposTheory.Chapter5.CompactlyGeneratedLocalization` (Hub `#4063`), where the proof
  correctly takes small colimits in `Ind_κ(C)` (`admitsColimitsIndexedBy_smallShapes_indObjects`).
- No external Lean source repositories were adapted or vendored in this module.

## Contents

1. **General ordinary-nerve colimit and idempotent-completeness bridges**:
   - `nerve_exists_isColimit_of_isColimitDiagram`: extracts an ordinary colimit cocone in `A`
     from a Book colimit diagram `N(I) ⋆ Δ⁰ ⟶ N(A)` over `N(F)`.
   - `admitsPushouts_nerve_of_span`, `admitsKappaSmallCoproducts_nerve`, and
     `isKappaClosed_nerve_of_pushouts_and_coproducts`: turns ordinary pushouts and `κ`-small
     coproducts in `A` into `IsKappaClosed (nerve A) κ` via HTT Proposition 4.4.2.6.
   - `isIdempotentComplete_nerve_of_split`: shows `IsIdempotentComplete (nerve A)` whenever every
     ordinary idempotent in `A` splits.
2. **Exact `κ = ω` witness `N(FinSet)` (Hub `#4504`)**:
   - `FinSetCat.{u}` and `finSetNerve.{u} := nerve FinSetCat.{u}` (with universe lift
     `finSetNerveULift.{u}` and `finSetCatRex.{u} : CatRexObject.{u} ℵ₀`).
   - `isKappaClosed_finSetNerve` and `isIdempotentComplete_finSetNerve`: `N(FinSet)` satisfies
     all hypotheses of HTT Proposition 5.5.7.10 at `κ = ω` and is even idempotent complete.
   - `hom_finSetTwo_equiv_nat_bool_of_isColimit`: any colimit cone over the countable discrete
     diagram `natSingletonDiagram` of singletons with apex `Q` induces an explicit bijection
     `(Q ⟶ finSetTwo) ≃ (ℕ → Bool)`.
   - `not_exists_colimit_natSingletonDiagram`,
     `not_admitsColimitsIndexedBy_smallShapes_finSetNerve`,
     `not_admitsColimitsIndexedBy_smallShapes_finSetNerveULift`, and
     `not_admitsSmallColimits_finSetNerveULift`: refutes existence of small colimits in
     `N(FinSet)`.
3. **Generalization to every regular cardinal `κ`**:
   - `KappaSmallSetCat.{u} κ` and `kappaSmallSetNerve.{u} κ := nerve (KappaSmallSetCat κ)`
     (with lift `kappaSmallSetNerveULift.{u} κ` and `kappaSmallSetCatRex`).
   - `isKappaClosed_kappaSmallSetNerve` and `isIdempotentComplete_kappaSmallSetNerve`: for every
     regular cardinal `κ`, `kappaSmallSetNerve κ` is `κ`-closed and idempotent complete.
   - `not_exists_colimit_kappaSingletonDiagram`,
     `not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerve`,
     `not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerveULift`, and
     `not_admitsSmallColimits_kappaSmallSetNerveULift`: refutes existence of `κ`-indexed
     coproducts of singletons (and hence all small colimits) in `kappaSmallSetNerve κ`.
4. **Formal refutation of the printed final proof sentence and `Ind_κ(C)` contrast**:
   - `PrintedProofFinalSentence` and `PrintedProofFinalSentenceULift`: literal formalizations of
     the printed final sentence ("every small `κ`-closed `∞`-category `C` admits all small
     colimits").
   - `not_printedProofFinalSentence` and `not_printedProofFinalSentenceULift`: refutation for
     every regular cardinal `κ` (and `not_printedProofFinalSentence_aleph0` via `N(FinSet)`).
   - `correctedProofFinalSentence`, `admitsColimitsIndexedBy_smallShapes_indFinSet`,
     `admitsSmallColimits_indFinSet`, and `indFinSetCompact_isKappaClosed`: positive contrast
     confirming that `Ind_κ(C)` admits all small colimits and `Ind_κ(C)^κ` is `κ`-closed.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CompactlyGeneratedLocalization
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd
  fullyFaithfulSSetULift quasicategory_ulift_iff uliftJoinStdIso uliftJoinStdIso_inl)
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory.CompactlyGeneratedProofErratum

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Ordinary-nerve colimit and idempotent-completeness bridges -/

/-- Any Book colimit diagram `q : N(I) ⋆ Δ⁰ ⟶ N(A)` extending `N(F)` arises from an ordinary
colimit cocone `c : Cocone F` in `A` whose apex is `rightConePoint q`. -/
theorem nerve_exists_isColimit_of_isColimitDiagram {I A : Type u} [SmallCategory I]
    [SmallCategory A] {F : I ⥤ A} {q : simplicialRightCone (nerve I) ⟶ nerve A}
    (hbase : simplicialRightConeDiagram.app (nerve I) ≫ q = nerveMap F)
    (hcol : IsColimitDiagram q) :
    ∃ c : Cocone F,
      nerveCoconeDiagram c = q ∧
      c.pt = nerveEquiv (rightConePoint q) ∧
      Nonempty (IsColimit c) := by
  let v : (simplicialUndercategory (nerveMap F)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hbase⟩
  let c : Cocone F := nerveEquiv ((nerveCoconeIso F).inv.app (op ⦋0⦌) v)
  have hv : (nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm c) = v := by
    dsimp only [c]
    rw [Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso F).inv_hom_id (op ⦋0⦌)) v
  have hdiag : nerveCoconeDiagram c = q := by
    rw [nerveCoconeDiagram_eq_vertexEquiv, hv]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv (nerveMap F)).apply_symm_apply _)
  have hpt : c.pt = nerveEquiv (rightConePoint q) := by
    have hinr := nerveCoconeDiagram_inr c
    rw [hdiag] at hinr
    have hpt0 : rightConePoint q = nerveEquiv.symm c.pt := by
      change SSet.yonedaEquiv (simplicialJoinInr (nerve I) (Δ[0] : SSet.{u}) ≫ q) = _
      rw [hinr, Equiv.apply_symm_apply]
    rw [hpt0, Equiv.apply_symm_apply]
  have hcolc : Nonempty (IsColimit c) :=
    (isColimitDiagram_nerveCoconeDiagram_iff c).1 (hdiag.symm ▸ hcol)
  exact ⟨c, hdiag, hpt, hcolc⟩

/-- Every discrete simplicial diagram `discreteDiagram X : N(Discrete α) ⟶ N(A)` is the nerve of
the ordinary discrete functor `Discrete.functor (fun a ↦ nerveEquiv (X a))`. -/
private theorem discreteDiagram_eq_nerveMap {α A : Type u} [SmallCategory A]
    (X : α → (nerve A) _⦋0⦌) :
    discreteDiagram X = nerveMap (Discrete.functor (fun a ↦ nerveEquiv (X a))) := by
  apply (cancel_epi (discreteNerveIsoCoproduct α).inv).1
  apply Sigma.hom_ext
  intro a
  have hι : Sigma.ι (fun _ : α ↦ (Δ[0] : SSet.{u})) a ≫ (discreteNerveIsoCoproduct α).inv =
      discreteNerveVertex α a := by
    rw [← discreteNerveVertex_comp_hom α a, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, hι, discreteNerveVertex_comp_discreteDiagram]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hv : SSet.yonedaEquiv (discreteNerveVertex α a) = (Functor.const _).obj ⟨a⟩ := rfl
  rw [hv]
  apply ComposableArrows.ext₀
  rfl

/-- If every diagram `F : SpanPoset.{u} ⥤ A` admits a colimit cocone in `A`, then `nerve A`
admits pushouts (`AdmitsPushouts (nerve A)`). -/
theorem admitsPushouts_nerve_of_span {A : Type u} [SmallCategory A]
    (hSpan : ∀ F : SpanPoset.{u} ⥤ A, ∃ c : Cocone F, Nonempty (IsColimit c)) :
    AdmitsPushouts (nerve A) := by
  intro p
  let F : SpanPoset.{u} ⥤ A :=
    (nerveFunctor.preimage (X := Cat.of SpanPoset.{u}) (Y := Cat.of A)
      (horn20IsoNerveSpan.{u}.inv ≫ p)).toFunctor
  have hF : nerveMap F = horn20IsoNerveSpan.{u}.inv ≫ p :=
    nerveFunctor.map_preimage (X := Cat.of SpanPoset.{u}) (Y := Cat.of A)
      (horn20IsoNerveSpan.{u}.inv ≫ p)
  obtain ⟨c, ⟨hc⟩⟩ := hSpan F
  let q : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve A :=
    simplicialRightConeFunctor.map horn20IsoNerveSpan.{u}.hom ≫ nerveCoconeDiagram c
  refine ⟨q, ?_, ?_⟩
  · change simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u}) ≫
        simplicialRightConeFunctor.map horn20IsoNerveSpan.{u}.hom ≫ nerveCoconeDiagram c = p
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality horn20IsoNerveSpan.{u}.hom,
      Category.assoc]
    change horn20IsoNerveSpan.{u}.hom ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
      nerveCoconeDiagram c = p
    rw [nerveCoconeDiagram_inl, hF, Iso.hom_inv_id_assoc]
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso horn20IsoNerveSpan.{u}.hom)
      (nerveCoconeDiagram c)).1 ((isColimitDiagram_nerveCoconeDiagram_iff c).2 ⟨hc⟩)

/-- If every `κ`-small family of objects in `A` admits a coproduct cocone in `A`, then `nerve A`
admits `κ`-small coproducts (`AdmitsKappaSmallCoproducts (nerve A) κ`). -/
theorem admitsKappaSmallCoproducts_nerve {A : Type u} [SmallCategory A] {κ : Cardinal.{u}}
    (hCop : ∀ (α : Type u), HasCardinalLT α κ → ∀ X : α → A,
      ∃ c : Cocone (Discrete.functor X), Nonempty (IsColimit c)) :
    AdmitsKappaSmallCoproducts (nerve A) κ := by
  intro α hα X
  obtain ⟨c, ⟨hc⟩⟩ := hCop α hα (fun a ↦ nerveEquiv (X a))
  have hbase : simplicialJoinInl (nerve (Discrete α)) (Δ[0] : SSet.{u}) ≫ nerveCoconeDiagram c =
      discreteDiagram X :=
    (nerveCoconeDiagram_inl c).trans (discreteDiagram_eq_nerveMap X).symm
  refine ⟨(simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm
    ⟨nerveCoconeDiagram c, hbase⟩, ?_⟩
  rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact (isColimitDiagram_nerveCoconeDiagram_iff c).2 ⟨hc⟩

/-- An ordinary small category `A` with pushouts and `κ`-small coproducts (for regular `κ`) has
`κ`-closed nerve `IsKappaClosed (nerve A) κ`, via HTT Proposition 4.4.2.6. -/
theorem isKappaClosed_nerve_of_pushouts_and_coproducts {A : Type u} [SmallCategory A]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hSpan : ∀ F : SpanPoset.{u} ⥤ A, ∃ c : Cocone F, Nonempty (IsColimit c))
    (hCop : ∀ (α : Type u), HasCardinalLT α κ → ∀ X : α → A,
      ∃ c : Cocone (Discrete.functor X), Nonempty (IsColimit c)) :
    IsKappaClosed (nerve A) κ :=
  isKappaClosed_of_admitsKappaSmallCoproducts hκ
    (admitsPushouts_nerve_of_span hSpan)
    (admitsKappaSmallCoproducts_nerve hCop)

/-- Nerve map for functors from a `Type 0` category with `Type u` homs into a `u`-small category. -/
private def mixedNerveMap0 {B : Type 0} [Category.{u} B] {C : Type u} [SmallCategory.{u} C]
    (G : B ⥤ C) : (nerve B : SSet.{u}) ⟶ (nerve C : SSet.{u}) where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ G
  naturality _ _ _ := rfl

/-- Nerve map for functors from a `u`-small category into a `Type 0` category with `Type u` homs. -/
private def mixedNerveMapTo0 {B : Type u} [SmallCategory.{u} B] {C : Type 0} [Category.{u} C]
    (G : B ⥤ C) : (nerve B : SSet.{u}) ⟶ (nerve C : SSet.{u}) where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ G
  naturality _ _ _ := rfl

/-- If every ordinary idempotent in a small category `A` splits, then `nerve A` is idempotent
complete in the Book's `∞`-categorical sense (`IsIdempotentComplete (nerve A)`). -/
theorem isIdempotentComplete_nerve_of_split {A : Type u} [SmallCategory A]
    (hSplit : ∀ {X : A} (e : X ⟶ X), e ≫ e = e →
      ∃ (Y : A) (r : X ⟶ Y) (i : Y ⟶ X), i ≫ r = 𝟙 Y ∧ r ≫ i = e) :
    IsIdempotentComplete (nerve A) := by
  intro F
  let downF : AsSmall.{u} WalkingIdempotent.{u} ⥤ WalkingIdempotent.{u} := AsSmall.down
  let upF : WalkingIdempotent.{u} ⥤ AsSmall.{u} WalkingIdempotent.{u} := AsSmall.up
  let d : nerve (AsSmall.{u} WalkingIdempotent.{u}) ⟶ (Idem.{u} : SSet.{u}) :=
    mixedNerveMapTo0 downF
  let H' : AsSmall.{u} WalkingIdempotent.{u} ⥤ A :=
    (nerveFunctor.preimage (X := Cat.of (AsSmall.{u} WalkingIdempotent.{u})) (Y := Cat.of A)
      (d ≫ F)).toFunctor
  have hH' : nerveMap H' = d ≫ F :=
    nerveFunctor.map_preimage (X := Cat.of (AsSmall.{u} WalkingIdempotent.{u})) (Y := Cat.of A)
      (d ≫ F)
  let H : WalkingIdempotent.{u} ⥤ A := upF ⋙ H'
  have hH : mixedNerveMap0 H = F := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH' n) (σ ⋙ upF)
  let x₀ : WalkingIdempotent.{u} := SingleObj.star _
  let eA : H.obj x₀ ⟶ H.obj x₀ := H.map (ULift.up WalkingIdempotentEnd.idempotent)
  have heA : eA ≫ eA = eA := by
    dsimp only [eA]
    rw [← H.map_comp]
    congr 1
  obtain ⟨Y, r, i, hir, hri⟩ := hSplit eA heA
  let G : WalkingRetract ⥤ A :=
    { obj := fun a ↦
        match a with
        | .X => H.obj x₀
        | .Y => Y
      map := fun {a b} f ↦
        match a, b, f with
        | .X, .X, ⟨.identity⟩ => 𝟙 (H.obj x₀)
        | .X, .X, ⟨.idempotent⟩ => eA
        | .X, .Y, _ => r
        | .Y, .X, _ => i
        | .Y, .Y, _ => 𝟙 Y
      map_id := fun a ↦
        match a with
        | .X => rfl
        | .Y => rfl
      map_comp := fun {a b c} f g ↦ by
        cases a <;> cases b <;> cases c
        · rcases f with ⟨f⟩; rcases g with ⟨g⟩
          cases f <;> cases g
          · exact (Category.id_comp _).symm
          · exact (Category.id_comp _).symm
          · exact (Category.comp_id _).symm
          · exact heA.symm
        · rcases f with ⟨f⟩
          cases f
          · exact (Category.id_comp _).symm
          · calc r = r ≫ 𝟙 Y := (Category.comp_id r).symm
              _ = r ≫ (i ≫ r) := by rw [hir]
              _ = (r ≫ i) ≫ r := (Category.assoc r i r).symm
              _ = eA ≫ r := by rw [hri]
        · exact hri.symm
        · exact (Category.comp_id r).symm
        · rcases g with ⟨g⟩
          cases g
          · exact (Category.comp_id _).symm
          · calc i = 𝟙 Y ≫ i := (Category.id_comp i).symm
              _ = (i ≫ r) ≫ i := by rw [hir]
              _ = i ≫ (r ≫ i) := Category.assoc i r i
              _ = i ≫ eA := by rw [hri]
        · exact hir.symm
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm }
  refine ⟨mixedNerveMap0 G, ?_⟩
  rw [← hH]
  have hFunc : WalkingRetract.idemInclusion.{u} ⋙ G = H := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {a b} f ↦ ?_)
    rcases f with ⟨f⟩
    cases f
    · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (H.map_id x₀).symm
    · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  change (σ ⋙ WalkingRetract.idemInclusion.{u}) ⋙ G = σ ⋙ H
  rw [← hFunc]
  rfl

/-! ### Section 2: Helper lemmas for `SpanPoset` and ordinary pushouts / coproducts -/

private abbrev sp00 : SpanPoset.{u} := ⟨⟨(0, 0), by decide⟩⟩
private abbrev sp10 : SpanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
private abbrev sp01 : SpanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩

private theorem sp00_le (j : SpanPoset.{u}) : sp00 ≤ j := by
  rcases j with ⟨⟨⟨a, b⟩, hab⟩⟩
  exact ⟨Fin.zero_le a, Fin.zero_le b⟩

private theorem spanPoset_cases (j : SpanPoset.{u}) :
    j = sp00 ∨ j = sp10 ∨ j = sp01 := by
  rcases j with ⟨⟨⟨a, b⟩, hab⟩⟩
  fin_cases a <;> fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact (hab rfl).elim

private theorem not_sp10_le_sp01 : ¬ (sp10.{u} ≤ sp01.{u}) := by
  intro h
  have h1 : (1 : Fin 2) ≤ (0 : Fin 2) := h.1
  omega

private theorem not_sp01_le_sp10 : ¬ (sp01.{u} ≤ sp10.{u}) := by
  intro h
  have h2 : (1 : Fin 2) ≤ (0 : Fin 2) := h.2
  omega

private theorem not_sp10_le_sp00 : ¬ (sp10.{u} ≤ sp00.{u}) := by
  intro h
  have h1 : (1 : Fin 2) ≤ (0 : Fin 2) := h.1
  omega

private theorem not_sp01_le_sp00 : ¬ (sp01.{u} ≤ sp00.{u}) := by
  intro h
  have h2 : (1 : Fin 2) ≤ (0 : Fin 2) := h.2
  omega

/-- Relation generating the pushout quotient of a span `B ← A → C` in `Type`. -/
private inductive PushoutRel {A B C : Type u} (f : A → B) (g : A → C) : B ⊕ C → B ⊕ C → Prop where
  | glue (a : A) : PushoutRel f g (Sum.inl (f a)) (Sum.inr (g a))

/-! ### Section 3: Exact `κ = ω` witness `N(FinSet)` (Hub `#4504`) -/

/-- The `u`-small skeleton of the category of finite sets: objects are `ULift.{u} ℕ` (representing
`Fin n`) and morphisms `m ⟶ n` are functions `Fin m.down → Fin n.down`. -/
structure FinSetCat : Type u where
  /-- Cardinality of the finite set `Fin card.down`. -/
  card : ULift.{u} ℕ

instance : SmallCategory.{u} FinSetCat.{u} where
  Hom a b := ULift.{u} (Fin a.card.down → Fin b.card.down)
  id _ := ULift.up id
  comp f g := ULift.up (g.down ∘ f.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The finite set `Fin n` as an object of `FinSetCat.{u}`. -/
@[expose]
def finSetObj (n : ℕ) : FinSetCat.{u} := ⟨ULift.up n⟩

/-- The singleton `{0}` in `FinSetCat.{u}`. -/
abbrev finSetOne : FinSetCat.{u} := finSetObj 1

/-- The two-element set `{0, 1}` in `FinSetCat.{u}`. -/
abbrev finSetTwo : FinSetCat.{u} := finSetObj 2

/-- The nerve `N(FinSet)` of the `u`-small skeleton of finite sets (`SSet.{u}`). -/
abbrev finSetNerve : SSet.{u} := nerve FinSetCat.{u}

/-- The universe lift of `N(FinSet)` to `SSet.{u + 1}`, matching `CatRexObject.{u} ℵ₀` and
`PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
abbrev finSetNerveULift : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj finSetNerve.{u}

private theorem finSetCat_hasSpanColimit (F : SpanPoset.{u} ⥤ FinSetCat.{u}) :
    ∃ c : Cocone F, Nonempty (IsColimit c) := by
  let f : Fin (F.obj sp00).card.down → Fin (F.obj sp10).card.down :=
    (F.map (homOfLE (sp00_le sp10))).down
  let g : Fin (F.obj sp00).card.down → Fin (F.obj sp01).card.down :=
    (F.map (homOfLE (sp00_le sp01))).down
  let Q := Quot (PushoutRel f g)
  have : Finite Q := Finite.of_surjective (Quot.mk (PushoutRel f g)) Quot.exists_rep
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let leg10 : Fin (F.obj sp10).card.down → Fin N := fun b ↦ e (Quot.mk _ (Sum.inl b))
  let leg01 : Fin (F.obj sp01).card.down → Fin N := fun c ↦ e (Quot.mk _ (Sum.inr c))
  let leg00 : Fin (F.obj sp00).card.down → Fin N := fun a ↦ leg10 (f a)
  have hglue : ∀ a, leg10 (f a) = leg01 (g a) := fun a ↦
    congrArg e (Quot.sound (PushoutRel.glue a))
  let leg : ∀ j : SpanPoset.{u}, F.obj j ⟶ finSetObj N := fun j ↦
    if h0 : j = sp00 then
      eqToHom (congrArg F.obj h0) ≫ ULift.up leg00
    else if h1 : j = sp10 then
      eqToHom (congrArg F.obj h1) ≫ ULift.up leg10
    else
      have h2 : j = sp01 := by
        rcases spanPoset_cases j with rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h1 rfl).elim
        · rfl
      eqToHom (congrArg F.obj h2) ≫ ULift.up leg01
  have hleg00 : leg sp00 = ULift.up leg00 := by simp [leg]
  have hleg10 : leg sp10.{u} = ULift.up leg10 := by
    have hne : sp10.{u} ≠ sp00.{u} := fun h ↦ not_sp10_le_sp00.{u} h.le
    simp [leg, hne]
  have hleg01 : leg sp01.{u} = ULift.up leg01 := by
    have hne0 : sp01.{u} ≠ sp00.{u} := fun h ↦ not_sp01_le_sp00.{u} h.le
    have hne1 : sp01.{u} ≠ sp10.{u} := fun h ↦ not_sp01_le_sp10.{u} h.le
    simp [leg, hne0, hne1]
  let c : Cocone F :=
    { pt := finSetObj N
      ι :=
        { app := leg
          naturality := fun {i j} hij ↦ by
            change F.map hij ≫ leg j = leg i ≫ 𝟙 (finSetObj N)
            rw [Category.comp_id (f := leg i)]
            rcases spanPoset_cases i with rfl | rfl | rfl <;>
              rcases spanPoset_cases j with rfl | rfl | rfl
            · have : hij = 𝟙 sp00 := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp]
            · rw [hleg10, hleg00]
              have : hij = homOfLE (sp00_le sp10) := Subsingleton.elim _ _
              rw [this]
              rfl
            · rw [hleg01, hleg00]
              have : hij = homOfLE (sp00_le sp01) := Subsingleton.elim _ _
              rw [this]
              exact congrArg ULift.up (funext fun a ↦ (hglue a).symm)
            · exact (not_sp10_le_sp00.{u} (leOfHom hij)).elim
            · have : hij = 𝟙 sp10.{u} := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp]
            · exact (not_sp10_le_sp01.{u} (leOfHom hij)).elim
            · exact (not_sp01_le_sp00.{u} (leOfHom hij)).elim
            · exact (not_sp01_le_sp10.{u} (leOfHom hij)).elim
            · have : hij = 𝟙 sp01.{u} := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp] } }
  refine ⟨c, ⟨{
    desc := fun s ↦ ULift.up fun k ↦
      Quot.lift
        (Sum.elim (s.ι.app sp10).down (s.ι.app sp01).down)
        (fun x y hxy ↦ by
          cases hxy with
          | glue a =>
            have h1 := s.w (homOfLE (sp00_le sp10))
            have h2 := s.w (homOfLE (sp00_le sp01))
            have h1a := congrFun (congrArg ULift.down h1) a
            have h2a := congrFun (congrArg ULift.down h2) a
            exact h1a.trans h2a.symm)
        (e.symm k)
    fac := fun s j ↦ by
      rcases spanPoset_cases j with rfl | rfl | rfl
      · change leg sp00 ≫ _ = _
        rw [hleg00]
        have h1 := s.w (homOfLE (sp00_le sp10))
        apply congrArg ULift.up
        funext a
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inl (f a))))) = _
        rw [e.symm_apply_apply]
        exact congrFun (congrArg ULift.down h1) a
      · change leg sp10 ≫ _ = _
        rw [hleg10]
        apply congrArg ULift.up
        funext b
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inl b)))) = _
        rw [e.symm_apply_apply]
        rfl
      · change leg sp01 ≫ _ = _
        rw [hleg01]
        apply congrArg ULift.up
        funext x
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inr x)))) = _
        rw [e.symm_apply_apply]
        rfl
    uniq := fun s m hm ↦ by
      apply congrArg ULift.up
      funext k
      obtain ⟨q, rfl⟩ := e.surjective k
      induction q using Quot.ind with
      | _ x =>
        rw [e.symm_apply_apply]
        cases x with
        | inl b =>
          have hb := congrFun (congrArg ULift.down (hm sp10)) b
          change (leg sp10 ≫ m).down b = (s.ι.app sp10).down b at hb
          rw [hleg10] at hb
          exact hb
        | inr y =>
          have hy := congrFun (congrArg ULift.down (hm sp01)) y
          change (leg sp01 ≫ m).down y = (s.ι.app sp01).down y at hy
          rw [hleg01] at hy
          exact hy }⟩⟩

private theorem finSetCat_hasFiniteCoproduct (α : Type u) (hα : HasCardinalLT α Cardinal.aleph0.{u})
    (X : α → FinSetCat.{u}) :
    ∃ c : Cocone (Discrete.functor X), Nonempty (IsColimit c) := by
  have : Finite α := (hasCardinalLT_aleph0_iff α).1 hα
  have : Finite (Σ a : α, Fin (X a).card.down) := inferInstance
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ a : α, Fin (X a).card.down)
  let c : Cocone (Discrete.functor X) :=
    { pt := finSetObj N
      ι := Discrete.natTrans fun a ↦ ULift.up fun i ↦ e ⟨a.as, i⟩ }
  refine ⟨c, ⟨{
    desc := fun s ↦ ULift.up fun k ↦
      let ⟨a, i⟩ := e.symm k
      (s.ι.app ⟨a⟩).down i
    fac := fun s a ↦ by
      rcases a with ⟨a⟩
      apply congrArg ULift.up
      funext i
      change (let p := e.symm (e ⟨a, i⟩); (s.ι.app ⟨p.1⟩).down p.2) = (s.ι.app ⟨a⟩).down i
      rw [e.symm_apply_apply]
    uniq := fun s m hm ↦ by
      apply congrArg ULift.up
      funext k
      obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective k
      have ha := congrFun (congrArg ULift.down (hm ⟨a⟩)) i
      change m.down (e ⟨a, i⟩) =
        (let p := e.symm (e ⟨a, i⟩); (s.ι.app ⟨p.1⟩).down p.2)
      rw [e.symm_apply_apply]
      exact ha }⟩⟩

/-- `N(FinSet)` admits all finite simplicial colimits (`IsKappaClosed finSetNerve ℵ₀`). -/
theorem isKappaClosed_finSetNerve : IsKappaClosed finSetNerve.{u} Cardinal.aleph0.{u} :=
  isKappaClosed_nerve_of_pushouts_and_coproducts Cardinal.isRegular_aleph0
    finSetCat_hasSpanColimit finSetCat_hasFiniteCoproduct

/-- `N(FinSet)` is idempotent complete (every idempotent `e : Fin n → Fin n` splits through its
finite image). -/
theorem isIdempotentComplete_finSetNerve : IsIdempotentComplete finSetNerve.{u} := by
  refine isIdempotentComplete_nerve_of_split fun {X} e he ↦ ?_
  have : Finite (Set.range e.down) := inferInstance
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Set.range e.down)
  let r : X ⟶ finSetObj m := ULift.up fun x ↦ eqv ⟨e.down x, x, rfl⟩
  let i : finSetObj m ⟶ X := ULift.up fun y ↦ (eqv.symm y).1
  refine ⟨finSetObj m, r, i, ?_, ?_⟩
  · apply congrArg ULift.up
    funext y
    obtain ⟨z, rfl⟩ := eqv.surjective y
    rcases z with ⟨z, x, rfl⟩
    have hidem : e.down (e.down x) = e.down x := congrFun (congrArg ULift.down he) x
    apply congrArg eqv
    apply Subtype.ext
    change e.down (eqv.symm (eqv ⟨e.down x, x, rfl⟩)).1 = e.down x
    rw [eqv.symm_apply_apply]
    exact hidem
  · apply congrArg ULift.up
    funext x
    change (eqv.symm (eqv ⟨e.down x, x, rfl⟩)).1 = e.down x
    rw [eqv.symm_apply_apply]

/-- `N(FinSet)↑` as a concrete object of `Cat_∞^{Rex(ω)}` (`CatRexObject.{u} ℵ₀`). -/
def finSetCatRex : CatRexObject.{u} Cardinal.aleph0.{u} :=
  ⟨⟨finSetNerveULift.{u}, (quasicategory_ulift_iff finSetNerve.{u}).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨finSetNerve.{u}, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩,
    isKappaClosed_ulift_iff.2 isKappaClosed_finSetNerve⟩

/-- The underlying simplicial set of `finSetCatRex` is `finSetNerveULift`. -/
@[simp]
theorem finSetCatRex_carrier : finSetCatRex.{u}.1.1 = finSetNerveULift.{u} := by
  unfold finSetCatRex; rfl

/-- The constant countable discrete diagram of singletons in `FinSetCat.{u}`. -/
@[expose]
def natSingletonFunctor : Discrete (ULift.{u} ℕ) ⥤ FinSetCat.{u} :=
  (Functor.const (Discrete (ULift.{u} ℕ))).obj finSetOne.{u}

/-- The nerve of the countable discrete diagram of singletons `N(Discrete ℕ) ⟶ N(FinSet)`. -/
@[expose]
def natSingletonDiagram : nerve (Discrete (ULift.{u} ℕ)) ⟶ finSetNerve.{u} :=
  nerveMap natSingletonFunctor.{u}

/-- **Exact `#4504` bijection:** if `q : N(Discrete ℕ) ⋆ Δ⁰ ⟶ N(FinSet)` were a colimit diagram
extending `natSingletonDiagram` with apex `Q`, then `Hom(Q, {0, 1}) ≃ (ℕ → Bool)`. -/
theorem hom_finSetTwo_equiv_nat_bool_of_isColimit
    {q : simplicialRightCone (nerve (Discrete (ULift.{u} ℕ))) ⟶ finSetNerve.{u}}
    (hbase : simplicialRightConeDiagram.app (nerve (Discrete (ULift.{u} ℕ))) ≫ q =
      natSingletonDiagram.{u})
    (hcol : IsColimitDiagram q) :
    Nonempty ((nerveEquiv (rightConePoint q) ⟶ finSetTwo.{u}) ≃ (ℕ → Bool)) := by
  obtain ⟨c, _, hpt, ⟨hc⟩⟩ := nerve_exists_isColimit_of_isColimitDiagram hbase hcol
  rw [← hpt]
  let boolOfFin2 : Fin 2 → Bool := fun x ↦ x.val == 1
  let fin2OfBool : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  have hbf : ∀ b, boolOfFin2 (fin2OfBool b) = b := by intro b; cases b <;> rfl
  have hfb : ∀ x : Fin 2, fin2OfBool (boolOfFin2 x) = x := by intro x; fin_cases x <;> rfl
  refine ⟨{
    toFun := fun f n ↦ boolOfFin2 ((c.ι.app ⟨ULift.up n⟩ ≫ f).down (0 : Fin 1))
    invFun := fun φ ↦ hc.desc
      { pt := finSetTwo.{u}
        ι :=
          { app := fun n ↦ ULift.up fun _ ↦ fin2OfBool (φ n.as.down)
            naturality := fun {i j} hij ↦ by
              rcases i with ⟨i⟩; rcases j with ⟨j⟩
              obtain rfl : i = j := Discrete.eq_of_hom hij
              simp } }
    left_inv := fun f ↦ by
      refine hc.hom_ext fun n ↦ ?_
      rcases n with ⟨⟨n⟩⟩
      rw [hc.fac]
      apply congrArg ULift.up
      funext i
      fin_cases i
      exact hfb _
    right_inv := fun φ ↦ by
      funext n
      let s : Cocone natSingletonFunctor.{u} :=
        { pt := finSetTwo.{u}
          ι :=
            { app := fun k ↦ ULift.up fun _ ↦ fin2OfBool (φ k.as.down)
              naturality := fun {i j} hij ↦ by
                rcases i with ⟨i⟩; rcases j with ⟨j⟩
                obtain rfl : i = j := Discrete.eq_of_hom hij
                simp } }
      have hfac : c.ι.app ⟨ULift.up n⟩ ≫ hc.desc s = s.ι.app ⟨ULift.up n⟩ :=
        hc.fac s ⟨ULift.up n⟩
      change boolOfFin2 ((c.ι.app ⟨ULift.up n⟩ ≫ hc.desc s).down (0 : Fin 1)) = φ n
      rw [hfac]
      exact hbf (φ n) }⟩

/-- The countable discrete diagram of singletons admits no colimit in `N(FinSet)`. -/
theorem not_exists_colimit_natSingletonDiagram :
    ¬ ∃ q : simplicialRightCone (nerve (Discrete (ULift.{u} ℕ))) ⟶ finSetNerve.{u},
        simplicialRightConeDiagram.app (nerve (Discrete (ULift.{u} ℕ))) ≫ q =
          natSingletonDiagram.{u} ∧ IsColimitDiagram q := by
  rintro ⟨q, hbase, hcol⟩
  obtain ⟨e⟩ := hom_finSetTwo_equiv_nat_bool_of_isColimit hbase hcol
  have : Finite (nerveEquiv (rightConePoint q) ⟶ finSetTwo.{u}) :=
    Finite.of_equiv (Fin (nerveEquiv (rightConePoint q)).card.down → Fin 2) Equiv.ulift.symm
  have : Finite (ℕ → Bool) := Finite.of_equiv _ e
  have hInf : Infinite (ℕ → Bool) := by
    refine Infinite.of_injective (fun (n : ℕ) (k : ℕ) ↦ decide (k = n)) fun m n hmn ↦ ?_
    have hm := congrFun hmn m
    simpa using hm
  exact not_finite (ℕ → Bool)

/-- `N(FinSet)` does not admit all `u`-small colimits (`¬ AdmitsColimitsIndexedBy smallShapes`). -/
theorem not_admitsColimitsIndexedBy_smallShapes_finSetNerve :
    ¬ AdmitsColimitsIndexedBy smallShapes.{u, u} finSetNerve.{u} := by
  intro h
  have hK : smallShapes.{u, u} (nerve (Discrete (ULift.{u} ℕ))) := by
    change FunctorToTypes.Small.{u} _
    infer_instance
  exact not_exists_colimit_natSingletonDiagram (h hK natSingletonDiagram.{u})

/-- The universe lift `N(FinSet)↑ : SSet.{u + 1}` does not admit all `u`-small colimits. -/
theorem not_admitsColimitsIndexedBy_smallShapes_finSetNerveULift :
    ¬ AdmitsColimitsIndexedBy smallShapes.{u, u + 1} finSetNerveULift.{u} := by
  intro h
  let K₀ : SSet.{u} := nerve (Discrete (ULift.{u} ℕ))
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj K₀
  have hK : smallShapes.{u, u + 1} K := by
    change FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj K₀)
    intro n
    exact small_of_injective ULift.down_injective
  obtain ⟨q, hbase, hcol⟩ := h hK ((SSet.uliftFunctor.{u + 1, u}).map natSingletonDiagram.{u})
  let eJ := uliftJoinStdIso.{u, u + 1} K₀ ⦋0⦌
  obtain ⟨q₀, hq₀⟩ := (fullyFaithfulSSetULift.{u, u + 1}).map_surjective (eJ.hom ≫ q)
  have hLift : IndAmbient.liftCone.{u, u + 1} q₀ = q := by
    unfold IndAmbient.liftCone
    change eJ.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q₀ = q
    rw [hq₀, Iso.inv_hom_id_assoc]
  have hbase₀ : simplicialRightConeDiagram.app K₀ ≫ q₀ = natSingletonDiagram.{u} := by
    apply (fullyFaithfulSSetULift.{u, u + 1}).map_injective
    rw [Functor.map_comp, hq₀, ← Category.assoc]
    have hnat : (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeDiagram.app K₀) ≫ eJ.hom =
        simplicialRightConeDiagram.app K :=
      uliftJoinStdIso_inl.{u, u + 1} K₀ ⦋0⦌
    rw [hnat, hbase]
  have hcol₀ : IsColimitDiagram q₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q₀).1 (hLift.symm ▸ hcol)
  exact not_exists_colimit_natSingletonDiagram ⟨q₀, hbase₀, hcol₀⟩

/-- `N(FinSet)↑` does not satisfy `PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
theorem not_admitsSmallColimits_finSetNerveULift :
    ¬ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} finSetNerveULift.{u} :=
  fun h ↦ not_admitsColimitsIndexedBy_smallShapes_finSetNerveULift
    ((admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits _).2 h)

/-! ### Section 4: Positive `Ind_ω(N(FinSet))` contrast -/

/-- Contrast to `not_admitsColimitsIndexedBy_smallShapes_finSetNerveULift`: `Ind_ω(N(FinSet))`
DOES admit all `u`-small colimits (HTT Theorem 5.5.1.1 / Example 5.3.6.8). -/
theorem admitsColimitsIndexedBy_smallShapes_indFinSet :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1}
      (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1}) :=
  admitsColimitsIndexedBy_smallShapes_indObjects isKappaClosed_finSetNerve

/-- `Ind_ω(N(FinSet))` satisfies `PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
theorem admitsSmallColimits_indFinSet :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1}) :=
  (admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits _).1
    admitsColimitsIndexedBy_smallShapes_indFinSet

/-- `Ind_ω(N(FinSet))` is `ω`-compactly generated (`IsKappaCompactlyGeneratedQuasicategory`). -/
theorem isKappaCompactlyGenerated_indFinSet :
    HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.{u, u + 1}
      (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1}) Cardinal.aleph0.{u} :=
  (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory _
    Cardinal.isRegular_aleph0).1
    ⟨admitsColimitsIndexedBy_smallShapes_indFinSet,
      ⟨finSetNerve.{u}, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

/-- The `ω`-compact subcategory `Ind_ω(N(FinSet))^ω` is `ω`-closed (via the corrected proof of
HTT Proposition 5.5.7.10 using colimits in `Ind_ω(N(FinSet))`). -/
theorem indFinSetCompact_isKappaClosed :
    IsKappaClosed
      (kappaCompactObjectSubcategory.{u + 1, u, u}
        (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1})
        Cardinal.aleph0.{u} : SSet.{u + 1})
      Cardinal.aleph0.{u} :=
  (IsIdempotentCompletion.isKappaClosed_and_preserves_of_small isKappaClosed_finSetNerve
    (isIdempotentCompletion_indYonedaToCompact finSetNerve.{u} Cardinal.isRegular_aleph0)).1

/-! ### Section 5: Generalization to EVERY regular cardinal `κ` -/

/-- The `u`-small category of subsets of `κ.out` of cardinality `< κ` and all functions between
them. For regular `κ`, every `u`-small set of cardinality `< κ` is isomorphic to an object of
`KappaSmallSetCat κ`. -/
structure KappaSmallSetCat (κ : Cardinal.{u}) : Type u where
  /-- Underlying subset of `κ.out`. -/
  carrier : Set κ.out
  /-- Strict cardinality bound `< κ`. -/
  small : HasCardinalLT carrier κ

instance (κ : Cardinal.{u}) : SmallCategory.{u} (KappaSmallSetCat κ) where
  Hom a b := a.carrier → b.carrier
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The nerve of the `u`-small category of `κ`-small sets (`SSet.{u}`). -/
abbrev kappaSmallSetNerve (κ : Cardinal.{u}) : SSet.{u} := nerve (KappaSmallSetCat κ)

/-- The universe lift of `kappaSmallSetNerve κ` to `SSet.{u + 1}`. -/
abbrev kappaSmallSetNerveULift (κ : Cardinal.{u}) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (kappaSmallSetNerve κ)

private theorem kappaSmallSetCat_exists_equiv {κ : Cardinal.{u}} {α : Type u}
    (hα : HasCardinalLT α κ) :
    ∃ a : KappaSmallSetCat κ, Nonempty (α ≃ a.carrier) := by
  have hle : Cardinal.mk α ≤ Cardinal.mk κ.out := by
    rw [Cardinal.mk_out]
    exact le_of_lt (by simpa [HasCardinalLT] using hα)
  obtain ⟨emb⟩ := (Cardinal.le_def α κ.out).1 hle
  let e : α ≃ Set.range emb := Equiv.ofInjective emb emb.injective
  have hsmall : HasCardinalLT (Set.range emb) κ := by
    change Cardinal.lift (Cardinal.mk (Set.range emb)) < Cardinal.lift κ
    rw [Cardinal.mk_congr e.symm]
    exact hα
  exact ⟨⟨Set.range emb, hsmall⟩, ⟨e⟩⟩

private theorem kappaSmallSetCat_hasSpanColimit {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (F : SpanPoset.{u} ⥤ KappaSmallSetCat κ) :
    ∃ c : Cocone F, Nonempty (IsColimit c) := by
  let f : (F.obj sp00.{u}).carrier → (F.obj sp10.{u}).carrier :=
    F.map (homOfLE (sp00_le.{u} sp10.{u}))
  let g : (F.obj sp00.{u}).carrier → (F.obj sp01.{u}).carrier :=
    F.map (homOfLE (sp00_le.{u} sp01.{u}))
  let Q := Quot (PushoutRel f g)
  have hQlt : HasCardinalLT Q κ := by
    have h1 : Cardinal.mk Q ≤ Cardinal.mk ((F.obj sp10.{u}).carrier ⊕ (F.obj sp01.{u}).carrier) :=
      Cardinal.mk_le_of_surjective Quot.exists_rep
    have h2 : Cardinal.mk ((F.obj sp10.{u}).carrier ⊕ (F.obj sp01.{u}).carrier) =
        Cardinal.mk (F.obj sp10.{u}).carrier + Cardinal.mk (F.obj sp01.{u}).carrier := by
      simp
    have hlt1 : Cardinal.mk (F.obj sp10.{u}).carrier < κ := by
      simpa [HasCardinalLT] using (F.obj sp10.{u}).small
    have hlt2 : Cardinal.mk (F.obj sp01.{u}).carrier < κ := by
      simpa [HasCardinalLT] using (F.obj sp01.{u}).small
    have hsum : Cardinal.mk (F.obj sp10.{u}).carrier + Cardinal.mk (F.obj sp01.{u}).carrier < κ :=
      Cardinal.add_lt_of_lt hκ.aleph0_le hlt1 hlt2
    simpa [HasCardinalLT] using lt_of_le_of_lt (h1.trans_eq h2) hsum
  obtain ⟨pt, ⟨e⟩⟩ := kappaSmallSetCat_exists_equiv hQlt
  let leg10 : (F.obj sp10).carrier → pt.carrier := fun b ↦ e (Quot.mk _ (Sum.inl b))
  let leg01 : (F.obj sp01).carrier → pt.carrier := fun c ↦ e (Quot.mk _ (Sum.inr c))
  let leg00 : (F.obj sp00).carrier → pt.carrier := fun a ↦ leg10 (f a)
  have hglue : ∀ a, leg10 (f a) = leg01 (g a) := fun a ↦
    congrArg e (Quot.sound (PushoutRel.glue a))
  let leg : ∀ j : SpanPoset.{u}, F.obj j ⟶ pt := fun j ↦
    if h0 : j = sp00 then
      eqToHom (congrArg F.obj h0) ≫ leg00
    else if h1 : j = sp10 then
      eqToHom (congrArg F.obj h1) ≫ leg10
    else
      have h2 : j = sp01 := by
        rcases spanPoset_cases j with rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h1 rfl).elim
        · rfl
      eqToHom (congrArg F.obj h2) ≫ leg01
  have hleg00 : leg sp00 = leg00 := by simp [leg]
  have hleg10 : leg sp10.{u} = leg10 := by
    have hne : sp10.{u} ≠ sp00.{u} := fun h ↦ not_sp10_le_sp00.{u} h.le
    simp [leg, hne]
  have hleg01 : leg sp01.{u} = leg01 := by
    have hne0 : sp01.{u} ≠ sp00.{u} := fun h ↦ not_sp01_le_sp00.{u} h.le
    have hne1 : sp01.{u} ≠ sp10.{u} := fun h ↦ not_sp01_le_sp10.{u} h.le
    simp [leg, hne0, hne1]
  let c : Cocone F :=
    { pt := pt
      ι :=
        { app := leg
          naturality := fun {i j} hij ↦ by
            change F.map hij ≫ leg j = leg i ≫ 𝟙 pt
            rw [Category.comp_id (f := leg i)]
            rcases spanPoset_cases i with rfl | rfl | rfl <;>
              rcases spanPoset_cases j with rfl | rfl | rfl
            · have : hij = 𝟙 sp00 := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp]
            · rw [hleg10, hleg00]
              have : hij = homOfLE (sp00_le sp10) := Subsingleton.elim _ _
              rw [this]
              rfl
            · rw [hleg01, hleg00]
              have : hij = homOfLE (sp00_le sp01) := Subsingleton.elim _ _
              rw [this]
              exact funext fun a ↦ (hglue a).symm
            · exact (not_sp10_le_sp00.{u} (leOfHom hij)).elim
            · have : hij = 𝟙 sp10.{u} := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp]
            · exact (not_sp10_le_sp01.{u} (leOfHom hij)).elim
            · exact (not_sp01_le_sp00.{u} (leOfHom hij)).elim
            · exact (not_sp01_le_sp10.{u} (leOfHom hij)).elim
            · have : hij = 𝟙 sp01.{u} := Subsingleton.elim _ _
              rw [this, F.map_id, Category.id_comp] } }
  refine ⟨c, ⟨{
    desc := fun s k ↦
      Quot.lift
        (Sum.elim (s.ι.app sp10) (s.ι.app sp01))
        (fun x y hxy ↦ by
          cases hxy with
          | glue a =>
            have h1 := s.w (homOfLE (sp00_le sp10))
            have h2 := s.w (homOfLE (sp00_le sp01))
            exact (congrFun h1 a).trans (congrFun h2 a).symm)
        (e.symm k)
    fac := fun s j ↦ by
      rcases spanPoset_cases j with rfl | rfl | rfl
      · change leg sp00 ≫ _ = _
        rw [hleg00]
        have h1 := s.w (homOfLE (sp00_le sp10))
        funext a
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inl (f a))))) = _
        rw [e.symm_apply_apply]
        exact congrFun h1 a
      · change leg sp10 ≫ _ = _
        rw [hleg10]
        funext b
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inl b)))) = _
        rw [e.symm_apply_apply]
        rfl
      · change leg sp01 ≫ _ = _
        rw [hleg01]
        funext x
        change Quot.lift _ _ (e.symm (e (Quot.mk _ (Sum.inr x)))) = _
        rw [e.symm_apply_apply]
        rfl
    uniq := fun s m hm ↦ by
      funext k
      obtain ⟨q, rfl⟩ := e.surjective k
      induction q using Quot.ind with
      | _ x =>
        rw [e.symm_apply_apply]
        cases x with
        | inl b =>
          have hb := congrFun (hm sp10) b
          change (leg sp10 ≫ m) b = s.ι.app sp10 b at hb
          rw [hleg10] at hb
          exact hb
        | inr y =>
          have hy := congrFun (hm sp01) y
          change (leg sp01 ≫ m) y = s.ι.app sp01 y at hy
          rw [hleg01] at hy
          exact hy }⟩⟩

private theorem kappaSmallSetCat_hasKappaSmallCoproduct {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (α : Type u) (hα : HasCardinalLT α κ) (X : α → KappaSmallSetCat κ) :
    ∃ c : Cocone (Discrete.functor X), Nonempty (IsColimit c) := by
  have hSig : HasCardinalLT (Σ a : α, (X a).carrier) κ := by
    change Cardinal.lift (Cardinal.mk (Σ a : α, (X a).carrier)) < Cardinal.lift κ
    simp only [Cardinal.lift_id, Cardinal.mk_sigma]
    have hα' : Cardinal.lift.{u, u} (Cardinal.mk α) < κ := by
      simpa [HasCardinalLT] using hα
    exact Cardinal.sum_lt_lift_of_isRegular hκ hα'
      (fun a ↦ by simpa [HasCardinalLT] using (X a).small)
  obtain ⟨pt, ⟨e⟩⟩ := kappaSmallSetCat_exists_equiv hSig
  let c : Cocone (Discrete.functor X) :=
    { pt := pt
      ι := Discrete.natTrans fun a i ↦ e ⟨a.as, i⟩ }
  refine ⟨c, ⟨{
    desc := fun s k ↦
      let ⟨a, i⟩ := e.symm k
      s.ι.app ⟨a⟩ i
    fac := fun s a ↦ by
      rcases a with ⟨a⟩
      funext i
      change (let p := e.symm (e ⟨a, i⟩); s.ι.app ⟨p.1⟩ p.2) = s.ι.app ⟨a⟩ i
      rw [e.symm_apply_apply]
    uniq := fun s m hm ↦ by
      funext k
      obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective k
      have ha := congrFun (hm ⟨a⟩) i
      change m (e ⟨a, i⟩) = (let p := e.symm (e ⟨a, i⟩); s.ι.app ⟨p.1⟩ p.2)
      rw [e.symm_apply_apply]
      exact ha }⟩⟩

/-- For every regular cardinal `κ : Cardinal.{u}`, `kappaSmallSetNerve κ` is `κ`-closed. -/
theorem isKappaClosed_kappaSmallSetNerve {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed (kappaSmallSetNerve κ) κ :=
  isKappaClosed_nerve_of_pushouts_and_coproducts hκ
    (kappaSmallSetCat_hasSpanColimit hκ)
    (kappaSmallSetCat_hasKappaSmallCoproduct hκ)

/-- For every cardinal `κ : Cardinal.{u}`, `kappaSmallSetNerve κ` is idempotent complete. -/
theorem isIdempotentComplete_kappaSmallSetNerve (κ : Cardinal.{u}) :
    IsIdempotentComplete (kappaSmallSetNerve κ) := by
  refine isIdempotentComplete_nerve_of_split fun {X} e he ↦ ?_
  let S : Set κ.out := Subtype.val '' Set.range e
  have hSsmall : HasCardinalLT S κ := by
    have hle : Cardinal.mk S ≤ Cardinal.mk X.carrier := by
      refine Cardinal.mk_le_of_surjective (f := fun x : X.carrier ↦ (⟨(e x).1, e x, ⟨x, rfl⟩, rfl⟩ : S)) ?_
      rintro ⟨y, ⟨z, ⟨x, rfl⟩, rfl⟩⟩
      exact ⟨x, rfl⟩
    exact lt_of_le_of_lt (by simpa [HasCardinalLT] using hle) X.small
  let Y : KappaSmallSetCat κ := ⟨S, hSsmall⟩
  let r : X ⟶ Y := fun x ↦ ⟨(e x).1, e x, ⟨x, rfl⟩, rfl⟩
  let i : Y ⟶ X := fun y ↦ ⟨y.1, by
    rcases y.2 with ⟨z, _, hz⟩
    exact hz ▸ z.2⟩
  refine ⟨Y, r, i, ?_, ?_⟩
  · funext y
    rcases y with ⟨y, ⟨z, ⟨x, rfl⟩, hy⟩⟩
    apply Subtype.ext
    have hidem : e (e x) = e x := congrFun he x
    change (e ⟨y, _⟩).1 = y
    subst hy
    exact congrArg Subtype.val hidem
  · funext x
    rfl

/-- `kappaSmallSetNerveULift κ` as a concrete object of `Cat_∞^{Rex(κ)}` for every regular `κ`. -/
def kappaSmallSetCatRex {κ : Cardinal.{u}} (hκ : κ.IsRegular) : CatRexObject.{u} κ :=
  ⟨⟨kappaSmallSetNerveULift κ, (quasicategory_ulift_iff (kappaSmallSetNerve κ)).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨kappaSmallSetNerve κ, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩,
    isKappaClosed_ulift_iff.2 (isKappaClosed_kappaSmallSetNerve hκ)⟩

/-- The underlying simplicial set of `kappaSmallSetCatRex hκ` is `kappaSmallSetNerveULift κ`. -/
@[simp]
theorem kappaSmallSetCatRex_carrier {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    (kappaSmallSetCatRex hκ).1.1 = kappaSmallSetNerveULift κ := by
  unfold kappaSmallSetCatRex; rfl

/-- A chosen singleton object in `KappaSmallSetCat κ` for any regular cardinal `κ`. -/
def kappaOne {κ : Cardinal.{u}} (hκ : κ.IsRegular) : KappaSmallSetCat κ :=
  (kappaSmallSetCat_exists_equiv (α := PUnit.{u + 1}) (by
    change Cardinal.lift (Cardinal.mk PUnit.{u + 1}) < Cardinal.lift κ
    simp only [Cardinal.lift_id, Cardinal.mk_punit]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ.aleph0_le)).choose

private def kappaOneEquiv {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    PUnit.{u + 1} ≃ (kappaOne hκ).carrier :=
  (kappaSmallSetCat_exists_equiv (α := PUnit.{u + 1}) (by
    change Cardinal.lift (Cardinal.mk PUnit.{u + 1}) < Cardinal.lift κ
    simp only [Cardinal.lift_id, Cardinal.mk_punit]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ.aleph0_le)).choose_spec.some

private def kappaTwo {κ : Cardinal.{u}} (hκ : κ.IsRegular) : KappaSmallSetCat κ :=
  (kappaSmallSetCat_exists_equiv (α := ULift.{u} Bool) (by
    change Cardinal.lift (Cardinal.mk (ULift.{u} Bool)) < Cardinal.lift κ
    simp only [Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
    exact lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 2)) hκ.aleph0_le)).choose

private def kappaTwoEquiv {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ULift.{u} Bool ≃ (kappaTwo hκ).carrier :=
  (kappaSmallSetCat_exists_equiv (α := ULift.{u} Bool) (by
    change Cardinal.lift (Cardinal.mk (ULift.{u} Bool)) < Cardinal.lift κ
    simp only [Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
    exact lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 2)) hκ.aleph0_le)).choose_spec.some

/-- The constant `κ`-indexed discrete diagram of singletons in `KappaSmallSetCat κ`. -/
@[expose]
def kappaSingletonFunctor {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Discrete κ.out ⥤ KappaSmallSetCat κ :=
  (Functor.const (Discrete κ.out)).obj (kappaOne hκ)

/-- The nerve of the `κ`-indexed discrete diagram of singletons `N(Discrete κ.out) ⟶ N(Sets_<κ)`. -/
@[expose]
def kappaSingletonDiagram {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    nerve (Discrete κ.out) ⟶ kappaSmallSetNerve κ :=
  nerveMap (kappaSingletonFunctor hκ)

/-- For every regular cardinal `κ`, the `κ`-indexed discrete diagram of singletons admits no
colimit in `kappaSmallSetNerve κ`: any apex `Q` would inject `κ.out ↪ Q.carrier`, contradicting
`#Q.carrier < κ`. -/
theorem not_exists_colimit_kappaSingletonDiagram {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ¬ ∃ q : simplicialRightCone (nerve (Discrete κ.out)) ⟶ kappaSmallSetNerve κ,
        simplicialRightConeDiagram.app (nerve (Discrete κ.out)) ≫ q =
          kappaSingletonDiagram hκ ∧ IsColimitDiagram q := by
  rintro ⟨q, hbase, hcol⟩
  obtain ⟨c, _, _, ⟨hc⟩⟩ := nerve_exists_isColimit_of_isColimitDiagram hbase hcol
  let pt1 : (kappaOne hκ).carrier := kappaOneEquiv hκ PUnit.unit
  let emb : κ.out → c.pt.carrier := fun i ↦ c.ι.app ⟨i⟩ pt1
  have hemb : Function.Injective emb := by
    intro i j hij
    by_contra hne
    classical
    let s : Cocone (kappaSingletonFunctor hκ) :=
      { pt := kappaTwo hκ
        ι :=
          { app := fun k _ ↦ kappaTwoEquiv hκ (ULift.up (if k.as = i then true else false))
            naturality := fun {a b} hab ↦ by
              rcases a with ⟨a⟩; rcases b with ⟨b⟩
              obtain rfl : a = b := Discrete.eq_of_hom hab
              simp } }
    let d : c.pt ⟶ kappaTwo hκ := hc.desc s
    have hdi : d (emb i) = kappaTwoEquiv hκ (ULift.up true) := by
      have hfac := congrFun (hc.fac s ⟨i⟩) pt1
      exact hfac.trans (by simp [s])
    have hdj : d (emb j) = kappaTwoEquiv hκ (ULift.up false) := by
      have hfac := congrFun (hc.fac s ⟨j⟩) pt1
      exact hfac.trans (by simp [s, Ne.symm hne])
    have htf : kappaTwoEquiv hκ (ULift.up true) = kappaTwoEquiv hκ (ULift.up false) :=
      hdi.symm.trans ((congrArg d hij).trans hdj)
    have hbool : true = false := congrArg ULift.down ((kappaTwoEquiv hκ).injective htf)
    exact Bool.noConfusion hbool
  have hle : κ ≤ Cardinal.mk c.pt.carrier := by
    simpa [Cardinal.mk_out] using Cardinal.mk_le_of_injective hemb
  have hlt : Cardinal.mk c.pt.carrier < κ := by
    simpa [HasCardinalLT] using c.pt.small
  exact not_lt_of_ge hle hlt

/-- For every regular cardinal `κ`, `kappaSmallSetNerve κ` does not admit all `u`-small colimits. -/
theorem not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerve {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ¬ AdmitsColimitsIndexedBy smallShapes.{u, u} (kappaSmallSetNerve κ) := by
  intro h
  have hK : smallShapes.{u, u} (nerve (Discrete κ.out)) := by
    change FunctorToTypes.Small.{u} _
    infer_instance
  exact not_exists_colimit_kappaSingletonDiagram hκ (h hK (kappaSingletonDiagram hκ))

/-- For every regular cardinal `κ`, `kappaSmallSetNerveULift κ` does not admit all `u`-small
colimits. -/
theorem not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerveULift {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ¬ AdmitsColimitsIndexedBy smallShapes.{u, u + 1} (kappaSmallSetNerveULift κ) := by
  intro h
  let K₀ : SSet.{u} := nerve (Discrete κ.out)
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj K₀
  have hK : smallShapes.{u, u + 1} K := by
    change FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj K₀)
    intro n
    exact small_of_injective ULift.down_injective
  obtain ⟨q, hbase, hcol⟩ := h hK ((SSet.uliftFunctor.{u + 1, u}).map (kappaSingletonDiagram hκ))
  let eJ := uliftJoinStdIso.{u, u + 1} K₀ ⦋0⦌
  obtain ⟨q₀, hq₀⟩ := (fullyFaithfulSSetULift.{u, u + 1}).map_surjective (eJ.hom ≫ q)
  have hLift : IndAmbient.liftCone.{u, u + 1} q₀ = q := by
    unfold IndAmbient.liftCone
    change eJ.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q₀ = q
    rw [hq₀, Iso.inv_hom_id_assoc]
  have hbase₀ : simplicialRightConeDiagram.app K₀ ≫ q₀ = kappaSingletonDiagram hκ := by
    apply (fullyFaithfulSSetULift.{u, u + 1}).map_injective
    rw [Functor.map_comp, hq₀, ← Category.assoc]
    have hnat : (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeDiagram.app K₀) ≫ eJ.hom =
        simplicialRightConeDiagram.app K :=
      uliftJoinStdIso_inl.{u, u + 1} K₀ ⦋0⦌
    rw [hnat, hbase]
  have hcol₀ : IsColimitDiagram q₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q₀).1 (hLift.symm ▸ hcol)
  exact not_exists_colimit_kappaSingletonDiagram hκ ⟨q₀, hbase₀, hcol₀⟩

/-- For every regular cardinal `κ`, `kappaSmallSetNerveULift κ` does not satisfy
`PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
theorem not_admitsSmallColimits_kappaSmallSetNerveULift {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ¬ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (kappaSmallSetNerveULift κ) :=
  fun h ↦ not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerveULift hκ
    ((admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits _).2 h)

/-! ### Section 6: Refutation of the printed final proof sentence & corrected statement -/

/-- Literal formalization of the final sentence in the printed proof of HTT Proposition 5.5.7.10
(April 9, 2017, printed p. 504 / PDF p. 522; Hub `#4504`): every small `κ`-closed `∞`-category
`C` admits all small colimits. -/
@[expose]
def PrintedProofFinalSentence (κ : Cardinal.{u}) : Prop :=
  ∀ C : SSet.{u}, IsKappaClosed C κ → AdmitsColimitsIndexedBy smallShapes.{u, u} C

/-- Universe-lifted (`u`-essentially small in `SSet.{u + 1}`) form of `PrintedProofFinalSentence`,
matching `CatRexObject.{u} κ` and `PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
@[expose]
def PrintedProofFinalSentenceULift (κ : Cardinal.{u}) : Prop :=
  ∀ C : SSet.{u + 1}, IsEssentiallySmallQuasicategory.{u} C → IsKappaClosed C κ →
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C

/-- **HTT Proposition 5.5.7.10 proof-text erratum (Hub `#4504`, `κ = ω`):**
the printed final proof sentence is false at `κ = ω`, witnessed by `N(FinSet)`. -/
theorem not_printedProofFinalSentence_aleph0 :
    ¬ PrintedProofFinalSentence Cardinal.aleph0.{u} :=
  fun h ↦ not_admitsColimitsIndexedBy_smallShapes_finSetNerve
    (h finSetNerve.{u} isKappaClosed_finSetNerve)

/-- **HTT Proposition 5.5.7.10 proof-text erratum (Hub `#4504`, all regular `κ`):**
the printed final proof sentence is false for every regular cardinal `κ`, witnessed by
`kappaSmallSetNerve κ`. -/
theorem not_printedProofFinalSentence {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ¬ PrintedProofFinalSentence κ :=
  fun h ↦ not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerve hκ
    (h (kappaSmallSetNerve κ) (isKappaClosed_kappaSmallSetNerve hκ))

/-- Universe-lifted refutation of `PrintedProofFinalSentenceULift` for every regular cardinal `κ`. -/
theorem not_printedProofFinalSentenceULift {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ¬ PrintedProofFinalSentenceULift κ :=
  fun h ↦ not_admitsSmallColimits_kappaSmallSetNerveULift hκ
    (h (kappaSmallSetNerveULift κ)
      (isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
        ⟨kappaSmallSetNerve κ, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩)
      (isKappaClosed_ulift_iff.2 (isKappaClosed_kappaSmallSetNerve hκ)))

/-- **Corrected final proof sentence of HTT Proposition 5.5.7.10 (Hub `#4504`):**
for any small `κ`-closed `∞`-category `C`, it is `Ind_κ(C)` (not `C`) that admits all small
colimits, and its `κ`-compact subcategory `Ind_κ(C)^κ` (the idempotent completion `C'`) admits
all `κ`-small colimits. -/
theorem correctedProofFinalSentence {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaClosed C κ) :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1} (indObjects C κ : SSet.{u + 1}) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (indObjects C κ : SSet.{u + 1}) ∧
      IsKappaClosed
        (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C κ : SSet.{u + 1}) κ :
          SSet.{u + 1}) κ := by
  let : C.Quasicategory := hC.quasicategory
  exact ⟨admitsColimitsIndexedBy_smallShapes_indObjects hC,
    (admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits _).1
      (admitsColimitsIndexedBy_smallShapes_indObjects hC),
    (IsIdempotentCompletion.isKappaClosed_and_preserves_of_small hC
      (isIdempotentCompletion_indYonedaToCompact C hC.isRegular)).1⟩

end

end HigherToposTheory.CompactlyGeneratedProofErratum
