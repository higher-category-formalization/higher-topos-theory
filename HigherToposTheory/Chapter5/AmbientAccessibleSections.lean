module

public import HigherToposTheory.Chapter5.SectionPresentabilityAmbient
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.AmbientAccessibleProducts
public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
import HigherToposTheory.Chapter5.AccessibleSectionCategories
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# HTT Corollary 5.4.7.17 at an ambient universe

[HTT Corollary 5.4.7.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474) (April 9,
2017, printed p. 456), coCartesian case. Let `p : X ⟶ S` be a coCartesian fibration with `S`
small, accessible fibers `X_s` and accessible associated functors `X_s ⟶ X_{s'}`. Then
`Map_S(S, X)` is accessible, and a functor from an accessible ∞-category into `Map_S(S, X)` is
accessible if and only if each of its vertex evaluations is.

`AccessibleSectionCategories` follows the printed proof for quasicategories in `SSet.{u + 1}`:
the accessible ∞-categories and accessible functors form a subcategory of `Ĉat∞` satisfying
conditions (a)–(c) of HTT Proposition 5.4.7.11 (HTT Remark 5.4.7.13, second example), and
Proposition 5.4.7.11 for `E = ∅` gives the corollary. This module runs the same argument for
quasicategories in `SSet.{max (u + 1) w}`, with accessibility at smallness universe `u`
(`IsAccessibleQuasicategory.{u, max (u + 1) w}`, HTT Definition 5.4.2.1 in the form of
Proposition 5.4.2.2) and accessible functors in the form `IsAccessibleFunctorInAmbient`
(HTT Definition 5.4.2.5: preserving small `κ`-filtered colimits for some small regular `κ`).
This is the universe in which HTT Proposition 5.5.3.17 is cited in the proof of HTT
Theorem 5.5.3.18 (`SectionPresentabilityAmbient`).

The inputs of the subcategory `ambientAccessibleCatSubcategory` are:

* **small products** (HTT Lemma 5.4.7.2):
  `AccessibleProducts.isAccessibleQuasicategory_pi_ambient`, and the pointwise criterion for
  colimits in a product (`isColimitDiagram_pi_iff`);
* **pullbacks along categorical fibrations**, from HTT Proposition 5.4.6.6
  (`IsJoyalHomotopyCartesian.accessibility`, already stated at the ambient universe): a strict
  pullback along a categorical fibration is Joyal homotopy Cartesian;
* **towers of categorical fibrations** (the tower case of HTT Proposition 5.4.7.3): the strict
  limit is categorically equivalent to the Joyal homotopy equalizer of the identity and the shift
  on `∏ₙ Yₙ` (`AmbientTower.exists_categoricalEquivalence_towerLimit_homotopyEqualizer`), which
  is a strict pullback along a categorical fibration of products and of `Fun(J, ∏ₙ Yₙ)`;
* **`Fun(Δ¹, -)`** (HTT Proposition 5.4.4.3, `isAccessibleQuasicategory_ihom`) and condition (c)
  of HTT Proposition 5.4.7.11, from the pointwise criterion for colimits in functor
  ∞-categories (HTT Corollary 5.1.2.3).

## Main results

* `ambientAccessibleCatSubcategory`: HTT Remark 5.4.7.13, second example, at the ambient
  universe.
* `ambientAccessibleSections`: HTT Corollary 5.4.7.17, coCartesian case, at the ambient
  universe, including the criterion for accessible functors into `Map_S(S, X)`.
* `ambientAccessibleSectionsStatement`: the hypothesis `AmbientAccessibleSectionsStatement` of
  `SectionPresentabilityAmbient` holds.
* `sectionPresentability`: HTT Proposition 5.5.3.17 at the universe of `Pr^R`.
* `prR_isClosedUnderSmallLimitDiagrams_of_presentableFibrationClassification` and
  `prR_admitsSmallLimits_and_preservesSmallLimits_of_presentableFibrationClassification`:
  HTT Theorem 5.5.3.18 from HTT Proposition 5.5.3.3(1) alone.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Accessible functors at the ambient universe -/

private theorem isRegular_max {a b : Cardinal.{u}} (ha : a.IsRegular) (hb : b.IsRegular) :
    (max a b).IsRegular := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

private theorem preservesSmallKappaFilteredColimits_of_le {C D : SSet.{max (u + 1) w}}
    {f : C ⟶ D} {κ τ : Cardinal.{u}}
    (hf : PreservesSmallKappaFilteredColimits.{max (u + 1) w, u, u} f κ)
    (hκ : κ.IsRegular) (h : κ ≤ τ) :
    PreservesSmallKappaFilteredColimits.{max (u + 1) w, u, u} f τ :=
  fun hK c hc ↦ hf (hK.of_le hκ h) c hc

private theorem inAmbient_id (C : SSet.{max (u + 1) w}) :
    IsAccessibleFunctorInAmbient.{u, w} (𝟙 C) :=
  ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun {K} _ _ c hc ↦
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩

private theorem inAmbient_comp {C D E : SSet.{max (u + 1) w}} {f : C ⟶ D} {g : D ⟶ E}
    (hf : IsAccessibleFunctorInAmbient.{u, w} f) (hg : IsAccessibleFunctorInAmbient.{u, w} g) :
    IsAccessibleFunctorInAmbient.{u, w} (f ≫ g) := by
  obtain ⟨κ, hκ, hf⟩ := hf
  obtain ⟨τ, hτ, hg⟩ := hg
  refine ⟨max κ τ, isRegular_max hκ hτ, fun {K} _ hK c hc ↦ ?_⟩
  have h₁ := preservesSmallKappaFilteredColimits_of_le hf hκ (le_max_left κ τ) hK c hc
  have h₂ := preservesSmallKappaFilteredColimits_of_le hg hτ (le_max_right κ τ) hK _ h₁
  exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f g)).mp h₂

private theorem inAmbient_of_categoricalEquivalence {C D : SSet.{max (u + 1) w}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e) :
    IsAccessibleFunctorInAmbient.{u, w} e :=
  ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun _ c hc ↦
    (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc⟩

private theorem inAmbient_of_areHomotopic {C D : SSet.{max (u + 1) w}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) (hf : IsAccessibleFunctorInAmbient.{u, w} f) :
    IsAccessibleFunctorInAmbient.{u, w} g := by
  obtain ⟨κ, hκ, hf⟩ := hf
  exact ⟨κ, hκ, fun hK c hc ↦ (isColimitDiagram_comp_iff_of_areHomotopic h c).1 (hf hK c hc)⟩

/-- Precomposition with a categorical equivalence detects accessible functors. -/
private theorem inAmbient_iff_comp_of_categoricalEquivalence {Z M N : SSet.{max (u + 1) w}}
    [M.Quasicategory] [N.Quasicategory] (r : M ⟶ N) (hr : categoricalEquivalences r)
    (f : Z ⟶ M) :
    IsAccessibleFunctorInAmbient.{u, w} f ↔ IsAccessibleFunctorInAmbient.{u, w} (f ≫ r) := by
  refine ⟨fun hf ↦ inAmbient_comp hf (inAmbient_of_categoricalEquivalence hr), fun hf ↦ ?_⟩
  obtain ⟨s, hrs, hsr⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨r, hsr, hrs⟩
  have h := inAmbient_comp hf (inAmbient_of_categoricalEquivalence hs)
  refine inAmbient_of_areHomotopic ?_ h
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, Category.assoc, ← pre_functionSpaceIsoClass, hrs,
    pre_functionSpaceIsoClass, Category.comp_id]

/-- An accessible functor into a small product is detected by the projections (HTT
Lemma 5.4.7.2, second clause). -/
private theorem inAmbient_pi_iff {I : Type (max (u + 1) w)} [Small.{u} I]
    {D : I → SSet.{max (u + 1) w}} {Z : SSet.{max (u + 1) w}} (f : Z ⟶ ∏ᶜ D) :
    IsAccessibleFunctorInAmbient.{u, w} f ↔
      ∀ i, IsAccessibleFunctorInAmbient.{u, w} (f ≫ Pi.π D i) := by
  constructor
  · rintro ⟨κ, hκ, hf⟩ i
    refine ⟨κ, hκ, fun {K} _ hK c hc ↦ ?_⟩
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f (Pi.π D i))).mp
      ((isColimitDiagram_pi_iff (c ≫ f)).1 (hf hK c hc) i)
  · intro h
    choose κ hκ hf using h
    let μ : Cardinal.{u} := max Cardinal.aleph0 (⨆ i : I, κ i)
    let τ : Cardinal.{u} := Order.succ μ
    have hτ : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
    have hκi (i : I) : κ i ≤ τ :=
      (le_ciSup Cardinal.bddAbove_of_small i).trans ((le_max_right _ _).trans (Order.le_succ _))
    refine ⟨τ, hτ, fun {K} _ hK c hc ↦ (isColimitDiagram_pi_iff (c ≫ f)).2 fun i ↦ ?_⟩
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f (Pi.π D i))).mpr
      (preservesSmallKappaFilteredColimits_of_le (hf i) (hκ i) (hκi i) hK c hc)

/-! ### Functor ∞-categories -/

/-- **Pointwise colimits in `Fun(K, Y)`** (HTT Corollary 5.1.2.3), ambient universe. -/
private theorem isColimitDiagram_ihom_iff {Y K L : SSet.{max (u + 1) w}}
    [FunctorToTypes.Small.{u} L] {κ : Cardinal.{u}}
    (hY : HasSmallKappaFilteredColimits.{max (u + 1) w, u, u} Y κ) (hL : IsKappaFiltered L κ)
    (c : simplicialRightCone L ⟶ (ihom K).obj Y) :
    IsColimitDiagram c ↔ ∀ s : K _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s Y) := by
  let := hY.quasicategory
  exact isColimitDiagram_functorSimplicialSet_iff (S := K) (D := Y) c
    (fun _ ↦ hY.exists_colimit hL _)

/-- A small accessible quasicategory has small `κ`-filtered colimits at some small regular `κ`. -/
private theorem IsAccessibleQuasicategory.exists_hasSmallKappaFilteredColimits'
    {Y : SSet.{max (u + 1) w}} (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y) :
    ∃ κ : Cardinal.{u}, HasSmallKappaFilteredColimits.{max (u + 1) w, u, u} Y κ :=
  ⟨hY.2.choose, hY.2.choose_spec.1⟩

private theorem IsAccessibleQuasicategory.quasicategory' {Y : SSet.{max (u + 1) w}}
    (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y) : Y.Quasicategory :=
  hY.2.choose_spec.1.quasicategory

/-- Evaluation `Fun(K, Y) ⟶ Y` at a vertex is accessible when `Y` is accessible. -/
private theorem inAmbient_evalAtVertex {K Y : SSet.{max (u + 1) w}}
    (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y) (x : K _⦋0⦌) :
    IsAccessibleFunctorInAmbient.{u, w} (evalAtVertex x Y) := by
  obtain ⟨κ, hκ⟩ := hY.exists_hasSmallKappaFilteredColimits'
  exact ⟨κ, hκ.isRegular, fun hL c hc ↦ (isColimitDiagram_ihom_iff hκ hL c).1 hc x⟩

/-- The constant-diagram functor `Y ⟶ Fun(K, Y)` is accessible when `Y` is accessible. -/
private theorem inAmbient_constDiagram {K Y : SSet.{max (u + 1) w}}
    (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y) :
    IsAccessibleFunctorInAmbient.{u, w} (curry (snd K Y)) := by
  obtain ⟨κ, hκ⟩ := hY.exists_hasSmallKappaFilteredColimits'
  refine ⟨κ, hκ.isRegular, fun {L} _ hL c hc ↦ (isColimitDiagram_ihom_iff hκ hL _).2 fun s ↦ ?_⟩
  have he : curry (snd K Y) ≫ evalAtVertex s Y = 𝟙 Y := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  rwa [Category.assoc, he, Category.comp_id]

/-- A vertex of `Δ¹` is one of its two cofaces. -/
private theorem stdSimplex_zero_hom_one_cases_ambient (x : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :
    x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv (yonedaEquiv x)) with h | h
  · right
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl
  · left
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl

/-- **Condition (c) of HTT Proposition 5.4.7.11 for accessible functors**, ambient universe.
A functor `Z ⟶ Fun(Δ¹, Y)` into an accessible ∞-category is accessible if and only if both of
its evaluations are. -/
private theorem inAmbient_arrow_iff {Z Y : SSet.{max (u + 1) w}}
    (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y)
    (f : Z ⟶ (ihom (Δ[1] : SSet.{max (u + 1) w})).obj Y) :
    IsAccessibleFunctorInAmbient.{u, w} f ↔
      ∀ v : (Δ[0] : SSet.{max (u + 1) w}) ⟶ (Δ[1] : SSet.{max (u + 1) w}),
        IsAccessibleFunctorInAmbient.{u, w} (f ≫ arrowEvaluation v Y) := by
  obtain ⟨κY, hκY⟩ := hY.exists_hasSmallKappaFilteredColimits'
  have hev (v : (Δ[0] : SSet.{max (u + 1) w}) ⟶ (Δ[1] : SSet.{max (u + 1) w})) :
      IsAccessibleFunctorInAmbient.{u, w} (arrowEvaluation v Y) := by
    rw [arrowEvaluation_eq_evalAtVertex]
    exact inAmbient_evalAtVertex hY _
  refine ⟨fun hf v ↦ inAmbient_comp hf (hev v), fun h ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, h₀⟩ := h (stdSimplex.δ 0)
  obtain ⟨κ₁, hκ₁, h₁⟩ := h (stdSimplex.δ 1)
  let τ := max (max κ₀ κ₁) κY
  have hτ : τ.IsRegular := isRegular_max (isRegular_max hκ₀ hκ₁) hκY.isRegular
  refine ⟨τ, hτ, fun {L} _ hL c hc ↦ ?_⟩
  refine (isColimitDiagram_ihom_iff (hκY.of_le hτ (le_max_right _ κY)) hL (c ≫ f)).2 fun s ↦ ?_
  have := (congrArg (IsColimitDiagram (K := L)) (Category.assoc c f (evalAtVertex s Y))).mpr
  apply this
  have hs : evalAtVertex s Y = arrowEvaluation (yonedaEquiv.symm s) Y := by
    rw [arrowEvaluation_eq_evalAtVertex, Equiv.apply_symm_apply]
  rw [hs]
  rcases stdSimplex_zero_hom_one_cases_ambient (yonedaEquiv.symm s) with h' | h'
  · rw [h']
    exact preservesSmallKappaFilteredColimits_of_le h₀ hκ₀
      ((le_max_left κ₀ κ₁).trans (le_max_left _ κY)) hL c hc
  · rw [h']
    exact preservesSmallKappaFilteredColimits_of_le h₁ hκ₁
      ((le_max_right κ₀ κ₁).trans (le_max_left _ κY)) hL c hc

/-! ### Products and pullbacks -/

/-- A simplicial set isomorphic to a quasicategory is a quasicategory. -/
private theorem quasicategory_of_iso_ambient {X Y : SSet.{v}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  refine (quasicategory_iff_categoricalFibrations_terminal_from X).2 ?_
  rw [show terminal.from X = e.hom ≫ terminal.from Y from Subsingleton.elim _ _]
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
    ((quasicategory_iff_categoricalFibrations_terminal_from Y).1 inferInstance)

/-- **HTT Lemma 5.4.7.2**, ambient universe, for any limit fan: the apex of a small family of
accessible ∞-categories is accessible, and accessible functors into it are detected by the
projections. -/
private theorem accessible_fan {I : Type (max (u + 1) w)} [Small.{u} I]
    {D : I → SSet.{max (u + 1) w}} {c : Fan D} (hc : IsLimit c)
    (hD : ∀ i, IsAccessibleQuasicategory.{u, max (u + 1) w} (D i)) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} c.pt ∧
      ∀ {Z : SSet.{max (u + 1) w}} (f : Z ⟶ c.pt), IsAccessibleFunctorInAmbient.{u, w} f ↔
        ∀ i, IsAccessibleFunctorInAmbient.{u, w} (f ≫ c.proj i) := by
  have hq : ∀ i, (D i).Quasicategory := fun i ↦ (hD i).quasicategory'
  have hP := AccessibleProducts.isAccessibleQuasicategory_pi_ambient.{u, w} hD
  let : (∏ᶜ D).Quasicategory := hP.quasicategory'
  let e : c.pt ≅ ∏ᶜ D := hc.conePointUniqueUpToIso (limit.isLimit _)
  let : c.pt.Quasicategory := quasicategory_of_iso_ambient e
  refine ⟨hP.of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv),
    fun {Z} f ↦ ?_⟩
  have hproj : ∀ i, e.hom ≫ Pi.π D i = c.proj i := fun i ↦
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
  rw [inAmbient_iff_comp_of_categoricalEquivalence e.hom (categoricalEquivalences.of_isIso _) f,
    inAmbient_pi_iff]
  simp only [Category.assoc, hproj]

/-- **Pullbacks along categorical fibrations** (from HTT Proposition 5.4.6.6), ambient universe. -/
private theorem accessible_pullback {P A B Q : SSet.{max (u + 1) w}} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ Q} {g : B ⟶ Q} (sq : IsPullback fst snd f g) (hg : categoricalFibrations g)
    (hA : IsAccessibleQuasicategory.{u, max (u + 1) w} A)
    (hB : IsAccessibleQuasicategory.{u, max (u + 1) w} B)
    (hQ : IsAccessibleQuasicategory.{u, max (u + 1) w} Q)
    (hf : IsAccessibleFunctorInAmbient.{u, w} f) (hgM : IsAccessibleFunctorInAmbient.{u, w} g) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} P ∧ IsAccessibleFunctorInAmbient.{u, w} fst ∧
      IsAccessibleFunctorInAmbient.{u, w} snd ∧
        ∀ {Z : SSet.{max (u + 1) w}}, IsAccessibleQuasicategory.{u, max (u + 1) w} Z →
          ∀ h : Z ⟶ P, IsAccessibleFunctorInAmbient.{u, w} h ↔
            IsAccessibleFunctorInAmbient.{u, w} (h ≫ fst) ∧
              IsAccessibleFunctorInAmbient.{u, w} (h ≫ snd) := by
  let := hA.quasicategory'
  let := hB.quasicategory'
  let := hQ.quasicategory'
  have hfst : categoricalFibrations fst := MorphismProperty.of_isPullback sq.flip hg
  have : P.Quasicategory := by
    refine (quasicategory_iff_categoricalFibrations_terminal_from P).2 ?_
    rw [show terminal.from P = fst ≫ terminal.from A from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hfst
      ((quasicategory_iff_categoricalFibrations_terminal_from A).1 inferInstance)
  have ind := fun (X : SSet.{max (u + 1) w}) [X.Quasicategory] ↦
    isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory.{u, w} X
  obtain ⟨hP, hdet, hsnd, hfst'⟩ :=
    (IsJoyalHomotopyCartesian.of_isPullback sq.flip hg).accessibility
    ((ind B).1 hB) ((ind A).1 hA) ((ind Q).1 hQ) hgM hf
  refine ⟨(ind P).2 hP, hfst', hsnd, fun {Z} hZ h ↦ ?_⟩
  let := hZ.quasicategory'
  exact (hdet ((ind Z).1 hZ) h).trans and_comm

/-! ### Towers (HTT Proposition 5.4.7.3, tower case) -/

private theorem small_coherentIso_ambient :
    FunctorToTypes.Small.{u} SSet.coherentIso.{max (u + 1) w} := by
  intro ⟨n⟩
  refine small_of_injective (f := fun x : SSet.coherentIso.{max (u + 1) w}.obj (op n) ↦
    fun i : Fin (n.len + 1) ↦ WalkingIso.equivBool
      (SSet.coherentIso.homEquivVertices (stdSimplex.obj n) (SSet.yonedaEquiv.symm x)
        (stdSimplex.obj₀Equiv.symm i))) ?_
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply (SSet.coherentIso.homEquivVertices _).injective
  funext v
  have hv := congrFun h (stdSimplex.obj₀Equiv v)
  dsimp only at hv
  have hsymm : stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) = v := Equiv.symm_apply_apply _ _
  rw [hsymm] at hv
  exact WalkingIso.equivBool.injective hv

private theorem small_ulift_nat : Small.{u} (ULift.{max (u + 1) w} ℕ) :=
  small_of_injective (f := fun n : ULift.{max (u + 1) w} ℕ ↦ ULift.up.{u} n.down)
    (fun a b h ↦ by cases a; cases b; simp at h; rw [h])

private theorem small_ulift_bool : Small.{u} (ULift.{max (u + 1) w} Bool) :=
  small_of_injective (f := fun b : ULift.{max (u + 1) w} Bool ↦ ULift.up.{u} b.down)
    (fun a b h ↦ by cases a; cases b; simp at h; rw [h])

/-- Binary products of accessible ∞-categories, with detection by both projections. -/
private theorem accessible_tensor {X Y : SSet.{max (u + 1) w}}
    (hX : IsAccessibleQuasicategory.{u, max (u + 1) w} X)
    (hY : IsAccessibleQuasicategory.{u, max (u + 1) w} Y) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} (X ⊗ Y) ∧
      ∀ {Z : SSet.{max (u + 1) w}} (f : Z ⟶ X ⊗ Y), IsAccessibleFunctorInAmbient.{u, w} f ↔
        IsAccessibleFunctorInAmbient.{u, w} (f ≫ fst X Y) ∧
          IsAccessibleFunctorInAmbient.{u, w} (f ≫ snd X Y) := by
  let D : ULift.{max (u + 1) w} Bool → SSet.{max (u + 1) w} := fun b ↦ if b.down then X else Y
  let proj : ∀ b : ULift.{max (u + 1) w} Bool, X ⊗ Y ⟶ D b := fun ⟨b⟩ ↦
    match b with
    | true => fst X Y
    | false => snd X Y
  let c : Fan D := Fan.mk (X ⊗ Y) proj
  have hc : IsLimit c :=
    { lift := fun s ↦ lift (s.π.app ⟨⟨true⟩⟩) (s.π.app ⟨⟨false⟩⟩)
      fac := fun s ⟨⟨b⟩⟩ ↦ by
        cases b
        · exact CartesianMonoidalCategory.lift_snd _ _
        · exact CartesianMonoidalCategory.lift_fst _ _
      uniq := fun s m hm ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simpa [c, proj] using hm ⟨⟨true⟩⟩
        · simpa [c, proj] using hm ⟨⟨false⟩⟩ }
  have hD : ∀ b, IsAccessibleQuasicategory.{u, max (u + 1) w} (D b) := fun ⟨b⟩ ↦ by
    cases b <;> assumption
  have : Small.{u} (ULift.{max (u + 1) w} Bool) := small_ulift_bool
  obtain ⟨hpt, hdet⟩ := accessible_fan hc hD
  refine ⟨hpt, fun {Z} f ↦ (hdet f).trans ?_⟩
  constructor
  · intro h
    exact ⟨by simpa [c, proj] using h ⟨true⟩, by simpa [c, proj] using h ⟨false⟩⟩
  · rintro ⟨h1, h2⟩ ⟨b⟩
    cases b
    · simpa [c, proj] using h2
    · simpa [c, proj] using h1

/-- **The tower case of HTT Proposition 5.4.7.3**, ambient universe. The limit of a tower of
categorical fibrations between accessible ∞-categories with accessible transition functors is
accessible, and accessible functors into it are detected by the projections. The strict limit is
categorically equivalent to the Joyal homotopy equalizer `towerHomotopyEqualizer F`, a pullback
along the categorical fibration `Fun(J, P) ⟶ P × P` with `P = ∏ₙ Fₙ`. -/
private theorem accessible_tower {F : ℕᵒᵖ ⥤ SSet.{max (u + 1) w}} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ n, IsAccessibleQuasicategory.{u, max (u + 1) w} (F.obj (op n)))
    (hfib : ∀ n, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hmor : ∀ n, IsAccessibleFunctorInAmbient.{u, w} (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} c.pt ∧
      ∀ {Z : SSet.{max (u + 1) w}}, IsAccessibleQuasicategory.{u, max (u + 1) w} Z →
        ∀ h : Z ⟶ c.pt, IsAccessibleFunctorInAmbient.{u, w} h ↔
          ∀ n, IsAccessibleFunctorInAmbient.{u, w} (h ≫ c.π.app (op n)) := by
  have hq : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hF n).quasicategory'
  -- Step 1: the product `P = ∏ₙ Fₙ`.
  have : Small.{u} (ULift.{max (u + 1) w} ℕ) := small_ulift_nat
  let πP (n : ℕ) : AmbientTower.towerProduct F ⟶ F.obj (op n) :=
    Pi.π (fun m : ULift.{max (u + 1) w} ℕ ↦ F.obj (op m.down)) ⟨n⟩
  have hP : IsAccessibleQuasicategory.{u, max (u + 1) w} (AmbientTower.towerProduct F) :=
    AccessibleProducts.isAccessibleQuasicategory_pi_ambient.{u, w} fun n ↦ hF n.down
  have hP_det {Z : SSet.{max (u + 1) w}} (g : Z ⟶ AmbientTower.towerProduct F) :
      IsAccessibleFunctorInAmbient.{u, w} g ↔
        ∀ n : ℕ, IsAccessibleFunctorInAmbient.{u, w} (g ≫ πP n) :=
    (inAmbient_pi_iff g).trans ⟨fun h n ↦ h ⟨n⟩, fun h ⟨n⟩ ↦ h n⟩
  have hP_proj (n : ℕ) : IsAccessibleFunctorInAmbient.{u, w} (πP n) := by
    simpa using (hP_det (𝟙 _)).1 (inAmbient_id _) n
  -- Step 2: `P ⊗ P`, `Fun(J, P)` and the two maps of the homotopy equalizer.
  obtain ⟨hPP, hPP_det⟩ := accessible_tensor hP hP
  let : (AmbientTower.towerProduct F).Quasicategory := hP.quasicategory'
  have : FunctorToTypes.Small.{u} SSet.coherentIso.{max (u + 1) w} := small_coherentIso_ambient
  have hJP : IsAccessibleQuasicategory.{u, max (u + 1) w}
      ((ihom SSet.coherentIso.{max (u + 1) w}).obj (AmbientTower.towerProduct F)) :=
    isAccessibleQuasicategory_ihom hP
  have hShift : IsAccessibleFunctorInAmbient.{u, w} (AmbientTower.towerShift F) := by
    refine (hP_det (AmbientTower.towerShift F)).2 fun n ↦ ?_
    simp only [πP, AmbientTower.towerShift, Pi.lift_comp_π]
    exact inAmbient_comp (hP_proj (n + 1)) (hmor n)
  have hDiag : IsAccessibleFunctorInAmbient.{u, w} (AmbientTower.towerDiagShift F) := by
    refine (hPP_det (AmbientTower.towerDiagShift F)).2 ⟨?_, ?_⟩
    · rw [AmbientTower.towerDiagShift, lift_fst]; exact inAmbient_id _
    · rw [AmbientTower.towerDiagShift, lift_snd]; exact hShift
  have hEval : IsAccessibleFunctorInAmbient.{u, w} (AmbientTower.towerCoherentEval F) := by
    refine (hPP_det (AmbientTower.towerCoherentEval F)).2 ⟨?_, ?_⟩
    · rw [AmbientTower.towerCoherentEval, lift_fst]; exact inAmbient_evalAtVertex hP _
    · rw [AmbientTower.towerCoherentEval, lift_snd]; exact inAmbient_evalAtVertex hP _
  -- Step 3: the homotopy equalizer, a pullback along a categorical fibration.
  have hEvalFib : categoricalFibrations (AmbientTower.towerCoherentEval F) :=
    AmbientTower.categoricalFibrations_towerCoherentEval F
  obtain ⟨hE, hEfst, -, hE_det⟩ := accessible_pullback (IsPullback.of_hasPullback _ _) hEvalFib
    hP hJP hPP hDiag hEval
  let : (AmbientTower.towerHomotopyEqualizer F).Quasicategory := hE.quasicategory'
  -- Step 4: the strict limit is a quasicategory, equivalent to the homotopy equalizer.
  have hu : categoricalEquivalences (AmbientTower.towerToHomotopyEqualizer F) :=
    AmbientTower.exists_categoricalEquivalence_towerLimit_homotopyEqualizer F hfib
  have hLimQ : (limit F).Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    let liftStep (m : ℕ) (w : (Δ[n + 2] : SSet.{max (u + 1) w}) ⟶ F.obj (op m))
        (hw : (horn (n + 2) i).ι ≫ w = σ ≫ limit.π F (op m)) :
        { w' : (Δ[n + 2] : SSet.{max (u + 1) w}) ⟶ F.obj (op (m + 1)) //
          (horn (n + 2) i).ι ≫ w' = σ ≫ limit.π F (op (m + 1)) ∧
          w' ≫ F.map (homOfLE (Nat.le_succ m)).op = w } := by
      have sq : CommSq (σ ≫ limit.π F (op (m + 1))) (horn (n + 2) i).ι
          (F.map (homOfLE (Nat.le_succ m)).op) w :=
        ⟨by rw [hw, Category.assoc, limit.w]⟩
      have : HasLiftingProperty (horn (n + 2) i).ι (F.map (homOfLE (Nat.le_succ m)).op) :=
        hfib m (horn (n + 2) i).ι
          ⟨inferInstance, (SSet.innerAnodyneExtensions.horn_ι hi0 hin).categoricalEquivalence⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    obtain ⟨w₀, hw₀⟩ := (hq 0).hornFilling hi0 hin (σ ≫ limit.π F (op 0))
    let seq : ∀ m : ℕ, { w : (Δ[n + 2] : SSet.{max (u + 1) w}) ⟶ F.obj (op m) //
        (horn (n + 2) i).ι ≫ w = σ ≫ limit.π F (op m) } :=
      Nat.rec ⟨w₀, hw₀.symm⟩ fun m w ↦
        ⟨(liftStep m w.val w.property).val, (liftStep m w.val w.property).property.1⟩
    have hseq_step (m : ℕ) :
        (seq (m + 1)).val ≫ F.map (homOfLE (Nat.le_succ m)).op = (seq m).val :=
      (liftStep m (seq m).val (seq m).property).property.2
    have hseq_nat : ∀ {a b : ℕ} (hab : a ≤ b),
        (seq b).val ≫ F.map (homOfLE hab).op = (seq a).val := by
      intro a b hab
      induction hab with
      | refl => rw [show (homOfLE (le_refl a)).op = 𝟙 (op a) from rfl, F.map_id, Category.comp_id]
      | @step k hak ih =>
        have hfac : homOfLE (Nat.le_succ_of_le hak) = homOfLE hak ≫ homOfLE (Nat.le_succ k) := rfl
        rw [hfac, op_comp, F.map_comp, ← Category.assoc, hseq_step k, ih]
    let τ : (Δ[n + 2] : SSet.{max (u + 1) w}) ⟶ limit F := limit.lift F
      { pt := Δ[n + 2]
        π :=
          { app := fun ⟨m⟩ ↦ (seq m).val
            naturality := fun ⟨a⟩ ⟨b⟩ φ ↦ by
              simp only [Functor.const_obj_map]
              exact (Category.id_comp _).trans (hseq_nat (leOfHom φ.unop)).symm } }
    refine ⟨τ, ?_⟩
    apply limit.hom_ext; intro ⟨m⟩
    rw [Category.assoc, limit.lift_π]
    exact (seq m).property.symm
  let : (limit F).Quasicategory := hLimQ
  obtain ⟨r, hur, hru⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hu
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2
      ⟨AmbientTower.towerToHomotopyEqualizer F, hru, hur⟩
  have hLimAcc : IsAccessibleQuasicategory.{u, max (u + 1) w} (limit F) :=
    hE.of_categoricalEquivalences hr
  -- Step 5: transport along `c.pt ≅ limit F`.
  let eLim : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
  let : c.pt.Quasicategory := quasicategory_of_iso_ambient eLim
  refine ⟨hLimAcc.of_categoricalEquivalences (categoricalEquivalences.of_isIso eLim.inv),
    fun {Z} hZ h ↦ ?_⟩
  let u' := AmbientTower.towerToHomotopyEqualizer F
  rw [inAmbient_iff_comp_of_categoricalEquivalence eLim.hom (categoricalEquivalences.of_isIso _) h,
    inAmbient_iff_comp_of_categoricalEquivalence u' hu (h ≫ eLim.hom), hE_det hZ]
  have hFst : (h ≫ eLim.hom ≫ u') ≫
      pullback.fst (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F) =
      h ≫ eLim.hom ≫ Pi.lift (fun n : ULift.{max (u + 1) w} ℕ ↦ limit.π F (op n.down)) := by
    rw [Category.assoc, Category.assoc, show u' ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _]
  have hSnd : (h ≫ eLim.hom ≫ u') ≫
      pullback.snd (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F) =
      ((h ≫ eLim.hom ≫ u') ≫
        pullback.fst (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F)) ≫
        curry (snd SSet.coherentIso.{max (u + 1) w} (AmbientTower.towerProduct F)) := by
    rw [hFst, Category.assoc, Category.assoc, Category.assoc,
      show u' ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _]
    simp only [Category.assoc]
  have hAnd : (IsAccessibleFunctorInAmbient.{u, w}
        (((h ≫ eLim.hom) ≫ u') ≫
          pullback.fst (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F)) ∧
      IsAccessibleFunctorInAmbient.{u, w}
        (((h ≫ eLim.hom) ≫ u') ≫
          pullback.snd (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F))) ↔
      IsAccessibleFunctorInAmbient.{u, w}
        ((h ≫ eLim.hom ≫ u') ≫
          pullback.fst (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F)) := by
    rw [Category.assoc h eLim.hom u', hSnd]
    exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, inAmbient_comp h1 (inAmbient_constDiagram hP)⟩⟩
  rw [hAnd, hFst, hP_det]
  refine forall_congr' fun n ↦ ?_
  have hπ : eLim.hom ≫ limit.π F (op n) = c.π.app (op n) :=
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit F) (op n)
  simp only [πP, Category.assoc, Pi.lift_comp_π]
  rw [hπ]

/-! ### The subcategory of accessible ∞-categories -/

/-- **HTT Remark 5.4.7.13, second example, at the ambient universe.** The accessible
∞-categories in `SSet.{max (u + 1) w}` (at smallness universe `u`) and the accessible functors
between them form a replete subcategory of `Ĉat∞` satisfying conditions (a)–(c) of HTT
Proposition 5.4.7.11. A morphism is a functor into a quasicategory preserving small `κ`-filtered
colimits for some small regular `κ`. -/
def ambientAccessibleCatSubcategory : LimitClosedCatSubcategory.{u, max (u + 1) w} where
  Obj X := IsAccessibleQuasicategory.{u, max (u + 1) w} X
  Mor {_ Y} f := Y.Quasicategory ∧ IsAccessibleFunctorInAmbient.{u, w} f
  quasicategory_of_obj hX := hX.quasicategory'
  mor_id hX := ⟨hX.quasicategory', inAmbient_id _⟩
  mor_comp hf hg := ⟨hg.1, inAmbient_comp hf.2 hg.2⟩
  obj_of_categoricalEquivalence f hX hY hf := by
    let := hX.quasicategory'
    exact hX.of_categoricalEquivalences hf
  mor_of_categoricalEquivalence f hX hY hf := by
    let := hX.quasicategory'
    let := hY.quasicategory'
    exact ⟨inferInstance, inAmbient_of_categoricalEquivalence hf⟩
  mor_congr h hf := by
    let := hf.1
    exact ⟨hf.1, inAmbient_of_areHomotopic ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h)
      hf.2⟩
  product hc hD := by
    obtain ⟨hpt, hdet⟩ := accessible_fan hc hD
    have hproj := (hdet (𝟙 _)).1 (inAmbient_id _)
    simp only [Category.id_comp] at hproj
    exact ⟨hpt, fun i ↦ ⟨(hD i).quasicategory', hproj i⟩, fun hZ f ↦
      ⟨fun hf i ↦ ⟨(hD i).quasicategory', (hdet f).1 hf.2 i⟩,
        fun hf ↦ ⟨hpt.quasicategory', (hdet f).2 fun i ↦ (hf i).2⟩⟩⟩
  pullback sq hg hA hB hQ hf hgM := by
    obtain ⟨hP, hfst, hsnd, hdet⟩ := accessible_pullback sq hg hA hB hQ hf.2 hgM.2
    exact ⟨hP, ⟨hA.quasicategory', hfst⟩, ⟨hB.quasicategory', hsnd⟩, fun hZ h ↦
      ⟨fun hh ↦ ⟨⟨hA.quasicategory', ((hdet hZ h).1 hh.2).1⟩,
          ⟨hB.quasicategory', ((hdet hZ h).1 hh.2).2⟩⟩,
        fun hh ↦ ⟨hP.quasicategory', (hdet hZ h).2 ⟨hh.1.2, hh.2.2⟩⟩⟩⟩
  tower hc hF hfib hmor := by
    obtain ⟨hpt, hdet⟩ := accessible_tower hc hF hfib fun n ↦ (hmor n).2
    have hproj := (hdet hpt (𝟙 _)).1 (inAmbient_id _)
    simp only [Category.id_comp] at hproj
    exact ⟨hpt, fun n ↦ ⟨(hF n).quasicategory', hproj n⟩, fun hZ h ↦
      ⟨fun hh n ↦ ⟨(hF n).quasicategory', (hdet hZ h).1 hh.2 n⟩,
        fun hh ↦ ⟨hpt.quasicategory', (hdet hZ h).2 fun n ↦ (hh n).2⟩⟩⟩
  obj_arrow hX := by
    let := hX.quasicategory'
    have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{max (u + 1) w}) :=
      small_stdSimplex_one_ambient
    exact isAccessibleQuasicategory_ihom hX
  mor_arrow_iff {_ Y} hX hY f := by
    let := hY.quasicategory'
    constructor
    · intro hf v
      exact ⟨inferInstance, (inAmbient_arrow_iff hY f).1 hf.2 v⟩
    · intro hf
      let : ((ihom (Δ[1] : SSet.{max (u + 1) w})).obj Y).Quasicategory :=
        functorSimplicialSet_quasicategory (Δ[1] : SSet.{max (u + 1) w}) Y
      exact ⟨inferInstance, (inAmbient_arrow_iff hY f).2 fun v ↦ (hf v).2⟩

/-! ### HTT Corollary 5.4.7.17 -/

private theorem yonedaEquiv_symm_eq_const_ambient {X : SSet.{v}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm x = (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

/-- **HTT Corollary 5.4.7.17** (printed p. 456), coCartesian case, for simplicial sets in
`SSet.{max (u + 1) w}`. Let `p : X ⟶ S` be a coCartesian fibration with (1) `S` `u`-small,
(2) every fiber `X_s` accessible (as in `AccessibleSectionCategories`, the fiber is the section
space `vertexSections p s`, canonically isomorphic to the strict fiber), and (3) every functor
associated to an edge of `S` accessible.
Then `Map_S(S, X)` is accessible, and a functor from an accessible ∞-category into `Map_S(S, X)` is
accessible if and only if all of its evaluations at vertices of `S` are. -/
theorem ambientAccessibleSections {X S : SSet.{max (u + 1) w}} (p : X ⟶ S)
    (hS : FunctorToTypes.Small.{u} S) (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, IsAccessibleQuasicategory.{u, max (u + 1) w} (vertexSections p s))
    (hF : ∀ (e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        IsAccessibleFunctorInAmbient.{u, w} F) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} (sectionSpace p (𝟙 S)) ∧
      ∀ {Z : SSet.{max (u + 1) w}}, IsAccessibleQuasicategory.{u, max (u + 1) w} Z →
        ∀ f : Z ⟶ sectionSpace p (𝟙 S), IsAccessibleFunctorInAmbient.{u, w} f ↔
          ∀ s : S _⦋0⦌, IsAccessibleFunctorInAmbient.{u, w}
            (f ≫ sectionVertexEvaluation p (𝟙 S) s) := by
  let C := ambientAccessibleCatSubcategory.{u, w}
  have hlc : IsLocallyCocartesianFibration p :=
    ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1, fun e ↦
      (isCocartesianFibration_iff_shared _).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
          (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).1 hp))⟩
  have hfib' : ∀ s, C.Obj (vertexSections p s) := hfib
  have hF' : ∀ (e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F → C.Mor F := by
    intro e F hFa
    have hq := hlc.isCocartesianFibration_pullback e
    let : InnerFibration (pullback.snd p e) :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
    exact ⟨SSet.quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _), hF e F hFa⟩
  have hedge : ∀ σ : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S, C.SectionsIn p σ :=
    fun σ ↦ C.sectionsIn_edge hlc hfib' hF' σ
  have : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n) := hS
  obtain ⟨hObj, hdet⟩ := LimitClosedCatSubcategory.sectionsIn_of_edges
    hp.categoricalFibrations_of_arbitrary_base hfib' hedge S (𝟙 S)
  refine ⟨hObj, fun {Z} hZ f ↦ ?_⟩
  have h := hdet hZ f
  refine ⟨fun hf ↦ fun s ↦ ((h.1 ⟨hObj.quasicategory', hf⟩) s).2, fun hf ↦ (h.2 fun s ↦ ?_).2⟩
  exact ⟨(C.obj_sectionSpace_vertex hfib' _).quasicategory', hf s⟩

/-- **HTT Corollary 5.4.7.17 at the universe `SSet.{max (u + 1) w}`**: the hypothesis
`AmbientAccessibleSectionsStatement` of `SectionPresentabilityAmbient` holds. -/
theorem ambientAccessibleSectionsStatement : AmbientAccessibleSectionsStatement.{u, w} := by
  intro X S p hS hp hfib hF
  refine (ambientAccessibleSections p hS hp (fun s ↦ ?_) hF).1
  change IsAccessibleQuasicategory.{u, max (u + 1) w} (sectionSpace p (yonedaEquiv.symm s))
  rw [yonedaEquiv_symm_eq_const_ambient]
  exact ambientAccessibleCatSubcategory.{u, w}.obj_of_iso (pointSectionSpaceIso p _).symm (hfib s)

/-! ### HTT Proposition 5.5.3.17 and HTT Theorem 5.5.3.18 -/

/-- **HTT Proposition 5.5.3.17 at the universe of `Pr^R`.** For a presentable fibration
`p : X ⟶ S` over a `u`-small simplicial set in `SSet.{u + 2}`, the ∞-category of sections is
presentable, and the presentable sections are characterized as in
`SectionPresentability`. -/
theorem sectionPresentability : SectionPresentability.{u} :=
  sectionPresentability_of_ambientAccessibleSections ambientAccessibleSectionsStatement.{u, u + 2}

/-- **HTT Theorem 5.5.3.18, closure form**, from HTT Proposition 5.5.3.3(1): a small limit cone
in `Ĉat∞` over a diagram in `Pr^R` lies in `Pr^R`, together with the factorization property of
`prR_isClosedUnderSmallLimitDiagrams`. -/
theorem prR_isClosedUnderSmallLimitDiagrams_of_presentableFibrationClassification
    (h3 : PresentableFibrationClassification.{u}) :
    IsClosedUnderSmallLimitDiagrams prR.{u} :=
  prR_isClosedUnderSmallLimitDiagrams h3 sectionPresentability

/-- **HTT Theorem 5.5.3.18 from HTT Proposition 5.5.3.3(1).** `Pr^R` admits small limits and
the inclusion `Pr^R ⊆ Ĉat∞` preserves them. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits_of_presentableFibrationClassification
    (h3 : PresentableFibrationClassification.{u}) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      HigherToposTheory.PreservesSmallLimits.{u, u + 2} prR.{u}.ι :=
  prR_admitsSmallLimits_and_preservesSmallLimits h3 sectionPresentability

end

end HigherToposTheory
