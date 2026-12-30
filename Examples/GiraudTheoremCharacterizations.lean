module

import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.GiraudTheoremCharacterizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ZeroTopoiLocales

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.DisjointCoproductPullback (HasDisjointCoproducts upperLeftCorner)
open HigherToposTheory.ElementaryToposCartesianClosed
open LeanFormalizations.Quasicategories (IsInitial quasicategory_ulift_iff)
open scoped MonoidalCategory Simplicial

/-! Consequences of HTT Theorem 6.1.0.6.

* Presheaves on `Δ[1]`, in the ambient universe `2`, form an ∞-topos by the criterion of HTT Remark
  6.1.3.11. No localization is given. The literal form of the theorem in this universe then gives a
  small ∞-category `C₀` with the lift of `Ind_κ(C₀)` equivalent to them.
* The nerve `X` of the poset `{⊥ < ⊤}` is presentable and its small colimits are universal, but it
  is not an ∞-topos: `⊤ ⊔ ⊤ = ⊤`, while `⊤ ⊓ ⊤ = ⊤` is not initial. By the criterion, Cartesian
  transformations in `X` are not stable under pushouts. So condition (2) of HTT Proposition 6.1.3.10
  does not follow from condition (1).
* A slice of spaces satisfies the Giraud axioms, and the literal form of the theorem gives a small
  ∞-category `C₀` with `Ind_κ(C₀)` equivalent to it. -/

namespace HigherToposTheory.Examples.GiraudTheoremCharacterizations

noncomputable section

/-! ### Presheaves -/

private abbrev P : SSet.{2} := PresheafAmbient.presheaves.{0, 2} Δ[1]

private instance : P.Quasicategory :=
  (quasicategory_ulift_iff (printedPresheaves Δ[1])).2 (functorSimplicialSet_quasicategory _ _)

private theorem isInfinityTopos_P : IsInfinityTopos.{0, 2} P :=
  (IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts.{0, 2}
    (isPresentableQuasicategory_printedPresheaves_ulift Δ[1])).2
    ⟨presheaves_hasSmallUniversalColimits.{0, 2} Δ[1], presheaves_hasCartesianArrowPushouts.{0, 2} _⟩

example : ∃ κ : Cardinal.{0}, κ.IsRegular ∧ ∃ (C₀ : SSet.{0}) (_ : C₀.Quasicategory)
    (e : (SSet.uliftFunctor.{2, 1}).obj (indObjects C₀ κ : SSet.{1}) ⟶ P),
      SSet.categoricalEquivalences e := by
  obtain ⟨⟨hA, -⟩, -⟩ :=
    (isInfinityTopos_tfae_isIndPresentableQuasicategory.{0, 2}.out 1 2).1 isInfinityTopos_P
  exact hA

/-! ### The poset `{⊥ < ⊤}` -/

private abbrev A : Type 1 := ULift.{1} Bool

private abbrev X : SSet.{1} := nerve A

private theorem presentable : IsPresentableQuasicategory.{0, 1} X :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

private theorem isLocale : IsLocale A := isLocale_iff_sSup_inf_eq.2 fun s a ↦ by
  obtain rfl | rfl : a = ⊥ ∨ a = ⊤ := by
    obtain ⟨_ | _⟩ := a
    exacts [Or.inl rfl, Or.inr rfl]
  · simp only [inf_bot_eq, sSup_eq_bot, Set.mem_image]
    rintro _ ⟨_, _, rfl⟩
    rfl
  · simp only [inf_top_eq, Set.image_id']

private theorem universal : HasSmallUniversalColimits.{1, 0} X :=
  (isLocallyCartesianClosed_nerve_iff_isLocale.2 isLocale).hasSmallUniversalColimits

/-- The square with `⊥` in the upper left corner and `⊤` in the other three corners. -/
private def square : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ X :=
  squareIsoNerve.hom ≫ nerveMap (Monotone.functor
    (f := fun p : SquarePoset.{1} ↦ if p.down = (0, 0) then (⊥ : A) else ⊤) fun p q h ↦ by
      by_cases hq : q.down = (0, 0)
      · have hp : p.down = (0, 0) := le_antisymm (hq ▸ h) bot_le
        simp [hp, hq]
      · simp [hq])

private theorem square_corner (i j : Fin 2) :
    squareCorner square i j = if (i, j) = (0, 0) then ⊥ else ⊤ :=
  rfl

private theorem not_hasDisjointCoproducts : ¬ HasDisjointCoproducts X := by
  intro h
  have hCorner : upperLeftCorner square = nerveEquiv.symm (⊥ : A) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    change squareCorner square _ _ = ⊥
    exact square_corner 0 0
  have hInit : IsInitial X (upperLeftCorner square) := hCorner ▸
    (isInitial_nerve_iff_nonempty_isInitial (⊥ : A)).2 ⟨Limits.IsInitial.ofUniqueHom
      (fun _ ↦ homOfLE bot_le) fun _ _ ↦ Subsingleton.elim _ _⟩
  have hPush : IsPushoutSquare square := by
    rw [isPushoutSquare_nerve_iff]
    simp [square_corner]
  have hPull := (isPullbackSquare_nerve_iff square).1 (h square hInit hPush)
  simp only [square_corner, Prod.mk.injEq, one_ne_zero, and_true, true_and,
    ite_true, ite_false, Set.pair_eq_singleton] at hPull
  exact bot_ne_top (hPull.unique isGLB_singleton)

private theorem not_isInfinityTopos : ¬ IsInfinityTopos.{0, 1} X :=
  fun h ↦ not_hasDisjointCoproducts h.hasDisjointCoproducts

/-- `X` satisfies condition (1) of HTT Proposition 6.1.3.10 and not condition (2). -/
example : HasSmallUniversalColimits.{1, 0} X ∧ ¬ HasCartesianArrowPushouts X :=
  ⟨universal, fun h ↦ not_isInfinityTopos
    ((IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts.{0, 1}
      presentable).2 ⟨universal, h⟩)⟩

/-! ### Slices of spaces -/

/-- A slice of spaces is `Ind_κ(C₀)` for a small `C₀`, and it satisfies the other Giraud axioms. -/
example (y : spaces.{0} _⦋0⦌) :
    let S := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    (∃ κ : Cardinal.{0}, κ.IsRegular ∧ ∃ (C₀ : SSet.{0}) (_ : C₀.Quasicategory)
      (e : (indObjects C₀ κ : SSet.{1}) ⟶ S), SSet.categoricalEquivalences e) ∧
      HasSmallUniversalColimits.{1, 0} S ∧ HasDisjointCoproducts S := by
  intro S
  have hS : IsInfinityTopos.{0, 1} S :=
    isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces y
  let : S.Quasicategory := hS.quasicategory_ambient
  obtain ⟨⟨hA, -⟩, hU, hD, -⟩ := (isInfinityTopos_tfae_isIndAccessible.out 1 3).1 hS
  exact ⟨hA, hU, hD⟩

end

end HigherToposTheory.Examples.GiraudTheoremCharacterizations
