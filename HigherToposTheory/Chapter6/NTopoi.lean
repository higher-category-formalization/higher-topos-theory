module

public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# `n`-topoi

Let `0 ≤ n < ∞`. An `n`-topos is an accessible left exact localization of the ∞-category
`𝒫_{≤n-1}(C)` of `(n-1)`-truncated presheaves on a small ∞-category `C`. This is
[HTT Definition 6.4.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657).

If `Y` is an ∞-topos, then `τ≤n-1 Y` is an `n`-topos. This is the implication (2) ⇒ (3) of
[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658). If `X` is an
`n`-topos and `m ≤ n`, then `τ≤m-1 X` is an `m`-topos. This is
[HTT Proposition 6.4.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672).

The source deduces the proposition from the implication (3) ⇒ (2) of the theorem. We do not use that
implication. Instead we restrict a localization `L ⊣ R` to the truncated objects: `L` and `R` are
both left exact, so they preserve truncated objects, and truncated presheaves are closed under
filtered colimits, so the restriction is still accessible.

## Main results

- `IsNTopos`: the definition.
- `IsNTopos.of_categoricalEquivalences`: being an `n`-topos is invariant under equivalences.
- `isNTopos_zero_iff_isLiteralZeroTopos`: for `n = 0` this is the notion of
  [HTT §6.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660).
- `IsInfinityTopos.isNTopos_truncatedObjects` and `IsInfinityTopos.isNTopos_of_equivalence`:
  Theorem 6.4.1.5, (2) ⇒ (3).
- `IsNTopos.truncatedObjects_of_le`: Proposition 6.4.5.4 for finite `n`.
- `IsNTopos.exists_isNCategory`: an `n`-topos is equivalent to an `n`-category.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

-- The universe of the site is independent of the ambient universe, as in `IsInfinityTopos`.
set_option linter.checkUnivs false in
/-- **`n`-topoi** (HTT Definition 6.4.1.1). An ∞-category `X` is an `n`-topos if there is a small
∞-category `C` and a left exact localization `L : 𝒫_{≤n-1}(C) ⟶ X`, with fully faithful right
adjoint `R`, such that `L ≫ R` preserves `κ`-filtered colimits for some small regular cardinal `κ`.
The presheaves and the smallness convention are those of `IsInfinityTopos`. -/
@[expose] def IsNTopos (n : ℕ) (X : SSet.{max (u + 1) v}) : Prop :=
  ∃ C : SSet.{u}, C.Quasicategory ∧
    ∃ (L : (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
      (R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ

/-! ### Left exact accessible localizations -/

section Localization

variable {P Q X Y : SSet.{w}} {κ : Cardinal.{u}}

/-- `L : P ⟶ X` is a left exact localization with right adjoint `R`, and is `κ`-accessible. -/
private structure IsTopLoc (L : P ⟶ X) (R : X ⟶ P) (κ : Cardinal.{u}) : Prop where
  adj : IsQuasicategoryLeftAdjoint L R
  ff : SimplicialMap.IsFullyFaithful R
  lex : IsLeftExact L
  cont : IsKappaContinuousOfSize (L ≫ R) κ

private theorem exists_homotopyInverse' {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ s : B ⟶ A, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 A) ∧
      AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{w}} {e : A ⟶ B}
    (he : categoricalEquivalences e) : SimplicialMap.IsFullyFaithful e :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1

private theorem isLeftExact_of_categoricalEquivalences {A B : SSet.{w}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) : IsLeftExact e := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
      (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

/-- Composition of a localization with an equivalence of its target. -/
private theorem IsTopLoc.comp_equivalence {L : P ⟶ X} {R : X ⟶ P} (h : IsTopLoc L R κ)
    [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e) :
    ∃ (L' : P ⟶ Y) (R' : Y ⟶ P), IsTopLoc L' R' κ := by
  have : P.Quasicategory := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' he
  refine ⟨L ≫ e, s ≫ R, isQuasicategoryLeftAdjoint_comp _ _ _ _ h.adj
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂),
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_of_categoricalEquivalences hs) h.ff,
    IsKappaLeftExact.comp h.lex (isLeftExact_of_categoricalEquivalences he),
    h.cont.1, h.cont.2, h.cont.3, h.cont.exists_colimit, fun hK c hc ↦ ?_⟩
  have hh : AreHomotopic ((L ≫ e) ≫ s ≫ R) (L ≫ R) := by
    have h' := (h₁.comp_left L).comp_right R
    simpa only [Category.assoc, Category.comp_id] using h'
  exact (isColimitDiagram_comp_iff_of_areHomotopic hh c).2 (h.cont.preserves_colimit hK c hc)

private theorem comp_assoc₅ {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁)
    (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) :
    ((a ≫ b) ≫ c ≫ d) ≫ e = a ≫ (b ≫ c) ≫ d ≫ e := by
  simp only [Category.assoc]

/-- Transport of a localization along an isomorphism of its source. -/
private theorem IsTopLoc.of_iso {L : P ⟶ X} {R : X ⟶ P} (h : IsTopLoc L R κ) (e : Q ≅ P) :
    IsTopLoc (e.hom ≫ L) (R ≫ e.inv) κ := by
  have : P.Quasicategory := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  have : Q.Quasicategory := by
    let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
    exact SSet.quasicategory_of_innerFibration e.hom
  have hi := SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv
  refine ⟨IsQuasicategoryLeftAdjoint.of_endpointIso h.adj e (Iso.refl X) (Category.comp_id _).symm
    (by simp), SimplicialMap.IsFullyFaithful.comp h.ff
      (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)),
    IsKappaLeftExact.comp
      (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)) h.lex,
    inferInstance, inferInstance, h.cont.3, fun {K} _ hK d ↦ ?_, fun {K} _ hK c hc ↦ ?_⟩
  · obtain ⟨c, hc, hcolim⟩ := h.cont.exists_colimit hK (d ≫ e.hom)
    exact ⟨c ≫ e.inv, by rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id],
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hi c).2 hcolim⟩
  · have h' := h.cont.preserves_colimit hK (c ≫ e.hom)
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso e.hom) c).2 hc)
    exact (congrArg (IsColimitDiagram (K := K)) (comp_assoc₅ c e.hom L R e.inv)).mp
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence hi _).2 h')

/-- The target of a left exact localization has finite limits if the source does. -/
private theorem IsTopLoc.admitsFiniteColimits_op {L : P ⟶ X} {R : X ⟶ P} (h : IsTopLoc L R κ)
    (hP : AdmitsFiniteColimits P.op) : AdmitsFiniteColimits X.op := by
  have : P.Quasicategory := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := h.adj.exists_isLimitDiagram_of_leftExact h.ff h.lex p
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K _)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- **Restriction of a localization to `k`-truncated objects.** -/
private theorem IsTopLoc.restrict {L : P ⟶ X} {R : X ⟶ P} (h : IsTopLoc L R κ)
    (hP : AdmitsFiniteColimits P.op) (k : ℤ)
    (hk : TruncatedClosedUnderFilteredColimits.{u} P k κ) :
    ∃ (L' : (truncatedObjects k P).toSSet ⟶ (truncatedObjects k X).toSSet)
      (R' : (truncatedObjects k X).toSSet ⟶ (truncatedObjects k P).toSSet), IsTopLoc L' R' κ := by
  obtain ⟨hLk, hRk, hadj, hff, hlex⟩ :=
    h.adj.restrict_truncatedObjects h.ff h.lex hP (h.admitsFiniteColimits_op hP) k
  have hLR (x : P _⦋0⦌) (hx : IsTruncatedObject k x) :
      IsTruncatedObject k ((L ≫ R).app (op ⦋0⦌) x) := hRk _ (hLk x hx)
  have e : truncatedObjectsMap L k hLk ≫ truncatedObjectsMap R k hRk =
      truncatedObjectsMap (L ≫ R) k hLR := by
    apply (cancel_mono (truncatedObjects k P).ι).1
    simp only [Category.assoc, truncatedObjectsMap_ι, truncatedObjectsMap_ι_assoc]
  exact ⟨_, _, hadj, hff, hlex, e ▸ h.cont.restrict_truncatedObjects hk hLR⟩

end Localization

private theorem isNTopos_iff {n : ℕ} {X : SSet.{max (u + 1) v}} :
    IsNTopos.{u, v} n X ↔ ∃ C : SSet.{u}, C.Quasicategory ∧
      ∃ (L : (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
        (R : _) (κ : Cardinal.{u}), IsTopLoc L R κ :=
  ⟨fun ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩ ↦ ⟨C, hC, L, R, κ, h₁, h₂, h₃, h₄⟩,
    fun ⟨C, hC, L, R, κ, h₁, h₂, h₃, h₄⟩ ↦ ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩⟩

/-! ### First properties -/

section Properties

variable {n : ℕ} {X Y : SSet.{max (u + 1) v}}

/-- An `n`-topos is an ∞-category. -/
theorem IsNTopos.quasicategory (h : IsNTopos.{u, v} n X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := h
  exact h.2.1

/-- **Invariance.** An ∞-category which is equivalent to an `n`-topos is an `n`-topos. -/
theorem IsNTopos.of_categoricalEquivalences [Y.Quasicategory] (h : IsNTopos.{u, v} n X)
    {e : X ⟶ Y} (he : categoricalEquivalences e) : IsNTopos.{u, v} n Y := by
  obtain ⟨C, hC, _, _, κ, h⟩ := isNTopos_iff.1 h
  obtain ⟨L, R, h'⟩ := h.comp_equivalence he
  exact isNTopos_iff.2 ⟨C, hC, L, R, κ, h'⟩

/-- Equivalent ∞-categories are `n`-topoi together. -/
theorem isNTopos_iff_of_categoricalEquivalences [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y}
    (he : categoricalEquivalences e) : IsNTopos.{u, v} n X ↔ IsNTopos.{u, v} n Y := by
  obtain ⟨s, hs, -⟩ := exists_homotopyInverse' he
  exact ⟨fun h ↦ h.of_categoricalEquivalences he, fun h ↦ h.of_categoricalEquivalences hs⟩

/-- An `n`-topos has finite limits. -/
theorem IsNTopos.admitsFiniteColimits_op (h : IsNTopos.{u, v} n X) :
    AdmitsFiniteColimits X.op := by
  obtain ⟨C, _, _, _, _, h⟩ := isNTopos_iff.1 h
  exact h.admitsFiniteColimits_op (admitsFiniteColimits_op_truncatedObjects
    (PresheafAmbient.admitsFiniteColimits_op_presheaves C) _)

/-- **Every object of an `n`-topos is `(n-1)`-truncated.** -/
theorem IsNTopos.isTruncatedObject (h : IsNTopos.{u, v} n X) (x : X _⦋0⦌) :
    IsTruncatedObject ((n : ℤ) - 1) x := by
  obtain ⟨C, _, L, R, κ, h⟩ := isNTopos_iff.1 h
  have := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  have hff :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap R).1
      h.ff
  intro y
  -- The mapping spaces of `X` are those of the images under the fully faithful functor `R`.
  have hR : IsTruncatedObject ((n : ℤ) - 1) (R.app (op ⦋0⦌) x) :=
    .of_fullSubcategory (isTruncatedObject_val _)
  have h₁ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso y x).hom) ((n : ℤ) - 1)
  have h₂ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (hff y x)) ((n : ℤ) - 1)
  have h₃ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (rightMappingSpaceIso (R.app (op ⦋0⦌) y) (R.app (op ⦋0⦌) x)).hom) ((n : ℤ) - 1)
  exact (h₁.trans (h₂.trans h₃.symm)).2 (hR _)

/-- **An `n`-topos is equivalent to an `n`-category.** -/
theorem IsNTopos.exists_isNCategory (h : IsNTopos.{u, v} n X) :
    ∃ (D : SSet.{max (u + 1) v}) (f : D ⟶ X),
      IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f := by
  have := h.quasicategory
  have hn : (-1 : ℤ) ≤ n := by omega
  exact ((tfae_categoricalEquivalence_isNCategory hn).out 3 2).1 fun x y ↦ h.isTruncatedObject y x

/-! ### Truncated objects of topoi -/

/-- **HTT Theorem 6.4.1.5, (2) ⇒ (3).** If `Y` is an ∞-topos, then `τ≤n-1 Y` is an `n`-topos. -/
theorem IsInfinityTopos.isNTopos_truncatedObjects (h : IsInfinityTopos.{u, v} Y) (n : ℕ) :
    IsNTopos.{u, v} n (truncatedObjects ((n : ℤ) - 1) Y).toSSet := by
  obtain ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩ := h
  obtain ⟨L', R', h'⟩ := IsTopLoc.restrict ⟨h₁, h₂, h₃, h₄⟩
    (PresheafAmbient.admitsFiniteColimits_op_presheaves C) ((n : ℤ) - 1)
    (PresheafAmbient.truncatedClosedUnderFilteredColimits C _ κ)
  exact isNTopos_iff.2 ⟨C, hC, L', R', κ, h'⟩

/-- **HTT Theorem 6.4.1.5, (2) ⇒ (3)**, for an ∞-category `X` with an equivalence
`X ⟶ τ≤n-1 Y`, where `Y` is an ∞-topos. -/
theorem IsInfinityTopos.isNTopos_of_equivalence [X.Quasicategory] (h : IsInfinityTopos.{u, v} Y)
    {e : X ⟶ (truncatedObjects ((n : ℤ) - 1) Y).toSSet} (he : categoricalEquivalences e) :
    IsNTopos.{u, v} n X := by
  have hY := h.isNTopos_truncatedObjects n
  have := hY.quasicategory
  exact (isNTopos_iff_of_categoricalEquivalences he).2 hY

/-- **HTT Proposition 6.4.5.4**, for finite `n`. If `X` is an `n`-topos and `m ≤ n`, then `τ≤m-1 X`
is an `m`-topos. For an ∞-topos, see `IsInfinityTopos.isNTopos_truncatedObjects`. -/
theorem IsNTopos.truncatedObjects_of_le (h : IsNTopos.{u, v} n X) {m : ℕ} (hmn : m ≤ n) :
    IsNTopos.{u, v} m (truncatedObjects ((m : ℤ) - 1) X).toSSet := by
  obtain ⟨C, hC, L, R, κ, h⟩ := isNTopos_iff.1 h
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hc (k : ℤ) : TruncatedClosedUnderFilteredColimits.{u} (PresheafAmbient.presheaves.{u, v} C)
      k κ := PresheafAmbient.truncatedClosedUnderFilteredColimits C k κ
  obtain ⟨L', R', h'⟩ := h.restrict (admitsFiniteColimits_op_truncatedObjects hP _) ((m : ℤ) - 1)
    (TruncatedClosedUnderFilteredColimits.restrict_truncatedObjects hP (hc _) (hc _)
      fun _ p ↦ PresheafAmbient.exists_colimitDiagram_presheaves_of_small C p)
  exact isNTopos_iff.2 ⟨C, hC, _, _, κ,
    h'.of_iso (truncatedObjectsTruncatedIso hP (show (m : ℤ) - 1 ≤ n - 1 by omega)).symm⟩

end Properties

/-! ### Presheaves -/

/-- The ∞-category of presheaves on a small ∞-category is an ∞-topos. -/
private theorem isInfinityTopos_presheaves' (C : SSet.{u}) [hC : C.Quasicategory] :
    IsInfinityTopos.{u, v} (PresheafAmbient.presheaves.{u, v} C) := by
  have h := AreHomotopic.refl (𝟙 (PresheafAmbient.presheaves.{u, v} C) ≫ 𝟙 _)
  rw [Category.comp_id] at h
  refine ⟨C, hC, 𝟙 _, 𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rwa [Category.comp_id]) (by rwa [Category.comp_id]),
    isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _),
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso _), Cardinal.aleph0,
    inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ p ↦ PresheafAmbient.exists_colimitDiagram_presheaves_of_small C p, fun {K} _ _ c hc ↦ ?_⟩
  exact (congrArg (IsColimitDiagram (K := K))
    ((congrArg (c ≫ ·) (Category.comp_id _)).trans (Category.comp_id c))).mpr hc

/-- The ∞-category `𝒫_{≤n-1}(C)` is an `n`-topos, for a small ∞-category `C`. -/
theorem isNTopos_truncatedPresheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    IsNTopos.{u, v} n
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
  (isInfinityTopos_presheaves' C).isNTopos_truncatedObjects n

/-! ### Rank zero -/

private def subterminalPresheavesIso (C : SSet.{u}) {k : ℤ} (hk : k = -1) :
    (truncatedObjects k (PresheafAmbient.presheaves.{u, u + 1} C)).toSSet ≅
      (SubterminalPresheaves C).toSSet := by
  subst hk
  exact truncatedObjectsIsoOfIso (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)) (-1)

/-- **`0`-topoi.** For `n = 0`, the definition of an `n`-topos agrees with `IsLiteralZeroTopos`. The
latter also requires that `𝒫_{≤-1}(C)` is accessible, which is automatic. Together with
`isLiteralZeroTopos_iff_exists_locale` this identifies the `0`-topoi with the locales. -/
theorem isNTopos_zero_iff_isLiteralZeroTopos {X : SSet.{u + 1}} :
    IsNTopos.{u, u + 1} 0 X ↔ IsLiteralZeroTopos X := by
  rw [isNTopos_iff]
  constructor
  · rintro ⟨C, hC, L, R, κ, h⟩
    have h' := h.of_iso (subterminalPresheavesIso C (by norm_num)).symm
    obtain ⟨μ, hμ, hS⟩ := HasCardinalLT.exists_regular_cardinal.{u} (InfinitySieve C)
    exact ⟨C, hC, _, _, h'.adj, h'.ff, h'.lex,
      ⟨μ, presheaves.subterminalPresheaves_isKappaAccessible C hμ hS⟩,
      κ, ⟨h'.cont.1, h'.cont.3, h'.cont.exists_colimit⟩, h'.cont.2, h'.cont.preserves_colimit⟩
  · rintro ⟨C, hC, L, R, h₁, h₂, h₃, -, κ, h₄⟩
    have h : IsTopLoc L R κ := ⟨h₁, h₂, h₃, h₄.domain.1, h₄.codomain, h₄.domain.2,
      h₄.domain.exists_colimit, h₄.preserves_colimit⟩
    exact ⟨C, hC, _, _, κ, h.of_iso (subterminalPresheavesIso C (by norm_num))⟩

end

end HigherToposTheory
