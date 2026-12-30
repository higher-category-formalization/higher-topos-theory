module

public import HigherToposTheory.Chapter6.CompactLocalClassifierExistence
public import HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms
public import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
public import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
public import HigherToposTheory.Chapter6.LocalMorphismClasses.Compatibility

/-!
# Classifiers for truncated morphisms: (4) ⇔ (5) of HTT Theorem 6.4.1.5

[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)
(April 9, 2017, printed p. 640). For a presentable `∞`-category `𝒳` and `0 ≤ n < ∞`, consider

4. colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and the class of
   `(n − 2)`-truncated morphisms in `𝒳` is local;
5. colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and for all sufficiently
   large regular cardinals `κ` there is an object of `𝒳` classifying the `(n − 2)`-truncated
   relatively `κ`-compact morphisms (`SatisfiesTruncatedClassifierCriterion`).

The printed proof says that the proof of
[HTT Theorem 6.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=588) (printed p. 570)
adapts without change. That proof is ported here with the class `S` of `(n − 2)`-truncated
morphisms in place of the class of all morphisms. Locality of `S` replaces Theorems 6.1.0.6 and
6.1.3.9.

## Main results

* `TruncatedClassifierCriterion.isLocalMorphismClass_truncatedEdges_of_classifiers` and
  `htt6415_five_imp_four`: **(5) ⇒ (4)**, as printed. A small diagram of morphisms is relatively
  `τ`-compact for one regular `τ ≥ κ₀` (`exists_common_relativelyKappaCompact_rank`). The class
  `S_τ` of `(n − 2)`-truncated relatively `τ`-compact morphisms has a classifying object, so it is
  local (HTT Proposition 6.1.6.3), and the descent condition (Lemma 6.1.3.7) for the diagram
  follows from that of `S_τ ⊆ S`.
* `htt6415_four_imp_five` and `htt6415_four_iff_five`: **(4) ⇒ (5)** and **(4) ⇔ (5)**, as
  printed, for every presentable `𝒳` and `0 ≤ n < ∞`. This applies HTT Proposition 6.1.6.7 in
  its unconditional regular-rank form
  (`exists_classifyingObject_relativelyKappaCompactLocalClass_threshold`) to the local class of
  `(n − 2)`-truncated morphisms.
* `htt6415_four_imp_five_of_pullbackClosed` and `htt6415_four_iff_five_of_pullbackClosed`: the
  earlier fixed-rank pullback-closed forms, kept for compatibility.
* `SatisfiesSharpTruncatedClassifierCriterion` and `htt6415_four_iff_sharpFive`: the sharp-rank
  variant of (5), kept for compatibility.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace TruncatedClassifierCriterion

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- The `k`-truncated relatively `κ`-compact morphisms are the class `S_κ` of HTT
Proposition 6.1.6.7 for the class `S` of `k`-truncated morphisms. -/
theorem truncatedRelativelyCompactArrows_eq (k : ℤ) (κ : Cardinal.{u}) :
    truncatedRelativelyCompactArrows.{u + 1, u, u} X k κ =
      relativelyKappaCompactLocalClass X (truncatedEdges X k) κ :=
  rfl

/-- For finite `n`, `truncatedArrows X n` is the class of `(n − 2)`-truncated morphisms. -/
theorem truncatedArrows_eq_truncatedEdges (n : ℕ) :
    truncatedArrows X n = truncatedEdges X ((n : ℤ) - 2) :=
  Set.ext fun f ↦ mem_truncatedArrows_coe n f

/-- The `k`-truncated relatively `κ`-compact morphisms are stable under pullback. -/
theorem isPullbackStableArrowClass_truncatedRelativelyCompactArrows (k : ℤ) (κ : Cardinal.{u}) :
    IsPullbackStableArrowClass (truncatedRelativelyCompactArrows.{u + 1, u, u} X k κ) :=
  isPullbackStableArrowClass_relativelyKappaCompactLocalClass
    (TruncatedSubcategoryLocalMorphisms.isPullbackStableArrowClass_truncatedEdges X k) κ

/-- The descent step of HTT Theorem 6.1.6.8, `⇐`, for `k`-truncated morphisms. Let `𝒳` be
presentable with universal small colimits. Suppose that for every small diagram `d` of morphisms
of `𝒳` there is a cardinal `τ` such that all morphisms of `d` are relatively `τ`-compact and the
`k`-truncated relatively `τ`-compact morphisms have a classifying object. Then the class of
`k`-truncated morphisms is local, in the colimit-descent form of HTT Lemma 6.1.3.7. -/
theorem isLocalMorphismClass_truncatedEdges_of_forall_diagram
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) (k : ℤ)
    (h : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (d : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X), ∃ τ : Cardinal.{u},
        (∃ y : X _⦋0⦌,
          IsClassifyingObject (truncatedRelativelyCompactArrows.{u + 1, u, u} X k τ) y) ∧
        ∀ x : K _⦋0⦌, arrowVertexEquiv X (d.app (op ⦋0⦌) x) ∈ relativelyKappaCompactArrows X τ) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} (truncatedEdges X k) := by
  refine ⟨TruncatedSubcategoryLocalMorphisms.isPullbackStableArrowClass_truncatedEdges X k,
    fun K _ α h0 h1 hK hS ↦ ?_⟩
  obtain ⟨τ, hy, hdτ⟩ := h K (simplicialRightConeDiagram.app K ≫ α)
  obtain ⟨hLoc, -⟩ := (exists_classifyingObject_iff_local_and_essentiallySmall_of_universal hPres
    hUniv (isPullbackStableArrowClass_truncatedRelativelyCompactArrows k τ)).1 hy
  obtain ⟨hC, hA⟩ := hLoc.2 K α h0 h1 hK fun x ↦ show _ ∧ _ from ⟨hS x, hdτ x⟩
  exact ⟨hC, (show _ ∧ _ from hA).1⟩

/-- **HTT Theorem 6.4.1.5, (5) ⇒ (4), locality.** Let `𝒳` be presentable with universal small
colimits, and suppose that for every regular `κ ≥ κ₀` some object classifies the `k`-truncated
relatively `κ`-compact morphisms. Then the class of `k`-truncated morphisms is local, in the
colimit-descent form of HTT Lemma 6.1.3.7. -/
theorem isLocalMorphismClass_truncatedEdges_of_classifiers
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) (k : ℤ) (κ₀ : Cardinal.{u})
    (hClass : ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (truncatedRelativelyCompactArrows.{u + 1, u, u} X k κ) y) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} (truncatedEdges X k) :=
  isLocalMorphismClass_truncatedEdges_of_forall_diagram hPres hUniv k fun _ _ d ↦ by
    obtain ⟨τ, hτ, hκ₀τ, -, -, hdτ⟩ :=
      exists_common_relativelyKappaCompact_rank hPres.atSuccessor κ₀ d
    exact ⟨τ, hClass τ hτ hκ₀τ, hdτ⟩

/-- In a presentable `𝒳` with universal small colimits, the root locality predicate
(HTT Definition 6.1.3.8) is the colimit-descent predicate of HTT Lemma 6.1.3.7. -/
theorem isLocalMorphismClass_iff (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) :
    IsLocalMorphismClass.{u + 1, u} S ↔ LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S :=
  LocalMorphismClasses.rootIsLocalMorphismClass_iff_isLocalMorphismClass
    (arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv) hPres.2 hUniv S

end TruncatedClassifierCriterion

open TruncatedClassifierCriterion

/-- Condition (5) of HTT Theorem 6.4.1.5 with classifiers asked only at the uncountable regular
cardinals `τ ≥ σ` sharply larger than an accessibility rank `κ` of `𝒳`
(`HasSharpCardinalBound κ τ`). This is the form in which main proves HTT Proposition 6.1.6.7 for
presentable `𝒳`. -/
def SatisfiesSharpTruncatedClassifierCriterion (n : ℕ) (X : SSet.{u + 1}) [X.Quasicategory] :
    Prop :=
  HasSmallUniversalColimits.{u + 1, u} X ∧
    (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
    ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : X _⦋0⦌, IsClassifyingObject
          (truncatedRelativelyCompactArrows.{u + 1, u, u} X ((n : ℤ) - 2) τ) y

variable {n : ℕ} {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Theorem 6.4.1.5, (5) ⇒ (4)**, as printed. Let `𝒳` be presentable and satisfy (5):
small colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and for all
sufficiently large regular `κ` some object classifies the `(n − 2)`-truncated relatively
`κ`-compact morphisms. Then the class of `(n − 2)`-truncated morphisms is local
(HTT Definition 6.1.3.8). -/
theorem htt6415_five_imp_four (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (h5 : SatisfiesTruncatedClassifierCriterion n X) :
    HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n) := by
  obtain ⟨hU, hN, κ₀, hCl⟩ := h5
  refine ⟨hU, hN, ?_⟩
  rw [truncatedArrows_eq_truncatedEdges, isLocalMorphismClass_iff hPres hU]
  exact isLocalMorphismClass_truncatedEdges_of_classifiers hPres hU _ κ₀ hCl

/-- **HTT Theorem 6.4.1.5, (4) ⇒ (5)**, as printed. Let `𝒳` be a presentable `∞`-category and
`0 ≤ n < ∞`. If small colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and
the class of `(n − 2)`-truncated morphisms is local (HTT Definition 6.1.3.8), then for all
sufficiently large regular cardinals `κ` there is an object of `𝒳` classifying the
`(n − 2)`-truncated relatively `κ`-compact morphisms (`SatisfiesTruncatedClassifierCriterion`).

This applies HTT Proposition 6.1.6.7
(`exists_classifyingObject_relativelyKappaCompactLocalClass_threshold`) directly to the local
class of `(n − 2)`-truncated morphisms, with no pullback-closure or sharpness hypothesis. -/
theorem htt6415_four_imp_five (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (h4 : HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) :
    SatisfiesTruncatedClassifierCriterion n X := by
  obtain ⟨hU, hN, hL⟩ := h4
  refine ⟨hU, hN, ?_⟩
  rw [truncatedArrows_eq_truncatedEdges, isLocalMorphismClass_iff hPres hU] at hL
  obtain ⟨κ₀, hκ₀⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_threshold hPres hU hL
  refine ⟨κ₀, fun κ hκ hle ↦ ?_⟩
  obtain ⟨-, -, y, hy⟩ := hκ₀ hκ hle
  exact ⟨y, by rwa [truncatedRelativelyCompactArrows_eq]⟩

/-- **HTT Theorem 6.4.1.5, (4) ⇔ (5)**, as printed, for every presentable `∞`-category `𝒳` and
`0 ≤ n < ∞`. -/
theorem htt6415_four_iff_five (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    (HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) ↔
      SatisfiesTruncatedClassifierCriterion n X :=
  ⟨htt6415_four_imp_five hPres, htt6415_five_imp_four hPres⟩

/-- **HTT Theorem 6.4.1.5, (4) ⇒ (5)**, assuming that the `τ`-compact objects of `𝒳` are closed
under pullbacks for all sufficiently large regular `τ` (true in every `∞`-topos,
`IsInfinityTopos.exists_isPullbackClosedCompactObjects_threshold`). The classifiers come from HTT
Proposition 6.1.6.7 for the local class of `(n − 2)`-truncated morphisms. -/
theorem htt6415_four_imp_five_of_pullbackClosed (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hPull : ∃ κ₁ : Cardinal.{u}, ∀ τ : Cardinal.{u}, τ.IsRegular → κ₁ ≤ τ →
      IsPullbackClosedCompactObjects X τ)
    (h4 : HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) :
    SatisfiesTruncatedClassifierCriterion n X := by
  obtain ⟨hU, hN, hL⟩ := h4
  refine ⟨hU, hN, ?_⟩
  rw [truncatedArrows_eq_truncatedEdges, isLocalMorphismClass_iff hPres hU] at hL
  obtain ⟨κ, hAcc⟩ := hPres.1.2
  obtain ⟨κ₁, hκ₁⟩ := hPull
  refine ⟨max (Order.succ κ) κ₁, fun τ hτ hle ↦ ?_⟩
  have hκτ : κ < τ := lt_of_lt_of_le (Order.lt_succ κ) (le_trans (le_max_left _ _) hle)
  obtain ⟨-, -, y, hy⟩ := exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable
    hPres hU hAcc hτ hκτ (hκ₁ τ hτ (le_trans (le_max_right _ _) hle)) hL
  exact ⟨y, by rwa [truncatedRelativelyCompactArrows_eq]⟩

/-- **HTT Theorem 6.4.1.5, (4) ⇔ (5)**, for a presentable `𝒳` whose `τ`-compact objects are
closed under pullbacks for all sufficiently large regular `τ`. -/
theorem htt6415_four_iff_five_of_pullbackClosed (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hPull : ∃ κ₁ : Cardinal.{u}, ∀ τ : Cardinal.{u}, τ.IsRegular → κ₁ ≤ τ →
      IsPullbackClosedCompactObjects X τ) :
    (HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) ↔
      SatisfiesTruncatedClassifierCriterion n X :=
  ⟨htt6415_four_imp_five_of_pullbackClosed hPres hPull, htt6415_five_imp_four hPres⟩

/-- **HTT Theorem 6.4.1.5, (4) ⇔ (5)**, with (5) in the sharp-rank form
`SatisfiesSharpTruncatedClassifierCriterion`, for every presentable `𝒳`. -/
theorem htt6415_four_iff_sharpFive (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    (HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) ↔
      SatisfiesSharpTruncatedClassifierCriterion n X := by
  constructor
  · rintro ⟨hU, hN, hL⟩
    refine ⟨hU, hN, ?_⟩
    rw [truncatedArrows_eq_truncatedEdges, isLocalMorphismClass_iff hPres hU] at hL
    obtain ⟨κ, σ, -, hAcc, hT⟩ :=
      exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable hPres hU hL
    refine ⟨κ, σ, hAcc, fun τ hτ hτ₀ hστ hSh ↦ ?_⟩
    obtain ⟨-, -, -, -, -, y, hy⟩ := hT hτ hτ₀ hστ hSh
    exact ⟨y, by rwa [truncatedRelativelyCompactArrows_eq]⟩
  · rintro ⟨hU, hN, κ, σ, hAcc, hCl⟩
    refine ⟨hU, hN, ?_⟩
    rw [truncatedArrows_eq_truncatedEdges, isLocalMorphismClass_iff hPres hU]
    refine isLocalMorphismClass_truncatedEdges_of_forall_diagram hPres hU _ fun _ _ d ↦ ?_
    obtain ⟨τ, hτ, hτ₀, hστ, hSh, hdτ⟩ := exists_sharp_relativelyKappaCompact_rank hAcc σ d
    exact ⟨τ, hCl τ hτ hτ₀ hστ hSh, hdτ⟩

end

end HigherToposTheory
