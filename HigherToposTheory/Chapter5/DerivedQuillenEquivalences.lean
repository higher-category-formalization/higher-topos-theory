module

public import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
public import HigherToposTheory.Chapter5.DerivedQuillenHomotopyCategories

/-!
# Functors between nerves associated to Quillen equivalences

Let `F ⊣ G` be a simplicial Quillen adjunction between simplicial model categories `C` and `D`, and
let `f : N(C°) ⟶ N(D°)` be the functor of HTT Proposition 5.2.4.6 (April 2017). If `F` is a Quillen
equivalence, then `f` is a categorical equivalence. No object is assumed to be cofibrant or fibrant.
In HTT Corollary A.3.1.12 all objects of `C` are cofibrant, and `G` itself gives the equivalence.

The functor `f` comes with a transformation in the nerve of the collage. Its component at a
bifibrant object `x` is an edge from `x` to `f x`, given by a morphism `F x ⟶ f x` of `D`. This
morphism is a weak equivalence.

## Main results

- `categoricalEquivalences_of_isAssociatedLeft`: `f` is a categorical equivalence if the left
  derived functor of `F` is an equivalence.
- `weakEquivalence_of_cocartesianCylinder`: the components `F x ⟶ f x` are weak equivalences.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CollageComparison
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] {F : EnrichedFunctor V C D}
  {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
  {f : (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)) ⟶
    (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))}

include q A hC hD

/-- The functor `N(C°) ⟶ N(D°)` associated to a simplicial Quillen equivalence is a categorical
equivalence. -/
theorem categoricalEquivalences_of_isAssociatedLeft [q.leftDerived.IsEquivalence]
    (hf : (correspondence F).IsAssociatedLeft f) : categoricalEquivalences f := by
  obtain ⟨_, g, -, hg⟩ := exists_originalDerivedTransitions q A hC hD
  obtain ⟨α⟩ := nonempty_leftDerivedIso q A hC hD hf
  let H := originalAdjunction q A hC hD
  have := H.sourceQuasicategory
  have := H.targetQuasicategory
  have h : IsQuasicategoryLeftAdjoint f g := ⟨H, hf, hg⟩
  have : (mapHomotopyCategory f ⋙ liftedNerveToLocalization.{u, w, max u v w} hD).IsEquivalence :=
    Functor.isEquivalence_of_iso α
  have : (mapHomotopyCategory f).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (liftedNerveToLocalization.{u, w, max u v w} hD)
  exact h.categoricalEquivalences_left

/-- Let `f : N(C°) ⟶ N(D°)` be associated to the collage of `F` by the transformation `K`. The
component of `K` at a vertex `x` is an edge of the nerve of the collage from `x` to `f x`. The
corresponding morphism `F x ⟶ f x` in `D` is a weak equivalence. -/
theorem weakEquivalence_of_cocartesianCylinder
    (K : (correspondence F).Cylinder (correspondence F).sourceInclusion
      (f ≫ (correspondence F).targetInclusion))
    (hK : ∀ x, IsCocartesianEdge (correspondence F).projection
      (IntervalCorrespondence.intervalEdge x ≫ K.hom)) (x) :
    WeakEquivalence ((foldFunctor F).forget.map
      (homOfNerveEdge (C := U (Collage F)) (K.edge x))) := by
  have := correspondence_innerFibration q A hC hD
  have := correspondence_total_quasicategory q A hC hD
  let σ := sourceBlockIso q hC hD
  let τ := targetBlockIso q hD
  let l := IntervalCorrespondence.leftHomotopyTrans K
  have h₁ : IsIso (leftTrans σ τ l) := isIso_leftTrans σ τ (collageToLocalization_bijective q hD)
    (IntervalCorrespondence.representsLeft K hK)
  have h₂ : IsIso ((leftTrans σ τ l).app (HomotopyCategory.mk x)) := inferInstance
  have h₃ : IsIso ((collageToLocalization q hD).map (l.app (HomotopyCategory.mk x))) :=
    (isIso_comp_right_iff _ (τ.hom.app _)).1 ((isIso_comp_left_iff (σ.hom.app _) _).1 h₂)
  rw [IntervalCorrespondence.leftHomotopyTrans_app] at h₃
  rw [weakEquivalence_iff_localization_isIso]
  exact (nerveToLocalization_map_homMk (foldFunctor F) hD (foldFunctor_isCofibrant q)
    (K.edge x)) ▸ h₃

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
