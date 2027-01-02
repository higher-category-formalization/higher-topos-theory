module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

/-!
# Extending an invertible enriched edge

[HTT Lemma A.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=910),
April 2017, printed p. 892. The extension uses the given factorization of
the canonical map from the enriched walking arrow to the walking isomorphism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

private theorem weakEquivalence_pushoutExtension
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e]
    (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    WeakEquivalence (pushout.inr i f) := by
  exact ((enrichedInvertibility_iff_derived hW hProper i e he).1 hInvert) f

/-- HTT Lemma A.3.5.3. The actual classified arrow in a fibrant enriched
category is invertible in its homotopy category exactly when it extends
along the given cofibration to the chosen walking-isomorphism replacement. -/
theorem localizedClassifiedEdge_isIso_iff_exists_extension
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e] [IsFibrant C]
    (f : walkingArrow (𝟙_ V) ⟶ C) :
    IsIso (localizedClassifiedEdge f) ↔ ∃ j : E ⟶ C, i ≫ j = f := by
  constructor
  · intro h
    let : WeakEquivalence (pushout.inr i f) := weakEquivalence_pushoutExtension hW hProper hInvert i e he f
    let square : CommSq (𝟙 C) (pushout.inr i f) (terminal.from C) (terminal.from (pushout i f)) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    refine ⟨pushout.inl i f ≫ square.lift, ?_⟩
    rw [← Category.assoc, pushout.condition, Category.assoc, square.fac_left, Category.comp_id]
  · rintro ⟨j, rfl⟩
    have h : IsIso (localizedClassifiedEdge (i ≫ e)) :=
      he.symm ▸ isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := V)
    have : IsIso (localizedClassifiedEdge i) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW i e).1 h
    rw [localizedClassifiedEdge_comp]
    exact (forgetHo j).map_isIso _

end

end HigherToposTheory.EnrichedModel
