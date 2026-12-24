module

import HigherToposTheory.Chapter1.EnrichedSmallObjectObstruction

/-!
The ordinary functor from HTT A.1.2.5 factors both arrows. The enriched Hom
between them admits a parameter that cannot be preserved between the outputs.
-/

open CategoryTheory CategoryTheory.MorphismProperty HigherToposTheory
open HigherToposTheory.EnrichedSmallObjectObstruction
open scoped CategoryTheory.SemilatticeInf CategoryTheory.MonoidalClosed

noncomputable section

private abbrev asArrow (y : BooleanSquare) :=
  Arrow.mk ((arrowDiagram y).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem isFactorization
    (data : FunctorialFactorizationData (weakSaturation.{0} generators) generators.rlp)
    (y : BooleanSquare) :
    IsOriginalFactorization (arrowDiagram y) ((factorizationDiagram data).obj (asArrow y)) :=
  ⟨rfl, rfl, data.hi (asArrow y), data.hp (asArrow y)⟩

example : ∃ (p q : Fin 3 ⥤ BooleanSquare),
    IsOriginalFactorization (arrowDiagram split) p ∧
    IsOriginalFactorization (arrowDiagram ⊤) q ∧
    p.obj 1 = ⊥ ∧ q.obj 1 = ⊤ ∧
    Nonempty (split ⟶ (arrowDiagram ⊤ ⟶[BooleanSquare] arrowDiagram split)) ∧
    IsEmpty (split ⟶ (q ⟶[BooleanSquare] p)) := by
  let : IsLocallyPresentable.{0} BooleanSquare := isLocallyPresentable
  obtain ⟨data, _⟩ := exists_smallObjectFactorization generators
  have hp := isFactorization data split
  have hq := isFactorization data ⊤
  exact ⟨_, _, hp, hq, forced_middle_proper split_ne_top hp, forced_middle_top hq,
    ⟨inputHom⟩, no_middle_hom hp hq⟩

example : ¬ ∃ (T : EnrichedFunctor BooleanSquare (Fin 2 ⥤ BooleanSquare) (Fin 3 ⥤ BooleanSquare)),
    ∀ f, IsOriginalFactorization f (T.obj f) :=
  no_enrichedSmallObjectFactorization
