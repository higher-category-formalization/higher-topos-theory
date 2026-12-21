module

import HigherToposTheory.Chapter4.StrictKanPullbacks

/-! Strict pullback squares of Kan complexes that are pullback squares in `spaces`.

The product of two Kan complexes is their strict pullback over the terminal simplicial set,
and the map from a Kan complex to the terminal simplicial set is a Kan fibration, so the
product square is a pullback square in `spaces`. Base change of any Kan fibration between
Kan complexes gives a second family. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HomotopicalAlgebra
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples

private theorem isPullback_productSquare (X Y : SSet.{u}) :
    IsPullback (fst X Y) (snd X Y) (terminal.from X) (terminal.from Y) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y) terminalIsTerminal

private theorem kanComplex_terminal : (⊤_ SSet.{u}).KanComplex := by
  have : IsIso (terminal.from (⊤_ SSet.{u})) :=
    ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩
  exact (HomotopicalAlgebra.isFibrant_iff _).2
    ((HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _))

private theorem kanComplex_tensor (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := by
  have : Fibration (fst X Y) := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback (isPullback_productSquare X Y).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration (terminal.from Y))))
  exact isFibrant_of_fibration (fst X Y)

/-- The product of two Kan complexes is a product in `spaces`: its square over the terminal
simplicial set is a pullback square, since the map from `X` to the terminal simplicial set
is a Kan fibration. -/
example (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    let : (X ⊗ Y).KanComplex := kanComplex_tensor X Y
    let : (⊤_ SSet.{u}).KanComplex := kanComplex_terminal
    IsPullbackSquare (strictKanSquareNerve (fst X Y) (snd X Y) (terminal.from X)
      (terminal.from Y) (isPullback_productSquare X Y).w) := by
  let : (X ⊗ Y).KanComplex := kanComplex_tensor X Y
  let : (⊤_ SSet.{u}).KanComplex := kanComplex_terminal
  exact isPullbackSquare_strictKanSquareNerve _ _ _ _ (isPullback_productSquare X Y)

/-- The strict pullback of a Kan fibration between Kan complexes along any map from a Kan
complex is a pullback square in `spaces`. -/
example {A B S : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] (f : A ⟶ S)
    [Fibration f] (g : B ⟶ S) :
    let : Fibration (pullback.snd f g) :=
      LeanFormalizations.Quasicategories.kanFibration_pullback_snd f g
    let : (pullback f g).KanComplex := isFibrant_of_fibration (pullback.snd f g)
    IsPullbackSquare (strictKanSquareNerve (pullback.fst f g) (pullback.snd f g) f g
      (IsPullback.of_hasPullback f g).w) := by
  let : Fibration (pullback.snd f g) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd f g
  let : (pullback f g).KanComplex := isFibrant_of_fibration (pullback.snd f g)
  exact isPullbackSquare_strictKanSquareNerve _ _ _ _ (IsPullback.of_hasPullback f g)

/-- The product square of the standard point with itself, a concrete instance. -/
example :
    let : (Δ[0] : SSet.{0}).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_standardPoint
    let : ((Δ[0] : SSet.{0}) ⊗ Δ[0]).KanComplex := kanComplex_tensor Δ[0] Δ[0]
    let : (⊤_ SSet.{0}).KanComplex := kanComplex_terminal
    IsPullbackSquare (strictKanSquareNerve (fst (Δ[0] : SSet.{0}) Δ[0]) (snd Δ[0] Δ[0])
      (terminal.from Δ[0]) (terminal.from Δ[0]) (isPullback_productSquare Δ[0] Δ[0]).w) := by
  let : (Δ[0] : SSet.{0}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : ((Δ[0] : SSet.{0}) ⊗ Δ[0]).KanComplex := kanComplex_tensor Δ[0] Δ[0]
  let : (⊤_ SSet.{0}).KanComplex := kanComplex_terminal
  exact isPullbackSquare_strictKanSquareNerve _ _ _ _ (isPullback_productSquare _ _)

end HigherToposTheory.Examples
