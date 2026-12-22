module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Fibrant objects in the contravariant model structure

[HTT Corollary 2.2.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=103)
(April 9, 2017, printed p. 85): for any map of simplicial sets `p : X ⟶ S`,
`p` is a right fibration if and only if `p` exhibits `X` as a fibrant object of
`Over S` with respect to the contravariant model structure.

The implication from fibrancy to being a right fibration is the dual of
HTT Proposition 2.1.4.9(3) (`isRightFibration_hom_of_contravariantHFibrations`).
For the converse, every monomorphic contravariant equivalence extends maps into
any right fibration over `S` (`extends_into_rightFibration_of_contravariantHEquivalence`),
which supplies the right lifting property of the terminal map `X ⟶ Over.mk (𝟙 S)`
against all contravariant trivial cofibrations.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

private theorem contravariantHFibrations_eq_rlp (S : SSet.{u}) :
    contravariantHFibrations S =
      (contravariantCofibrations S ⊓ contravariantHEquivalences S).rlp := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  let := M
  rw [← hF, ← trivialCofibrations_rlp, trivialCofibrations, hC, hW]

/-- Any model structure on `Over S` whose cofibrations and weak equivalences are
the printed contravariant classes has `contravariantHFibrations S` as its
fibrations. -/
theorem fibrations_eq_contravariantHFibrations {S : SSet.{u}} [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S) :
    fibrations (Over S) = contravariantHFibrations S := by
  rw [contravariantHFibrations_eq_rlp, ← trivialCofibrations_rlp, trivialCofibrations, hC, hW]

/-- **HTT Corollary 2.2.3.12 (fibration class form, `rightFibrations`).**
A map into the terminal object `Over.mk (𝟙 S)` is a contravariant fibration if
and only if the structure map `X.hom` lies in `rightFibrations`. -/
theorem contravariantHFibrations_terminal_iff_rightFibrations {S : SSet.{u}}
    {X : Over S} (t : X ⟶ Over.mk (𝟙 S)) :
    contravariantHFibrations S t ↔ rightFibrations X.hom := by
  constructor
  · intro ht
    exact (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_hom_of_contravariantHFibrations t ht)
  · intro hX
    rw [contravariantHFibrations_eq_rlp]
    intro A B j hj
    let : Mono j.left := (contravariantCofibrations_iff j).1 hj.1
    apply HasLiftingProperty.mk
    intro a b _
    obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence j hj.2 hX a
    exact ⟨⟨l, hl, Over.mkIdTerminal.hom_ext _ _⟩⟩

/-- **HTT Corollary 2.2.3.12 (fibration class form, `IsRightFibration`).**
A map into the terminal object `Over.mk (𝟙 S)` is a contravariant fibration if
and only if the structure map `X.hom` is a right fibration. -/
theorem contravariantHFibrations_terminal_iff_isRightFibration {S : SSet.{u}}
    {X : Over S} (t : X ⟶ Over.mk (𝟙 S)) :
    contravariantHFibrations S t ↔ IsRightFibration X.hom :=
  (contravariantHFibrations_terminal_iff_rightFibrations t).trans
    (isRightFibration_iff_rightFibrations X.hom).symm

/-- **HTT Corollary 2.2.3.12 (for an object of `Over S`).** For any model
structure on `Over S` whose fibrations are the contravariant fibrations, an
object `X : Over S` is fibrant if and only if its structure map is a right
fibration. -/
theorem isFibrant_iff_isRightFibration {S : SSet.{u}} [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (X : Over S) :
    IsFibrant X ↔ IsRightFibration X.hom := by
  let t := Over.mkIdTerminal.from X
  rw [isFibrant_iff_of_isTerminal t Over.mkIdTerminal, fibration_iff, hF]
  exact contravariantHFibrations_terminal_iff_isRightFibration t

/-- **HTT Corollary 2.2.3.12 (`rightFibrations` form, for an object of `Over S`).**
For any model structure on `Over S` whose fibrations are the contravariant
fibrations, an object `X : Over S` is fibrant if and only if
`rightFibrations X.hom`. -/
theorem isFibrant_iff_rightFibrations {S : SSet.{u}} [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (X : Over S) :
    IsFibrant X ↔ rightFibrations X.hom :=
  (isFibrant_iff_isRightFibration hF X).trans (isRightFibration_iff_rightFibrations X.hom)

/-- **HTT Corollary 2.2.3.12.** Let `p : X ⟶ S` be a map of simplicial sets.
For any model structure on `Over S` whose fibrations are the contravariant
fibrations, `p` is a right fibration if and only if `Over.mk p` is a fibrant
object of `Over S`. -/
theorem isRightFibration_iff_isFibrant_overMk {S X : SSet.{u}} [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (p : X ⟶ S) :
    IsRightFibration p ↔ IsFibrant (Over.mk p) :=
  (isFibrant_iff_isRightFibration hF (Over.mk p)).symm

/-- **HTT Corollary 2.2.3.12 (`rightFibrations` form for `p : X ⟶ S`).**
For any map `p : X ⟶ S` and any model structure on `Over S` whose fibrations are
the contravariant fibrations, `rightFibrations p` holds if and only if
`Over.mk p` is fibrant. -/
theorem rightFibrations_iff_isFibrant_overMk {S X : SSet.{u}} [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (p : X ⟶ S) :
    rightFibrations p ↔ IsFibrant (Over.mk p) :=
  (isFibrant_iff_rightFibrations hF (Over.mk p)).symm

end

end HigherToposTheory
