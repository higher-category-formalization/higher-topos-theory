import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter4.MixedNerveInvariance

/-!
# The point is final in the `∞`-category of spaces

The simplicial category `KanCat.{u}` of Kan complexes has a large type of objects and small hom
objects, so the nerve passages in one universe do not apply to it. The space of maps from a Kan
complex to the point is a point, so the point is final in `KanCat.{u}`. By HTT Remark 1.2.12.2 it is
final in the nerve `spaces.{u}`.
-/

open CategoryTheory EnrichedCategory Limits MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace MixedNerveInvarianceExample

private abbrev point : KanCat.{u} := ⟨Δ[0], kanComplex_standardPoint⟩

private theorem isHFinal_point : IsHFinal point.{u} := by
  refine (isHFinal_iff_weakEquivalence _).2 fun K ↦ ?_
  have h : IsTerminal (K ⟶[SSet.{u}] point) :=
    IsTerminal.isTerminalObj (ihom K.obj) _ stdSimplex.isTerminalObj₀
  have : IsIso (stdSimplex.isTerminalObj₀.from (K ⟶[SSet.{u}] point)) :=
    isIso_of_isTerminal h stdSimplex.isTerminalObj₀ _
  exact simplicialGeometricWeakEquivalences.of_isIso _

example : SimplicialMap.IsHFinal (spaces.ofKan point.{u}) :=
  (isHFinal_iff_isHFinal_simplicialNerve point).1 isHFinal_point

end MixedNerveInvarianceExample
