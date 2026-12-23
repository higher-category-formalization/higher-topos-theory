module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalNerve
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open LeanFormalizations.CompleteSegalSpaces

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev evaluatedExtendedBar : SimplicialObject MarkedSSet.{u} :=
  markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x

private def nativeNerveComponent (n : ℕ) :
    ((evaluatedExtendedBar i F x ⋙ MarkedSSet.forget).obj (op ⦋n⦌)) ≅
      ((transposeSimplicialSpace (markedBarRelativeBisimplicial i F x)).obj (op ⦋n⦌)) :=
  NatIso.ofComponents (fun d ↦ (markedExtendedBarDegreeRelativeNerveEquiv i F x d n).toIso) (by
    intro d e k
    apply ConcreteCategory.hom_ext
    intro z
    exact markedExtendedBarDegreeRelativeNerveEquiv_naturality i F x d n k z)

/-- The exact evaluated left-extension diagram and the transpose of
the native relative factorization nerves agree in both indices. -/
def markedExtendedBarRelativeBisimplicialIso :
    markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x ⋙ MarkedSSet.forget ≅
      transposeSimplicialSpace (markedBarRelativeBisimplicial i F x) :=
  NatIso.ofComponents (fun q ↦ nativeNerveComponent i F x q.unop.len) (by
    intro q r k
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    exact markedExtendedBarDegreeRelativeNerveEquiv_horizontal i F x d k.unop z)

/-- The original enriched relabeling gives the strict map of relative
factorization nerves in both simplicial indices. -/
def markedBarRelativeBisimplicialRelabel {A : SmallSimplicialCategory.{u}} (j : A ⟶ B) :
    markedBarRelativeBisimplicial (j ≫ i) F x ⟶ markedBarRelativeBisimplicial i F x where
  app d := nerveFunctor.map (markedBarRelativeRelabel i F x j d).toCatHom
  naturality d e k := by
    change (nerveFunctor.{u, u}).map (markedBarRelativeDegreeMap (j ≫ i) F x k).toCatHom ≫ _ =
      _ ≫ (nerveFunctor.{u, u}).map (markedBarRelativeDegreeMap i F x k).toCatHom
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (nerveFunctor.{u, u}).map
      (Cat.ext (markedBarRelativeRelabel_vertical i F x j k).symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
