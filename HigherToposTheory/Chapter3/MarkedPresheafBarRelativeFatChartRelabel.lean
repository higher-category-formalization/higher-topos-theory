module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatCharts
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- Relabeling the original sharply marked fat chart acts on its
original extended coefficient and keeps its actual weight. -/
theorem relativeFatChart_composedRelabel (n : ℕ) :
    (relativeFatWeight n ◁ (evaluate x).map (markedBarComposedDegreeRelabel i j F (op ⦋n⦌))) ≫
      relativeFatChart i F x n =
    relativeFatChart (j ≫ i) F x n ≫ relativeFreshMixedMarkedNerveRelabel i j F x := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  obtain ⟨m, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨s, a⟩
  let k := (evaluate x).map (markedBarComposedDegreeRelabel i j F (op ⦋n⦌))
  let z := SSet.stdSimplex.objEquiv s
  let b := markedExtendedBarDegreeRelativeNerveEquiv (j ≫ i) F x (op ⦋m⦌) n a
  change FreshIdentity.diagonalChart (relativeCategoryRows i F x) z
      (markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n (k.hom.app _ a)) =
    (relativeFreshMixedMarkedNerveRelabel i j F x).hom.app _
      (FreshIdentity.diagonalChart (relativeCategoryRows (j ≫ i) F x) z b)
  rw [relativeFreshMixedMarkedNerveRelabel_chartValue]
  exact congrArg (FreshIdentity.diagonalChart (relativeCategoryRows i F x) z)
    (markedExtendedBarDegreeRelativeNerveEquiv_relabel i j F x (op ⦋m⦌) n a)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
