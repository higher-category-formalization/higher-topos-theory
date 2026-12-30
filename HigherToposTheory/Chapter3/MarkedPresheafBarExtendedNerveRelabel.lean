module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedRelabelCharts
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedRelabelCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainRelabel

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- On every original evaluated bar degree, the actual marked left
extension relabel agrees with the strict native factorization map. -/
theorem markedExtendedBarDegreeRelativeNerveEquiv_relabel (d : SimplexCategoryᵒᵖ) (n : ℕ)
    (a : ((extend (j ≫ i) ⋙ evaluate x).obj
      ((markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F)).obj (op ⦋n⦌))).obj.obj d) :
    markedExtendedBarDegreeRelativeNerveEquiv i F x d n
      (((evaluate x).map (markedBarComposedDegreeRelabel i j F (op ⦋n⦌))).hom.app d a) =
    markedExtendedBarDegreeRelativeNerveEquiv (j ≫ i) F x d n a ⋙ markedBarRelativeRelabel i F x j d := by
  let e := markedExtendedBarDegreeCoefficientIso (j ≫ i) F x d n
  obtain ⟨⟨b, v⟩, hv⟩ := e.symm.toEquiv.surjective a
  have hva : (markedExtendedBarDegreeCoefficientInclusion (j ≫ i) F x n b).hom.app d v = a :=
    (markedExtendedBarDegreeCoefficientIso_inv (j ≫ i) F x d n b v).symm.trans hv
  let r := (evaluate x).map (markedBarComposedDegreeRelabel i j F (op ⦋n⦌))
  let s := markedExtendedBarCoefficientRelabel i j F x n b
  have h := congrArg (fun f : markedExtendedBarCoefficient (j ≫ i) F x n b ⟶
      ((extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))) ↦
        f.hom.app d v) (markedExtendedBarDegreeCoefficientInclusion_relabel i j F x n b)
  change r.hom.app d ((markedExtendedBarDegreeCoefficientInclusion (j ≫ i) F x n b).hom.app d v) =
    (markedExtendedBarDegreeCoefficientInclusion i F x n (j.obj ∘ b)).hom.app d (s.hom.app d v) at h
  change markedExtendedBarDegreeRelativeNerveEquiv i F x d n (r.hom.app d a) = _
  rw [← hva, h, markedExtendedBarDegreeRelativeNerveEquiv_inclusion, markedExtendedBarDegreeRelativeNerveEquiv_inclusion,
    ← markedBarRelativeChain_toRelativeCategory_relabel]
  rcases v with ⟨g, w⟩
  exact congrArg MarkedBarRelativeChain.toRelativeCategory
    (markedBarRelativeChainOfCoefficient_relabel i j F x d n b g w).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
