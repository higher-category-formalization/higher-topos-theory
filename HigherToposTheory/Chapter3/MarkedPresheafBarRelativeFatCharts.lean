module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- The original sharply marked weight, at a specified ordinal. -/
abbrev relativeFatWeight (n : ℕ) : MarkedSSet.{u} :=
  sharp.obj (Δ[n] : SSet.{u})

/-- The evaluated original left extension in one horizontal degree. -/
abbrev relativeFatValue (n : ℕ) : MarkedSSet.{u} :=
  ((extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌)))

private def relativeFatChartUnderlying (n : ℕ) :
    (relativeFatWeight n ⊗ relativeFatValue i F x n).obj ⟶ (relativeFreshMixedMarkedNerve i F x).obj where
  app d := ↾fun v ↦ FreshIdentity.diagonalChart (relativeCategoryRows i F x)
    (stdSimplex.objEquiv v.1) (markedExtendedBarDegreeRelativeNerveEquiv i F x d n v.2)
  naturality d e k := by
    obtain ⟨m, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    obtain ⟨l, rfl⟩ : ∃ n, e = op ⦋n⦌ := ⟨e.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨s, a⟩
    change FreshIdentity.diagonalChart (relativeCategoryRows i F x)
      (k.unop ≫ stdSimplex.objEquiv s)
      (markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋l⦌) n ((relativeFatValue i F x n).obj.map k a)) =
      (FreshIdentity.diagonalNerve (relativeCategoryRows i F x)).map k
        (FreshIdentity.diagonalChart (relativeCategoryRows i F x) (stdSimplex.objEquiv s)
          (markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n a))
    rw [FreshIdentity.diagonalChart_map]
    exact congrArg (FreshIdentity.diagonalChart (relativeCategoryRows i F x) (k.unop ≫ stdSimplex.objEquiv s))
      (markedExtendedBarDegreeRelativeNerveEquiv_naturality i F x _ n k a)

/-- The original fat cell with its sharp weight maps to the actual
fresh relative nerve with the original coefficient marking. -/
def relativeFatChart (n : ℕ) :
    relativeFatWeight n ⊗ relativeFatValue i F x n ⟶ relativeFreshMixedMarkedNerve i F x where
  hom := relativeFatChartUnderlying i F x n
  map_mem {e} he := by
    let A := relativeFatWeight.{u} n
    let V := relativeFatValue i F x n
    let w := (SSet.yonedaEquiv (X := (A ⊗ V).obj)) e
    let b := markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) n w.2
    let s := stdSimplex.objEquiv w.1
    have hv := ((mem_tensorObj_marked_iff A V e).1 he).2
    have hc := (markedExtendedBarDegree_mem_iff_finalCoefficient i F x n (e ≫ (snd A V).hom)).1 hv
    unfold extendedEdgeCoefficientMarked at hc
    rw [SSet.yonedaEquiv_comp] at hc
    have h : e ≫ relativeFatChartUnderlying i F x n =
        SSet.yonedaEquiv.symm (FreshIdentity.diagonalChart (relativeCategoryRows i F x) s b) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [h]
    exact relativeFreshMarked_of_chain i F x s b hc

/-- The original horizontal operator transports the relative word and
the coefficient exactly as in the coordinate restriction of the fat
chart. -/
theorem relativeFatChart_dinatural {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k] :
    (sharp.map (stdSimplex.map k) ▷ relativeFatValue i F x n) ≫ relativeFatChart i F x n =
      (relativeFatWeight m ◁ (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x).map k.op) ≫ relativeFatChart i F x m := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, a⟩
  let z := stdSimplex.objEquiv s
  let b := markedExtendedBarDegreeRelativeNerveEquiv i F x d n a
  let b' := markedExtendedBarDegreeRelativeNerveEquiv i F x d m
    (((markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x).map k.op).hom.app d a)
  change FreshIdentity.diagonalChart (relativeCategoryRows i F x) (z ≫ k) b =
    FreshIdentity.diagonalChart (relativeCategoryRows i F x) z b'
  rw [FreshIdentity.diagonalChart_face]
  exact congrArg (FreshIdentity.diagonalChart (relativeCategoryRows i F x) z)
    (markedExtendedBarDegreeRelativeNerveEquiv_horizontal i F x d k a).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
