module

public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
public import HigherToposTheory.Chapter7.ParameterizedPresheafDiagonalRelativeCores
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter6.FibrewiseComponents

/-! The exact evaluation out of the relative cores of a pullback total agrees on
both original projections with the product of the relative core evaluations. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {T P Q S : SSet.{u}} {f : T ⟶ P} {g : T ⟶ Q} {p : P ⟶ S} {q : Q ⟶ S}

/-- The standard-simplex diagram of the original relative core products. -/
abbrev relativeDiagramCoreSimplicialProducts (p : P ⟶ S) (hq : IsCartesianFibration q) :
    BisimplicialDiagonal.Diagram.{u} :=
  SSet.stdSimplex.op ⋙ relativeDiagramCoreProducts p hq ⋙ Over.forget S

/-- Apply diagonal evaluation to the existing relative core product comparison. -/
def relativeDiagramCoreProductDiagonalEvaluation (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (ht : IsCartesianFibration (g ≫ q)) :
    diagonal.obj (relativeDiagramCoreSimplicialProducts p hq) ⟶ T :=
  diagonal.map (CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerLeft SSet.stdSimplex.op
    (relativeDiagramCoreProductsComparison h hp hq ht)) (Over.forget S)) ≫
    relativeDiagramCoreDiagonalEvaluation ht

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDiagramCoreProductDiagonalEvaluation_app
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (ht : IsCartesianFibration (g ≫ q)) (n : SimplexCategory)
    (x : (pullback p (relativeDiagramCoreBase q (stdSimplex.obj n))).obj (op n)) :
    let K := stdSimplex.obj n
    let i := stdSimplex.objEquiv.symm (𝟙 n)
    let u := SSet.yonedaEquiv.symm x
    (relativeDiagramCoreProductDiagonalEvaluation h hp hq ht).app (op n) x =
      ((K ◁ u) ≫ productCoreTotalEval h K).app (op n) (i, i) := by
  intro K i u
  let m := relativeDiagramCoreProductMap h hp hq K
  let r := (relativeDiagramCoreToCotensor ht).app (op n)
  have hm : m ≫ r = curry (productCoreTotalEval h K) := by
    change m ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι ≫
      relativeDiagramForgetBase (g ≫ q) K = _
    rw [← Category.assoc, relativeDiagramCoreProductMap_ι]
    exact pullback.lift_fst _ _ _
  let a : ((ihom K).obj T).obj (op n) := r.app (op n) (m.app (op n) x)
  have ha : SSet.yonedaEquiv.symm a = u ≫ (m ≫ r) := by
    apply SSet.yonedaEquiv.injective
    dsimp only [u, a]
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app_apply]
    rfl
  change (uncurry (SSet.yonedaEquiv.symm a)).app (op n) (i, i) = _
  rw [ha, hm, uncurry_natural_left, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
/-- The same pointed total receives the diagonal evaluation, with its original parameter
projection and the original index evaluation as its two coordinates. -/
theorem relativeDiagramCoreProductDiagonalEvaluation_projections_app
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (ht : IsCartesianFibration (g ≫ q)) (n : SimplexCategory)
    (x : (pullback p (relativeDiagramCoreBase q (stdSimplex.obj n))).obj (op n)) :
    let K := stdSimplex.obj n
    let a := relativeDiagramCoreProductDiagonalEvaluation h hp hq ht
    (a ≫ f).app (op n) x = (pullback.fst p (relativeDiagramCoreBase q K)).app (op n) x ∧
      (a ≫ g).app (op n) x = (relativeDiagramCoreDiagonalEvaluation hq).app (op n)
        ((pullback.snd p (relativeDiagramCoreBase q K)).app (op n) x) := by
  intro K a
  let i := stdSimplex.objEquiv.symm (𝟙 n)
  let u := SSet.yonedaEquiv.symm x
  have hu : u.app (op n) i = x := Equiv.apply_symm_apply SSet.yonedaEquiv x
  have ha := relativeDiagramCoreProductDiagonalEvaluation_app h hp hq ht n x
  constructor
  · change f.app (op n) (a.app (op n) x) = _
    rw [ha]
    change ((K ◁ u) ≫ productCoreTotalEval h K ≫ f).app (op n) (i, i) = _
    rw [productCoreTotalEval_f, whiskerLeft_snd_assoc]
    exact congrArg (fun y ↦ (pullback.fst p (relativeDiagramCoreBase q K)).app (op n) y) hu
  · change g.app (op n) (a.app (op n) x) = _
    rw [ha]
    change ((K ◁ u) ≫ productCoreTotalEval h K ≫ g).app (op n) (i, i) = _
    rw [productCoreTotalEval_g, ← uncurry_natural_left]
    let r := (relativeDiagramCoreToCotensor hq).app (op n)
    let m := pullback.snd p (relativeDiagramCoreBase q K)
    let y : ((ihom K).obj Q).obj (op n) := r.app (op n) (m.app (op n) x)
    have hy : SSet.yonedaEquiv.symm y = u ≫ productCoreRightDiagram p q K := by
      apply SSet.yonedaEquiv.injective
      dsimp only [u, y]
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    change (uncurry (u ≫ productCoreRightDiagram p q K)).app (op n) (i, i) =
      (uncurry (SSet.yonedaEquiv.symm y)).app (op n) (i, i)
    rw [hy]

set_option backward.isDefEq.respectTransparency false in
private def relativeDiagramCoreProductDiagonalFst (p : P ⟶ S) (hq : IsCartesianFibration q) :
    diagonal.obj (relativeDiagramCoreSimplicialProducts p hq) ⟶ P where
  app n := (pullback.fst p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).app n
  naturality {m n} θ := by
    apply ConcreteCategory.hom_ext
    intro x
    let a := stdSimplex.map θ.unop
    let t := relativeDiagramCoreProductRestrict p hq a
    let l := pullback.fst p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))
    change l.app n ((pullback p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).map θ (t.app m x)) =
      P.map θ ((pullback.fst p (relativeDiagramCoreBase q (stdSimplex.obj m.unop))).app m x)
    rw [NatTrans.naturality_apply]
    exact congrArg (fun z ↦ P.map θ (z.app m x)) (relativeDiagramCoreProductRestrict_fst p hq a)

set_option backward.isDefEq.respectTransparency false in
private def relativeDiagramCoreProductDiagonalSnd (p : P ⟶ S) (hq : IsCartesianFibration q) :
    diagonal.obj (relativeDiagramCoreSimplicialProducts p hq) ⟶
      diagonal.obj (relativeDiagramCoreSimplicialDiagram hq) where
  app n := (pullback.snd p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).app n
  naturality {m n} θ := by
    apply ConcreteCategory.hom_ext
    intro x
    let a := stdSimplex.map θ.unop
    let t := relativeDiagramCoreProductRestrict p hq a
    let l := pullback.snd p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))
    let N := relativeDiagramCore q (stdSimplex.obj n.unop)
    change l.app n ((pullback p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).map θ (t.app m x)) =
      N.map θ ((relativeDiagramCoreRestrict hq a).app m
        ((pullback.snd p (relativeDiagramCoreBase q (stdSimplex.obj m.unop))).app m x))
    rw [NatTrans.naturality_apply]
    exact congrArg (fun z ↦ N.map θ (z.app m x)) (relativeDiagramCoreProductRestrict_snd p hq a)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_relativeDiagramCoreProductDiagonal (p : P ⟶ S) (hq : IsCartesianFibration q) :
    IsPullback (relativeDiagramCoreProductDiagonalFst p hq) (relativeDiagramCoreProductDiagonalSnd p hq)
      p (relativeDiagramCoreDiagonalProjection hq) := by
  apply isPullback_of_isPullback_app
  · apply NatTrans.ext
    funext n
    exact congr_app (pullback.condition (f := p) (g := relativeDiagramCoreBase q (stdSimplex.obj n.unop))) n
  · intro n
    exact (IsPullback.of_hasPullback p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).app n

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the actual product diagram is the pullback of the original
index evaluation along the original pointed total projection. Its other leg takes
the original core-product second projection in every degree. -/
theorem exists_isPullback_relativeDiagramCoreProductDiagonalEvaluation
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (ht : IsCartesianFibration (g ≫ q)) :
    ∃ e : diagonal.obj (relativeDiagramCoreSimplicialProducts p hq) ⟶
        diagonal.obj (relativeDiagramCoreSimplicialDiagram hq),
      IsPullback (relativeDiagramCoreProductDiagonalEvaluation h hp hq ht) e g
        (relativeDiagramCoreDiagonalEvaluation hq) ∧
      ∀ n, e.app n = (pullback.snd p (relativeDiagramCoreBase q (stdSimplex.obj n.unop))).app n := by
  let a := relativeDiagramCoreProductDiagonalEvaluation h hp hq ht
  let l := relativeDiagramCoreProductDiagonalFst p hq
  let e := relativeDiagramCoreProductDiagonalSnd p hq
  have hf : a ≫ f = l := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (relativeDiagramCoreProductDiagonalEvaluation_projections_app h hp hq ht n.unop x).1
  have hg : a ≫ g = e ≫ relativeDiagramCoreDiagonalEvaluation hq := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (relativeDiagramCoreProductDiagonalEvaluation_projections_app h hp hq ht n.unop x).2
  have hP := isPullback_relativeDiagramCoreProductDiagonal p hq
  change IsPullback l e p (relativeDiagramCoreDiagonalProjection hq) at hP
  rw [← relativeDiagramCoreDiagonalEvaluation_comp hq, ← hf] at hP
  exact ⟨e, hP.of_right hg h, fun _ ↦ rfl⟩

end
end HigherToposTheory
