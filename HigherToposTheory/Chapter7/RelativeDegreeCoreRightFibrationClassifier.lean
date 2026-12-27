module

public import HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres
public import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
public import Mathlib.CategoryTheory.Functor.Currying
import all HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres
import all HigherToposTheory.Chapter6.FilteredToposEvaluation
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-! The actual standard-simplex relative degree-core map of a pointed right
fibration has a single chosen classifier over the entire site and arrow shape. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual comparison of the pointed and unpointed degree cores,
on the original opposite site. -/
@[expose]
def relativeDiagramDegreeCoresRightFibrationMapOverOpposite
    {T E B : SSet.{u}} {g : T ⟶ E} {q : E ⟶ B}
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) :
    relativeDiagramDegreeCoresOverOpposite hT ⟶ relativeDiagramDegreeCoresOverOpposite hq :=
  Functor.whiskerLeft ((AsSmall.down (C := SimplexCategory)).op ⋙ stdSimplex.op)
    (Functor.whiskerRight (relativeDiagramCoresRightFibrationMap hg hq hT) (overOpFunctor B))

/-- The single strict diagram over the degree shape and the walking arrow.
Time zero is the pointed total and time one is the original index. -/
@[expose]
def relativeDiagramDegreeCoresRightFibrationArrow
    {T E B : SSet.{u}} {g : T ⟶ E} {q : E ⟶ B}
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) :
    ((AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2) ⥤ Over B.op :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (relativeDiagramDegreeCoresRightFibrationMapOverOpposite hg hq hT)).flip

set_option backward.isDefEq.respectTransparency false in
private theorem essentiallySmall_oppositeDegreeCoreFibre
    {E B : SSet.{u + 1}} {q : E ⟶ B} (hq : IsCartesianFibration q)
    (hSmall : ∀ (n : SimplexCategory) (b : Δ[0] ⟶ B),
      IsEssentiallySmallSpace.{u} (pullback (relativeDiagramCoreBase q (stdSimplex.obj n)) b))
    (d : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) (x : B.op _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
      (pullback ((relativeDiagramDegreeCoresOverOpposite hq).obj d).hom
        (SSet.const x : Δ[0] ⟶ B.op)) := by
  let n := AsSmall.down.obj d.unop
  let p := relativeDiagramCoreBase q (stdSimplex.obj n)
  let b := SSet.const (X := (Δ[0] : SSet.{u + 1})) (SSet.opObjEquiv x)
  have h := essentiallySmall_space_opposite (hSmall n b)
  have e : (pullback p b).op ≅ pullback (opFunctor.map p) (SSet.const x : Δ[0] ⟶ B.op) := by
    simpa only [Equiv.symm_apply_apply] using opFiberIso p (SSet.opObjEquiv x)
  exact essentiallySmallSpace_iso e h

private theorem leftFibrations_oppositeDegreeCore
    {E B : SSet.{u + 1}} {q : E ⟶ B} (hq : IsCartesianFibration q)
    (d : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) :
    leftFibrations ((relativeDiagramDegreeCoresOverOpposite hq).obj d).hom :=
  (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_relativeDiagramCoreBase hq _))

set_option backward.isDefEq.respectTransparency false in
/-- The original classified index and its actual pointed total jointly have one
small classifier for the entire arrow of standard-simplex degree-core families. -/
theorem exists_smallCoherentCovariantClassifier_relativeDegreeCoreRightFibrationArrow
    {T E B : SSet.{u + 1}} [B.Quasicategory] {g : T ⟶ E} {q : E ⟶ B}
    {χ : B ⟶ ambientOppositeCatInfinity.{u}} (hq : ClassifiesLargeCartesianFibration q χ)
    (hg : IsRightFibration g)
    {a : T.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    {R : E.op ⟶ spaces.{u}}
    (hR : IsPullback a (opFunctor.map g) pointedSpacesProjection R) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2
    let hT := isCartesianFibration_comp hg.isCartesianFibration hq.1
    let F := relativeDiagramDegreeCoresRightFibrationArrow
      ((isRightFibration_iff_rightFibrations _).1 hg) hq.1 hT
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    ∃ c : B.op ⊗ nerve D ⟶ spaces.{u},
      (∃ (G : D ⥤ Over B.op) (η : F ⟶ G), (∀ d, covariantHEquivalences B.op (η.app d)) ∧
        leftFibrations (relativeNerveOverProjection G) ∧
        LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection G)))
          (Over.mk (pullback.snd pointedSpacesProjection (U.map c ≫ spacesValueUniverseLift.{u})))) ∧
      ∀ d, let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
           LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro D hT F U
  apply exists_smallCoherentCovariantDiagramClassifier_of_smallFibres F
  · rintro ⟨d, i⟩
    fin_cases i
    · exact leftFibrations_oppositeDegreeCore hT d
    · exact leftFibrations_oppositeDegreeCore hq.1 d
  · rintro ⟨d, i⟩ x
    fin_cases i
    · exact essentiallySmall_oppositeDegreeCoreFibre hT
        (fun n b ↦ isEssentiallySmallSpace_pointedRelativeDiagramCoreDegreeFiber hq hg hR n.len b) d x
    · exact essentiallySmall_oppositeDegreeCoreFibre hq.1
        (fun n b ↦ isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified hq n.len b) d x

end
end HigherToposTheory
