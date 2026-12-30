module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientRepresentation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientRepresentation
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# The actual classifier map and the raw categorical coefficient

Forgetting the geometric marking gives literal categorical postcomposition.
Its identity value evaluates to a categorical equivalence.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

/-- The actual slice diagram with its geometric-morphism marking forgotten. -/
abbrev actualSliceRawClassifierDiagram
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :=
  actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι

/-- The small categorical coefficient of the actual slice at a space. -/
abbrev actualSliceRawClassifierCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) : SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv (SSet.opObjEquiv ((actualSliceRawClassifierDiagram ψ).app (op ⦋0⦌) (ULift.up K)))

/-- The raw classifier restricted to a space is the point of its categorical coefficient. -/
theorem actualSliceRawClassifierPoint_eq
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    (SSet.const (ULift.up K) : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u}) ≫
        actualSliceRawClassifierDiagram ψ = SSet.const (categoricalClassifierVertex (actualSliceRawClassifierCoefficient ψ K)) := by
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
  rw [SSet.const_comp k (actualSliceRawClassifierDiagram ψ)]
  change SSet.const ((actualSliceRawClassifierDiagram ψ).app (op ⦋0⦌) (ULift.up K)) =
    SSet.const (SSet.opObjEquiv.symm (catInfinity.vertexEquiv.symm (catInfinity.vertexEquiv _)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Forget the geometric-morphism marking after the actual classifier slice
map, retaining the same represented point on the original space diagram. -/
def actualSliceClassifierForgetToRawCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let b := actualSliceOppositeBase ψ
    let d : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const (ULift.up K)
    (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b))) ⟶
      classifierCoefficientOver (actualSliceRawClassifierDiagram ψ) (actualSliceRawClassifierCoefficient ψ K) := by
  intro b d
  let v := SSet.opFunctor.map LTop.{u}.ι
  let χ := actualSliceRawClassifierDiagram ψ
  let w := categoricalClassifierVertex (actualSliceRawClassifierCoefficient ψ K)
  let p := simplicialOvercategoryProjection (d ≫ b)
  let q := simplicialOvercategoryProjection (SSet.const w : Δ[0] ⟶ catInfinity.{u + 1}.op)
  let e : (d ≫ b) ≫ v = SSet.const w := (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ K)
  let u := simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory e)
  have hu : u ≫ q = p ≫ v := by
    unfold u
    rw [Category.assoc, simplicialOvercategory_eqToHom_projection e,
      simplicialOvercategoryPostcomp_projection]
  let f := pullback.lift (pullback.fst p b ≫ u) (pullback.snd p b) (by
    rw [Category.assoc, hu, pullback.condition_assoc])
  exact Over.homMk f (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The composite through the geometric classifier acts by literal
postcomposition with its underlying categorical diagram. -/
theorem actualSliceClassifierSliceMap_comp_forget_left_fst
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let d : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const (ULift.up K)
    let χ := actualSliceRawClassifierDiagram ψ
    let w := categoricalClassifierVertex (actualSliceRawClassifierCoefficient ψ K)
    let q := simplicialOvercategoryProjection (SSet.const w : Δ[0] ⟶ catInfinity.{u + 1}.op)
    (actualSliceClassifierSliceMap ψ K ≫ actualSliceClassifierForgetToRawCoefficient ψ K).left ≫
        pullback.fst q χ =
      simplicialOvercategoryPostcomp d χ ≫
        eqToHom (congrArg simplicialOvercategory (actualSliceRawClassifierPoint_eq ψ K)) := by
  intro d χ w q
  let b := actualSliceOppositeBase ψ
  let v := SSet.opFunctor.map LTop.{u}.ι
  let e : (d ≫ b) ≫ v = SSet.const w := (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ K)
  let u := simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory e)
  have huName : (actualSliceClassifierForgetToRawCoefficient ψ K).left ≫ pullback.fst q χ =
      pullback.fst (simplicialOvercategoryProjection (d ≫ b)) b ≫ u := pullback.lift_fst _ _ _
  have hpost : (actualSliceClassifierSliceMap ψ K).left ≫
      pullback.fst (simplicialOvercategoryProjection (d ≫ b)) b = simplicialOvercategoryPostcomp d b := by
    unfold actualSliceClassifierSliceMap
    exact pullback.lift_fst _ _ _
  rw [Over.comp_left, Category.assoc, huName, ← Category.assoc, hpost]
  have hcomp := simplicialOvercategoryPostcomp_comp_eq d b v (rfl : b ≫ v = χ)
  have he : eqToHom (congrArg simplicialOvercategory e) =
      eqToHom (congrArg simplicialOvercategory ((Category.assoc d b v).trans
        (congrArg (d ≫ ·) (rfl : b ≫ v = χ)))) ≫
      eqToHom (congrArg simplicialOvercategory (actualSliceRawClassifierPoint_eq ψ K)) := by
    rw [eqToHom_trans]
  change simplicialOvercategoryPostcomp d b ≫
      (simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory e)) = _
  conv_lhs => rw [he]
  simpa only [Category.assoc] using
    congrArg (· ≫ eqToHom (congrArg simplicialOvercategory (actualSliceRawClassifierPoint_eq ψ K))) hcomp


set_option backward.isDefEq.respectTransparency false in
/-- The composite raw representable map sends the identity of the space to
the literal identity of the corresponding categorical coefficient. -/
theorem actualSliceClassifierSliceMap_comp_forget_identity_fst
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let χ := actualSliceRawClassifierDiagram ψ
    let w := categoricalClassifierVertex (actualSliceRawClassifierCoefficient ψ K)
    let q := simplicialOvercategoryProjection (SSet.const w : Δ[0] ⟶ catInfinity.{u + 1}.op)
    let x : (simplicialOvercategory d) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K ≫ actualSliceClassifierForgetToRawCoefficient ψ K
    (pullback.fst q χ).app (op ⦋0⦌) (f.left.app (op ⦋0⦌) x) =
      overcategoryVertex (Edge.id w) := by
  intro B k d χ w q x f
  have hw : χ.app (op ⦋0⦌) k = w := by
    have h := congrArg SSet.yonedaEquiv (actualSliceRawClassifierPoint_eq ψ K)
    change SSet.yonedaEquiv (d ≫ χ) = SSet.yonedaEquiv (SSet.const w) at h
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  have hMap := actualSliceClassifierSliceMap_comp_forget_left_fst ψ K
  have hApp := ConcreteCategory.congr_hom (congr_app hMap (op ⦋0⦌)) x
  change (pullback.fst q χ).app (op ⦋0⦌) (f.left.app (op ⦋0⦌) x) =
    ((simplicialOvercategoryPostcomp d χ ≫
      eqToHom (congrArg simplicialOvercategory (actualSliceRawClassifierPoint_eq ψ K))).app (op ⦋0⦌)) x at hApp
  rw [hApp]
  have compare {y : (catInfinity.{u + 1}.op) _⦋0⦌} (h : χ.app (op ⦋0⦌) k = y)
      (e : d ≫ χ = SSet.const y) :
      ((simplicialOvercategoryPostcomp d χ ≫
        eqToHom (congrArg simplicialOvercategory e)).app (op ⦋0⦌)) x =
        overcategoryVertex (Edge.id y) := by
    subst y
    have he : e = SSet.const_comp k χ := Subsingleton.elim _ _
    rw [he, ← pointSliceMap_eq χ k, show x = overcategoryVertex (Edge.id k) from rfl,
      pointSliceMap_overcategoryVertex, Edge.map_id]
  exact compare hw (actualSliceRawClassifierPoint_eq ψ K)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A represented coefficient vertex whose arrow leg is the literal identity
evaluates to a categorical equivalence in the actual fiber after base change. -/
theorem categoricalEquivalences_classifierCoefficientComparisonOver_of_identity
    {S : SSet.{v + 1}} (χ : S ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v})
    (x : (classifierCoefficientOver χ D).left _⦋0⦌)
    (hx : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (categoricalClassifierVertex D) : Δ[0] ⟶ catInfinity.{v}.op)) χ).app (op ⦋0⦌) x =
        overcategoryVertex (Edge.id (categoricalClassifierVertex D))) :
    categoricalEquivalences (coefficientVertexFunctor (cartesianClassifierPullback_rlp χ)
      ((classifierCoefficientComparisonOver χ D).left.app (op ⦋0⦌) x)) := by
  let B := catInfinity.{v}.op
  let P₀ := classifierCoefficientOver (𝟙 B) D
  let Z := cartesianClassifierPullback (𝟙 B)
  let Z' := cartesianClassifierPullback χ
  let K := catInfinity.lift D
  let w := categoricalClassifierVertex D
  let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v + 1}) ⟶ B)
  let p := MarkedSSet.coefficientProjection K Z
  let m := classifierCoefficientPullbackMap (𝟙 B) D
  let i := classifierCoefficientOverBaseChangeIso χ D
  let y : (pullback p χ) _⦋0⦌ := ((i.hom ≫ (Over.pullback χ).map m).left.app (op ⦋0⦌)) x
  let y₀ := (pullback.fst p χ).app (op ⦋0⦌) y
  let hU := ((i.hom.left ≫ pullback.fst P₀.hom χ).app (op ⦋0⦌)) x
  let eU := cartesianClassifierPullbackBaseChangeIso χ
  let hZ := cartesianClassifierPullback_rlp (𝟙 B)
  let hZ' := cartesianClassifierPullback_rlp χ
  have hy : y₀ = m.left.app (op ⦋0⦌) hU := by
    have hMap : (i.hom ≫ (Over.pullback χ).map m).left ≫ pullback.fst p χ =
        (i.hom.left ≫ pullback.fst P₀.hom χ) ≫ m.left := by
      rw [Over.comp_left, Category.assoc, Category.assoc]
      exact congrArg (i.hom.left ≫ ·) (pullback.lift_fst _ _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hMap (op ⦋0⦌)) x
  have hh : (pullback.fst π (𝟙 B)).app (op ⦋0⦌) hU = (pullback.fst π χ).app (op ⦋0⦌) x := by
    have hMap : i.hom.left ≫ pullback.fst P₀.hom χ ≫ pullback.fst π (𝟙 B) =
        pullback.fst π χ := by
      have hInvFst : (pullbackLeftPullbackSndIso π (𝟙 B) χ).inv ≫
          pullback.fst P₀.hom χ ≫ pullback.fst π (𝟙 B) = pullback.fst π (χ ≫ 𝟙 B) := by
        rw [Iso.inv_comp_eq]
        exact (pullbackLeftPullbackSndIso_hom_fst π (𝟙 B) χ).symm
      change ((pullback.congrHom rfl (Category.comp_id χ)).symm ≪≫
          (pullbackLeftPullbackSndIso π (𝟙 B) χ).symm).hom ≫ pullback.fst P₀.hom χ ≫
        pullback.fst π (𝟙 B) = _
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, hInvFst, pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hMap (op ⦋0⦌)) x
  have hUid : hU = universalClassifierIdVertex D := by
    let j := pullback.fst π (𝟙 B)
    let : IsIso j := by
      dsimp only [j]
      infer_instance
    apply SSet.yonedaEquiv.symm.injective
    apply (cancel_mono j).mp
    have h : (SSet.const hU : (Δ[0] : SSet.{v + 1}) ⟶ P₀.left) ≫ j =
        SSet.const (universalClassifierIdVertex D) ≫ j := by
      rw [universalClassifierIdVertex_fst]
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (hh.trans hx))
    simpa only [SSet.yonedaEquiv_symm_zero] using h
  have hId : categoricalEquivalences (coefficientVertexFunctor hZ y₀) := by
    rw [hy, hUid]
    exact isCategoricalEquivalence_universalClassifierCoeff_id D
  obtain ⟨fib, hFib⟩ := coefficientVertexFunctor_baseChange_post χ hZ hZ' eU y
  let fm := (coefficientProjectionBaseChangeIso K Z χ).hom ≫ coefficientProjectionPost K eU.hom
  let x' := fm.left.app (op ⦋0⦌) y
  have hx' : (classifierCoefficientComparisonOver χ D).left.app (op ⦋0⦌) x = x' := by
    have hc : classifierCoefficientComparisonOver χ D = (i.hom ≫ (Over.pullback χ).map m) ≫ fm := by
      unfold classifierCoefficientComparisonOver fm eU i m
      simp only [Category.assoc]
      rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun a ↦ a.left) hc) (op ⦋0⦌)) x
  rw [hx']
  exact categoricalEquivalences.of_postcomp _ fib.hom (categoricalEquivalences.of_isIso _)
    (hFib.symm ▸ hId)


set_option backward.isDefEq.respectTransparency false in
/-- The raw evaluation of the actual classifier map at the literal identity
of a space is an equivalence of categorical coefficients. -/
theorem categoricalEquivalences_actualSliceClassifierSliceMap_identity_evaluation
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const k
    let v : (simplicialOvercategory d) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫
      classifierCoefficientComparisonOver χ D
    categoricalEquivalences (coefficientVertexFunctor (cartesianClassifierPullback_rlp χ)
      (f.left.app (op ⦋0⦌) v)) := by
  intro χ D k d v f
  exact categoricalEquivalences_classifierCoefficientComparisonOver_of_identity χ D
    ((actualSliceClassifierSliceMap ψ K ≫ actualSliceClassifierForgetToRawCoefficient ψ K).left.app
      (op ⦋0⦌) v) (actualSliceClassifierSliceMap_comp_forget_identity_fst ψ K)

end
end HigherToposTheory.ToposShape
