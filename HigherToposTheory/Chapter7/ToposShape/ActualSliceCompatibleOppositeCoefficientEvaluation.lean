module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeGraphPoint
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedFiber

/-!
# Compatible opposite coefficient charts at the literal identity

The identity equivalences compare the strict point charts without
changing the coefficient arrow in the whole-base raw graph homotopy.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory.ToposShape

noncomputable section

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_categoricalEquivalence_lift_oppositeCoefficient (D : SmallQuasicategory.{v}) :
    ∃ r : (catInfinity.lift D).op ⟶ catInfinity.lift (oppositeCoefficient D),
      categoricalEquivalences r := by
  let U := SSet.uliftFunctor.{v + 1, v}
  let d := catInfinity.vertexEquiv.symm D
  let d' := (catInfinityOpposite.{v}).app (op ⦋0⦌) d
  have h := areHomotopic_const_comp_catInfinityOpposite (T := (Δ[0] : SSet.{v + 1})) D
  rw [SSet.const_comp] at h
  obtain ⟨g, hg⟩ := exists_categoricalEquivalence_of_homotopic_catInfinity_points h
  have hC : oppositeCoefficient D = catInfinity.vertexEquiv d' := rfl
  let i : (oppositeCoefficient D).1 ⟶ D.1.op :=
    eqToHom (congrArg Subtype.val hC) ≫ g ≫ eqToHom (congrArg Subtype.val
      (Equiv.apply_symm_apply catInfinity.vertexEquiv (oppositeQuasicategory D)))
  have hi : categoricalEquivalences i :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hg (categoricalEquivalences.of_isIso _))
  let : (oppositeCoefficient D).1.Quasicategory := (oppositeCoefficient D).2
  let : D.1.Quasicategory := D.2
  let : D.1.op.Quasicategory := quasicategory_op
  obtain ⟨j, hj₁, hj₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hi
  have hj : categoricalEquivalences j := (categoricalEquivalences_iff_exists_inverse _).2 ⟨i, hj₂, hj₁⟩
  refine ⟨(uliftOpIso D.1).inv ≫ U.map j, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_uliftFunctor_map hj)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_categoricalEquivalence_compatible_with_two_charts
    {A B C : SSet.{v}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (f : A ⟶ B) (g : A ⟶ C) (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    ∃ h : B ⟶ C, categoricalEquivalences h ∧ AreHomotopic (f ≫ h) g := by
  obtain ⟨i, hfi, hif⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hf
  have hi : categoricalEquivalences i := (categoricalEquivalences_iff_exists_inverse _).2 ⟨f, hif, hfi⟩
  let h := i ≫ g
  refine ⟨h, categoricalEquivalences.comp_mem _ _ hi hg, ?_⟩
  have H : AreHomotopic (f ≫ i) (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfi
  simpa only [h, Category.assoc, Category.id_comp] using H.comp_right g

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_opposite_coefficient_chart_matched_to_graph
    {A W W' : SSet.{v + 1}} [W.Quasicategory] [W'.Quasicategory] (D : SmallQuasicategory.{v})
    (e : A ⟶ catInfinity.lift D) (F : catInfinity.lift D ⟶ W)
    (F' : catInfinity.lift (oppositeCoefficient D) ⟶ W') (α : A ⟶ W)
    (hF : categoricalEquivalences F) (hF' : categoricalEquivalences F')
    (h : AreHomotopic (SSet.opFunctor.map e ≫ SSet.opFunctor.map F) (SSet.opFunctor.map α)) :
    ∃ (r : (catInfinity.lift D).op ⟶ catInfinity.lift (oppositeCoefficient D)) (J : W.op ⟶ W'),
      categoricalEquivalences r ∧ categoricalEquivalences J ∧
        AreHomotopic (SSet.opFunctor.map F ≫ J) (r ≫ F') ∧
        AreHomotopic (SSet.opFunctor.map e ≫ r ≫ F') (SSet.opFunctor.map α ≫ J) := by
  obtain ⟨r, hr⟩ := exists_categoricalEquivalence_lift_oppositeCoefficient D
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let : (catInfinity.lift D).op.Quasicategory := quasicategory_op
  let : W.op.Quasicategory := quasicategory_op
  have hFop : categoricalEquivalences (SSet.opFunctor.map F) := (categoricalEquivalences_op_iff _).2 hF
  obtain ⟨J, hJ, hMatch⟩ := exists_categoricalEquivalence_compatible_with_two_charts
    (SSet.opFunctor.map F) (r ≫ F') hFop (categoricalEquivalences.comp_mem _ _ hr hF')
  refine ⟨r, J, hr, hJ, hMatch, ?_⟩
  have h₁ := hMatch.symm.comp_left (SSet.opFunctor.map e)
  have h₂ := h.comp_right J
  rw [Category.assoc] at h₂
  exact h₁.trans h₂

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientSection_basePoint_eq {B C : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (x : P.left _⦋0⦌) (f : P ⟶ Over.mk (MarkedSSet.coefficientProjection C Z))
    (b : (Δ[0] : SSet.{v}) ⟶ B) (h : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P.left) ≫ P.hom = b) :
    (SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌) (f.left.app (op ⦋0⦌) x)) :
      (Δ[0] : SSet.{v}) ⟶ B) = b := by
  have hW : f.left ≫ MarkedSSet.coefficientProjection C Z = P.hom := f.w
  have hx := congrArg (fun k : P.left ⟶ B ↦ k.app (op ⦋0⦌) x) hW
  exact (congrArg SSet.const hx).trans ((SSet.const_comp _ _).symm.trans h)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The opposite of a marked graph identified on the whole base
agrees at its represented identity with evaluation in a common strict
opposite chart. Both identity evaluations and the chart comparison
are categorical equivalences. -/
theorem exists_compatible_oppositeClassifierCoefficientEvaluation
    {B C : SSet.{v + 1}} {P : Over B}
    (χ : B ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v}) :
    let χ' := χ ≫ classifierOppositeMap
    let D' := oppositeCoefficient D
    let Z := cartesianClassifierPullback χ
    let Z' := cartesianClassifierPullback χ'
    let hZ := cartesianClassifierPullback_rlp χ
    let hZ' := cartesianClassifierPullback_rlp χ'
    ∀ (x : P.left _⦋0⦌) (r : P ⟶ classifierCoefficientOver χ D)
      (g : P ⟶ Over.mk (MarkedSSet.coefficientProjection C Z)) (e : C ⟶ catInfinity.lift D),
      let f := r ≫ classifierCoefficientComparisonOver χ D
      let f' := r ≫ classifierCoefficientOppositeMap χ D ≫ classifierCoefficientComparisonOver χ' D'
      let z := r.left.app (op ⦋0⦌) x
      let yf := f.left.app (op ⦋0⦌) x
      let yf' := f'.left.app (op ⦋0⦌) x
      let yg := g.left.app (op ⦋0⦌) x
      let w := categoricalClassifierVertex D
      let p := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op)
      (pullback.fst p χ).app (op ⦋0⦌) z = overcategoryVertex (Edge.id w) →
      SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) g →
      ∀ (b : (Δ[0] : SSet.{v + 1}) ⟶ B) (_hb : (SSet.const x : (Δ[0] : SSet.{v + 1}) ⟶ P.left) ≫ P.hom = b),
        ∀ (hf : (SSet.const ((MarkedSSet.coefficientProjection (catInfinity.lift D) Z).app
              (op ⦋0⦌) yf) : (Δ[0] : SSet.{v + 1}) ⟶ B) = b)
          (hf' : (SSet.const ((MarkedSSet.coefficientProjection (catInfinity.lift D') Z').app
              (op ⦋0⦌) yf') : (Δ[0] : SSet.{v + 1}) ⟶ B) = b)
          (hg : (SSet.const ((MarkedSSet.coefficientProjection C Z).app
              (op ⦋0⦌) yg) : (Δ[0] : SSet.{v + 1}) ⟶ B) = b),
        let W := pullback Z.hom.hom b
        let W' := pullback Z'.hom.hom b
        let F : catInfinity.lift D ⟶ W :=
          coefficientVertexFunctor hZ yf ≫ (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hf).hom
        let F' : catInfinity.lift D' ⟶ W' :=
          coefficientVertexFunctor hZ' yf' ≫ (pullback.congrHom (rfl : Z'.hom.hom = Z'.hom.hom) hf').hom
        ∀ (α : C ⟶ W),
          AreHomotopic (coefficientVertexFunctor hZ yg ≫ (pullback.congrHom rfl hg).hom) α →
          ∃ (ρ : (catInfinity.lift D).op ⟶ catInfinity.lift D') (J : W.op ⟶ W'),
            categoricalEquivalences F ∧ categoricalEquivalences F' ∧
            categoricalEquivalences ρ ∧ categoricalEquivalences J ∧
            AreHomotopic (SSet.opFunctor.map F ≫ J) (ρ ≫ F') ∧
            AreHomotopic (SSet.opFunctor.map e ≫ ρ ≫ F') (SSet.opFunctor.map α ≫ J) := by
  intro χ' D' Z Z' hZ hZ' x r g e f f' z yf yf' yg w p hId hMatch b hb hf hf' hg W W' F F' α hα
  have hF₀ : categoricalEquivalences (coefficientVertexFunctor hZ yf) :=
    categoricalEquivalences_classifierCoefficientComparisonOver_of_identity χ D z hId
  have hF₁ : categoricalEquivalences (coefficientVertexFunctor hZ' yf') :=
    categoricalEquivalences_classifierCoefficientComparisonOver_oppositeIdentity χ D z hId
  have hF : categoricalEquivalences F := categoricalEquivalences.comp_mem _ _ hF₀ (categoricalEquivalences.of_isIso _)
  have hF' : categoricalEquivalences F' := categoricalEquivalences.comp_mem _ _ hF₁ (categoricalEquivalences.of_isIso _)
  have hOpp := areHomotopic_oppositeCoefficientVertexFunctor_pre_of_homotopicOver hZ x f g e hMatch b hb hf hg α hα
  let : InnerFibration Z.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : InnerFibration Z'.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ').1.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : W'.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨ρ, J, hρ, hJ, hJ₀, hJ₁⟩ := exists_opposite_coefficient_chart_matched_to_graph D e F F' α hF hF' hOpp
  exact ⟨ρ, J, hF, hF', hρ, hJ, hJ₀, hJ₁⟩

end
end HigherToposTheory.ToposShape
