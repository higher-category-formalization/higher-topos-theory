module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceAttachedGraph
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeGraphPoint
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison

/-!
# Evaluation on the coefficient and graph in the original classifier

Normalize the comparison at the identity by a categorical equivalence
from the slice itself. Precomposing with the attached canonical pair
then compares both coordinates over the whole strict source.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem exists_normalizedCoefficientComparison
    {B C D J : SSet.{v}} [D.Quasicategory] {P : Over B}
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (hx : rightAnodyneExtensions x)
    (f : P ⟶ rawCoefficientObject D Z) (g : P ⟶ rawCoefficientObject C Z)
    (hf : categoricalEquivalences (coefficientSectionPointFunctor hZ x f))
    (N : C ⟶ J) (j : J ⟶ pullback Z.hom.hom (x ≫ P.hom))
    (hj : categoricalEquivalences j)
    (h : AreHomotopic (N ≫ j) (coefficientSectionPointFunctor hZ x g)) :
    ∃ e : J ⟶ D, categoricalEquivalences e ∧
      SimplicialHomotopicOver (f ≫ coefficientProjectionPre (N ≫ e) Z) g := by
  let F := pullback Z.hom.hom (x ≫ P.hom)
  let a := coefficientSectionPointFunctor hZ x f
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration Z.hom.hom := hCart.innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨i, hai, hia⟩ := (categoricalEquivalences_iff_exists_inverse a).1 hf
  have hi : categoricalEquivalences i := (categoricalEquivalences_iff_exists_inverse _).2 ⟨a, hia, hai⟩
  have hInv : AreHomotopic (i ≫ a) (𝟙 F) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hia
  refine ⟨j ≫ i, categoricalEquivalences.comp_mem _ _ hj hi, ?_⟩
  apply homotopicOver_coefficientProjectionPre_of_homotopicAtPoint hZ x hx
  have he := hInv.comp_left (N ≫ j)
  rw [Category.comp_id] at he
  simpa only [a, Category.assoc] using he.trans h

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare a Cartesian family with the literal classifier evaluation.
A comparison with a diagram in the join slice at the identity yields a
single equivalence from that slice to the classifier coefficient. The
resulting homotopy lies over the entire original base. -/
theorem exists_actualSliceAttachedClassifier
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) (D : SSet.{u + 1}) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let q := overcategoryToFixedTargetArrowFiber d
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let S := Over.mk (U.map (i ≫ a))
    let χ := actualSliceRawClassifierDiagram ψ
    let Z := cartesianClassifierPullback χ
    let X := actualSliceRawClassifierCoefficient ψ K
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let A : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory A) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (A ≫ b)))
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj D))
    ∀ (c : U.obj E ⟶ Z.left.obj), c ≫ Z.hom.hom = U.map p →
      (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E, HigherToposTheory.IsCartesianEdge (U.map p) e →
        HigherToposTheory.IsCartesianEdge Z.hom.hom (e ≫ c)) →
      categoricalEquivalences c →
      ∀ (N : D ⟶ spaceSliceTopos K) (R : D ⟶ P) (H : P ⊗ D ⟶ E),
      AreHomotopic (N ≫ q) R → H ≫ p = fst P D ≫ i ≫ a →
      (∀ (r : I ⟶ P) (z : D _⦋0⦌),
        HigherToposTheory.IsCartesianEdge p (lift r (SSet.const z) ≫ H)) →
      lift (SSet.const x) (𝟙 D) ≫ H = R ≫ i →
      ∃ (m : S ⟶ Q) (e : U.obj (spaceSliceTopos K) ⟶ catInfinity.lift X) (g : G ⟶ Z),
        categoricalEquivalences e ∧
        g.left.hom = (Functor.Monoidal.μIso U P D).hom ≫ U.map H ≫ c ∧
        SimplicialHomotopicOver (actualSliceStrictSourceComparison K ≫ m) f ∧
        m.left.app (op ⦋0⦌) ((actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v) =
          f.left.app (op ⦋0⦌) v ∧
        SimplicialHomotopicOver
          (m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫
            classifierCoefficientComparisonOver χ X ≫ coefficientProjectionPre (U.map N ≫ e) Z)
          (actualSliceMarkedGraphTranspose (U.obj D) S Z g) := by
  intro C I E p d P i a q x U B S χ Z X b k A v f Q G c hc hcCart hcEq N R H hN hH hC hR
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp χ
  have hMark := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).2
  obtain ⟨g, hg⟩ := exists_markedFamilyOfActualSlice Z.hom.hom hMark K c hc hcCart D H hH hC
  obtain ⟨hb, J, hJ, hEval⟩ := exists_actualSliceMarkedFamilyIdentity hZ K D H R c g hc hg hR
  have hJE := categoricalEquivalences_actualStrictSliceChart hZ K c hc hcCart hcEq J hJ
  let n := actualSliceMarkedGraphTranspose (U.obj D) S Z g
  let z : S.left _⦋0⦌ := ULift.up x
  let y : (Δ[0] : SSet.{u + 2}) ⟶ S.left := SSet.const z
  have ha : y ≫ S.hom = A := by
    have hx : (i ≫ a).app (op ⦋0⦌) x = K := by
      change (q ≫ i ≫ a).app (op ⦋0⦌) (overcategoryVertex (Edge.id K)) = K
      rw [overcategoryToFixedTargetArrowFiber_source]
      exact simplicialOvercategoryProjection_overcategoryVertex _
    rw [show y = SSet.const z from rfl, SSet.const_comp]
    exact congrArg SSet.const (congrArg ULift.up hx)
  let e₀ := pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) ha
  let j := U.map q ≫ J ≫ e₀.inv
  have hj : categoricalEquivalences j := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_overcategoryToFixedTargetArrowFiber d))
    (categoricalEquivalences.comp_mem _ _ hJE (categoricalEquivalences.of_isIso _))
  have hV : coefficientSectionPointFunctor hZ y n ≫ e₀.hom = U.map R ≫ J :=
    (coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq hZ z n A ha hb).trans hEval
  have hE : AreHomotopic (U.map N ≫ j) (coefficientSectionPointFunctor hZ y n) := by
    have he : coefficientSectionPointFunctor hZ y n = U.map R ≫ J ≫ e₀.inv := by
      rw [← Category.assoc, ← hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [he]
    simpa only [j, Functor.map_comp, Category.assoc] using
      (areHomotopic_uliftFunctor_map hN).comp_right (J ≫ e₀.inv)
  obtain ⟨m, hm, hmv, hz, hv⟩ := exists_rawClassifierEvaluation_finalPoint ψ K
  let M := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientComparisonOver χ X
  have hx : (actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v = z :=
    (actualSliceStrictIdentity_mapped_from_join_and_lift K).2
  rw [hx] at hz hv
  let : (catInfinity.lift X).Quasicategory := (quasicategory_ulift_iff _).2 X.2
  obtain ⟨e, he, h⟩ := exists_normalizedCoefficientComparison hZ y hz M n hv (U.map N) j hj hE
  exact ⟨m, e, g, he, hg, hm, hmv, by simpa only [M, Category.assoc] using h⟩

end
end HigherToposTheory.ToposShape
