module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations

/-!
# Strict opposite fibers of the actual slice classifier

The strict fiber of the marked classifier is equivalent to the opposite of the
literal actual slice.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem exists_categoricalEquivalence_of_homotopic_catInfinity_points
    {x y : catInfinity.{v} _⦋0⦌}
    (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}) (SSet.const y)) :
    ∃ f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1, categoricalEquivalences f := by
  obtain ⟨e, h₀, h₁, hI⟩ := exists_equivalenceEdge_of_areHomotopic_const h
  have h₀' : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = catInfinity.vertexEquiv x := by
    rw [← edgeEndpointPoint_zero e]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.const (edgeVertex e 0))) = _
    rw [SSet.yonedaEquiv_const, h₀]
  have h₁' : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = catInfinity.vertexEquiv y := by
    rw [← edgeEndpointPoint_one e]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.const (edgeVertex e 1))) = _
    rw [SSet.yonedaEquiv_const, h₁]
  obtain ⟨f, hf⟩ := exists_eq_catInfinityEdgeOf e h₀' h₁'
  refine ⟨f, (isIso_homMk_catInfinity_iff_categoricalEquivalences f).1 ?_⟩
  change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf f))))
  rw [← hf]
  exact (isIso_homMk_iff_nonempty_invStruct _).2 hI

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each strict base fibre, the actual opposite chart is categorically
equivalent to the literal opposite of the actual arrow fibre. -/
theorem exists_categoricalEquivalence_actualSliceOppositeFixedFiber
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :

    let x := (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    ∃ c : U.obj P.op ⟶ pullback lTopMarkedFibration.{u}.hom.hom
        (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ _),
      categoricalEquivalences c := by
  intro x U P
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
  let α := ψ.app (op ⦋0⦌) (SSet.opObjEquiv.symm k)
  let C := catInfinity.vertexEquiv α.val
  let D := catInfinity.vertexEquiv
    ((catInfinityOpposite.{u + 1}).app (op ⦋0⦌) α.val)
  let s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op := SSet.const x
  let χ := largeOppositeClassifier LTop.{u}.ι
  have hClass : ClassifiesLargeCartesianFibration lTopMarkedFibration.{u}.hom.hom χ :=
    ⟨isCartesianFibration_lTopMarkedFibration,
      .of_iso lTopMarkedFibrationForgetIso.{u} lTopMarkedFibrationForgetIso_hom_snd.{u}⟩
  have hD : ambientOppositeVertex (s ≫ χ) = D := by
    have hPt : SSet.yonedaEquiv (s ≫ χ) = catInfinity.oppositeIso.hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((catInfinityOpposite.{u + 1}).app (op ⦋0⦌) α.val)) := by
      change SSet.yonedaEquiv (SSet.const x ≫ χ) = _
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (s ≫ χ))).unop = D
    rw [hPt, catInfinity.oppositeIso_vertex]
  obtain ⟨b, hb⟩ := hClass.exists_fiber_equivalence s
  have hOpp := areHomotopic_const_comp_catInfinityOpposite (T := (Δ[0] : SSet.{u + 2})) C
  have hCpt : catInfinity.vertexEquiv.symm C = α.val := Equiv.symm_apply_apply _ _
  rw [hCpt, SSet.const_comp] at hOpp
  obtain ⟨g, hg⟩ := exists_categoricalEquivalence_of_homotopic_catInfinity_points hOpp
  let e : D.1 ⟶ C.1.op := g ≫ eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply
    catInfinity.vertexEquiv (oppositeQuasicategory C)))
  have he : categoricalEquivalences e := categoricalEquivalences.comp_mem _ _ hg
    (categoricalEquivalences.of_isIso _)
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_spacesSliceClassifierVertex ψ hψ K
  let q : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
  let m : C.1.op ⟶ P.op := SSet.opFunctor.map (f ≫ overcategoryToFixedTargetArrowFiber q)
  have hm : categoricalEquivalences m := (categoricalEquivalences_op_iff _).2
    (categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences_targetEvalFiber_comparison
      isInfinityTopos_spaces K))
  let : P.op.Quasicategory := @quasicategory_op P
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let : D.1.Quasicategory := D.2
  obtain ⟨n, hn⟩ := (categoricalEquivalences_iff_exists_inverse (e ≫ m)).1
    (categoricalEquivalences.comp_mem _ _ he hm)
  have hn' : categoricalEquivalences n :=
    (categoricalEquivalences_iff_exists_inverse n).2 ⟨_, hn.2, hn.1⟩
  refine ⟨U.map n ≫ eqToHom (congrArg (fun E : SmallQuasicategory.{u + 1} ↦ U.obj E.1) hD.symm) ≫ b, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hn')
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hb.categoricalEquivalences)

end
end HigherToposTheory.ToposShape
