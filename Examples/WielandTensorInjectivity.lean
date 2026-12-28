module

import HigherToposTheory.Chapter7.WielandTensorInjectivity
import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Extending across the positive polynomial summand

Test the extension on a mixed Cartan term in the tensor with J(2), and
on the first two degrees for J(0).
-/

namespace HigherToposTheory.WielandUnstableSquares

open BrownGitler

-- Classify the coefficient of t^l and follow the images of the monomials.
private noncomputable def testClass (l n : ℕ) : (representer l).grade n :=
  (classify l polynomialModule LinearMap.id).map n (monomial n)

private theorem testClass_top (l : ℕ) : BrownGitler.evaluation l (testClass l l) = 1 :=
  DFunLike.congr_fun (evaluation_classify l polynomialModule LinearMap.id) (monomial l)

-- The missing vector is 1 ⊗ testClass l l. Extend the identity on the positive summand.
private theorem properExtension (l : ℕ) :
    ¬ Function.Surjective ((positiveTensorInclusion (action l)).map l) ∧
    ∃ g : (polynomialTensor (representer l)).Hom (TensorTarget l),
      ∀ n (x : (TensorTarget l).grade n),
        g.map n ((positiveTensorInclusion (action l)).map n x) = x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h (tensorPure (action l) l (Fin.last l) (testClass l l))
    have hz : ((positiveTensorInclusion (action l)).map l x) (Fin.last l) = 0 := x.property
    erw [hx, tensorPure, LinearMap.single_apply, Pi.single_eq_same] at hz
    exact one_ne_zero ((testClass_top l).symm.trans ((congrArg (BrownGitler.evaluation l) hz).trans
      (map_zero _)))
  · exact tensorTarget_injective l (TensorTarget l) (polynomialTensor (representer l))
      (positiveTensorInclusion (action l)) (fun n => (positiveTensorGrade _ n).subtype_injective)
      ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩

-- In Sq²(t ⊗ x), the coefficient of t² is Sq¹ x. Both factors move.
example :
    ∃ g : (polynomialTensor (representer 2)).Hom (TensorTarget 2),
      BrownGitler.evaluation 2 ((g.map 4 (tensorSq (action 2) 2 2
        (tensorPure (action 2) 2 1 (testClass 2 1)))).val 2) = 1 := by
  obtain ⟨g, hg⟩ := (properExtension 2).2
  refine ⟨g, ?_⟩
  let x : (TensorTarget 2).grade 2 := ⟨tensorPure (action 2) 2 1 (testClass 2 1), by
    erw [mem_positiveTensorGrade]
    rfl⟩
  have h : BrownGitler.evaluation 2 ((action 2).sq 1 1 (testClass 2 1)) = 1 :=
    (congrArg (BrownGitler.evaluation 2)
      ((classify 2 polynomialModule LinearMap.id).comm_sq 1 1 (monomial 1)).symm).trans
        (testClass_top 2)
  have hs := tensorSq_pure (action 2) 2 2 1 (testClass 2 1) 2
  exact (congrArg (fun y : (TensorTarget 2).grade 4 => BrownGitler.evaluation 2 (y.val 2))
    (hg 4 ((TensorTarget 2).sq 2 2 x))).trans ((congrArg (BrownGitler.evaluation 2) hs).trans h)

-- For J(0) the extension kills the unit but retains t.
example :
    ∃ g : (polynomialTensor (representer 0)).Hom (TensorTarget 0),
      g.map 0 (tensorPure (action 0) 0 0 (testClass 0 0)) = 0 ∧
      BrownGitler.evaluation 0
        ((g.map 1 (tensorPure (action 0) 1 0 (testClass 0 0))).val 0) = 1 := by
  obtain ⟨g, hg⟩ := (properExtension 0).2
  refine ⟨g, ?_, ?_⟩
  · exact (positiveTensorProjection_positiveTensorInclusion (action 0) 0 _).symm.trans
      (positiveTensorProjection_zero _ _)
  · let x : (TensorTarget 0).grade 1 := ⟨tensorPure (action 0) 1 0 (testClass 0 0), by
      erw [mem_positiveTensorGrade]
      rfl⟩
    exact (congrArg (fun y : (TensorTarget 0).grade 1 => BrownGitler.evaluation 0 (y.val 0))
      (hg 1 x)).trans (testClass_top 0)

end HigherToposTheory.WielandUnstableSquares
