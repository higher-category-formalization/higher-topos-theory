module

import all HigherToposTheory.Chapter7.ClassicalEtaleUniformConeExtension
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback

/-! The existing colimit completion keeps the stipulated vertex cones when
assembling a family over the original coefficient diagram. -/

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open WeakExponentialLimit

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem exists_spaceColimitConeFamily_withVertices {T B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} T]
    (d : B ⟶ (ihom T).obj spaces.{u})
    (q : B _⦋0⦌ → (simplicialRightCone T ⟶ spaces.{u}))
    (hq : ∀ b, IsColimitDiagram (q b))
    (hd : ∀ b, functionSpaceVertexEquiv T spaces.{u} (colimitConeDiagram (q b)) =
      d.app (op ⦋0⦌) b) :
    ∃ r : B ⟶ (ihom (simplicialRightCone T)).obj spaces.{u},
      r ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u} = d ∧
        ∀ b, r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (q b) := by
  let S := spaces.{u}
  let D := colimitCones T S
  let ρ := completeColimitRestriction T S
  let i := constantVertexMap (X := B) id
  let c (b : B _⦋0⦌) : D.toSSet _⦋0⦌ := ⟨functionSpaceVertexEquiv _ _ (q b), by
    exact (mem_fullSubcategory_obj_zero (colimitConeObjects T S)
      (functionSpaceVertexEquiv _ _ (q b))).2 (by
      change IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ (q b)))
      rw [Equiv.symm_apply_apply]
      exact hq b)⟩
  let a := constantVertexMap c
  obtain ⟨_, _, _, _, hρ⟩ := exists_colimitCompletion (K := T) (C := S)
    (fun f ↦ exists_colimitDiagram_spaces f)
  have hs : CommSq a i ρ d := ⟨by
    change constantVertexMap c ≫ ρ = constantVertexMap (X := B) id ≫ d
    rw [constantVertexMap_comp, constantVertexMap_comp]
    apply congrArg constantVertexMap
    funext b
    change ((MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app S).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (q b)) = d.app (op ⦋0⦌) b
    exact (functionSpaceVertexEquiv_pre (simplicialRightConeDiagram.app T) (q b)).trans (hd b)⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hρ
  obtain ⟨l⟩ := ((hρ i (mono_constantVertexMap B)).sq_hasLift hs).exists_lift
  refine ⟨l.l ≫ D.ι, ?_, ?_⟩
  · exact (Category.assoc l.l D.ι _).trans l.fac_right
  · intro b
    have h := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) b
    change l.l.app (op ⦋0⦌) (i.app (op ⦋0⦌) b) = a.app (op ⦋0⦌) b at h
    rw [constantVertexMap_app_zero, constantVertexMap_app_zero] at h
    exact congrArg (D.ι.app (op ⦋0⦌)) h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
