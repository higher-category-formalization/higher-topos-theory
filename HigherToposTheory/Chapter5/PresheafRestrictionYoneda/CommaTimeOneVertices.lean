module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneFaces
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import LeanFormalizations.Quasicategories.InnerAnodyneVertices

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LeftKanExtension
open scoped Simplicial

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem timeOneCylinder_vertex {C D : SSet.{v}} (δ : C ⟶ D)
    (z : LeftExtensionCylinder δ _⦋0⦌)
    (hz : (LeftExtensionCylinder.projection δ).app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 1) :
    ∃ d : D _⦋0⦌, (LeftExtensionCylinder.targetIn δ).app (op ⦋0⦌) d = z := by
  let E := (evaluation _ (Type v)).obj (op ⦋0⦌)
  let P := LeftExtensionCylinder.isPushout δ
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves E P.isColimit) z
  rcases j with _ | (_ | _)
  ·
      change ((SSet.ι₁ : C ⟶ C ⊗ Δ[1]) ≫ LeftExtensionCylinder.prismIn δ).app (op ⦋0⦌) x = z at hx
      rw [LeftExtensionCylinder.timeOne_prismIn] at hx
      exact ⟨δ.app (op ⦋0⦌) x, hx⟩
  ·
      change (LeftExtensionCylinder.prismIn δ).app (op ⦋0⦌) x = z at hx
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (LeftExtensionCylinder.prismIn_projection δ)
        (op ⦋0⦌)) x
      change (LeftExtensionCylinder.projection δ).app (op ⦋0⦌)
        ((LeftExtensionCylinder.prismIn δ).app (op ⦋0⦌) x) = x.2 at h
      rw [hx, hz] at h
      obtain ⟨c, i⟩ := x
      change stdSimplex.obj₀Equiv.symm 1 = i at h
      subst i
      refine ⟨δ.app (op ⦋0⦌) c, ?_⟩
      have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (LeftExtensionCylinder.timeOne_prismIn δ)
        (op ⦋0⦌)) c
      exact h'.symm.trans hx
  ·
      exact ⟨x, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every time-one vertex of the actual chosen inner-anodyne factorization
comes from an original target vertex. -/
theorem chosenTimeOne_vertex {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f) (z : F.shape _⦋0⦌)
    (hz : F.time.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 1) :
    ∃ d : B _⦋0⦌, targetAt F (printedYonedaEvaluationVertex d) = z := by
  obtain ⟨p, hp⟩ := F.innerAnodyne.bijective_app_zero.2 z
  have ht : (LeftExtensionCylinder.projection (oppositeLift f)).app (op ⦋0⦌) p =
      stdSimplex.obj₀Equiv.symm 1 := by
    rw [← F.over]
    change F.time.app (op ⦋0⦌) (F.fromCylinder.app (op ⦋0⦌) p) = _
    rw [hp, hz]
  obtain ⟨⟨d⟩, hd⟩ := timeOneCylinder_vertex (oppositeLift f) p ht
  exact ⟨SSet.opObjEquiv d, (congrArg (F.fromCylinder.app (op ⦋0⦌)) hd).trans hp⟩

end
end HigherToposTheory.presheaves
