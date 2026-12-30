module

import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers

/-!
Transport the actual identity of the terminal vertex of the walking
isomorphism back to its initial vertex. The transported edge is the
forward isomorphism of the original indexing path.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev I := coherentIso.{0}
private abbrev initialPoint := coherentIso.x₀.{0}
private abbrev finalPoint := coherentIso.x₁.{0}

private def lastIdentity : (Δ[0] : SSet.{0}) ⟶ twistedArrowFiber finalPoint finalPoint :=
  pullback.lift (SSet.const (SSet.Edge.id finalPoint).edge) (𝟙 _) (by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, Category.id_comp, Limits.prod.lift_fst,
        SSet.const_comp, (twistedArrow_endpoints (SSet.Edge.id finalPoint)).1]
    · rw [Category.assoc, twistedArrowProjection_snd, Category.id_comp, Limits.prod.lift_snd,
        SSet.const_comp]
      congr 1)

example : ∃ t : twistedArrowFiber finalPoint finalPoint ⟶ twistedArrowFiber initialPoint finalPoint,
    HasSimplicialHomotopyInverse t ∧
      SSet.yonedaEquiv (lastIdentity ≫ t ≫ twistedArrowFiberInclusion initialPoint finalPoint) =
        coherentIso.hom.edge := by
  obtain ⟨t, ht, _⟩ := exists_twistedFiberTransport_of_coherentPath (𝟙 I) finalPoint
  refine ⟨t, ht, ?_⟩
  let f := lastIdentity ≫ t ≫ twistedArrowFiberInclusion initialPoint finalPoint
  let a := SSet.yonedaEquiv f
  let e : I.Edge (I.δ 1 a) (I.δ 0 a) := ⟨a, rfl, rfl⟩
  have he := twistedArrow_endpoints e
  have hSource : (twistedArrowSource I).app (op ⦋0⦌) a = initialPoint := by
    change (twistedArrowSource I).app (op ⦋0⦌) (SSet.yonedaEquiv f) = _
    rw [← SSet.yonedaEquiv_comp]
    simp only [f, Category.assoc, (TwistedArrowCenteredBoundary.endpoints initialPoint finalPoint).1,
      SSet.comp_const, SSet.yonedaEquiv_const]
  have hTarget : opObjEquiv ((twistedArrowTarget I).app (op ⦋0⦌) a) = finalPoint := by
    change opObjEquiv ((twistedArrowTarget I).app (op ⦋0⦌) (SSet.yonedaEquiv f)) = _
    rw [← SSet.yonedaEquiv_comp]
    simp only [f, Category.assoc, (TwistedArrowCenteredBoundary.endpoints initialPoint finalPoint).2,
      SSet.comp_const, SSet.yonedaEquiv_const, opObjEquiv.apply_symm_apply]
  let g : I.Edge initialPoint finalPoint := ⟨a, he.1.symm.trans hSource, he.2.symm.trans hTarget⟩
  have hg : g = coherentIso.hom := nerve.homEquiv.injective (Subsingleton.elim _ _)
  exact congrArg SSet.Edge.edge hg
