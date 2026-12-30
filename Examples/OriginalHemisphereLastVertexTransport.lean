module

import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport
import all Examples.OriginalHemisphereChartIdentity
import all HigherToposTheory.Chapter6.OriginalHemisphere.FatConeExtensions

/-! The marked last vertex moves between two distinct points of the original
iterated slice of the walking isomorphism. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalHemisphereLastVertexTransport

noncomputable section

open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison
open HigherToposTheory.Examples.VaryingHemispherePrism
open HigherToposTheory.Examples.OriginalHemisphereChartIdentity

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e
private abbrev P := (Δ[0] : SSet.{1})
private abbrev I := coherentIso.{1}

set_option maxHeartbeats 1600000 in
/-- The transport keeps the original degree-zero equator on return to the
fat classifier. The two actual base points have different evaluations. -/
example :
    ∃ (a b : B _⦋0⦌) (s : Over.mk (pointClass b) ⟶ fatHemisphereSourceInSlice e 0),
      pointClass a ≫ fatBoundaryBaseMap e ≠ pointClass b ≫ fatBoundaryBaseMap e ∧
      (s.left ≫ fatSourceUnbased e 0 ≫ fatSourceLower e 0) ≫
        fatCylinderEvaluation e (SSet.const (boundaryLastVertex 0) ≫ equatorLower 0) =
          pointClass b ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫ fatTargetEquator e 0 =
        (s.left ≫ fatSourceUnbased e 0 ≫ fatSourceLower e 0) ≫ fatCylinderRestrict e (equatorLower 0) := by
  have hB : fillsMonos B := fillsMonos_overcategory product_fillsMonos (pointClass (overcategoryVertex e))
  obtain ⟨a, b, hab⟩ := two_boundary_vertices
  let v : twoPoints.{1} ⟶ B :=
    { app d := ↾fun x ↦ if x.down then (SSet.const b : twoPoints.{1} ⟶ B).app d x
        else (SSet.const a : twoPoints.{1} ⟶ B).app d x
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        intro x
        change (if x.down then (SSet.const b : twoPoints.{1} ⟶ B).app d' x
          else (SSet.const a : twoPoints.{1} ⟶ B).app d' x) =
          B.map φ (if x.down then (SSet.const b : twoPoints.{1} ⟶ B).app d x
            else (SSet.const a : twoPoints.{1} ⟶ B).app d x)
        by_cases hx : x.down = true
        · simp only [hx, ite_true]
          exact ConcreteCategory.congr_hom ((SSet.const b : twoPoints.{1} ⟶ B).naturality φ) x
        · simp only [hx]
          exact ConcreteCategory.congr_hom ((SSet.const a : twoPoints.{1} ⟶ B).naturality φ) x }
  let sq : CommSq v coherentEndpoints.{1} (terminal.from B) (terminal.from I) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := (hB _ coherentEndpoints_mono).sq_hasLift sq
  let J := sq.lift
  have hJ (w : Bool) : pointClass (if w then coherentIso.x₁ else coherentIso.x₀) ≫ J =
      pointClass (if w then b else a) := by
    let p : P ⟶ twoPoints.{1} := { app _ := ↾fun _ ↦ ULift.up w }
    have hp : p ≫ coherentEndpoints.{1} = pointClass (if w then coherentIso.x₁ else coherentIso.x₀) := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      cases w <;> rfl
    rw [← hp, Category.assoc, sq.fac_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases w <;> rfl
  let V₀ := (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) I (J ≫ fatBoundaryBaseMap e)).val
  let V := fatConeFamilyProduct (Δ[1] : SSet.{1}) I ≫ V₀
  let W := fst (Δ[1] : SSet.{1}) I ≫ SSet.yonedaEquiv.symm e.edge
  have hV : (fatJoinInr P (Δ[1] : SSet.{1}) ▷ I) ≫ V = W := by
    dsimp only [V]
    rw [← Category.assoc, fatConeFamilyProduct_base, Category.assoc]
    exact congrArg (fst (Δ[1] : SSet.{1}) I ≫ ·) (fatOvercategoryHomEquiv _ _ _).property
  have atPoint (w : I _⦋0⦌) (c : B _⦋0⦌) (hc : pointClass w ≫ J = pointClass c) :
      transportEnd (fatJoin P (Δ[1] : SSet.{1})) w ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) P
          (pointClass c ≫ fatBoundaryBaseMap e)).val := by
    dsimp only [V]
    rw [← Category.assoc, fatConeFamilyProduct_at, ← fatOvercategoryHomEquiv_naturality,
      ← Category.assoc, hc]
  let s₀ := pointClass a ≫ (nativeBaseIso e).hom ≫ hemisphereSourcePoint e 0
  let f₀ := s₀ ≫ thinToFatHemisphereSource e 0
  have hf₀ : f₀ ≫ fatHemisphereSourceEvaluation e 0 = pointClass a ≫ fatBoundaryBaseMap e := by
    dsimp only [f₀, s₀]
    simp only [Category.assoc, hemisphereSource_thinToFat_evaluation]
    rw [reassoc_of% hemisphereSourcePoint_evaluation]
    rfl
  obtain ⟨_, _, s, _, _, _, _, _, _, heval, hr, _⟩ := exists_fatHemisphereTransport_atIdentity e e 0
    f₀ b W (by simp [W]) (by simp [W]) V hV
    (by rw [hf₀]; exact atPoint _ _ (hJ false)) (atPoint _ _ (hJ true))
  refine ⟨a, b, s, ?_, heval, hr⟩
  let : Mono (fatBoundaryBaseMap e) := fatBoundaryBaseMap_mono e
  intro h
  apply hab
  have h' := (cancel_mono (fatBoundaryBaseMap e)).1 h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h'

end

end HigherToposTheory.Examples.OriginalHemisphereLastVertexTransport
