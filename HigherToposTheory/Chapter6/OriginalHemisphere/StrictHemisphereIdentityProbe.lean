module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereProbeBase
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCoherentHemisphere

/-! Place a point of the strict source and its literal restriction into
the two fat classifiers over one thin base triangle. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

private abbrev smallPoint := (Δ[0] : SSet.{u})
private abbrev largePoint := (Δ[0] : SSet.{u+1})
private abbrev pointRelabel := (uliftStdIso.{u,u+1} ⦋0⦌).inv

/-- On a strict point probe the sphere and lower family lift to the actual
iterated slice of the chart arrow. The same base point carries the equator
and upper family of the literal strict restriction. -/
theorem exists_strictHemispherePointInSlice
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    {D : SSet.{u+1}} (J : nerve Z ⟶ D) (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ smallPoint ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = CartesianMonoidalCategory.fst _ _ ≫ A.val.hom) :
    let e := strictSliceNerveEdge (boundaryChartMap p q)
    let l := (pointRelabel ▷ Lower.{u+1} i) ≫
      liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm)
    let g := (pointRelabel ▷ Sphere.{u+1} i) ≫
      liftEnrichedFamily (equatorUniverseIso (i + 1)) (strictSphereEnriched p q A i m hm)
    let m' := m ≫ (strictBoundaryRestriction p q i).left
    let hm' : m' ≫ strictEquatorBase p q i = CartesianMonoidalCategory.fst _ _ ≫ A.val.hom :=
      by rw [Category.assoc, strictBoundaryRestriction_base, hm]
    let l' := (pointRelabel ▷ Equator.{u+1} i) ≫
      liftEnrichedFamily (equatorUniverseIso i) (strictEquatorEnriched p q A i m' hm')
    let g' := (pointRelabel ▷ Upper.{u+1} i) ≫
      liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌) (strictUpperEnriched p q A i m' hm')
    ∃ (w : (largePoint ◁ lowerSphere i) ≫ g =
        l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _ e)))
      (w' : (largePoint ◁ equatorUpper i) ≫ g' =
        l' ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _ e)))
      (b : largePoint ⟶ boundarySlice (chartArrow J e))
      (s : Over.mk b ⟶ fatHemisphereSourceInSlice (chartArrow J e) i)
      (t : Over.mk b ⟶ fatHemisphereTargetInSlice (chartArrow J e) i),
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm (chartArrow J e).edge) largePoint
        (b ≫ fatBoundaryBaseMap (chartArrow J e))).val =
        fatJoin.map (𝟙 largePoint) edgeParameter ≫
          (coherentArrowExtensionPrism J e).extension
            ((pointRelabel ▷ largePoint) ≫
              liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i m hm)) ∧
      s.left ≫ pullback.fst _ _ = coherentHemisphereSource J e i l g w ∧
      t.left ≫ pullback.fst _ _ = coherentHemisphereTarget J e i l' g' w' ∧
      s ≫ fatHemisphereRestrictionInSlice (chartArrow J e) i = t := by
  dsimp only
  let e := strictSliceNerveEdge (boundaryChartMap p q)
  let l := liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm)
  let g := liftEnrichedFamily (equatorUniverseIso (i + 1)) (strictSphereEnriched p q A i m hm)
  obtain ⟨hw, _, _⟩ := strictCoherentHemisphere_restriction p q J A i m hm
  have nat {K M R : SSet.{u+1}} (f : K ⟶ M) (v : L.obj smallPoint ⊗ M ⟶ R) :
      (largePoint ◁ f) ≫ (pointRelabel ▷ M) ≫ v =
        (pointRelabel ▷ K) ≫ (L.obj smallPoint ◁ f) ≫ v := by
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  have w : (largePoint ◁ lowerSphere i) ≫ (pointRelabel ▷ Sphere i) ≫ g =
      ((pointRelabel ▷ Lower i) ≫ l) ≫
        probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _ e)) := by
    rw [nat, hw, Category.assoc]
  obtain ⟨b, s, t, hb, hs, ht, hr⟩ := exists_pointHemisphereRestrictionInSlice J e i
    ((pointRelabel ▷ Lower i) ≫ l) ((pointRelabel ▷ Sphere i) ≫ g) w
  have hl := (strictHemisphereEnriched_restriction p q A i m hm).1
  have hg := (strictHemisphereEnriched_restriction p q A i m hm).2
  rw [show strictEquatorEnriched _ _ _ _ _ _ = _ from hl,
    show strictUpperEnriched _ _ _ _ _ _ = _ from hg,
    ← liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_lower i),
    ← liftEnrichedFamily_restrict _ _ _ _ (upperSphereUniverseIso i)]
  simp only [← nat]
  refine ⟨w, coherentHemisphere_compatible e i _ _ w, b, s, t, ?_, hs, ht, hr⟩
  rw [hb, nat, strictLowerEnriched_lastVertex]

end

end HigherToposTheory.RelativeHomotopyBoundary
