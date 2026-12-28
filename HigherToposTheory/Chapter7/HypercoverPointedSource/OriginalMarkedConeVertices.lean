module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedConeBase
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedApex
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-! Distinct literal strict marks remain distinct vertices of the
original cone undercategory. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex
attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private theorem originalStrictMarkEdge_injective (J₀ K₀ : Over a)
    (hc : (simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) (X := complete J₀.left)
        (Y := complete a) J₀.hom).edge = (simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) (X := complete K₀.left)
        (Y := complete a) K₀.hom).edge) : J₀ = K₀ := by
  obtain ⟨b, f, rfl⟩ := Over.mk_surjective J₀
  obtain ⟨c, g, rfl⟩ := Over.mk_surjective K₀
  let e := simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) (X := complete b) (Y := complete a) f
  let d := simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) (X := complete c) (Y := complete a) g
  have hs := e.src_eq.symm.trans ((congrArg (fun w => (SimplicialNerve (KanIndex (HypercoverIndex.ObjectClass.split J X))).δ 1 w) hc).trans d.src_eq)
  have he : b = c := (simplicialNerveVertexEquiv (KanIndex (HypercoverIndex.ObjectClass.split J X))).symm.injective hs
  subst c
  exact congrArg Over.mk ((simplicialNerveHom_simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) f).symm.trans
    ((congrArg simplicialNerveHom (Edge.ext hc)).trans (simplicialNerveHom_simplicialNerveEdge (C := KanIndex (HypercoverIndex.ObjectClass.split J X)) g)))

private theorem originalStrictMarkVertex_injective :
    Function.Injective (strictMarkVertex a) := by
  intro j k h
  have H := congrArg (nativeMarkedSimplex a 0) h
  rw [nativeMarkedSimplex_strictMark, nativeMarkedSimplex_strictMark,
    originalMark_edge, originalMark_edge] at H
  exact ObjectProperty.FullSubcategory.ext (originalStrictMarkEdge_injective a j.obj k.obj H)

private theorem undercategoryPostcomp_app_injective {U V : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ U)
    (i : U ⟶ V) [Mono i] :
    Function.Injective ((simplicialUndercategoryPostcomp x i).app (op ⦋0⦌)) := by
  intro g h eq
  apply (SSet.yonedaEquiv (X := simplicialUndercategory x)).symm.injective
  apply (simplicialUndercategoryHomEquiv x Δ[0]).injective
  apply Subtype.ext
  apply (cancel_mono i).1
  rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp,
    SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, eq]

/-- The cone undercategory retains distinct members of the original
strict marked index. -/
theorem originalMarkedConeBaseVertex_injective :
    Function.Injective (originalMarkedConeBaseVertex a) := by
  let I := largeComparisonIndex J X
  let i := simplicialRightConeDiagram.app I
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl _ _
  intro j k h
  apply originalStrictMarkVertex_injective a
  apply undercategoryPostcomp_app_injective (SSet.const (originalLiftedStage a)) i
  change (originalMarkedConeBaseMap a).app (op ⦋0⦌) _ =
    (originalMarkedConeBaseMap a).app (op ⦋0⦌) _ at h
  rw [originalMarkedConeBaseMap, markedRightCone_diagram] at h
  exact h

private abbrev originalMarkedConeApexVertex :=
  SSet.yonedaEquiv (actualSourceConeRadial a)

private theorem originalMarkedConeApex_const :
    SSet.const (X := Δ[0]) (originalMarkedConeApexVertex a) = actualSourceConeRadial a := by
  apply SSet.yonedaEquiv.injective
  exact SSet.yonedaEquiv_const _

private theorem originalMarkedConeBase_ne_apex (j : MarkedSource a) :
    originalMarkedConeBaseVertex a j ≠ originalMarkedConeApexVertex a := by
  let I := largeComparisonIndex J X
  let x : (Δ[0] : SSet.{u+2}) ⟶ I := SSet.const (originalLiftedStage a)
  let p := simplicialUndercategoryProjection (qVertex a)
  let c := simplicialJoinColor I (Δ[0] : SSet.{u+2})
  let q := markedRightCone x
  let b := strictMarkVertex a j
  intro h
  have h₀ := congrArg (fun z => (SSet.const (X := (Δ[0] : SSet.{u+2})) z ≫ p) ≫ c) h
  have hb : SSet.const (X := Δ[0]) (originalMarkedConeBaseVertex a j) =
      SSet.const b ≫ simplicialRightConeDiagram.app (V x) ≫ q :=
    (SSet.const_comp b (originalMarkedConeBaseMap a)).symm
  rw [hb, originalMarkedConeApex_const, ← markedRightCone_apex_eq_radial a] at h₀
  have hp : q ≫ p = simplicialRightConeFunctor.map (simplicialUndercategoryProjection x) :=
    markedRightCone_projection x
  let d := simplicialUndercategoryProjection x
  have hn : simplicialRightConeDiagram.app (V x) ≫ simplicialRightConeFunctor.map d =
      d ≫ simplicialRightConeDiagram.app I := (simplicialRightConeDiagram.naturality d).symm
  have ha : simplicialRightConePoint.app (V x) ≫ simplicialRightConeFunctor.map d =
      simplicialRightConePoint.app I := by
    have t := simplicialRightConePoint.naturality d
    change 𝟙 (Δ[0] : SSet.{u+2}) ≫ simplicialRightConePoint.app I = _ at t
    exact t.symm.trans (Category.id_comp _)
  have h₁ : (SSet.const (X := Δ[0]) b ≫ d) ≫ simplicialRightConeDiagram.app I ≫ c =
      simplicialRightConePoint.app I ≫ c := by
    change ((SSet.const b ≫ simplicialRightConeDiagram.app (V x) ≫ q) ≫ p) ≫ c =
      ((simplicialRightConePoint.app (V x) ≫ q) ≫ p) ≫ c at h₀
    simp only [Category.assoc] at h₀ ⊢
    rw [← Category.assoc q p c, hp, ← Category.assoc (simplicialRightConeDiagram.app (V x)), hn,
      ← Category.assoc (simplicialRightConePoint.app (V x)), ha, Category.assoc] at h₀
    exact h₀
  change (SSet.const (X := Δ[0]) b ≫ d) ≫
      LeanFormalizations.Quasicategories.simplicialJoinInl I (Δ[0] : SSet.{u+2}) ≫ c =
      LeanFormalizations.Quasicategories.simplicialJoinInr I (Δ[0] : SSet.{u+2}) ≫ c at h₁
  rw [simplicialJoinInl_color, simplicialJoinInr_color, ← Category.assoc] at h₁
  have h₂ : (SSet.const (X := Δ[0]) b ≫ d) ≫ stdSimplex.isTerminalObj₀.from I = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₃ : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u+2}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h₂, h₃, Category.id_comp, Category.id_comp] at h₁
  have hf := stdSimplex.map_injective h₁
  have hk := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) hf
  exact (by decide : (0 : Fin 2) ≠ 1) hk

end
end HigherToposTheory.HoyoisEquivalenceRecognition
