module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConeTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedConeBase

/-! The lower triangle below an actual pointed cone leg is the literal
source cone triangle of that strict mark. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev coneLegChart {S : SSet.{u}} (y : S _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone S :=
  (simplicialJoinStdIso 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.const y ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private def markedLegChart :
    (Δ[2] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[1] :=
  let P : SSet.{u} := Δ[0]
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  (simplicialJoinStdIso 1 0).inv ≫ Jn.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 P) ≫
    (simplicialJoinAssociator P P P).hom ≫ Jn.map (𝟙 P ×ₘ (simplicialJoinStdIso 0 0).hom)

private theorem markedRightCone_leg {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) (y : (V x) _⦋0⦌) :
    markedLegChart ≫
      (simplicialUndercategoryHomEquiv (coneMark x) Δ[1] (coneLegChart y ≫ markedRightCone x)).val =
      (simplicialJoinStdIso 1 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (((simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryHomEquiv x Δ[0] (SSet.const y)).val) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  let P : SSet.{u} := Δ[0]
  let S := V x
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let c : P ⟶ S := SSet.const y
  let h := (simplicialUndercategoryHomEquiv x S (𝟙 S)).val
  let e := simplicialJoinStdIso.{u} 0 0
  let a₀ := simplicialJoinAssociator P P P
  let a₁ := simplicialJoinAssociator P S P
  have he : (simplicialUndercategoryHomEquiv (coneMark x) (simplicialRightCone S) (markedRightCone x)).val =
    a₁.inv ≫ Jn.map (h ×ₘ 𝟙 P) :=
    congrArg Subtype.val ((simplicialUndercategoryHomEquiv (coneMark x) (simplicialRightCone S)).apply_symm_apply _)
  rw [simplicialUndercategoryHomEquiv_naturality, he]
  have hc := simplicialUndercategoryHomEquiv_naturality x c (𝟙 S)
  rw [Category.comp_id] at hc
  have ha := simplicialJoinAssociator_naturality (𝟙 P) c (𝟙 P)
  have ha' : a₀.hom ≫ Jn.map (𝟙 P ×ₘ Jn.map (c ×ₘ 𝟙 P)) ≫ a₁.inv =
      Jn.map (Jn.map (𝟙 P ×ₘ c) ×ₘ 𝟙 P) := by
    rw [← Category.assoc]
    change (_ ≫ Jn.map (𝟙 P ×ₘ Jn.map (c ×ₘ 𝟙 P))) ≫ a₁.inv = _
    rw [← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change ((simplicialJoinStdIso 1 0).inv ≫ Jn.map (e.inv ×ₘ 𝟙 P) ≫ a₀.hom ≫
    Jn.map (𝟙 P ×ₘ e.hom)) ≫ Jn.map (𝟙 P ×ₘ (e.inv ≫ Jn.map (c ×ₘ 𝟙 P))) ≫
      a₁.inv ≫ Jn.map (h ×ₘ 𝟙 P) = _
  have hcancel : Jn.map (𝟙 P ×ₘ e.hom) ≫ Jn.map (𝟙 P ×ₘ (e.inv ≫ Jn.map (c ×ₘ 𝟙 P))) =
      Jn.map (𝟙 P ×ₘ Jn.map (c ×ₘ 𝟙 P)) := by
    rw [← Jn.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hcancel, reassoc_of% ha']
  let k := Jn.map (𝟙 P ×ₘ c)
  have hfold : Jn.map (k ×ₘ 𝟙 P) ≫ Jn.map (h ×ₘ 𝟙 P) = Jn.map ((k ≫ h) ×ₘ 𝟙 P) := by
    rw [← Jn.map_comp, prod_comp, Category.id_comp]
  have hfold' : Jn.map (e.inv ×ₘ 𝟙 P) ≫ Jn.map ((k ≫ h) ×ₘ 𝟙 P) =
      Jn.map ((e.inv ≫ k ≫ h) ×ₘ 𝟙 P) := by
    rw [← Jn.map_comp, prod_comp, Category.id_comp]
  change (simplicialJoinStdIso 1 0).inv ≫ Jn.map (e.inv ×ₘ 𝟙 P) ≫
    Jn.map (k ×ₘ 𝟙 P) ≫ Jn.map (h ×ₘ 𝟙 P) = _
  rw [hfold, hfold']
  let H := (simplicialUndercategoryHomEquiv x P c).val
  have hco : k ≫ h = H := hc.symm
  change (simplicialJoinStdIso 1 0).inv ≫ Jn.map ((e.inv ≫ k ≫ h) ×ₘ 𝟙 P) =
    (simplicialJoinStdIso 1 0).inv ≫ Jn.map ((e.inv ≫ H) ×ₘ 𝟙 P)
  exact congrArg (fun (f : Jn.obj (P, P) ⟶ I) => (simplicialJoinStdIso 1 0).inv ≫
    Jn.map ((e.inv ≫ f) ×ₘ 𝟙 P)) hco

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)

private abbrev originalMarkedConeLegMap (j : MarkedSource a) :=
  coneLegChart (strictMarkVertex a j) ≫ markedRightCone (SSet.const (originalLiftedStage a))

private theorem originalMarkedChart_vertex (j : MarkedSource a) :
    (simplicialUndercategoryHomEquiv (SSet.const (originalLiftedStage a)) Δ[0]
      (SSet.const (strictMarkVertex a j))).val =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (sourceRefinement j.obj.hom).edge := by
  have h : strictMarkVertex a j = underVertexOfEdge (sourceRefinement j.obj.hom) :=
    strictMarkedSourceSlice_vertex a j
  rw [h, ← SSet.yonedaEquiv_symm_zero (underVertexOfEdge (sourceRefinement j.obj.hom))]
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- On each original mark, the lower face of the pointed cone leg is
exactly the source triangle used to define the canonical forward path. -/
theorem originalMarkedConeLeg_triangle (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))
    (j : MarkedSource a) :
    markedLegChart ≫
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ×ₘ 𝟙 (Δ[1] : SSet.{u+2})) ≫
          (simplicialUndercategoryHomEquiv (actualSourceCoconeBasepoint K a v).edge Δ[1]
            (originalMarkedConeLegMap a j ≫ l.map)).val) =
      SSet.yonedaEquiv.symm (originalSourceConeTriangle K j.obj.hom).simplex := by
  let x : (Δ[0] : SSet.{u+2}) ⟶ largeComparisonIndex J X := SSet.const (originalLiftedStage a)
  let p := actualSourceCoconeBasepoint K a v
  have hLift := lifted_refinement_readback p l (originalMarkedConeLegMap a j)
  refine (congrArg (markedLegChart ≫ ·) hLift).trans ?_
  have h := markedRightCone_leg x (strictMarkVertex a j)
  change markedLegChart ≫ ((simplicialUndercategoryHomEquiv (coneMark x) Δ[1]
    (coneLegChart (strictMarkVertex a j) ≫ markedRightCone x)).val ≫ sourceCone K) = _
  rw [← Category.assoc, h, originalMarkedChart_vertex, Iso.inv_hom_id_assoc, originalTriangle_simplex,
    Equiv.symm_apply_apply]
  rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
