module

public import HigherToposTheory.Chapter7.HypercoverDisplayedColimit
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanEdges
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanEdges
import all HigherToposTheory.Chapter5.CompactFilteredLifts
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter2.InfinityColimits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Readback for a colimit after restricting its indexing diagram

The apex isomorphism is induced by the unique isomorphism of initial cocones
in the undercategory over the restricted diagram. Its class takes the
restricted cone to the Book's chosen colimit unit.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HypercoverDisplayedColimit

open FilteredDiagonalBaseChange
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

private theorem displayedCocone_source {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y)
    {F : I ⟶ Y} (hq : colimitConeDiagram q = F) :
    coconeDiagramVertex F = SSet.functionSpaceVertexEquiv I Y (colimitConeDiagram q) :=
  (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv I Y F).trans
    (congrArg (SSet.functionSpaceVertexEquiv I Y) hq.symm)

private def coconeAtVertex {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y)
    {v : (functorSimplicialSet I Y) _⦋0⦌}
    (hv : v = SSet.functionSpaceVertexEquiv I Y (colimitConeDiagram q)) :
    Edge v ((diagonalFunctor I Y).app (op ⦋0⦌) (colimitConeApex q)) :=
  hv.symm ▸ colimitConeNatTransEdge q

/-- The cocone edge of a specified cone, over its identified base diagram. -/
def displayedCocone {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y)
    {F : I ⟶ Y} (hq : colimitConeDiagram q = F) :
    Edge (coconeDiagramVertex F) ((diagonalFunctor I Y).app (op ⦋0⦌) (colimitConeApex q)) :=
  coconeAtVertex q (displayedCocone_source q hq)

private theorem coconeAtVertex_edge {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y)
    {v : (functorSimplicialSet I Y) _⦋0⦌}
    (hv : v = SSet.functionSpaceVertexEquiv I Y (colimitConeDiagram q)) :
    (coconeAtVertex q hv).edge = SSet.yonedaEquiv (colimitConeNaturalTransformation q) := by
  cases hv
  rfl

theorem displayedCocone_edge {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y)
    {F : I ⟶ Y} (hq : colimitConeDiagram q = F) :
    (displayedCocone q hq).edge = SSet.yonedaEquiv (colimitConeNaturalTransformation q) :=
  coconeAtVertex_edge q _

private theorem coconeAtVertex_bijective {I Y : SSet.{u}} [Y.Quasicategory]
    (q : simplicialRightCone I ⟶ Y) (hcolim : IsColimitDiagram q)
    {v : (functorSimplicialSet I Y) _⦋0⦌}
    (hv : v = SSet.functionSpaceVertexEquiv I Y (colimitConeDiagram q)) (x : Y _⦋0⦌) :
    Function.Bijective (fun φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x ↦
      homMk (coconeAtVertex q hv) ≫ (mapHomotopyCategory (diagonalFunctor I Y)).map φ) := by
  cases hv
  have h := @bijective_colimitConeNatTransEdge_comp I Y _ q hcolim x
  have hEq : (fun φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x ↦
      homMk (colimitConeNatTransEdge q) ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor I Y) (colimitConeApex q)).symm ≫
        (mapHomotopyCategory (diagonalFunctor I Y)).map φ) =
      (fun φ ↦ homMk (coconeAtVertex q rfl) ≫ (mapHomotopyCategory (diagonalFunctor I Y)).map φ) := by
    funext φ
    rw [eqToHom_refl, Category.id_comp]
    rfl
  exact hEq ▸ h

theorem displayedCocone_bijective {I Y : SSet.{u}} [Y.Quasicategory]
    (q : simplicialRightCone I ⟶ Y) (hcolim : IsColimitDiagram q)
    {F : I ⟶ Y} (hq : colimitConeDiagram q = F) (x : Y _⦋0⦌) :
    Function.Bijective (fun φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x ↦
      homMk (displayedCocone q hq) ≫ (mapHomotopyCategory (diagonalFunctor I Y)).map φ) :=
  coconeAtVertex_bijective q hcolim _ x

theorem exists_displayedCoconeFactor {I Y : SSet.{u}} [Y.Quasicategory]
    (q : simplicialRightCone I ⟶ Y) (hcolim : IsColimitDiagram q)
    {F : I ⟶ Y} (hq : colimitConeDiagram q = F) {x : Y _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) :
    ∃ e : Edge (colimitConeApex q) x,
      homMk (displayedCocone q hq) ≫ homMk (e.map (diagonalFunctor I Y)) =
        homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
          eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I Y x).symm) := by
  obtain ⟨φ, hφ⟩ := (displayedCocone_bijective q hcolim hq x).surjective
    (homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I Y x).symm))
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
  refine ⟨e, ?_⟩
  rw [← mapHomotopyCategory_map_homMk, he]
  exact hφ

theorem colimitConeDiagram_restrict {A B Y : SSet.{u}} (i : A ⟶ B)
    (q : simplicialRightCone B ⟶ Y) {F : B ⟶ Y} (hq : colimitConeDiagram q = F) :
    colimitConeDiagram (simplicialRightConeFunctor.map i ≫ q) = i ≫ F := by
  change simplicialRightConeDiagram.app A ≫ simplicialRightConeFunctor.map i ≫ q = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  exact congrArg (i ≫ ·) hq

/-- A colimiting restriction compares with the Book's chosen colimit through the
unique isomorphism of the two colimit cones in the restricted undercategory. -/
def restrictedColimitConeApexIso {A L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
    (i : L ⟶ A) {F : A ⟶ spaces.{u}}
    {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : simplicialRightConeDiagram.app A ≫ q = F)
    (hc : IsColimitDiagram (K := L) (simplicialRightConeFunctor.map i ≫ q)) :
    HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk ((spaceColimitFunctor L).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ _ (i ≫ F))) := by
  let d := i ≫ F
  let r : simplicialRightCone L ⟶ spaces.{u} := simplicialRightConeFunctor.map i ≫ q
  let s := spaceColimitCone L ≫ evalAtVertex
    (SSet.functionSpaceVertexEquiv L spaces.{u} d) spaces.{u}
  have hr : simplicialRightConeDiagram.app L ≫ r = d := by
    dsimp only [r, d]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq]
    rfl
  obtain ⟨hs, hsc, hsa⟩ := spaceColimitFunctor_vertex d
  let x := coconeVertex d r hr
  let y := coconeVertex d s hs
  letI : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  have hx : IsInfinityColimit d x := by
    apply (isInfinityColimit_iff_isColimitDiagram d x).2
    have hxq : (simplicialUndercategoryVertexEquiv d x).val = r := by
      dsimp only [x, coconeVertex]
      rw [Equiv.apply_symm_apply]
    rw [hxq]
    exact hc
  have hy : IsInfinityColimit d y :=
    (isInfinityColimit_iff_isColimitDiagram d y).2
      (by simpa only [y, coconeVertex, Equiv.apply_symm_apply] using hsc)
  let ix := ((isInfinityColimit_iff_isHInitial d x).1 hx).isInitial_homotopyCategory.some
  let iy := ((isInfinityColimit_iff_isHInitial d y).1 hy).isInitial_homotopyCategory.some
  let e := (mapHomotopyCategory (simplicialUndercategoryProjection d)).mapIso
    (ix.uniqueUpToIso iy)
  have hxa : (simplicialUndercategoryProjection d).app (op ⦋0⦌) x = colimitConeApex q :=
    (projection_coconeVertex d r hr).trans (coneApex_restrict i q)
  have hya : (simplicialUndercategoryProjection d).app (op ⦋0⦌) y =
      (spaceColimitFunctor L).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ d) :=
    (projection_coconeVertex d s hs).trans hsa.symm
  exact eqToIso (congrArg HomotopyCategory.mk hxa.symm) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk hya)

/-- Projecting an undercategory edge gives the comparison of its two displayed cocones. -/
private theorem displayedCocone_projectedEdge {A Y : SSet.{u}} [Y.Quasicategory]
    {F : A ⟶ Y} {q r : simplicialRightCone A ⟶ Y}
    (hq : colimitConeDiagram q = F) (hr : colimitConeDiagram r = F)
    (e : Edge (coconeVertex F q hq) (coconeVertex F r hr)) :
    let f := (e.map (simplicialUndercategoryProjection F)).ofEq
      (projection_coconeVertex F q hq) (projection_coconeVertex F r hr)
    homMk (displayedCocone q hq) ≫ homMk (f.map (diagonalFunctor A Y)) =
      homMk (displayedCocone r hr) := by
  dsimp only
  let P := simplicialUndercategoryProjection F
  let f := (e.map P).ofEq (projection_coconeVertex F q hq) (projection_coconeVertex F r hr)
  let E := (simplicialUndercategoryHomEquiv F Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hBase : simplicialJoinInl A Δ[1] ≫ E = F :=
    (simplicialUndercategoryHomEquiv F Δ[1] (SSet.yonedaEquiv.symm e.edge)).property
  have h₀ : simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ E = q := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (coconeVertex F q hq) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    have hn := simplicialUndercategoryHomEquiv_naturality F (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm e.edge)
    rw [h] at hn
    exact hn.symm.trans (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨q, hq⟩))
  have h₁ : simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ E = r := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (coconeVertex F r hr) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
    have hn := simplicialUndercategoryHomEquiv_naturality F (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm e.edge)
    rw [h] at hn
    exact hn.symm.trans (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨r, hr⟩))
  have hE : simplicialJoinInr A Δ[1] ≫ E = SSet.yonedaEquiv.symm f.edge := by
    change _ = SSet.yonedaEquiv.symm (e.map P).edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (simplicialUndercategoryProjection_homEquiv F (SSet.yonedaEquiv.symm e.edge)).symm
  have ht := coconeComparison_triangle_eq (hq.trans hr.symm) E (hBase.trans hq.symm) h₀ h₁ f hE
  rw [homMk_transport (colimitConeNatTransEdge q) (displayedCocone q hq)
      (displayedCocone_edge q hq).symm,
    homMk_transport (colimitConeNatTransEdge r) (displayedCocone r hr)
      (displayedCocone_edge r hr).symm] at ht
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk (displayedCocone_source q hq).symm))).1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id] at ht
  exact ht

/-- The existing apex isomorphism sends the restricted displayed cocone to the
section's displayed cocone. The endpoint equalities retain the original apex. -/
theorem restrictedColimitConeApexIso_cocone {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} B]
    (i : B ⟶ A) {F : A ⟶ spaces.{u}}
    {q : simplicialRightCone A ⟶ spaces.{u}} (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q)) :
    let D := i ≫ F
    let v := SSet.functionSpaceVertexEquiv B spaces.{u} D
    let r := simplicialRightConeFunctor.map i ≫ q
    let s := spaceColimitCone B ≫ evalAtVertex v spaces.{u}
    let hR := coneApex_restrict i q
    let hS := (spaceColimitFunctor_vertex D).2.2
    let j := restrictedColimitConeApexIso i hq hc
    homMk (displayedCocone r (colimitConeDiagram_restrict i q hq)) ≫
      (mapHomotopyCategory (diagonalFunctor B spaces.{u})).map
        (eqToHom (congrArg HomotopyCategory.mk hR) ≫ j.hom ≫
          eqToHom (congrArg HomotopyCategory.mk hS)) =
      homMk (displayedCocone s (spaceColimitFunctor_vertex D).1) := by
  dsimp only
  let D := i ≫ F
  let v := SSet.functionSpaceVertexEquiv B spaces.{u} D
  let r := simplicialRightConeFunctor.map i ≫ q
  let s := spaceColimitCone B ≫ evalAtVertex v spaces.{u}
  let hr := colimitConeDiagram_restrict i q hq
  let hs := spaceColimitFunctor_vertex D
  let x := coconeVertex D r hr
  let y := coconeVertex D s hs.1
  let : (simplicialUndercategory D).Quasicategory := quasicategory_simplicialUndercategory D
  have hx : IsInfinityColimit D x :=
    (isInfinityColimit_iff_isColimitDiagram D x).2
      (by simpa only [x, coconeVertex, Equiv.apply_symm_apply] using hc)
  have hy : IsInfinityColimit D y :=
    (isInfinityColimit_iff_isColimitDiagram D y).2
      (by simpa only [y, coconeVertex, Equiv.apply_symm_apply] using hs.2.1)
  let ix := ((isInfinityColimit_iff_isHInitial D x).1 hx).isInitial_homotopyCategory.some
  let iy := ((isInfinityColimit_iff_isHInitial D y).1 hy).isInitial_homotopyCategory.some
  let P := simplicialUndercategoryProjection D
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (ix.uniqueUpToIso iy).hom
  let hp := projection_coconeVertex D r hr
  let hq' := projection_coconeVertex D s hs.1
  let f := (e.map P).ofEq hp hq'
  have hf : (mapHomotopyCategory P).map (ix.uniqueUpToIso iy).hom =
      eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk f ≫
        eqToHom (congrArg HomotopyCategory.mk hq'.symm) := by
    rw [← he, mapHomotopyCategory_map_homMk]
    exact homMk_transport (e.map P) f rfl
  have h : (restrictedColimitConeApexIso i hq hc).hom =
      eqToHom (congrArg HomotopyCategory.mk (hp.trans (coneApex_restrict i q)).symm) ≫
        (mapHomotopyCategory P).map (ix.uniqueUpToIso iy).hom ≫
        eqToHom (congrArg HomotopyCategory.mk (hq'.trans hs.2.2.symm)) := by
    simp only [restrictedColimitConeApexIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
    rfl
  rw [h, hf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rw [mapHomotopyCategory_map_homMk]
  exact displayedCocone_projectedEdge hr hs.1 e

/-- In the function-space vertex chart the cocone comparison is the unit of
the chosen colimit section. -/
theorem restrictedColimitConeApexIso_unit {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} B]
    (i : B ⟶ A) {F : A ⟶ spaces.{u}}
    {q : simplicialRightCone A ⟶ spaces.{u}} (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q)) :
    let D := i ≫ F
    let v := SSet.functionSpaceVertexEquiv B spaces.{u} D
    let r := simplicialRightConeFunctor.map i ≫ q
    let hR := coneApex_restrict i q
    let j := restrictedColimitConeApexIso i hq hc
    let hv := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv B spaces.{u} D
    homMk (displayedCocone r (colimitConeDiagram_restrict i q hq)) ≫
      (mapHomotopyCategory (diagonalFunctor B spaces.{u})).map
        (eqToHom (congrArg HomotopyCategory.mk hR) ≫ j.hom) =
      eqToHom (congrArg HomotopyCategory.mk hv) ≫ homMk (spaceColimitUnit v) := by
  dsimp only
  let D := i ≫ F
  let v := SSet.functionSpaceVertexEquiv B spaces.{u} D
  let a := spaceColimitCone B ≫ evalAtVertex v spaces.{u}
  let ha := spaceColimitFunctor_vertex D
  let δ := mapHomotopyCategory (diagonalFunctor B spaces.{u})
  let hv := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv B spaces.{u} D
  have hU : homMk (displayedCocone a ha.1) =
      eqToHom (congrArg HomotopyCategory.mk hv) ≫ homMk (spaceColimitUnit v) ≫
        δ.map (eqToHom (congrArg HomotopyCategory.mk ha.2.2)) := by
    simp only [δ, eqToHom_map]
    exact homMk_transport (displayedCocone a ha.1) (spaceColimitUnit v)
      ((displayedCocone_edge a ha.1).trans (spaceColimitUnit_edge v).symm)
  have hC := restrictedColimitConeApexIso_cocone i hq hc
  let r := simplicialRightConeFunctor.map i ≫ q
  let hr := colimitConeDiagram_restrict i q hq
  let hR := coneApex_restrict i q
  let j := restrictedColimitConeApexIso i hq hc
  change homMk (displayedCocone r hr) ≫ δ.map
    (eqToHom (congrArg HomotopyCategory.mk hR) ≫ j.hom ≫
      eqToHom (congrArg HomotopyCategory.mk ha.2.2)) = homMk (displayedCocone a ha.1) at hC
  change homMk (displayedCocone r hr) ≫ δ.map (eqToHom (congrArg HomotopyCategory.mk hR) ≫ j.hom) =
    eqToHom (congrArg HomotopyCategory.mk hv) ≫ homMk (spaceColimitUnit v)
  rw [hU] at hC
  apply (cancel_mono (δ.map (eqToHom (congrArg HomotopyCategory.mk ha.2.2)))).1
  simpa only [← Functor.map_comp, Category.assoc] using hC


/-- The same apex isomorphism in the vertex chart used by the colimit mate. -/
def restrictedColimitIso {A I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ A) {F : A ⟶ spaces.{u}} {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q)) :
    HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex (i ≫ F))) :=
  restrictedColimitConeApexIso i hq hc ≪≫
    (mapHomotopyCategory (spaceColimitFunctor I)).mapIso
      (eqToIso (congrArg HomotopyCategory.mk
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv I spaces.{u} (i ≫ F)).symm))

/-- In the mate's chart, the apex isomorphism carries the whole restricted cocone
to the unit of the chosen space colimit. -/
theorem restrictedColimitIso_unit {A I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ A) {F : A ⟶ spaces.{u}} {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q)) :
    let r := simplicialRightConeFunctor.map i ≫ q
    let hr := colimitConeDiagram_restrict i q hq
    homMk (displayedCocone r hr) ≫
      (mapHomotopyCategory (diagonalFunctor I spaces.{u})).map
        (eqToHom (congrArg HomotopyCategory.mk (coneApex_restrict i q)) ≫
          (restrictedColimitIso i hq hc).hom) =
      homMk (spaceColimitUnit (coconeDiagramVertex (i ≫ F))) := by
  dsimp only
  let D := i ≫ F
  let hv := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv I spaces.{u} D
  let δ := mapHomotopyCategory (diagonalFunctor I spaces.{u})
  let L := mapHomotopyCategory (spaceColimitFunctor I)
  have hC := restrictedColimitConeApexIso_unit i hq hc
  have hNat := (spaceColimitSectionAdjunction I).unit.naturality
    (eqToHom (congrArg HomotopyCategory.mk hv.symm))
  rw [colimitAdjunction_unit, colimitAdjunction_unit] at hNat
  change eqToHom (congrArg HomotopyCategory.mk hv.symm) ≫ homMk (spaceColimitUnit (coconeDiagramVertex D)) =
    homMk (spaceColimitUnit (SSet.functionSpaceVertexEquiv I spaces.{u} D)) ≫
      δ.map (L.map (eqToHom (congrArg HomotopyCategory.mk hv.symm))) at hNat
  simp only [restrictedColimitIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc (eqToHom _) (restrictedColimitConeApexIso i hq hc).hom,
    Functor.map_comp, ← Category.assoc, hC]
  refine (Category.assoc _ _ _).trans
    ((congrArg (eqToHom (congrArg HomotopyCategory.mk hv) ≫ ·) hNat.symm).trans ?_)
  simp only [eqToHom_refl, Category.id_comp]
  rfl

theorem restrictedComparison_cocone {A I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ A) {F : A ⟶ spaces.{u}} {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q))
    {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy (i ≫ F) (SSet.const x))
    (e : Edge (colimitConeApex q) x)
    (he : homMk e = (restrictedColimitIso i hq hc).hom ≫ homMk (comparisonEdge H)) :
    let r := simplicialRightConeFunctor.map i ≫ q
    let hr := colimitConeDiagram_restrict i q hq
    homMk (displayedCocone r hr) ≫
      homMk ((e.ofEq (coneApex_restrict i q).symm rfl).map (diagonalFunctor I spaces.{u})) =
    homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm) := by
  dsimp only
  let hA := coneApex_restrict i q
  have he' : homMk (e.ofEq hA.symm rfl) = eqToHom (congrArg HomotopyCategory.mk hA) ≫ homMk e := by
    simpa only [eqToHom_refl, Category.comp_id] using homMk_transport (e.ofEq hA.symm rfl) e rfl
  rw [← mapHomotopyCategory_map_homMk, he', he, ← Category.assoc (eqToHom _),
    Functor.map_comp, ← Category.assoc, restrictedColimitIso_unit, mapHomotopyCategory_map_homMk]
  exact comparisonEdge_cocone H

/-- Restriction reads the original radial simplex at the image of the bounded vertex. -/
theorem restrictedComparison_leg {A I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ A) {F : A ⟶ spaces.{u}} {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q))
    {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy (i ≫ F) (SSet.const x))
    (e : Edge (colimitConeApex q) x)
    (he : homMk e = (restrictedColimitIso i hq hc).hom ≫ homMk (comparisonEdge H))
    (j : I _⦋0⦌) :
    homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) j)) ≫ homMk e =
      homMk (SliceClassification.homEdge H j) ≫
        eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) := by
  let r := simplicialRightConeFunctor.map i ≫ q
  let hr := colimitConeDiagram_restrict i q hq
  let hR := coneApex_restrict i q
  let d := e.ofEq hR.symm rfl
  have h := cocone_leg_class r hr rfl _ (displayedCocone_edge r hr) H d
    (restrictedComparison_cocone i hq hc H e he) j
  let l := displayedConeLeg q hq rfl (i.app (op ⦋0⦌) j)
  have hl : (displayedConeLeg r hr rfl j).edge = l.edge := by
    let k := (simplicialJoinStdIso.{u + 1} 0 0).inv
    have hmap : (k ≫ simplicialRightConeFunctor.map (SSet.const j)) ≫
        (simplicialRightConeFunctor.map i ≫ q) =
        (k ≫ simplicialRightConeFunctor.map (SSet.const (i.app (op ⦋0⦌) j))) ≫ q := by
      rw [Category.assoc, ← Functor.map_comp_assoc, SSet.const_comp, Category.assoc]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hmap).trans (SSet.yonedaEquiv_comp _ _))
  have hl' : homMk (displayedConeLeg r hr rfl j) =
      homMk l ≫ eqToHom (congrArg HomotopyCategory.mk hR.symm) := by
    simpa only [eqToHom_refl, Category.id_comp] using homMk_transport (displayedConeLeg r hr rfl j) l hl
  have hd : homMk d = eqToHom (congrArg HomotopyCategory.mk hR) ≫ homMk e := by
    simpa only [eqToHom_refl, Category.comp_id] using homMk_transport d e rfl
  rw [hl', hd] at h
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h

end

end HigherToposTheory.HypercoverDisplayedColimit
