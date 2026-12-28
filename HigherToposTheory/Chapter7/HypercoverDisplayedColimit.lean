module

import all HigherToposTheory.Chapter1.SimplicialJoin
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.CompactFilteredLifts
import all HigherToposTheory.Chapter5.CompactFilteredLifts
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
public import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial CategoryTheory.Prod

/-!
# The chosen space colimit and its displayed cocone

The section of colimit cones supplies the adjunction on homotopy categories.
Its unit is the edge of the chosen cone, and evaluating that edge recovers the
literal radial simplex. These identities are used for the fixed-coefficient
hypercover comparison.
-/

public section

namespace HigherToposTheory.HypercoverDisplayedColimit

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

private def sectionAdjunction {I Y : SSet.{u}} [Y.Quasicategory]
    (s : functorSimplicialSet I Y ⟶ (colimitDiagrams I Y : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I Y = 𝟙 _)
    {L : functorSimplicialSet I Y ⟶ Y} (hL : colimitFunctorIhom s = L) :
    mapHomotopyCategory L ⊣ mapHomotopyCategory (diagonalFunctor I Y) :=
  hL ▸ ordinaryColimitAdjunction s hs

private def sectionUnitEdge {I Y : SSet.{u}}
    (s : functorSimplicialSet I Y ⟶ (colimitDiagrams I Y : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I Y = 𝟙 _)
    {L : functorSimplicialSet I Y ⟶ Y} (hL : colimitFunctorIhom s = L)
    (v : (functorSimplicialSet I Y) _⦋0⦌) :
    Edge v ((diagonalFunctor I Y).app (op ⦋0⦌) (L.app (op ⦋0⦌) v)) :=
  hL ▸ (colimitSectionUnit s hs).component v

private theorem sectionAdjunction_unit {I Y : SSet.{u}} [Y.Quasicategory]
    (s : functorSimplicialSet I Y ⟶ (colimitDiagrams I Y : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I Y = 𝟙 _)
    {L : functorSimplicialSet I Y ⟶ Y} (hL : colimitFunctorIhom s = L)
    (v : (functorSimplicialSet I Y) _⦋0⦌) :
    (sectionAdjunction s hs hL).unit.app (HomotopyCategory.mk v) =
      homMk (sectionUnitEdge s hs hL v) := by
  cases hL
  exact ordinaryColimitAdjunction_unit_app s hs v

private theorem sectionUnitEdge_edge {I Y : SSet.{u}}
    (s : functorSimplicialSet I Y ⟶ (colimitDiagrams I Y : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I Y = 𝟙 _)
    {L : functorSimplicialSet I Y ⟶ Y} (hL : colimitFunctorIhom s = L)
    (v : (functorSimplicialSet I Y) _⦋0⦌) :
    (sectionUnitEdge s hs hL v).edge =
      SSet.yonedaEquiv (colimitConeNaturalTransformation
        (functorSimplicialSetVertexEquiv (HigherToposTheory.simplicialJoin I Δ[0]) Y
          ((s ≫ (colimitDiagrams I Y).ι).app (op ⦋0⦌) v))) := by
  cases hL
  exact colimitSectionUnit_component_edge s hs v

/-- The adjunction on homotopy categories induced by the chosen space colimit cones. -/
def spaceColimitSectionAdjunction (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    mapHomotopyCategory (spaceColimitFunctor I) ⊣ mapHomotopyCategory (diagonalFunctor I spaces.{u}) :=
  sectionAdjunction (spaceColimitDiagramSection I) (spaceColimitDiagramSection_restriction I)
    (colimitFunctorFromSection_spaceColimitDiagramSection I)

/-- The unit edge of the adjunction built from the displayed space colimit cone. -/
def spaceColimitUnit {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (v : (functorSimplicialSet I spaces.{u}) _⦋0⦌) :
    Edge v ((diagonalFunctor I spaces.{u}).app (op ⦋0⦌)
      ((spaceColimitFunctor I).app (op ⦋0⦌) v)) :=
  sectionUnitEdge (spaceColimitDiagramSection I) (spaceColimitDiagramSection_restriction I)
    (colimitFunctorFromSection_spaceColimitDiagramSection I) v

theorem colimitAdjunction_unit {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (v : (functorSimplicialSet I spaces.{u}) _⦋0⦌) :
    (spaceColimitSectionAdjunction I).unit.app (HomotopyCategory.mk v) = homMk (spaceColimitUnit v) :=
  sectionAdjunction_unit _ _ _ _

/-- The unit has exactly the underlying simplex of the displayed cocone. -/
theorem spaceColimitUnit_edge {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (v : (functorSimplicialSet I spaces.{u}) _⦋0⦌) :
    (spaceColimitUnit v).edge = SSet.yonedaEquiv (colimitConeNaturalTransformation
      (spaceColimitCone I ≫ evalAtVertex v spaces.{u})) := by
  rw [spaceColimitUnit, sectionUnitEdge_edge]
  apply congrArg (fun q : simplicialRightCone I ⟶ spaces.{u} ↦
    SSet.yonedaEquiv (colimitConeNaturalTransformation q))
  have h : spaceColimitDiagramSection I ≫ (colimitDiagrams I spaces.{u}).ι =
      HigherToposTheory.transposeFamily (spaceColimitCone I) := by
    unfold spaceColimitDiagramSection
    exact Subcomplex.lift_ι _ _
  change functorSimplicialSetVertexEquiv (simplicialRightCone I) spaces.{u}
    ((spaceColimitDiagramSection I ≫ (colimitDiagrams I spaces.{u}).ι).app (op ⦋0⦌) v) = _
  rw [h]
  change (SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm
    ((HigherToposTheory.transposeFamily (spaceColimitCone I)).app (op ⦋0⦌) v) = _
  rw [← HigherToposTheory.transposeFamily_apply, HigherToposTheory.transposeFamily_twice]

private theorem coneEdgeShape_at_vertex {I : SSet.{u}} (j : I _⦋0⦌) :
    lift (SSet.const j) (𝟙 (Δ[1] : SSet.{u})) ≫ coneEdgeShape I =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const j) := by
  let T := (Δ[0] : SSet.{u})
  let t : (Δ[1] : SSet.{u}) ⟶ (T ⊗ T) ⊗ Δ[1] :=
    lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 _)
  have ht : t ≫ fatJoinCylinderComparison T T = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Iso.inv_hom_id]
    have h := fatJoinCylinderComparison_comp_projection T T
    have hid : stdSimplex.isTerminalObj₀.from T = 𝟙 T := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hid, ← CategoryTheory.prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h
    rw [Category.assoc, h]
    exact lift_snd _ _
  have hshape :
      lift (SSet.const j) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (lift (fst I Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd I Δ[1]) =
        t ≫ ((SSet.const j ⊗ₘ 𝟙 T) ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerRight_fst, t]
        rfl
      · apply stdSimplex.isTerminalObj₀.hom_ext
    · rw [Category.assoc, lift_snd, lift_snd]
      rw [Category.assoc, show ((SSet.const j ⊗ₘ 𝟙 T) ▷ (Δ[1] : SSet.{u})) ≫
        snd (I ⊗ T) Δ[1] = snd (T ⊗ T) Δ[1] from whiskerRight_snd _ _, lift_snd]
  rw [coneEdgeShape, ← Category.assoc, hshape, Category.assoc,
    fatJoinCylinderComparison_naturality, ← Category.assoc, ht]
  rfl

private theorem eval_cone_edge {I Y : SSet.{u}}
    (q : simplicialRightCone I ⟶ Y) (j : I _⦋0⦌)
    {v w : (functorSimplicialSet I Y) _⦋0⦌} (a : Edge v w)
    (ha : a.edge = SSet.yonedaEquiv (colimitConeNaturalTransformation q)) :
    (a.map (evalAtVertex j Y)).edge = ((simplicialRightConeLeg j).map q).edge := by
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm ((evalAtVertex j Y).app (op ⦋1⦌) a.edge) =
    SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (simplicialRightConeLeg j).edge)
  rw [← SSet.yonedaEquiv_symm_comp, ha]
  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (colimitConeNaturalTransformation q))) ≫
    evalAtVertex j Y = _
  rw [Equiv.symm_apply_apply, comp_evalAtVertex,
    colimitConeNaturalTransformation, uncurry_curry, ← Category.assoc, coneEdgeShape_at_vertex,
    ← SSet.yonedaEquiv_symm_comp]
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ q
  rw [Equiv.symm_apply_apply, rightConeLegMap, simplicialJoinStdIso]

/-- The image of the literal radial edge in the displayed cone, with the specified endpoints. -/
@[expose] def displayedConeLeg {I Y : SSet.{u}} (q : simplicialRightCone I ⟶ Y) {F : I ⟶ Y}
    {a : Y _⦋0⦌} (hq : colimitConeDiagram q = F) (ha : colimitConeApex q = a)
    (j : I _⦋0⦌) : Edge (F.app (op ⦋0⦌) j) a where
  edge := ((simplicialRightConeLeg j).map q).edge
  src_eq := ((simplicialRightConeLeg j).map q).src_eq.trans
    (congrArg (fun f : I ⟶ Y ↦ f.app (op ⦋0⦌) j) hq)
  tgt_eq := ((simplicialRightConeLeg j).map q).tgt_eq.trans (by
    rw [← ha]
    exact (SSet.yonedaEquiv_comp (simplicialJoinInr I Δ[0]) q).symm)

theorem homMk_transport {Y : SSet.{u}} {a b a' b' : Y _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk
        (e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq))) ≫
      homMk e' ≫ eqToHom (congrArg HomotopyCategory.mk
        (e'.tgt_eq.symm.trans ((congrArg (Y.δ 0) h.symm).trans e.tgt_eq))) := by
  have hs : a = a' := e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq)
  have ht : b = b' := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)
  subst a'; subst b'
  obtain rfl := Edge.ext h
  simp

abbrev coconeDiagramVertex {I Y : SSet.{u}} (F : I ⟶ Y) :=
  (functorSimplicialSetVertexEquiv I Y).symm F

theorem coconeDiagonal_eq_constVertex (I Y : SSet.{u}) (x : Y _⦋0⦌) :
    (diagonalFunctor I Y).app (op ⦋0⦌) x = coconeDiagramVertex (SSet.const x) :=
  ((functorSimplicialSetVertexEquiv _ _).eq_symm_apply).2 (diagonalFunctor_vertex I _ x)

/-- The class of the composite with a radial leg is the component of the whole cocone
factorization. -/
theorem cocone_leg_class {I Y : SSet.{u}} {F : I ⟶ Y} {a x : Y _⦋0⦌}
    (q : simplicialRightCone I ⟶ Y) (hq : colimitConeDiagram q = F) (ha : colimitConeApex q = a)
    (c : Edge (coconeDiagramVertex F) ((diagonalFunctor I Y).app (op ⦋0⦌) a))
    (hc : c.edge = SSet.yonedaEquiv (colimitConeNaturalTransformation q))
    (H : SSet.Homotopy F (SSet.const x)) (e : Edge a x)
    (h : homMk c ≫ homMk (e.map (diagonalFunctor I Y)) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I Y x).symm))
    (j : I _⦋0⦌) :
    homMk (displayedConeLeg q hq ha j) ≫ homMk e =
      homMk (SliceClassification.homEdge H j) ≫
        eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) := by
  let ev := evalAtVertex j Y
  have h' := congrArg (mapHomotopyCategory ev).map h
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, eqToHom_map] at h'
  have hl := homMk_transport (c.map ev) (displayedConeLeg q hq ha j)
    (eval_cone_edge q j c hc)
  have he : ((e.map (diagonalFunctor I Y)).map ev).edge = e.edge := by
    change ((diagonalFunctor I Y ≫ ev).app (op ⦋1⦌) e.edge) = e.edge
    rw [diagonalFunctor_comp_evalAtVertex]
    rfl
  have he' := homMk_transport ((e.map (diagonalFunctor I Y)).map ev) e he
  have hH := homMk_transport (((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H).map ev)
    (SliceClassification.homEdge H j) (HigherToposTheory.edge_map_evalAtVertex H j)
  rw [hl, he', hH] at h'
  have hs : ev.app (op ⦋0⦌) (coconeDiagramVertex F) = F.app (op ⦋0⦌) j := by
    have hv : coconeDiagramVertex F = SSet.functionSpaceVertexEquiv I Y F :=
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv I Y F
    rw [evalAtVertex_app_zero, hv, Equiv.symm_apply_apply]
  have ht : x = ev.app (op ⦋0⦌) ((diagonalFunctor I Y).app (op ⦋0⦌) x) := by
    change x = (diagonalFunctor I Y ≫ ev).app (op ⦋0⦌) x
    rw [diagonalFunctor_comp_evalAtVertex]
    rfl
  apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk ht))).1
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hs))).1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h'

/-- The actual radial leg of the chosen colimit of a space-valued diagram. -/
@[expose] def spaceColimitLeg {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (F : I ⟶ spaces.{u}) (j : I _⦋0⦌) :
    Edge (F.app (op ⦋0⦌) j) ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)) :=
  displayedConeLeg (spaceColimitCone I ≫ evalAtVertex (coconeDiagramVertex F) spaces.{u})
    (spaceColimitFunctor_vertex F).1 (spaceColimitFunctor_vertex F).2.2.symm j

theorem spaceColimitLeg_edge {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (F : I ⟶ spaces.{u}) (j : I _⦋0⦌) :
    (spaceColimitLeg F j).edge =
      ((simplicialRightConeLeg j).map
        (spaceColimitCone I ≫ evalAtVertex (coconeDiagramVertex F) spaces.{u})).edge := rfl

theorem spaceColimitLeg_class {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x))
    (e : Edge ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)) x)
    (h : homMk (spaceColimitUnit (coconeDiagramVertex F)) ≫ homMk (e.map (diagonalFunctor I spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm))
    (j : I _⦋0⦌) :
    homMk (spaceColimitLeg F j) ≫ homMk e =
      homMk (SliceClassification.homEdge H j) ≫
        eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) :=
  cocone_leg_class _ (spaceColimitFunctor_vertex F).1 (spaceColimitFunctor_vertex F).2.2.symm
    _ (spaceColimitUnit_edge _) H e h j

/-- The mate recovers the whole cocone after composition with the displayed unit. -/
theorem colimitComparison_cocone {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x))
    (e : Edge ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)) x)
    (he : (spaceColimitSectionAdjunction I).homEquiv (HomotopyCategory.mk (coconeDiagramVertex F))
        (HomotopyCategory.mk x) (homMk e) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm)) :
    homMk (spaceColimitUnit (coconeDiagramVertex F)) ≫ homMk (e.map (diagonalFunctor I spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm) := by
  rw [Adjunction.homEquiv_unit, colimitAdjunction_unit, mapHomotopyCategory_map_homMk] at he
  exact he

/-- The adjunction mate is an edge from the Book's chosen colimit to the stated
constant apex. The equality specifies its class using the entire comparison cylinder. -/
theorem exists_colimitComparisonEdge {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) :
    ∃ e : Edge ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)) x,
      (spaceColimitSectionAdjunction I).homEquiv (HomotopyCategory.mk (coconeDiagramVertex F)) (HomotopyCategory.mk x)
        (homMk e) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm) := by
  let A := spaceColimitSectionAdjunction I
  let f := (functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H
  let q : HomotopyCategory.mk (coconeDiagramVertex F) ⟶
      (mapHomotopyCategory (diagonalFunctor I spaces.{u})).obj (HomotopyCategory.mk x) :=
    homMk f ≫ eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm)
  let g := (A.homEquiv (HomotopyCategory.mk (coconeDiagramVertex F)) (HomotopyCategory.mk x)).symm q
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom g
  exact ⟨e, by rw [he, Equiv.apply_symm_apply]⟩

/-- A representative of the mate to the fixed comparison cylinder. -/
def comparisonEdge {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) :
    Edge ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)) x :=
  (exists_colimitComparisonEdge H).choose

theorem comparisonEdge_cocone {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) :
    homMk (spaceColimitUnit (coconeDiagramVertex F)) ≫
        homMk ((comparisonEdge H).map (diagonalFunctor I spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm) :=
  colimitComparison_cocone H _ (exists_colimitComparisonEdge H).choose_spec

theorem comparisonEdge_leg {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x))
    (j : I _⦋0⦌) :
    homMk (spaceColimitLeg F j) ≫ homMk (comparisonEdge H) =
      homMk (SliceClassification.homEdge H j) ≫
        eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) :=
  spaceColimitLeg_class H _ (comparisonEdge_cocone H) j

end

end HigherToposTheory.HypercoverDisplayedColimit
