module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualLeafStages
public import HigherToposTheory.Chapter6.LeftExactLocalizations.InvertedStageComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CompositeLimitDescent
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter6.LeftExactLocalizations.UnitComparisonDescent
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualCenterStage
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualLeafStages
import all HigherToposTheory.Chapter6.LeftExactLocalizations.StageAssembly

/-!
# Left exact localizations

HTT Proposition 6.2.1.1 identifies left exactness of a localization of a
finitely complete quasicategory with pullback stability of its inverted arrows.
Finite completeness supplies a limit for every finite simplicial diagram. The
proof uses the equivalent finite-colimit condition on the opposite to reduce
preservation to pullbacks and a terminal vertex.

In the reverse direction, compare a given source pullback with the right-adjoint
image of a target pullback. The comparison changes the base of the cospan in
three steps using the original adjunction unit. Pullback stability inverts each
apex comparison. The middle-object change uses a pullback grid and the section
of the pullback of the unit. The fully faithful right adjoint then reflects the
limit of the original image cone.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint functionSpaceDiagramPoint
  leftCylinderEndpoint ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

local notation "I" => Δ[1]
local notation "K" => Λ[2, 2]

private theorem stageEnds_eq {A : SSet.{u}} (f g : (I : SSet.{u}) ⟶ Δ[3]) (i j : Fin 2)
    (h : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ f =
        (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ I) ≫ g) :
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (A ◁ f) =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ (A ◁ g) := by
  have hv := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at hv
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simpa only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp] using
      congrArg (SSet.const (X := A)) hv

private theorem center_initial {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) :
    SSet.ι₀ ≫ centerUnitStage η p = p := by
  have h := stageEnds_eq (A := (K : SSet.{u})) centerStageEdge cospanStageLongEdge 0 0 (by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro t
    fin_cases t
    rfl)
  change SSet.ι₀ ≫ ((K : SSet.{u}) ◁ centerStageEdge) =
    SSet.ι₀ ≫ ((K : SSet.{u}) ◁ cospanStageLongEdge) at h
  rw [centerUnitStage, ← Category.assoc, h, Category.assoc, localizationCospanStages_long,
    ← Category.assoc, SSet.ι₀_comp, Category.assoc]
  have he : IntervalCorrespondence.intervalFace X 0 ≫ η.h = 𝟙 X := η.h₀
  change p ≫ IntervalCorrespondence.intervalFace X 0 ≫ η.h = p
  rw [he, Category.comp_id]

private theorem center_leafA {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) :
    SSet.ι₁ ≫ centerUnitStage η p = SSet.ι₀ ≫ leafUnitStage η p 0 := by
  have h := stageEnds_eq (A := (K : SSet.{u})) centerStageEdge (leafStageEdge 0) 1 0 (by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro t
    fin_cases t
    rfl)
  change SSet.ι₁ ≫ ((K : SSet.{u}) ◁ centerStageEdge) =
    SSet.ι₀ ≫ ((K : SSet.{u}) ◁ leafStageEdge 0) at h
  simpa only [centerUnitStage, leafUnitStage, Category.assoc] using
    congrArg (· ≫ localizationCospanStages η p) h

private theorem leafA_leafC {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) :
    SSet.ι₁ ≫ leafUnitStage η p 0 = SSet.ι₀ ≫ leafUnitStage η p 1 := by
  have h := stageEnds_eq (A := (K : SSet.{u})) (leafStageEdge 0) (leafStageEdge 1) 1 0 (by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro t
    fin_cases t
    rfl)
  change SSet.ι₁ ≫ ((K : SSet.{u}) ◁ leafStageEdge 0) =
    SSet.ι₀ ≫ ((K : SSet.{u}) ◁ leafStageEdge 1) at h
  simpa only [leafUnitStage, Category.assoc] using congrArg (· ≫ localizationCospanStages η p) h

private theorem leafC_final {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) :
    SSet.ι₁ ≫ leafUnitStage η p 1 = p ≫ L ≫ G := by
  have h := stageEnds_eq (A := (K : SSet.{u})) (leafStageEdge 1) cospanStageLongEdge 1 1 (by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro t
    fin_cases t
    rfl)
  change SSet.ι₁ ≫ ((K : SSet.{u}) ◁ leafStageEdge 1) =
    SSet.ι₁ ≫ ((K : SSet.{u}) ◁ cospanStageLongEdge) at h
  rw [leafUnitStage, ← Category.assoc, h, Category.assoc, localizationCospanStages_long,
    ← Category.assoc, SSet.ι₁_comp, Category.assoc]
  have he : IntervalCorrespondence.intervalFace X 1 ≫ η.h = L ≫ G := η.h₁
  change p ≫ IntervalCorrespondence.intervalFace X 1 ≫ η.h = _
  rw [he]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_square_of_cospan_limits {X : SSet.{u}} [X.Quasicategory]
    (hX : ∀ (p : (K : SSet.{u}) ⟶ X), ∃ c, IsInfinityLimit p c)
    (p : (K : SSet.{u}) ⟶ X) :
    ∃ R : (I : SSet.{u}) ⊗ I ⟶ X, IsPullbackSquare R ∧ bookCospanInSquare ≫ R = p := by
  obtain ⟨c, hc⟩ := hX p
  let q := (simplicialOvercategoryVertexEquiv p c).val
  have hq : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram _ _).1 hc
  have hb : sJoinInr (Δ[0] : SSet.{u}) K ≫ q = p := (simplicialOvercategoryVertexEquiv p c).property
  let R := horn22LeftConeIsoSquare.inv ≫ q
  have hr : horn22LeftConeIsoSquare.hom ≫ R = q := by simp [R]
  refine ⟨R, ?_, ?_⟩
  · change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ R)
    rwa [hr]
  · change (sJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom) ≫ R = p
    exact (Category.assoc _ _ _).trans ((congrArg (sJoinInr (Δ[0] : SSet.{u}) K ≫ ·) hr).trans hb)

private theorem transposeComparison_source {A X : SSet.{u}}
    (W : (I : SSet.{u}) ⟶ (ihom A).obj X) (c : A ⟶ X)
    (h : stdSimplex.δ (1 : Fin 2) ≫ W = functionSpaceDiagramPoint c) :
    transposeComparison W ≫ arrowEndpoint X 0 = c := by
  have hb : leftCylinderEndpoint 0 A ≫ (β_ (I : SSet.{u}) A).hom = SSet.ι₀ := by
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [transposeComparison, curry_arrowEndpoint, ← Category.assoc, hb]
  rw [← curry_uncurry W, ← endpoint_zero, endpoint_curry] at h
  exact (functionSpaceVertexEquiv A X).injective (congrArg SSet.yonedaEquiv h)

private theorem transposeComparison_target {A X : SSet.{u}}
    (W : (I : SSet.{u}) ⟶ (ihom A).obj X) (c : A ⟶ X)
    (h : stdSimplex.δ (0 : Fin 2) ≫ W = functionSpaceDiagramPoint c) :
    transposeComparison W ≫ arrowEndpoint X 1 = c := by
  have hb : leftCylinderEndpoint 1 A ≫ (β_ (I : SSet.{u}) A).hom = SSet.ι₁ := by
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [transposeComparison, curry_arrowEndpoint, ← Category.assoc, hb]
  rw [← curry_uncurry W, ← endpoint_one, endpoint_curry] at h
  exact (functionSpaceVertexEquiv A X).injective (congrArg SSet.yonedaEquiv h)

set_option backward.isDefEq.respectTransparency false in
/-- The apex of an actual comparison between supplied source and localized
limit cones is inverted. The comparison restricts to the full original
cospan transformation and evaluates to the supplied cones at both ends. -/
theorem exists_inverted_localizationCospanComparison {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    (hS : IsPullbackStableArrowClass (invertedArrows L))
    (hX : ∀ (p : (K : SSet.{u}) ⟶ X), ∃ c, IsInfinityLimit p c)
    (c : sJoin (Δ[0] : SSet.{u}) K ⟶ X) (d : sJoin (Δ[0] : SSet.{u}) K ⟶ Y)
    (hc : IsLimitDiagram c) (hd : IsLimitDiagram d)
    (hd_base : sJoinInr (Δ[0] : SSet.{u}) K ≫ d = (sJoinInr (Δ[0] : SSet.{u}) K ≫ c) ≫ L) :
    ∃ q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (I : SSet.{u})).obj X,
      sJoinInr (Δ[0] : SSet.{u}) K ≫ q =
        unitArrowDiagram η (sJoinInr (Δ[0] : SSet.{u}) K ≫ c) ∧
      q ≫ arrowEndpoint X 0 = c ∧ q ≫ arrowEndpoint X 1 = d ≫ G ∧
      comparisonArrowAt q (SSet.yonedaEquiv (sJoinInl (Δ[0] : SSet.{u}) K)) ∈ invertedArrows L := by
  let O := horn22LeftConeIsoSquare.inv ≫ c
  let E := horn22LeftConeIsoSquare.inv ≫ d ≫ G
  have hOc : horn22LeftConeIsoSquare.hom ≫ O = c := by simp [O]
  have hEd : horn22LeftConeIsoSquare.hom ≫ E = d ≫ G := by simp [E]
  have hO : IsPullbackSquare O := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ O)
    rwa [hOc]
  have hE : IsPullbackSquare E := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ E)
    rw [hEd]
    exact hAdj.isLimitDiagram_comp d hd
  let p := bookCospanInSquare ≫ O
  have hp : p = sJoinInr (Δ[0] : SSet.{u}) K ≫ c := by
    change (sJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom) ≫ O = _
    rw [Category.assoc, hOc]
  have hbE : bookCospanInSquare ≫ E = p ≫ L ≫ G := by
    change (sJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom) ≫ E = _
    rw [Category.assoc, hEd, ← Category.assoc, hd_base, hp, Category.assoc]
  obtain ⟨R, hR, hbR⟩ := exists_square_of_cospan_limits hX (SSet.ι₁ ≫ centerUnitStage η p)
  obtain ⟨S, hS', hbS⟩ := exists_square_of_cospan_limits hX (SSet.ι₁ ≫ leafUnitStage η p 0)
  obtain ⟨F, hF, hF₀, hF₁, hFI⟩ :=
    exists_inverted_centerComparison_of_unitStage hS η hη hG hX O R hO hR
      (center_initial η p) hbR.symm
  obtain ⟨M, hM, hM₀, hM₁, hMI⟩ :=
    exists_inverted_leafComparison_of_unitStage hS η hη hG p 0 R S hR hS'
      ((center_leafA η p).symm.trans hbR.symm) hbS.symm
  obtain ⟨N, hN, hN₀, hN₁, hNI⟩ :=
    exists_inverted_leafComparison_of_unitStage hS η hη hG p 1 S E hS' hE
      ((leafA_leafC η p).symm.trans hbS.symm) ((leafC_final η p).trans hbE.symm)
  let P := curry (localizationCospanStages η p)
  have hhF : F ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P := by
    refine hF.trans ?_
    rw [centerUnitStage, curry_natural_left]
    exact Category.assoc _ _ _
  have hhM : M ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P := by
    refine hM.trans ?_
    rw [leafUnitStage, curry_natural_left]
    exact Category.assoc _ _ _
  have hhN : N ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ P := by
    refine hN.trans ?_
    rw [leafUnitStage, curry_natural_left]
    exact Category.assoc _ _ _
  obtain ⟨W, hW, hW₀, hW₁, hWI⟩ :=
    exists_inverted_long_coneComparison_of_inverted_stages P F M N
      (hF₁.trans hM₀.symm) (hM₁.trans hN₀.symm) hhF hhM hhN
      (SSet.yonedaEquiv (sJoinInl (Δ[0] : SSet.{u}) K)) hFI hMI hNI
  refine ⟨transposeComparison W, ?_, ?_, ?_, hWI⟩
  · rw [← hp]
    exact transposeComparison_restrict_unit _ η p W hW
  · apply transposeComparison_source
    exact hW₀.trans (hF₀.trans (congrArg functionSpaceDiagramPoint hOc))
  · apply transposeComparison_target
    exact hW₁.trans (hN₁.trans (congrArg functionSpaceDiagramPoint hEd))

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 6.2.1.1. A localization of a finitely complete
quasicategory is left exact precisely when its inverted arrows are stable
under pullback. -/
theorem isLeftExact_iff_isPullbackStable_invertedArrows {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (L : X ⟶ Y)
    (hFinite : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ X), ∃ c, IsInfinityLimit p c)
    (hLoc : IsLocalizationFunctor L) :
    IsLeftExact L ↔ IsPullbackStableArrowClass (invertedArrows L) := by
  have hX := admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hFinite
  have hCospan (p : (K : SSet.{u}) ⟶ X) : ∃ c, IsInfinityLimit p c := hFinite _ p
  refine ⟨fun h ↦ h.isPullbackStable_invertedArrows hFinite, ?_⟩
  intro hS
  obtain ⟨G, hAdj, hG⟩ := hLoc
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  apply isLeftExact_of_inverted_cospan_comparisons_by_reflection hAdj hG η hη hX
  · apply ReflectiveTargetLimits.exists_target_limit hAdj hG
    intro p
    obtain ⟨c, hc⟩ := hCospan p
    exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property, (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩
  · intro c d hc hd hd_base
    obtain ⟨q, hq, hq₀, hq₁, hqApex⟩ :=
      exists_inverted_localizationCospanComparison hAdj hG η hη hS hCospan c d hc hd hd_base
    refine ⟨q, hq, hq₀, hq₁, ?_⟩
    have hp : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans ((Fin.eq_zero _).symm))
    simpa only [← hp, ← SSet.yonedaEquiv_comp, Category.id_comp] using hqApex

end HigherToposTheory
