module

public import HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
public import HigherToposTheory.Chapter5.CompactGeneratorCofinality
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.CompactDiagramShapes
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

public section

open CategoryTheory Limits MorphismProperty SSet HomotopicalAlgebra
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories (leftFibrations fixedSourceArrowsTarget leftFibrations_fixedSourceArrowsTarget)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v shape

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

private abbrev baseInclusion {J : SSet.{u}} (E : Over (simplicialRightCone J)) :=
  pullback.fst E.hom (simplicialRightConeDiagram.app J)

private theorem geometric_iff_of_leftFibrationComparison {J : SSet.{u}} [J.Quasicategory]
    [(simplicialRightCone J).Quasicategory] {E F : Over (simplicialRightCone J)}
    (m : E ⟶ F) (hp : leftFibrations E.hom) (hq : leftFibrations F.hom)
    (hm : categoricalEquivalences m.left) :
    simplicialGeometricWeakEquivalences (baseInclusion E) ↔
      simplicialGeometricWeakEquivalences (baseInclusion F) := by
  let k := simplicialRightConeDiagram.app J
  let t := (Over.pullback k).map m
  have ht : categoricalEquivalences t.left := by
    apply categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback E.hom k).flip (IsPullback.of_hasPullback F.hom k).flip
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hp))
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hq))
      (r := 𝟙 J) (p := 𝟙 (simplicialRightCone J)) (q := m.left)
    · simp
    · rw [Category.comp_id, Over.w m]
    · exact categoricalEquivalences.id_mem _
    · exact categoricalEquivalences.id_mem _
    · exact hm
    · exact (Over.w t).trans (Category.comp_id _).symm
    · change t.left ≫ pullback.fst F.hom k = pullback.fst E.hom k ≫ m.left
      exact pullback.lift_fst _ _ _
  have eq : t.left ≫ baseInclusion F = baseInclusion E ≫ m.left := pullback.lift_fst _ _ _
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  have : IsIso (K.map t.left) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences ht
  have : IsIso (K.map m.left) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hm
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  change IsIso (K.map (baseInclusion E)) ↔ IsIso (K.map (baseInclusion F))
  rw [← isIso_comp_right_iff (K.map (baseInclusion E)) (K.map m.left), ← K.map_comp,
    ← eq, K.map_comp, isIso_comp_left_iff]

private def thinToConstantDiagramSlice {L C : SSet.{u}} (p : L ⟶ C) :
    simplicialUndercategory p ⟶ constantDiagramUndercategory p :=
  fatUndercategoryComparison p ≫ (fatUndercategoryIsoConstantDiagramSlice p).hom

private theorem thinToConstantDiagramSlice_projection {L C : SSet.{u}} (p : L ⟶ C) :
    thinToConstantDiagramSlice p ≫ pullback.snd _ _ = simplicialUndercategoryProjection p := by
  rw [thinToConstantDiagramSlice, Category.assoc, fatUndercategoryIsoConstantDiagramSlice_projection,
    fatUndercategoryComparison_projection]

/-- The actual total-space comparison for the undercategory of a diagram
is the compactness test of its diagram point on the constant-diagram cone. -/
theorem geometric_diagramUndercategoryBaseInclusion
    {L J C : SSet.{u}} [J.Quasicategory] [C.Quasicategory] (p : L ⟶ C)
    (c : simplicialRightCone J ⟶ C) {τ : Cardinal.{v}} [FunctorToTypes.Small.{shape} J]
    (hJ : IsKappaFiltered J τ) (hc : IsColimitDiagram c)
    (hp : IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv (diagramPoint p))) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection p) c)
        (simplicialRightConeDiagram.app J)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let : (simplicialRightCone J).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin J (Δ[0] : SSet.{u})
  let : ((ihom L).obj C).Quasicategory := functorSimplicialSet_quasicategory L C
  let d := c ≫ constantDiagramMap L C
  have hd₀ (s : L _⦋0⦌) : d ≫ evalAtVertex s C = c := by
    dsimp only [d]
    rw [Category.assoc, constantDiagramMap_eval, Category.comp_id]
  have hd : IsColimitDiagram d :=
    (isColimitDiagram_functorSimplicialSet_iff d (fun s ↦
      ⟨c, (congrArg (simplicialRightConeDiagram.app J ≫ ·) (hd₀ s).symm).trans
        (Category.assoc _ _ _).symm, hc⟩)).2 (fun s ↦ (hd₀ s).symm ▸ hc)
  have hpoint : diagramPoint p = SSet.const (SSet.functionSpaceVertexEquiv L C p) := by
    rw [← SSet.yonedaEquiv_symm_zero]
    apply uncurry_injective
    rw [diagramPoint, uncurry_curry]
    exact (const_functionSpaceVertexEquiv_uncurry p _).symm
  have hgeom := (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) d).1
    ((isKappaCompactObject_iff_corepresentingSpaces hp.1 _).1 hp hJ d hd)
  let m := corepresentingLeftFibrationToCylinder hpoint d
  let E := corepresentingLeftFibration (diagramPoint p) d
  let F := corepresentingCylinderFamily (SSet.functionSpaceVertexEquiv L C p) d
  have hF : simplicialGeometricWeakEquivalences (baseInclusion F) :=
    (geometric_iff_of_leftFibrationComparison m
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration _ _))
      (leftFibrations_corepresentingCylinderFamily _ _)
      (categoricalEquivalences_corepresentingLeftFibrationToCylinder hpoint d)).1 hgeom
  let q := fixedSourceArrowsTarget (SSet.functionSpaceVertexEquiv L C p)
  let δ := constantDiagramMap L C
  let G : Over (simplicialRightCone J) := Over.mk (pullback.snd (pullback.snd q δ) c)
  let e := pullbackLeftPullbackSndIso q δ c
  let eOver : G ⟶ F := Over.homMk e.hom (by
    change e.hom ≫ pullback.snd q (c ≫ δ) = pullback.snd _ _
    exact pullbackLeftPullbackSndIso_hom_snd q δ c)
  have hq := leftFibrations_fixedSourceArrowsTarget (SSet.functionSpaceVertexEquiv L C p)
  have hGq : leftFibrations (pullback.snd q δ) := leftFibrations.pullback_snd q δ hq
  have hG : leftFibrations G.hom := leftFibrations.pullback_snd (pullback.snd q δ) c hGq
  have hGgeom : simplicialGeometricWeakEquivalences (baseInclusion G) :=
    (geometric_iff_of_leftFibrationComparison eOver hG
      (leftFibrations_corepresentingCylinderFamily _ _) (categoricalEquivalences.of_isIso e.hom)).2 hF
  let H : Over (simplicialRightCone J) := Over.mk (pullback.snd (simplicialUndercategoryProjection p) c)
  let n : H ⟶ G := Over.homMk
    (pullback.map _ _ _ _ (thinToConstantDiagramSlice p) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (thinToConstantDiagramSlice_projection p).symm)
      (by simp)) (by simp [H, G])
  have hHq := isLeftFibration_simplicialUndercategoryProjection p
  have hH : leftFibrations H.hom :=
    leftFibrations.pullback_snd _ _ ((isLeftFibration_iff_leftFibrations _).1 hHq)
  have hn : categoricalEquivalences n.left :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) c).flip
      (IsPullback.of_hasPullback (pullback.snd q δ) c).flip
      (quasicategoryIsofibrations_of_isLeftFibration hHq)
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hGq))
      (by simp) ((Category.comp_id _).trans (thinToConstantDiagramSlice_projection p).symm)
      (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_fatUndercategoryComparison p)
        (categoricalEquivalences.of_isIso _))
      ((Over.w n).trans (Category.comp_id _).symm) (pullback.lift_fst _ _ _)
  exact (geometric_iff_of_leftFibrationComparison n hH hG hn).2 hGgeom

end

end HigherToposTheory.FunctorAccessibility
