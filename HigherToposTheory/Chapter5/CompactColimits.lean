module

public import HigherToposTheory.Chapter5.CompactLeftFibrationComparison
public import HigherToposTheory.Chapter5.CompactDiagramDiagonalComparison
public import HigherToposTheory.Chapter5.CompactColimitConeClosure
public import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import all HigherToposTheory.Chapter5.CorepresentingCylinderFamily

/-!
# Compact objects and small colimits

[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 9, 2017, printed p. 401). The proof keeps the colimit cone, the two
undercategory restrictions, and its apex. Compactness of the original
diagram gives compactness of its undercategory projection by base change
along the constant-diagram diagonal, as in Corollary 5.3.4.14.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- The actual constant-diagram functor preserves the original small
filtered colimit cones. -/
theorem HasSmallKappaFilteredColimits.preserves_functorDiagonal [C.Quasicategory]
    {κ : Cardinal.{v}} (hC :
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ) (K : SSet.{u}) :
    PreservesSmallKappaFilteredColimits.{u, v, shape} (functorDiagonal K C) κ := by
  intro L _ hL c hc
  apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ functorDiagonal K C)
    (fun x ↦ hC hL _)).2
  intro x
  have he : functorDiagonal K C ≫ evalAtVertex x C = 𝟙 C := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, CartesianMonoidalCategory.lift_snd]
  have he' : (c ≫ functorDiagonal K C) ≫ evalAtVertex x C = c :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) he).trans (Category.comp_id c))
  exact (congrArg IsColimitDiagram he').mpr hc

namespace CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits

export HigherToposTheory.HasSmallKappaFilteredColimits (preserves_functorDiagonal)

end CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits

/-- Compactness of the original diagram point implies compactness of its
undercategory projection. The corepresenting fibration is pulled back
along the original constant-diagram diagonal. -/
theorem isSmallKappaCompactLeftFibration_diagramUndercategory_of_diagramPoint [C.Quasicategory]
    {κ : Cardinal.{v}} (hC :
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (p : K ⟶ C) (hP : IsSmallKappaCompact.{u, v, shape} (diagramPoint p) κ) :
    IsSmallKappaCompactLeftFibration.{u, v, shape} (Over.mk (simplicialUndercategoryProjection p)) κ := by
  rw [diagramPoint_eq_functionSpaceDiagramPoint] at hP
  let D := (ihom K).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let P := functionSpaceDiagramPoint p
  let x := SSet.yonedaEquiv P
  have hPconst : P = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply P).symm.trans (SSet.yonedaEquiv_symm_zero x)
  let E := Over.mk (simplicialUndercategoryProjection P)
  let E' := Over.mk (fixedSourceArrowsTarget x)
  let m : E ⟶ E' := Over.homMk (undercategoryToFixedSource hPconst)
    (undercategoryToFixedSource_projection hPconst)
  have hE : IsSmallKappaCompactLeftFibration.{u, v, shape} E κ :=
    (isSmallKappaCompactLeftFibration_point_iff P κ).2 hP
  have hE' := (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence m hE.isLeftFibration
    ((isLeftFibration_iff_leftFibrations _).2 (leftFibrations_fixedSourceArrowsTarget x))
    (categoricalEquivalences_undercategoryToFixedSource hPconst) κ).1 hE
  have hPull : IsSmallKappaCompactLeftFibration.{u, v, shape} (diagonalCylinder p) κ :=
    hE'.pullback (hC.preserves_functorDiagonal K)
  let e := fatDiagramDiagonalIso p
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget C).map e.hom))
  have hFat := (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence e.hom
    (isLeftFibration_fatUndercategoryProjection p) hPull.isLeftFibration
    (categoricalEquivalences.of_isIso _) κ).2 hPull
  let comparison : Over.mk (simplicialUndercategoryProjection p) ⟶ Over.mk (fatUndercategoryProjection p) :=
    Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)
  exact (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence comparison
    (isLeftFibration_simplicialUndercategoryProjection p) hFat.isLeftFibration
    (categoricalEquivalences_fatUndercategoryComparison p) κ).2 hFat

private theorem categoricalEquivalence_of_trivialKanFibration {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact trivialKanFibrations_eq_rlp_monomorphisms ▸ hf

/-- The original colimit apex is small compact whenever the original
diagram point is small compact. -/
theorem isSmallKappaCompact_colimitConePoint_of_diagramPoint [C.Quasicategory]
    {κ : Cardinal.{v}} (hC :
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hP : IsSmallKappaCompact.{u, v, shape} (diagramPoint (simplicialRightConeDiagram.app K ≫ q)) κ) :
    IsSmallKappaCompact.{u, v, shape} (simplicialRightConePoint.app K ≫ q) κ := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let z := simplicialRightConePoint.app K ≫ q
  have h' := isSmallKappaCompactLeftFibration_diagramUndercategory_of_diagramPoint hC p hP
  have hQ := (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence (colimitUndercategoryToDiagram q)
    (isLeftFibration_simplicialUndercategoryProjection q) h'.isLeftFibration
    (categoricalEquivalence_of_trivialKanFibration (trivialKanFibrations_colimitUndercategoryToDiagram q hq))
    κ).2 h'
  have hZ : IsSmallKappaCompact.{u, v, shape} z κ :=
    (isSmallKappaCompactLeftFibration_point_iff z κ).1
      ((isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence (colimitUndercategoryToApex q)
        hQ.isLeftFibration (isLeftFibration_simplicialUndercategoryProjection z)
        (categoricalEquivalence_of_trivialKanFibration (trivialKanFibrations_colimitUndercategoryToApex q))
        κ).1 hQ)
  exact @hZ

/-- HTT Proposition 5.3.4.13 in the space-valued form, obtained from the
Book's native form `isSmallKappaCompact_diagramPoint_of_vertexwise`. -/
private theorem isSmallKappaCompact_diagramPoint_of_vertexwise_spaces [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsSmallKappaCompact.{u, v, shape} (SSet.const x ≫ p) κ) :
    IsSmallKappaCompact.{u, v, shape} (diagramPoint p) κ := by
  have hC' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hC
  have hD := hC'.diagramCategory K
  apply (isSmallKappaCompact_iff_isKappaCompactObject hD _).2
  rw [diagramPoint_eq_functionSpaceDiagramPoint]
  refine isSmallKappaCompact_diagramPoint_of_vertexwise hC' hK p fun x ↦ ?_
  have h := (isSmallKappaCompact_iff_isKappaCompactObject hC' _).1 (hp x)
  simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply] using h

/-- **HTT Corollary 5.3.4.15.** In a category with small filtered colimits,
the original colimit apex of a small diagram of compact objects is compact. -/
theorem isSmallKappaCompact_colimitConePoint [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsSmallKappaCompact.{u, v, shape}
      ((SSet.const x : Δ[0] ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ q) κ) :
    IsSmallKappaCompact.{u, v, shape} (simplicialRightConePoint.app K ≫ q) κ :=
  isSmallKappaCompact_colimitConePoint_of_diagramPoint hC q hq
    (isSmallKappaCompact_diagramPoint_of_vertexwise_spaces hκ hC hK _ hp)

/-- The full subcategory of objects compact for filtered indexing
shapes small in universe `shape`. -/
abbrev smallKappaCompactObjects (C : SSet.{u}) (κ : Cardinal.{v}) : C.Subcomplex :=
  fullSubcategory C (fun x ↦
    IsSmallKappaCompact.{u, v, shape} (SSet.const (SSet.HomotopyCategory.objEquiv x)) κ)

/-- The whole original colimit cone lands in the full subcategory of
compact objects when its indexing diagram does. -/
theorem IsColimitDiagram.range_le_smallKappaCompactObjects [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (hp : SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      smallKappaCompactObjects.{u, v, shape} C κ) :
    SSet.Subcomplex.range q ≤ smallKappaCompactObjects.{u, v, shape} C κ := by
  let P : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u, v, shape} (SSet.const (SSet.HomotopyCategory.objEquiv x)) κ
  refine simplicialJoin_range_le_fullSubcategory P q hp ?_
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  subst v
  have hVertices (x : K _⦋0⦌) : IsSmallKappaCompact.{u, v, shape}
      ((SSet.const x : Δ[0] ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ q) κ := by
    rw [SSet.const_comp]
    exact (mem_fullSubcategory_obj_zero P _).1 (hp _ ⟨x, rfl⟩)
  have hApex : IsSmallKappaCompact.{u, v, shape} (simplicialRightConePoint.app K ≫ q) κ :=
    isSmallKappaCompact_colimitConePoint hκ hC hK q hq hVertices
  have hv : SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let a := simplicialRightConePoint.app K ≫ q
  change IsSmallKappaCompact.{u, v, shape}
    (SSet.const (a.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) κ
  rw [← SSet.const_comp, hv, Category.id_comp]
  exact @hApex

/-- HTT Corollary 5.3.4.15 with the filtering shapes bounded by the
ambient simplicial universe. -/
theorem isKappaCompact_colimitConePoint {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompact ((SSet.const x : Δ[0] ⟶ K) ≫
      simplicialRightConeDiagram.app K ≫ q) κ) :
    IsKappaCompact (simplicialRightConePoint.app K ≫ q) κ := by
  let : C.Quasicategory := hC.quasicategory
  have hC' : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, u} C κ :=
    fun hL f ↦ hC.exists_colimit hL f
  apply (isSmallKappaCompact_iff_isKappaCompact _ κ).1
  exact isSmallKappaCompact_colimitConePoint hC.isRegular hC' hK q hq
    (fun x ↦ (isSmallKappaCompact_iff_isKappaCompact _ κ).2 (hp x))

end

end HigherToposTheory
