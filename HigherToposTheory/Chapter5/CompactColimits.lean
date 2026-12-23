module

public import HigherToposTheory.Chapter5.CompactLeftFibrationComparison
public import HigherToposTheory.Chapter5.CompactDiagramDiagonalComparison
public import HigherToposTheory.Chapter5.CompactColimitConeClosure
public import HigherToposTheory.Chapter5.CompactSmallColimits
public import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import all HigherToposTheory.Chapter5.CorepresentingCylinderFamily

/-!
# Compact objects and small colimits

[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 9, 2017, printed p. 401), in the space-valued form `IsSmallKappaCompact`.
It is derived from the Book's form `IsColimitDiagram.isKappaCompactObject_of_vertexwise`
through `isSmallKappaCompact_iff_isKappaCompactObject`. The module adds the
full-subcategory form and the form with filtering shapes bounded by the ambient universe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- **HTT Corollary 5.3.4.15.** In a category with small filtered colimits,
the original colimit apex of a small diagram of compact objects is compact.
This is the space-valued form of `IsColimitDiagram.isKappaCompactObject_of_vertexwise`,
transported along `isSmallKappaCompact_iff_isKappaCompactObject`. -/
theorem isSmallKappaCompact_colimitConePoint [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsSmallKappaCompact.{u, v, shape}
      ((SSet.const x : Δ[0] ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ q) κ) :
    IsSmallKappaCompact.{u, v, shape} (simplicialRightConePoint.app K ≫ q) κ := by
  have hC' : HigherToposTheory.HasSmallKappaFilteredColimits.{u, v, shape} C κ :=
    (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hC
  have hApex := hq.isKappaCompactObject_of_vertexwise hC' hK fun x ↦ by
    have h := (isSmallKappaCompact_iff_isKappaCompactObject hC' _).1 (hp x)
    simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply] using h
  rw [isSmallKappaCompact_iff_isKappaCompactObject hC']
  exact hApex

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
