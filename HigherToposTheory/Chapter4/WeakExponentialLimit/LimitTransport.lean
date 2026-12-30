module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.Evaluation
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.LimitSectionCriterion
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Passing the limit along the natural comparison

A natural equivalence between the full cone diagrams preserves the limit
property. The section test uses the two endpoint inclusions of the coherent
interval, both on the full shape and on the base of the supplied cone.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {A B D C E : SSet.{u}}

private theorem restriction_comp (i : A ⟶ B) (j : B ⟶ D)
    (p : E ⟶ C) (g : D ⟶ C) :
    sectionSpaceRestriction j p g ≫ sectionSpaceRestriction i p (j ≫ g) =
      sectionSpaceRestriction (i ≫ j) p g := by
  apply (sectionSpaceHomEquiv p ((i ≫ j) ≫ g) _).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv p (i ≫ j ≫ g) _ (_ ≫ _)).val = _
  rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction j p g),
    sectionSpaceHomEquiv_comp_restriction]
  have h := sectionSpaceHomEquiv_comp_restriction p g (i ≫ j)
    (𝟙 (sectionSpace p g))
  rw [Category.id_comp] at h
  rw [h, comp_whiskerRight, Category.assoc]

private theorem homotopyInverse_restriction_comp (i : A ⟶ B) (j : B ⟶ D)
    (p : E ⟶ C) (hp : leftFibrations p) (g : D ⟶ C) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ≫ j) p g) ↔
      IsIso (toKanHomotopyCategory.map (sectionSpaceRestriction j p g) ≫
        toKanHomotopyCategory.map (sectionSpaceRestriction i p (j ≫ g))) := by
  let := kanComplex_sectionSpace_left hp g
  let := kanComplex_sectionSpace_left hp ((i ≫ j) ≫ g)
  rw [← toKanHomotopyCategory.map_comp, restriction_comp]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

private def intervalEndpoint (A : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    A ⟶ A ⊗ coherentIso.{u} :=
  lift (𝟙 A) (SSet.const v)

private theorem intervalEndpoint_leftCofinal (A : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    IsLeftCofinal (intervalEndpoint A v) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  apply isCofinal_of_isCategoricalEquivalence
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  exact (categoricalEquivalences_op_iff _).2
    (coherentIso.categoricalEquivalence_cylinder_endpoint A v)

private theorem intervalEndpoint_naturality (i : A ⟶ B) (v : coherentIso.{u} _⦋0⦌) :
    intervalEndpoint A v ≫ (i ▷ coherentIso.{u}) = i ≫ intervalEndpoint B v := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEndpoint, SSet.comp_const]

private theorem endpoint_section_restriction (i : A ⟶ B) (p : E ⟶ C) (hp : leftFibrations p)
    (H : B ⊗ coherentIso.{u} ⟶ C) (v : coherentIso.{u} _⦋0⦌) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (intervalEndpoint B v ≫ H)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ▷ coherentIso.{u}) p H) := by
  let a := intervalEndpoint A v
  let b := intervalEndpoint B v
  let j := i ▷ coherentIso.{u}
  let := kanComplex_sectionSpace_left hp H
  let := kanComplex_sectionSpace_left hp (j ≫ H)
  let := kanComplex_sectionSpace_left hp (b ≫ H)
  let := kanComplex_sectionSpace_left hp (i ≫ b ≫ H)
  let := kanComplex_sectionSpace_left hp (a ≫ j ≫ H)
  have hb := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((intervalEndpoint_leftCofinal B v).hasSimplicialHomotopyInverse_restriction hp H)
  have ha := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((intervalEndpoint_leftCofinal A v).hasSimplicialHomotopyInverse_restriction hp (j ≫ H))
  have h₀ := (homotopyInverse_restriction_comp i b p hp H).trans
    (isIso_comp_left_iff (toKanHomotopyCategory.map (sectionSpaceRestriction b p H)) _)
  have h₁ := (homotopyInverse_restriction_comp a j p hp H).trans
    (isIso_comp_right_iff _ (toKanHomotopyCategory.map (sectionSpaceRestriction a p (j ≫ H))))
  rw [intervalEndpoint_naturality] at h₁
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm.trans
    (h₀.symm.trans (h₁.trans (isIso_toKanHomotopyCategory_map_iff_of_kan _)))

set_option backward.isDefEq.respectTransparency false in
/-- The limit property is invariant under equivalence of the full cones. -/
theorem isLimitDiagram_iff_of_coneEquivalence [C.Quasicategory] {K : SSet.{u}}
    (q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc : functionSpaceIsoClass q₀ = functionSpaceIsoClass q₁) :
    IsLimitDiagram q₀ ↔ IsLimitDiagram q₁ := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hc
  change intervalEndpoint _ _ ≫ H = q₀ at h₀
  change intervalEndpoint _ _ ≫ H = q₁ at h₁
  rw [← h₀, ← h₁, isLimitDiagram_iff_representableSectionRestriction,
    isLimitDiagram_iff_representableSectionRestriction]
  apply forall_congr'
  intro y
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  exact (endpoint_section_restriction (simplicialJoinInr Δ[0] K) p hp H _).trans
    (endpoint_section_restriction (simplicialJoinInr Δ[0] K) p hp H _).symm

/-- The contravariant exponential takes a supplied colimit to a limit whenever
the symmetric fixed-target adjunction has been exhibited. -/
theorem isLimitDiagram_exponential_of_isColimit {K : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) (R : C.op ⟶ C)
    (hR : IsQuasicategoryLeftAdjoint (opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map R) R) :
    IsLimitDiagram (oppositeCoconeDiagram q ≫ R) :=
  hR.isLimitDiagram_comp _ ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

end

end HigherToposTheory.WeakExponentialLimit
