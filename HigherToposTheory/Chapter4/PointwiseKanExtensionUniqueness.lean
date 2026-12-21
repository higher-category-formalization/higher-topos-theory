module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Uniqueness of pointwise Kan extensions up to homotopy

The uniqueness half of
[HTT Proposition 4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302)
(April 9, 2017, printed p. 284). Over a fixed base, restriction from the pointwise relative left
Kan extensions is a trivial Kan fibration (`trivialKanFibrations_pointwiseRestriction`), so it is
injective on isomorphism classes of the homotopy categories. Two pointwise relative left Kan
extensions of the same diagram are therefore homotopic
(`PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension.areHomotopic`). The dual statement
for pointwise relative right Kan extensions (HTT Remark 4.3.2.18) is obtained by passing to
opposites, and gives homotopic opposite diagrams
(`PointwiseKanExtension.IsPointwiseRelativeRightKanExtension.areHomotopic_op`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace PointwiseKanExtension

variable {B D E : SSet.{u}} {P : ObjectProperty B.HomotopyCategory}
  {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {p : D ⟶ E} {G : B ⟶ E}

/-- **Uniqueness in HTT Proposition 4.3.2.15.** Two pointwise relative left Kan extensions of the
same diagram over the same base are homotopic: restriction from the pointwise extensions is a
trivial Kan fibration, so it is injective on isomorphism classes. -/
theorem IsPointwiseRelativeLeftKanExtension.areHomotopic
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    {F F' : B ⟶ D} (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F)
    (hF' : IsPointwiseRelativeLeftKanExtension P F₀ p G F') : AreHomotopic F F' := by
  let e := strictSectionVertexEquiv p G
  let x := e.symm ⟨F, hF.base_eq⟩
  let x' := e.symm ⟨F', hF'.base_eq⟩
  have hex : (e x).val = F := congrArg Subtype.val (e.apply_symm_apply _)
  have hex' : (e x').val = F' := congrArg Subtype.val (e.apply_symm_apply _)
  have hx : x ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hex, hF.prefix_eq]
    exact hF
  have hx' : x' ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hex', hF'.prefix_eq]
    exact hF'
  let X := (pointwiseExtensions P p G : SSet.{u})
  let y : X _⦋0⦌ := ⟨x, hx⟩
  let y' : X _⦋0⦌ := ⟨x', hx'⟩
  let r := pointwiseRestriction P p G
  have hres : r.app (op ⦋0⦌) y = r.app (op ⦋0⦌) y' := by
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (congr_app (pointwiseRestriction_ι P p G) (op ⦋0⦌)) y
    have h' := ConcreteCategory.congr_hom (congr_app (pointwiseRestriction_ι P p G) (op ⦋0⦌)) y'
    change (r.app (op ⦋0⦌) y).val =
      (LeanFormalizations.Quasicategories.sectionSpaceRestriction
        (fullSubcategory B P).ι p G).app (op ⦋0⦌) x at h
    change (r.app (op ⦋0⦌) y').val =
      (LeanFormalizations.Quasicategories.sectionSpaceRestriction
        (fullSubcategory B P).ι p G).app (op ⦋0⦌) x' at h'
    rw [h, h']
    apply (strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ G)).injective
    apply Subtype.ext
    rw [strictSectionVertexEquiv_restriction, strictSectionVertexEquiv_restriction, hex, hex',
      hF.prefix_eq, hF'.prefix_eq]
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_pointwiseRestriction P p G hp
  have hcls : (hoFunctor ⋙ isomorphismClasses).map r (Quotient.mk _ (HomotopyCategory.mk y)) =
      (hoFunctor ⋙ isomorphismClasses).map r (Quotient.mk _ (HomotopyCategory.mk y')) := by
    change Quotient.mk _ (HomotopyCategory.mk (r.app (op ⦋0⦌) y)) =
      Quotient.mk _ (HomotopyCategory.mk (r.app (op ⦋0⦌) y'))
    rw [hres]
  obtain ⟨iso⟩ : Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk y') :=
    Quotient.exact ((SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hrlp).1 hcls)
  let proj : X ⟶ (ihom B).obj D := (pointwiseExtensions P p G).ι ≫
    pullback.fst ((ihom B).map p) (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint G)
  have hy : proj.app (op ⦋0⦌) y = SSet.functionSpaceVertexEquiv B D F := by
    rw [← hex, strictSectionVertex_projection]
    rfl
  have hy' : proj.app (op ⦋0⦌) y' = SSet.functionSpaceVertexEquiv B D F' := by
    rw [← hex', strictSectionVertex_projection]
    rfl
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B D F) ≅
    HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B D F'))
  rw [← hy, ← hy']
  exact ⟨(SSet.mapHomotopyCategory proj).mapIso iso⟩

/-- **Uniqueness in the dual of HTT Proposition 4.3.2.15 (Remark 4.3.2.18).** Two pointwise relative
right Kan extensions of the same diagram over the same base have homotopic opposites. -/
theorem IsPointwiseRelativeRightKanExtension.areHomotopic_op
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] [SSet.InnerFibration p]
    (hp : SSet.categoricalFibrations (SSet.opFunctor.map p)) {F F' : B ⟶ D}
    (hF : IsPointwiseRelativeRightKanExtension P F₀ p G F)
    (hF' : IsPointwiseRelativeRightKanExtension P F₀ p G F') :
    AreHomotopic (SSet.opFunctor.map F) (SSet.opFunctor.map F') := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : E.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isPointwiseRelativeRightKanExtension_iff_opposite] at hF hF'
  exact hF.areHomotopic hp hF'

end PointwiseKanExtension

end

end HigherToposTheory
