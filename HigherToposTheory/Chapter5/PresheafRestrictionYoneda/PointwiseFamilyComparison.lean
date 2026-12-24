module

import all HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B}

private abbrev coneSpaces (P : PointwiseFamily f) :=
  pointwiseExtensions (zeroVertices P.time) (terminal.from spaces.{u}) (terminal.from P.shape)

private abbrev sectionSource (P : PointwiseFamily f) :
    sectionSpace (terminal.from spaces.{u}) ((fullSubcategory P.shape (zeroVertices P.time)).ι ≫
      terminal.from P.shape) ⟶ presheaves A :=
  (terminalSectionSpaceIso (D := spaces.{u}) _).hom ≫
    (pre (sourceComparison P.fromCylinder P.over)).app spaces.{u}

private abbrev coneSource (P : PointwiseFamily f) : (coneSpaces P : SSet.{u + 1}) ⟶ presheaves A :=
  (coneSpaces P).ι ≫ sectionSpaceRestriction (fullSubcategory P.shape (zeroVertices P.time)).ι
    (terminal.from spaces.{u}) (terminal.from P.shape) ≫ sectionSource P

private abbrev sectionCylinder (P : PointwiseFamily f) :
    sectionSpace (terminal.from spaces.{u}) (terminal.from P.shape) ⟶
      (ihom (LeftExtensionCylinder (oppositeLift f))).obj spaces.{u} :=
  (terminalSectionSpaceIso (D := spaces.{u}) _).hom ≫ (pre P.fromCylinder).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem sectionCylinder_source (P : PointwiseFamily f) :
    sectionCylinder P ≫ (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u} =
      sectionSpaceRestriction (fullSubcategory P.shape (zeroVertices P.time)).ι
        (terminal.from spaces.{u}) (terminal.from P.shape) ≫ sectionSource P := by
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map]
  change (terminalSectionSpaceIso (D := spaces.{u}) _).hom ≫ _ =
    sectionSpaceRestriction (fullSubcategory P.shape (zeroVertices P.time)).ι _ _ ≫
      (terminalSectionSpaceIso (D := spaces.{u}) _).hom ≫ _
  rw [← Category.assoc (sectionSpaceRestriction _ _ _), terminalSectionSpaceIso_restriction]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, ← pre_map, sourceComparison_ι]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def sectionFamily (P : PointwiseFamily f) :
    zeroFiberLeftKanDiagrams P.time spaces.{u} ⟶ (coneSpaces P : SSet.{u + 1}) := by
  let j := (fullSubcategory _ (zeroFiberLeftKanObjects P.time spaces.{u})).ι
  let e := terminalSectionSpaceIso (D := spaces.{u}) (terminal.from P.shape)
  refine Subcomplex.lift (j ≫ e.inv) ?_
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hv := (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects P.time spaces.{u}) v.val).1 v.property
  let w := (j ≫ e.inv).app (op ⦋0⦌) v
  have hw : e.hom.app (op ⦋0⦌) w = v.val := by
    change ((j ≫ e.inv) ≫ e.hom).app _ v = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hw' := strictSectionVertex_projection (terminal.from spaces.{u}) (terminal.from P.shape) w
  change functionSpaceVertexEquiv _ _ _ = e.hom.app (op ⦋0⦌) w at hw'
  rw [hw] at hw'
  change IsLeftKanFromZeroFiber P.time ((functionSpaceVertexEquiv P.shape spaces.{u}).symm v.val) at hv
  rw [← hw', Equiv.symm_apply_apply] at hv
  exact (isLeftKanFromZeroFiber_iff_pointwise P.time _).1 hv

@[reassoc]
private theorem sectionFamily_cylinder (P : PointwiseFamily f) :
    sectionFamily P ≫ (coneSpaces P).ι ≫ sectionCylinder P =
      cylinderFamily P.time spaces.{u} P.fromCylinder := by
  rw [← Category.assoc, sectionFamily, Subcomplex.lift_ι]
  simp only [sectionCylinder, cylinderFamily, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem sectionFamily_source (P : PointwiseFamily f) :
    sectionFamily P ≫ coneSource P = diagramRestriction P.time spaces.{u} P.fromCylinder := by
  change sectionFamily P ≫ (coneSpaces P).ι ≫
    (sectionSpaceRestriction _ _ _ ≫ sectionSource P) = _
  rw [← sectionCylinder_source]
  have he := congrArg (fun k : zeroFiberLeftKanDiagrams P.time spaces.{u} ⟶
      (ihom (LeftExtensionCylinder (oppositeLift f))).obj spaces.{u} ↦
      k ≫ (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u})
    (sectionFamily_cylinder P)
  change _ = cylinderFamily P.time spaces.{u} P.fromCylinder ≫
    (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u}
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
private theorem coneSource_rlp (P : PointwiseFamily f) :
    (monomorphisms SSet.{u + 1}).rlp (coneSource P) := by
  let : P.shape.Quasicategory := P.quasicategory
  let π := terminal.from spaces.{u}
  let G := terminal.from P.shape
  let V := zeroVertices P.time
  have hq : trivialKanFibrations (sectionSource P) :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison P.fromCylinder P.over P.innerAnodyne))
  have h := extends_of_lifts V (sectionSource P) hq (P.diagram ≫ sectionFamily P) (by
    change (P.diagram ≫ sectionFamily P) ≫ coneSource P = _
    rw [Category.assoc, sectionFamily_source, P.restrict_source])
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from spaces.{u}).1 inferInstance
  have hm : trivialKanFibrations ((coneSpaces P).ι ≫ sectionSpaceRestriction (fullSubcategory _ V).ι π G) := by
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction V π G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso V π G h).hom)
  have hh : trivialKanFibrations (coneSource P) := by
    rw [coneSource, ← Category.assoc]
    exact trivialKanFibrations.comp_mem _ _ hm hq
  change SSet.modelCategoryQuillen.I.rlp (coneSource P) at hh
  rwa [SSet.rlp_monomorphisms]

set_option backward.isDefEq.respectTransparency false in
/-- Two pointwise families on the chosen factorization with the same literal
source compare coherently on the full original cylinder, fixing that source.
One endpoint is the restriction of the original chosen family along `b`. -/
theorem PointwiseFamily.exists_sourceFixedComparison (P : PointwiseFamily f)
    {T : SSet.{u + 1}} (b : T ⟶ presheaves A)
    (F : T ⟶ zeroFiberLeftKanDiagrams P.time spaces.{u})
    (hF : F ≫ diagramRestriction P.time spaces.{u} P.fromCylinder = b) :
    ∃ H : T ⊗ coherentIso.{u + 1} ⟶ (ihom (LeftExtensionCylinder (oppositeLift f))).obj spaces.{u},
      lift (𝟙 T) (SSet.const coherentIso.x₀) ≫ H =
        b ≫ P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder ∧
      lift (𝟙 T) (SSet.const coherentIso.x₁) ≫ H =
        F ≫ cylinderFamily P.time spaces.{u} P.fromCylinder ∧
      H ≫ (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u} =
        fst T coherentIso.{u + 1} ≫ b := by
  let t := b ≫ P.diagram ≫ sectionFamily P
  let s := F ≫ sectionFamily P
  have ht : t ≫ coneSource P = b := by
    dsimp only [t]
    rw [Category.assoc b, Category.assoc P.diagram, sectionFamily_source, P.restrict_source, Category.comp_id]
  have hs : s ≫ coneSource P = b := by
    dsimp only [s]
    rw [Category.assoc, sectionFamily_source, hF]
  obtain ⟨H, h₀, h₁, h⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (coneSource_rlp P) ht hs
  refine ⟨H ≫ (coneSpaces P).ι ≫ sectionCylinder P, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀]
    simp only [t, Category.assoc, sectionFamily_cylinder]
  · rw [← Category.assoc, h₁]
    simp only [s, Category.assoc, sectionFamily_cylinder]
  · rw [Category.assoc H, Category.assoc (coneSpaces P).ι, sectionCylinder_source]
    exact h

end
end HigherToposTheory.presheaves
