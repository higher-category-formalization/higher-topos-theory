module

import HigherToposTheory.Chapter4.RelativeColimitConeKan
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter5.RelativeColimitProductCones
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter3.CartesianExponentials
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

open PointwiseKanExtension FullInclusionKanExtension

local notation "Cone(" K ")" => simplicialJoin K Δ[0]
local notation "baseι(" K ")" => simplicialJoinInl K Δ[0]

set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem pointwiseTerminalColimit
    {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (c : Cone(K) ⟶ C) :
    IsPointwiseRelativeLeftKanExtension (rightConeBaseObjects K)
      ((fullSubcategory _ (rightConeBaseObjects K)).ι ≫ c)
      (terminal.from C) (terminal.from (Cone(K))) c ↔ IsColimitDiagram c := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let hp := (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  let : InnerFibration (terminal.from C) :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges (terminal.from C)).1 hp).1
  have hb : (rightConeBaseIso K).inv ≫ (baseι(K) ≫ c) =
      (fullSubcategory _ (rightConeBaseObjects K)).ι ≫ c := by
    rw [← Category.assoc, rightConeBaseIso_inv_diagram]
  rw [← hb, isPointwiseRelativeLeftKanExtension_rightCone_iff (terminal.from C)
    (baseι(K) ≫ c) (terminal.from _) c rfl
    (terminalIsTerminal.hom_ext _ _)]
  exact isRelativeColimitDiagram_terminal_iff c

private theorem terminalPointwiseExtensions {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hC : ∀ d : K ⟶ C, ∃ c : Cone(K) ⟶ C,
      baseι(K) ≫ c = d ∧ IsColimitDiagram c) :
    HasPointwiseExtensions (rightConeBaseObjects K) (terminal.from C)
      (terminal.from (Cone(K))) := by
  intro q _
  obtain ⟨c, hc, hcol⟩ := hC ((rightConeBaseIso K).hom ≫ q)
  have he : (fullSubcategory _ (rightConeBaseObjects K)).ι ≫ c = q := by
    rw [← rightConeBaseIso_inv_diagram, Category.assoc, hc, Iso.inv_hom_id_assoc]
  exact ⟨c, he ▸ (pointwiseTerminalColimit c).2 hcol⟩

private theorem terminalSectionVertex_readback {K C : SSet.{u}} [C.Quasicategory]
    (x : (sectionSpace (terminal.from C) (terminal.from K)) _⦋0⦌) :
    ((terminalSectionSpaceIso (D := C) (terminal.from K)).hom.app (op ⦋0⦌) x) =
       functionSpaceVertexEquiv K C (strictSectionVertexEquiv (terminal.from C) (terminal.from K) x).val := by
  symm
  exact strictSectionVertex_projection _ _ x

/-- Extend a coherent family of diagrams to actual colimit cones, preserving
the supplied original colimit cone at the fixed vertex. -/
private theorem exists_colimitFamily_with_suppliedVertex
    {K T C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hC : ∀ d : K ⟶ C, ∃ c : Cone(K) ⟶ C,
      baseι(K) ≫ c = d ∧ IsColimitDiagram c)
    (d : T ⟶ (ihom K).obj C) (t : (Δ[0] : SSet.{u}) ⟶ T) [Mono t]
    (q : Cone(K) ⟶ C) (hq : IsColimitDiagram q)
    (ht : t ≫ d = functionSpaceDiagramPoint (baseι(K) ≫ q)) :
    ∃ D : T ⟶ (ihom (Cone(K))).obj C,
      D ≫ (pre (baseι(K))).app C = d ∧
      t ≫ D = functionSpaceDiagramPoint q ∧
      ∀ z : T _⦋0⦌, IsColimitDiagram
        ((functionSpaceVertexEquiv (Cone(K)) C).symm (D.app (op ⦋0⦌) z)) := by
  let B := Cone(K)
  let P := rightConeBaseObjects K
  let i := (fullSubcategory B P).ι
  let e := rightConeBaseIso K
  let p := terminal.from C
  let G := terminal.from B
  let r := pointwiseRestriction P p G
  let z := (strictSectionVertexEquiv p G).symm ⟨q, terminalIsTerminal.hom_ext _ _⟩
  have hz := (strictSectionVertexEquiv p G).apply_symm_apply ⟨q, terminalIsTerminal.hom_ext _ _⟩
  have hz' : z ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hz]
    exact (pointwiseTerminalColimit q).2 hq
  let top : (Δ[0] : SSet.{u}) ⟶ (pointwiseExtensions P p G : SSet.{u}) := SSet.const ⟨z, hz'⟩
  let E := commaColimitDiagramsIso P p G (terminalPointwiseExtensions hC)
  let a := terminalSectionSpaceIso (D := C) (i ≫ G)
  let b := terminalSectionSpaceIso (D := C) G
  let l := d ≫ (pre e.inv).app C ≫ a.inv ≫ E.inv
  have htq : top ≫ (pointwiseExtensions P p G).ι ≫ b.hom = functionSpaceDiagramPoint q := by
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    have hb : b.hom.app (op ⦋0⦌) z = functionSpaceVertexEquiv B C q := by
      rw [terminalSectionVertex_readback, hz]
    rw [show SSet.yonedaEquiv top = ⟨z, hz'⟩ from SSet.yonedaEquiv_const _]
    change b.hom.app (op ⦋0⦌) z = SSet.yonedaEquiv (functionSpaceDiagramPoint q)
    rw [hb, Equiv.apply_symm_apply]
  have hbase : (pre (baseι(K))).app C ≫ (pre e.inv).app C =
      (pre i).app C := by
    simp only [← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun f ↦ (pre f).app C) (rightConeBaseIso_inv_diagram K)
  have sq : CommSq top t r l := ⟨by
    apply (cancel_mono (E.hom ≫ a.hom)).1
    have hR : r ≫ E.hom = (pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction i p G :=
      pointwiseRestriction_ι P p G
    rw [Category.assoc, ← Category.assoc r, hR, Category.assoc,
      show sectionSpaceRestriction i p G ≫ a.hom = b.hom ≫ (pre i).app C from
        terminalSectionSpaceIso_restriction i G, ← Category.assoc top, ← Category.assoc _ b.hom, Category.assoc top, htq, Category.assoc t,
      show l ≫ E.hom ≫ a.hom = d ≫ (pre e.inv).app C by
        simp [l, Category.assoc], ← Category.assoc t, ht]
    rw [← functionSpaceDiagramPoint_pre, Category.assoc, hbase]⟩
  let : B.Quasicategory := quasicategory_simplicialJoin _ _
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let hp := (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  have htriv := trivialKanFibrations_pointwiseRestriction P p G hp
  let : HasLiftingProperty t r :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ htriv) t inferInstance
  let D := sq.lift ≫ (pointwiseExtensions P p G).ι ≫ b.hom
  have hD : D ≫ (pre i).app C = d ≫ (pre e.inv).app C := by
    have hR : r ≫ E.hom = (pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction i p G :=
      pointwiseRestriction_ι P p G
    dsimp only [D]
    simp only [Category.assoc]
    rw [← show sectionSpaceRestriction i p G ≫ a.hom = b.hom ≫ (pre i).app C from
      terminalSectionSpaceIso_restriction i G, ← Category.assoc (pointwiseExtensions P p G).ι,
      ← hR, Category.assoc r E.hom, ← Category.assoc sq.lift r, sq.fac_right]
    simp [l, Category.assoc]
  have he : (pre e.inv).app C ≫ (pre e.hom).app C = 𝟙 _ := by
    simp only [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
  have hi : (pre i).app C ≫ (pre e.hom).app C =
      (pre (baseι(K))).app C := by
    simp only [← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun f ↦ (pre f).app C) (rightConeBaseIso_hom_ι K)
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [← hi, ← Category.assoc, hD, Category.assoc, he, Category.comp_id]
  · dsimp only [D]
    rw [← Category.assoc t, sq.fac_left]
    exact htq
  · intro v
    let x := sq.lift.app (op ⦋0⦌) v
    have hx := (mem_pointwiseExtensions_vertex P p G x.val).1 x.property
    have heval : D.app (op ⦋0⦌) v =
        functionSpaceVertexEquiv B C (strictSectionVertexEquiv p G x.val).val :=
      terminalSectionVertex_readback x.val
    rw [heval, Equiv.symm_apply_apply]
    exact (pointwiseTerminalColimit _).1 hx

end
end HigherToposTheory.RelativeCompactCartesianPushout
