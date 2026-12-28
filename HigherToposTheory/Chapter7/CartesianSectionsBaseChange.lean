module

public import HigherToposTheory.Chapter7.CompactArrowPointComma
public import HigherToposTheory.Chapter6.ToposSectionLimits
import all HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.FilteredToposEvaluation
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Cartesian sections and change of base

Restrict the section-space isomorphism to full subcomplexes, then transport
evaluation on a slice back to the original family over its probe.
-/

public section

open HigherToposTheory.SliceClassification (sliceOne sliceProj)

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open HigherToposTheory.PointwiseKanExtension (strictSectionVertexEquiv
  strictSectionVertexEquiv_parameter sectionSpaceParameterFamily sectionSpaceParameterFamily_eq)
open scoped Simplicial

universe w

namespace HigherToposTheory

variable {X S K : SSet.{w}} (p : X ⟶ S) (b : K ⟶ S)

/-- Projecting a base-changed family recovers the original family over every parameter. -/
theorem sectionSpaceParameterFamily_baseChange_fst {A : SSet.{w}}
    (f : A ⟶ sectionSpace p b) :
    sectionSpaceParameterFamily (pullback.snd p b) (𝟙 K)
        (f ≫ (sectionSpaceBaseChangeIso p b).hom) ≫ pullback.fst p b =
      sectionSpaceParameterFamily p b f := by
  rw [sectionSpaceParameterFamily_eq, sectionSpaceParameterFamily_eq,
    sectionSpaceHomEquiv_comp_parameter, Category.assoc, Category.assoc]
  dsimp only [sectionSpaceBaseChangeIso]
  rw [Equiv.apply_symm_apply, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
    Category.comp_id]

/-- Base change identifies Cartesian vertices along a probe with Cartesian sections
of the actual pullback fibration. -/
theorem mem_cartesianSectionsAlong_iff_baseChange (hp : IsCartesianFibration p)
    (x : (sectionSpace p b) _⦋0⦌) :
    x ∈ (cartesianSectionsAlong p b).obj (op ⦋0⦌) ↔
      (sectionSpaceBaseChangeIso p b).hom.app (op ⦋0⦌) x ∈
        (cartesianSections (pullback.snd p b)).obj (op ⦋0⦌) := by
  rw [mem_cartesianSectionsAlong_obj_zero_iff, mem_cartesianSections_vertex]
  apply forall_congr'
  intro e
  rw [hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b), Category.assoc]
  have h := sectionSpaceParameterFamily_baseChange_fst p b (𝟙 _)
  rw [Category.id_comp] at h
  rw [strictSectionVertexEquiv_parameter, Category.assoc, h,
    ← strictSectionVertexEquiv_parameter]
  rfl

open LeanFormalizations.Quasicategories

private theorem restrictSectionIso {X Y : SSet.{w}} (e : X ≅ Y)
    (D : X.Subcomplex) (C : Y.Subcomplex) (h : C.preimage e.hom = D) :
    ∃ t : D.toSSet ≅ C.toSSet, t.hom ≫ C.ι = D.ι ≫ e.hom := by
  subst D
  refine ⟨C.preimageIsoPullback e.hom ≪≫ asIso (pullback.snd e.hom C.ι), ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, ← pullback.condition,
    ← Category.assoc, Subcomplex.preimageIsoPullback_hom_fst]

/-- The section-space comparison restricts to the Cartesian sections. -/
theorem exists_cartesianSectionsAlong_baseChangeIso (hp : IsCartesianFibration p) :
    ∃ e : (cartesianSectionsAlong p b : SSet.{w}) ≅ (cartesianSections (pullback.snd p b) : SSet.{w}),
      e.hom ≫ (cartesianSections (pullback.snd p b)).ι =
        (cartesianSectionsAlong p b).ι ≫ (sectionSpaceBaseChangeIso p b).hom := by
  apply restrictSectionIso
  let i := (sectionSpaceBaseChangeIso p b).hom
  ext n x
  change i.app n x ∈ (cartesianSections (pullback.snd p b)).obj n ↔ _
  simp only [cartesianSectionsAlong_eq_fullSubcategory, cartesianSections, mem_fullSubcategory_obj]
  apply forall_congr' _
  intro v
  rw [← NatTrans.naturality_apply i v.op x]
  simpa only [i, cartesianSectionsAlong_eq_fullSubcategory, cartesianSections,
    mem_fullSubcategory_obj_zero] using (mem_cartesianSectionsAlong_iff_baseChange p b hp ((sectionSpace p b).map v.op x)).symm

/-- Evaluation along the slice projection retains the original total comma coordinate. -/
theorem exists_trivialKanFibration_compactCommaCartesianSliceEvaluationAlong
    {Y : SSet.{w + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{w, w + 1} Y)
    (U F : Y _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    let b := sliceProj U
    let a := SSet.const (X := (Δ[0] : SSet.{w + 1})) U
    ∃ E : (cartesianSectionsAlong p b : SSet.{w + 1}) ⟶ pullback p a,
      trivialKanFibrations E ∧ E ≫ pullback.fst p a =
        (cartesianSectionsAlong p b).ι ≫ sectionEvaluation p b (sliceOne U) ≫
          pullback.fst p (SSet.const (b.app (op ⦋0⦌) (sliceOne U))) := by
  intro p b a
  obtain ⟨e, he⟩ := exists_cartesianSectionsAlong_baseChangeIso p b
    (isCartesianFibration_compactArrowPointCommaBase hY F)
  obtain ⟨E, hE, hEval⟩ :=
    exists_trivialKanFibration_compactCommaCartesianSliceEvaluation hY U F
  refine ⟨e.hom ≫ E, trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) hE, ?_⟩
  rw [Category.assoc, hEval, cartesianSectionsEvaluation, Category.assoc,
    ← Category.assoc e.hom, he, Category.assoc,
    ← sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p b (sliceOne U),
    Category.assoc, Category.assoc, strictFiberPullbackIso_hom_fst]

end HigherToposTheory
