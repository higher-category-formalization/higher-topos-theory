module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCoinitiality
public import HigherToposTheory.Chapter7.DisjointEtaleChartGeneratedComparison
public import HigherToposTheory.Chapter7.DisjointEtaleRepresentedTests
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoinitiality
import all HigherToposTheory.Chapter7.DisjointEtaleRepresentedTests
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter7.HypercoverZeroTensorColimit

/-! Chart-generated refinement computes the represented comparison on the full
original ordinary component index. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HypercoverZeroTensor

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private theorem chartTestApp_isIso (Y : KanCat.{u}) (a : OriginalHypercover K)
    (ha : ChartGenerated K a) :
    IsIso ((originalClassicalTestComparison K Y).app (op (of.{u} a))) := by
  let : IsIso (schemeToAffineColimit K a) := schemeToAffineColimit_isIso_of_chartGenerated K a ha
  let e := asIso (toKanHomotopyCategory.map (schemeToAffineColimit K a))
  apply (isIso_iff_bijective _).2
  change Function.Bijective (fun v ↦ e.hom ≫ affineRepresentedStage K Y a v)
  have h : Function.Bijective (fun f : _ ⟶ toKanHomotopyCategory.obj Y.obj ↦ e.hom ≫ f) := by
    convert (Iso.homCongr e.symm (Iso.refl (toKanHomotopyCategory.obj Y.obj))).bijective using 1
    funext f
    simp only [Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  exact h.comp (affineRepresentedStage K Y a).bijective

local instance chartGeneratedOp_final : (chartGeneratedInclusion K).op.Final := by
  let : (chartGeneratedInclusion K).Initial := chartGeneratedInclusion_initial K
  infer_instance

private instance chartGeneratedTest_isIso (Y : KanCat.{u}) : IsIso
    (Functor.whiskerLeft (chartGeneratedInclusion K).op (originalClassicalTestComparison K Y)) := by
  let α := Functor.whiskerLeft (chartGeneratedInclusion K).op (originalClassicalTestComparison K Y)
  have h (a : ((chartGeneratedObjects K).FullSubcategory)ᵒᵖ) : IsIso (α.app a) :=
    chartTestApp_isIso K Y a.unop.obj a.unop.property
  exact NatIso.isIso_of_isIso_app α

instance classicalRepresentedTests_hasColimit (Y : KanCat.{u}) :
    HasColimit (classicalRepresentedTests K Y) := by
  let E := (chartGeneratedInclusion K).op
  let : HasColimit (E ⋙ classicalRepresentedTests K Y) :=
    hasColimit_of_iso (asIso (Functor.whiskerLeft E (originalClassicalTestComparison K Y))).symm
  exact Functor.Final.hasColimit_of_comp E

/-- The actual map on the original ordinary test colimit is an isomorphism.
It is computed on the coinitial family of chart-generated split covers. -/
theorem originalClassicalTestColimMap_isIso (Y : KanCat.{u}) :
    IsIso (colimMap (originalClassicalTestComparison K Y)) := by
  let E := (chartGeneratedInclusion K).op
  let α := originalClassicalTestComparison K Y
  let e := Functor.Final.colimitIso E (originalTests K Y)
  let f := Functor.Final.colimitIso E (classicalRepresentedTests K Y)
  let g := colimMap (Functor.whiskerLeft E α)
  have hg : IsIso g := (HasColimit.isoOfNatIso (asIso (Functor.whiskerLeft E α))).isIso_hom
  have h : e.hom ≫ colimMap α = g ≫ f.hom := by
    apply colimit.hom_ext
    intro a
    rw [Functor.Final.ι_colimitIso_hom_assoc, ι_colimMap]
    dsimp only [g]
    rw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
    rfl
  have eq : colimMap α = e.inv ≫ g ≫ f.hom := by rw [← h, Iso.inv_hom_id_assoc]
  rw [eq]
  infer_instance

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
