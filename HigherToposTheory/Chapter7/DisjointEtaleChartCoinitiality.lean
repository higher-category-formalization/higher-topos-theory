module

public import HigherToposTheory.Chapter7.DisjointEtaleChartResolution
public import Mathlib.CategoryTheory.Filtered.Final
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import HigherToposTheory.Chapter7.CoherentHypercoverCofiltered

/-! The actual chart-generated split affine hypercovers are coinitial in the
ordinary component index. This uses the original chart-only refinement map. -/

public noncomputable section

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HypercoverIndex HigherToposTheory.VerdierClasses
open HigherToposTheory.HoyoisDegreeZero HigherToposTheory.HoyoisEquivalenceRecognition

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- The chart-generated objects in the existing original ordinary index. -/
def chartGeneratedObjects : ObjectProperty (ComponentCategory.{u} (OriginalHypercover K)) :=
  fun a ↦ ChartGenerated K a

/-- Include the actual original component classes between chart-generated covers. -/
abbrev chartGeneratedInclusion :=
  (chartGeneratedObjects K).ι

omit [∀ i, IsSepClosed (K i)] in
private theorem originalComponentsCofiltered :
    CategoryTheory.IsCofiltered (ComponentCategory.{u} (OriginalHypercover K)) := by
  let e := (literalComponentStageFunctor (J := smallAffineTopology K)
    (X := smallAffineTerminal K)).asEquivalence
  let : CategoryTheory.IsFiltered _ := isFiltered_homotopyCategory_of_filtered
    (ambient_op_filtered (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K)))
  let : CategoryTheory.IsFiltered (ComponentCategory.{u} (OriginalHypercover K))ᵒᵖ :=
    CategoryTheory.IsFiltered.of_equivalence e.symm
  exact CategoryTheory.isCofiltered_of_isFiltered_op _

private theorem chartGeneratedHasRefinement (a : ComponentCategory.{u} (OriginalHypercover K)) :
    ∃ b : (chartGeneratedObjects K).FullSubcategory, Nonempty ((chartGeneratedInclusion K).obj b ⟶ a) := by
  obtain ⟨b, hb, ⟨r⟩⟩ := exists_chartGeneratedRefinement K (show OriginalHypercover K from a)
  exact ⟨⟨of b, hb⟩, ⟨componentMap r⟩⟩

/-- The inclusion of chart-generated split affine covers is initial in the
ordinary hypercover component category. -/
theorem chartGeneratedInclusion_initial : (chartGeneratedInclusion K).Initial where
  out a := by
    let F := chartGeneratedInclusion K
    let : CategoryTheory.IsCofiltered (ComponentCategory.{u} (OriginalHypercover K)) :=
      originalComponentsCofiltered K
    obtain ⟨b, ⟨f⟩⟩ := chartGeneratedHasRefinement K a
    let : Nonempty (CostructuredArrow F a) := ⟨CostructuredArrow.mk f⟩
    apply IsConnected.of_constant_of_preserves_morphisms
    intro Z G h p q
    obtain ⟨c, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs (F.obj p.left) (F.obj q.left)
    obtain ⟨d, t, ht⟩ := IsCofilteredOrEmpty.cone_maps (f ≫ p.hom) (g ≫ q.hom)
    obtain ⟨e, ⟨k⟩⟩ := chartGeneratedHasRefinement K d
    let o := CostructuredArrow.mk (S := F) (Y := e) ((k ≫ t ≫ f) ≫ p.hom)
    let l : o ⟶ p := CostructuredArrow.homMk (F.preimage (k ≫ t ≫ f)) (by rw [Functor.map_preimage]; rfl)
    let r : o ⟶ q := CostructuredArrow.homMk (F.preimage (k ≫ t ≫ g)) (by
      rw [Functor.map_preimage]
      change (k ≫ t ≫ g) ≫ q.hom = (k ≫ t ≫ f) ≫ p.hom
      simpa only [Category.assoc] using congrArg (k ≫ ·) ht.symm)
    exact (h l).symm.trans (h r)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
