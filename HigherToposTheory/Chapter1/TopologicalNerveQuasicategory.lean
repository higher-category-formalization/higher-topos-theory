module

public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter1.TopologicalNerve
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-!
# The topological nerve is a quasicategory

The singular mapping simplicial sets of a topological category are Kan.
The shared locally Kan nerve theorem (HTT Proposition 1.1.5.10) therefore
applies to the singular enrichment in Definition 1.1.5.5.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

/-- The topological nerve of any topological category is a quasicategory
(HTT Corollary 1.1.5.12). -/
theorem topologicalNerve_quasicategory (C : TopologicalCategory.{u, v}) :
    (topologicalNerve C).Quasicategory := by
  let D := ForgetEnrichment SSet.{u} (singularEnrichment C)
  have homKan (X Y : D) : (X ⟶[SSet.{u}] Y).KanComplex := by
    let i := singularEnrichmentHomIso C X Y
    have targetKan := singularSet_kanComplex (cgForgetToTop.obj
      ((show C from X) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from Y)))
    have fibration : Fibration i.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
    exact @isFibrant_of_fibration _ _ _ _ _ _ _ i.hom fibration targetKan
  exact @CategoryTheory.SimplicialNerve.quasicategory D _ _ homKan

end HigherToposTheory
