module

public import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

import HigherToposTheory.Chapter5.FundamentalGroupHomotopy

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

/-- A finite realization model of a topological stage admits a map into the given Kan
target. For each basepoint of the original stage, use its image under the homotopy inverse
as basepoint for the simplicial realization. The two maps then induce simultaneously bijective
fundamental group maps. -/
theorem exists_finite_originalKan_map_fundamentalGroup_transfer
    {A : TopCat.{u}} (hA : FiniteCellAssembly.Model A) {T : SSet.{u}} [T.KanComplex]
    (g : A ⟶ toTop.obj T) :
    ∃ K : SSet.{u}, K.Finite ∧
      ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) A) (f : K ⟶ T),
        (toTop.map f).hom.Homotopic (g.hom.comp e.toFun) ∧
        ∀ a, Function.Bijective (FundamentalGroup.map (toTop.map f).hom (e.symm a)) ↔
          Function.Bijective (FundamentalGroup.map g.hom a) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := FiniteCellAssembly.finite_simplicialModel_of_model hA
  obtain ⟨f, H, _⟩ := exists_originalKan_map_realizationClass (TopCat.ofHom (g.hom.comp e.toFun))
  have H' : g.hom.Homotopic ((toTop.map f).hom.comp e.symm.toFun) := by
    have hcomp := H.comp (ContinuousMap.Homotopic.refl e.invFun)
    have hcancel : ((g.hom.comp e.toFun).comp e.invFun).Homotopic g.hom := by
      rw [ContinuousMap.comp_assoc]
      simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl g.hom).comp e.right_inv
    exact (hcomp.trans hcancel).symm
  exact ⟨K, hK, e, f, H, fun a ↦
    (fundamentalGroup_map_bijective_iff_of_homotopic_comp_homotopyEquiv e.symm H' a).symm⟩

end HigherToposTheory
