module

import HigherToposTheory.Chapter6.EtaleGroupoidRealization.Theorem
import all Examples.EtaleSmallColimitsAssembly
import all Examples.EtaleToposSubcategory

/-! # Small colimits on a noninvertible étale edge -/

open CategoryTheory Opposite SSet
open HigherToposTheory.EtaleColimitEdgeDetection
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleSmallColimits

/-- Use the two-point slice projection. The inclusion preserves a colimit
of this arrow, and every ambient colimit of the arrow has étale legs. -/
theorem movingEdge_colimit :
    ∃ e : (rTopEt.{u} : SSet.{u + 2}) _⦋1⦌,
      ¬ IsIso (homMk (Edge.mk' e)) ∧
      let p : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm e
      (∃ q : simplicialRightCone (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}),
        simplicialRightConeDiagram.app (Δ[1] : SSet.{u + 2}) ≫ q = p ∧
        IsColimitDiagram q ∧ IsColimitDiagram (q ≫ rTopEt.{u}.ι)) ∧
      ∀ q₀ : simplicialRightCone (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialRightConeDiagram.app (Δ[1] : SSet.{u + 2}) ≫ q₀ = p ≫ rTopEt.{u}.ι →
        IsColimitDiagram q₀ →
        ∀ k : (Δ[1] : SSet.{u + 2}) _⦋0⦌,
          (colimitConeLeg (q₀ : simplicialJoin (Δ[1] : SSet.{u + 2}) Δ[0] ⟶ _) k).edge ∈
            rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨e, he⟩ := EtaleToposSubcategory.exists_not_isIso_rTopEt.{u}
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) :=
    HigherToposTheory.Examples.EtaleSmallColimitsAssembly.small_stdSimplex_one.{u}
  obtain ⟨hAdm, hPres⟩ := etaleSmallColimits.{u}
  let p : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm e
  obtain ⟨q, hBase, hCol⟩ := hAdm p
  exact ⟨e, he, ⟨q, hBase, hCol, hPres q hCol⟩, colimitLeg_mem_rTopEt p⟩

end HigherToposTheory.Examples.EtaleSmallColimits
