module

import HigherToposTheory.Chapter7.CellularSimplicialPresheaf
import HigherToposTheory.Chapter7.CoveringNervePresheaf
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible

/-! The principal presheaf at 1 on the natural-number poset supplies a
nonconstant input and a counterexample to support of the empty simplex. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite SSet
open HigherToposTheory.CellularPresheaf HomotopicalAlgebra
open scoped Simplicial

namespace CellularSimplicialPresheafExamples

noncomputable section

private abbrev F : ℕᵒᵖ ⥤ SSet := representableSimplicialPresheaf 1

private def vertex {b : ℕ} (hb : b ≤ 1) : (F.obj (op b)) _⦋0⦌ :=
  ULift.up (PLift.up hb)

private theorem F_contractible {b : ℕ} (hb : b ≤ 1) :
    IsWeaklyContractible (F.obj (op b)) := by
  let f : (Δ[0] : SSet) ⟶ F.obj (op b) := SSet.yonedaEquiv.symm (vertex hb)
  let g := SSet.stdSimplex.isTerminalObj₀.from (F.obj (op b))
  let (n : SimplexCategoryᵒᵖ) : Subsingleton ((F.obj (op b)).obj n) :=
    inferInstanceAs (Subsingleton (ULift.{0} (PLift (b ≤ 1))))
  let e : F.obj (op b) ≅ (Δ[0] : SSet) :=
    ⟨g, f, SSet.hom_ext (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isWeaklyContractible_iff_of_iso e).2 (isWeaklyContractible_stdSimplex _)

-- The actual restriction carries the section at 1 to the section at 0. The value
-- at 2 has no vertex, so the presheaf cannot be constant.
example :
    (F.map (homOfLE (Nat.zero_le 1)).op).app (op ⦋0⦌) (vertex le_rfl) =
      vertex (Nat.zero_le 1) ∧ IsEmpty ((F.obj (op 2)) _⦋0⦌) :=
  ⟨rfl, ⟨fun v ↦ (by decide : ¬ (2 : ℕ) ≤ 1) v.down.down⟩⟩

private abbrev P := approximation F

private def supportedVertex : Vertex P := by
  have hMap := simplicialGeometricWeakEquivalences_of_isCofinal
    (isCofinal_cofinalPosetToSSet (F.obj (op 1)))
  have h := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hMap).2
    (F_contractible (b := 1) le_rfl)
  let σ := Classical.choice h.nonempty
  exact toLinearExtension (⟨1, σ.obj 0⟩ : Total P)

-- The completed inclusion has a vertex with support exactly ↓1. Its
-- restriction to 0 factors through the same ambient vertex.
example :
    (∀ b : ℕ, b ≤ 1 ↔ OrderedSimplexFactors (completedInclusion P) {supportedVertex} b) ∧
      OrderedSimplexFactors (completedInclusion P) {supportedVertex} 0 ∧
      ¬OrderedSimplexFactors (completedInclusion P) {supportedVertex} 2 := by
  have h (b : ℕ) : b ≤ 1 ↔ OrderedSimplexFactors (completedInclusion P) {supportedVertex} b :=
    completed_singleton_support P supportedVertex b
  exact ⟨h, (h 0).1 (Nat.zero_le 1), fun h₂ ↦ (by decide : ¬ (2 : ℕ) ≤ 1) ((h 2).2 h₂)⟩

-- The projectively cofibrant completion retains the supported vertex and its
-- ambient image under restriction from 1 to 0.
example :
    letI := projectiveKanQuillenModelCategory ℕᵒᵖ
    IsCofibrant (completed P) ∧
      ∃ f : nerve {v : Vertex P // v ∈ ({supportedVertex} : Finset (Vertex P))} ⟶
          (completed P).obj (op 1),
        f ≫ (completed P).map (homOfLE (Nat.zero_le 1)).op ≫ (completedBottomIso P).hom =
          orderedSubsetSimplex {supportedVertex} := by
  obtain ⟨f, hf⟩ := (completed_singleton_support P supportedVertex 1).1 le_rfl
  refine ⟨completed_projectivelyCofibrant P, f, ?_⟩
  rw [completedBottomIso_hom]
  have h : (completed P).map (homOfLE (Nat.zero_le 1)).op ≫
      (completedInclusion P).app (op (⊥ : ℕ)) = (completedInclusion P).app (op 1) :=
    ((completedInclusion P).naturality (homOfLE (Nat.zero_le 1)).op).trans
      (Category.comp_id ((completedInclusion P).app (op 1)))
  rw [h, hf]

-- This input satisfies the bottom hypothesis. Every candidate inclusion fails
-- the printed finite-subset clause at the empty subset.
example :
    IsWeaklyContractible (F.obj (op 0)) ∧
      ∀ (V : Type) [LinearOrder V] (G : ℕᵒᵖ ⥤ SSet)
        (i : G ⟶ (Functor.const ℕᵒᵖ).obj (nerve V)),
        ¬ ∀ s : Finset V, ∃ b : ℕ, ∀ a : ℕ, a ≤ b ↔ OrderedSimplexFactors i s a := by
  exact ⟨F_contractible (Nat.zero_le 1), fun _ _ _ i ↦ not_exists_principalSupport_allFinsets_nat i⟩

end

end CellularSimplicialPresheafExamples
