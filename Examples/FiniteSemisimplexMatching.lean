module

import HigherToposTheory.Chapter6.FiniteSemisimplexMatching

/-! Two distinct edges of `[2]` have the same dimension. The matching category remembers
which vertices they hit, and taking the opposite reverses a proper face inclusion. -/

open CategoryTheory HigherToposTheory.SemiSimplexCoskeletal Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteSemisimplexMatching

private def edge (i : Fin 3) : SemiSlice 1 2 :=
  CostructuredArrow.mk (Y := ⟨⦋1⦌ₛ, by decide⟩)
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i))

private def firstVertex : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ := SemiSimplexCategory.homEquiv.symm (Fin.castSuccOrderEmb)

private def vertex : SemiSlice 1 2 :=
  CostructuredArrow.mk (Y := ⟨⦋0⦌ₛ, by decide⟩) (firstVertex ≫ (edge 1).hom)

private def inclusion : vertex ⟶ edge 1 :=
  CostructuredArrow.homMk (ObjectProperty.homMk firstVertex) rfl

private theorem mem_edge (i j : Fin 3) : j ∈ faceVertices (edge i) ↔ j ≠ i := by
  change j ∈ Finset.univ.map (Fin.succAboveOrderEmb i).toEmbedding ↔ _
  constructor
  · intro hj
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hj
    exact Fin.exists_succAbove_eq_iff.mp ⟨v, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq h
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩

-- Skipping the middle vertex gives {0,2}; skipping the last one gives {0,1}.
example : faceVertices (edge 1) = {0, 2} ∧ faceVertices (edge 2) = {0, 1} := by
  constructor <;> ext j <;> rw [mem_edge] <;> fin_cases j <;> decide

private theorem distinct : vertex ≠ edge 1 := by
  intro h
  have he := congrArg (fun a : SemiSlice 1 2 => a.left.obj.len) h
  exact (by decide : ¬ (0 : ℕ) = 1) he

-- The original arrow survives in the raised opposite and is not an identity loop.
example : ∃ f : op (AsSmall.up.obj (edge 1)) ⟶ op (AsSmall.up.obj vertex),
    (AsSmall.down.map f.unop = inclusion) ∧
      op (AsSmall.up.obj (edge 1)) ≠ op (AsSmall.up.obj vertex) := by
  refine ⟨(AsSmall.up.{0}.map inclusion).op, rfl, ?_⟩
  intro h
  exact distinct (congrArg (fun a => AsSmall.down.obj (unop a)) h).symm

end HigherToposTheory.Examples.FiniteSemisimplexMatching
