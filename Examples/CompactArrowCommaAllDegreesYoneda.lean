module

public import Examples.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter7.CompactArrowCommaAllDegreesYoneda

/-! The represented degree-two core has a section over the same moving
empty-to-point probe as the original degree-one core. -/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

/-- Degenerating the moving degree-one section gives a section of the actual
represented degree-two core over the empty-to-point edge. Two degree-one
faces recover the original section, with both original endpoint equations. -/
theorem moving_compact_comma_represented_degree_two :
    let D := compactArrowCommaDegrees isInfinityTopos_spaces F
    HasPrintedYonedaRepresentative ((D ⋙ overOpFunctor Y).obj (op ⦋2⦌)) ∧
      ∃ (φ : Over.mk baseChange ⟶ D.obj (op ⦋1⦌))
        (ψ : Over.mk baseChange ⟶ D.obj (op ⦋2⦌)),
        ψ.left ≫ (D.obj (op ⦋2⦌)).hom = baseChange ∧
        ψ ≫ D.map (SimplexCategory.δ (0 : Fin 3)).op = φ ∧
        ψ ≫ D.map (SimplexCategory.δ (1 : Fin 3)).op = φ ∧
        ∀ j : Fin 2,
          (φ ≫ D.map (SimplexCategory.δ j).op ≫
            (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom).left ≫
            compactArrowCommaCoreBase F = baseChange := by
  dsimp only
  let D := compactArrowCommaDegrees isInfinityTopos_spaces F
  obtain ⟨_, φ, _, _, _, hEndpoints⟩ := moving_compact_comma_degree_one
  let ψ := φ ≫ D.map (SimplexCategory.σ (0 : Fin 2)).op
  have face (j : Fin 3) (h : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌) :
      ψ ≫ D.map (SimplexCategory.δ j).op = φ := by
    dsimp only [ψ]
    rw [Category.assoc, ← D.map_comp, ← op_comp, h, op_id, D.map_id, Category.comp_id]
  refine ⟨hasPrintedYonedaRepresentative_compactArrowCommaAllDegrees isInfinityTopos_spaces F 2,
    φ, ψ, Over.w ψ, face 0 (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))),
    face 1 (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))), hEndpoints⟩

end HigherToposTheory.Examples.CompactArrowPointComma
