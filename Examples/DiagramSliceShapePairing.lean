module

import HigherToposTheory.Chapter2.DiagramSliceAdjunction

open CategoryTheory Limits HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

namespace DiagramSlicePairingExamples

noncomputable section

private abbrev X := (Δ[0] : SSet.{0})
private abbrev K := (Δ[1] : SSet.{0})
private abbrev S := simplicialJoin X K
private abbrev x : Over S := Over.mk (simplicialJoinInl X K)
private abbrev p : Over S := Over.mk (simplicialJoinInr X K)

-- Unlike a cone in a terminal ambient, this join contains the entire right-hand edge.
private noncomputable def cone : x ⟶ Over.mk (simplicialOvercategoryProjection p.hom) := by
  let a : {f : simplicialJoin X K ⟶ S // simplicialJoinInr X K ≫ f = p.hom} :=
    ⟨𝟙 S, Category.comp_id _⟩
  let t := (simplicialOvercategoryHomEquiv p.hom X).symm a
  refine Over.homMk t ?_
  change t ≫ simplicialOvercategoryProjection p.hom = x.hom
  rw [simplicialOvercategoryProjection_homEquiv]
  dsimp only [t]
  rw [Equiv.apply_symm_apply]
  exact Category.comp_id _

private theorem cone_join :
    (simplicialOvercategoryHomEquiv p.hom X cone.left).val = 𝟙 S :=
  congrArg Subtype.val ((simplicialOvercategoryHomEquiv p.hom X).apply_symm_apply _)

/-- Restrict the full right edge to either endpoint. Transposition uses the actual
chosen endpoint inclusion, rather than replacing it by a constant map. -/
example (i : Fin 2) :
    (simplicialUndercategoryHomEquiv x.hom X
      (SSet.stdSimplex.δ i ≫ ((diagramSlicePairing x p) cone).left)).val =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.δ i) := by
  rw [simplicialUndercategoryHomEquiv_naturality]
  change _ ≫ (simplicialUndercategoryHomEquiv x.hom p.left ((diagramSlicePairing x p) cone).left).val = _
  rw [diagramSlicePairing_join x p cone]
  change _ ≫ (simplicialOvercategoryHomEquiv p.hom X cone.left).val = _
  rw [cone_join]
  exact Category.comp_id (simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.δ i))

end

end DiagramSlicePairingExamples
