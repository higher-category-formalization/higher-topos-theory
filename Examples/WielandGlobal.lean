module

import HigherToposTheory.Chapter7.WielandGlobalAdem
import HigherToposTheory.Chapter7.CyclicNerveCohomology

/-!
# The asymmetric shuffle comparison in degree three

Restrict the degree-three bar cocycle on the alternating 7-simplex
to its eight faces. Faces 1 and 4 already differ on the front tetrahedron.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private noncomputable def barInput : (EM 3) _⦋7⦌ :=
  (barCocycle2 3).app _ (altSimplex 7)

private noncomputable def face (i : Fin 8) : (EM 3) _⦋6⦌ :=
  (EM 3).map (SimplexCategory.δ i).op barInput

-- Omitting vertex 1 doubles the first gap, whereas omitting 4 leaves it unchanged.
example : face 1 ≠ face 4 := by
  intro h
  have e := congrArg (fun c : (EM 3) _⦋6⦌ => c.1.1 (frontFace 3 3)) h
  change barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 1) =
    barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 4) at e
  have v : barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 4) = 1 := by
    rw [barInput, barCocycle2_app_val, barEval_eq_one_iff]
    apply eq_altSimplex_of_edgeLabel_eq_one
    intro j
    rw [b2_map_edgeLabel, altSimplex_map_toAdd]
    fin_cases j <;> rfl
  rw [v, barInput, barCocycle2_app_val, barEval_eq_one_iff] at e
  have d := congrArg (fun y : B2 _⦋3⦌ => edgeLabel y 0) e
  rw [b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_edgeLabel] at d
  exact zero_ne_one d

-- Evaluate after restricting the input, or restrict the resulting cochain.
private theorem restrictFace (p : EM 3 ⟶ cochains (ZMod 2) 6) (i : Fin 8) :
    (p.app _ (face i)).1 (𝟙 ⦋6⦌) = (p.app _ barInput).1 (SimplexCategory.δ i) := by
  rw [face, NatTrans.naturality_apply]
  change (p.app _ barInput).1 (𝟙 _ ≫ SimplexCategory.δ i) = _
  rw [Category.id_comp]

example (z : Obj 6) (i : Fin 8) :
    ((emPrism z 3 6).app _ (face i)).1 (𝟙 ⦋6⦌) =
      prismForm z (emForm barInput) 6 (leaf (SimplexCategory.δ i)) := by
  rw [restrictFace, emPrism_apply]

-- The same primitive accounts for both orders of the cuts on all eight faces.
example : ∃ p : EM 3 ⟶ cochains (ZMod 2) 6,
    (∑ i : Fin 8, (p.app _ (face i)).1 (𝟙 ⦋6⦌)) =
      FourFace.fullRow (b := 2) (j := 1) (l := 4) rfl barInput.1.1 (𝟙 ⦋7⦌) +
      FourFace.fullRow (b := 2) (j := 4) (l := 1) rfl barInput.1.1 (𝟙 ⦋7⦌) := by
  obtain ⟨p, hp⟩ := fullBoundary 2 3 1 4 rfl
  refine ⟨p, ?_⟩
  simpa only [cobdry_zmod2_apply, Pi.add_apply, Category.comp_id, restrictFace] using
    congrFun (hp barInput) (𝟙 ⦋7⦌)

-- On degree-three cocycles the two composites represent the same class.
example {X : SSet.{0}} (f : X ⟶ EM 3) :
    Quotient.mk (cocycleSetoid X 7) (f ≫ steenrodSq 2 3 ≫ steenrodSq 2 5) =
    Quotient.mk (cocycleSetoid X 7) (f ≫ steenrodSq 1 3 ≫ steenrodSq 3 4) := by
  have h := (universalAdem_iff 2 2 3).mp (universal_two 2 3 le_rfl (by decide) le_rfl)
    X (Quotient.mk (cocycleSetoid X 3) f)
  unfold WielandUnstableSquares.SquareAction.AdemAt at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (show 1 < 2 by decide),
    Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, zero_add] at h
  rw [← Category.assoc, ← Category.assoc]
  exact h

end HigherToposTheory.WielandTower.FourOp.Specialize
