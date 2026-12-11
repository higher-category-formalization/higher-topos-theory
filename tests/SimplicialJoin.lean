import HigherToposTheory

/-! Root-import regression for the Book join and undercategory (HTT §§1.2.8–9). -/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

namespace SimplicialJoinWitness

noncomputable section

private abbrev vertex {n : ℕ} (i : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ := ⦋0⦌.const ⦋n⦌ i

private def firstEdge : ⦋1⦌ ⟶ ⦋4⦌ := SimplexCategory.mkOfLe 0 1 (by decide)
private def lastTriangle : ⦋2⦌ ⟶ ⦋4⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨2 + i.val, by omega⟩
      monotone' := by decide }

private abbrev joinIso := (simplicialJoinStdIso.{2} 1 2).hom

private theorem leftBlock :
    simplicialJoinInl (Δ[1] : SSet.{2}) Δ[2] ≫ joinIso = SSet.stdSimplex.map firstEdge := by
  rw [simplicialJoinStdIso_inl]
  apply congrArg (SSet.stdSimplex.{2}.map)
  apply SimplexCategory.Hom.ext_one_left <;> rfl

private theorem rightBlock :
    simplicialJoinInr (Δ[1] : SSet.{2}) Δ[2] ≫ joinIso = SSet.stdSimplex.map lastTriangle := by
  rw [simplicialJoinStdIso_inr]
  apply congrArg (SSet.stdSimplex.{2}.map)
  ext i
  fin_cases i <;> rfl

-- On the factors use the edge (1,2) and the degeneracy (0,0,1).
private def up : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 1 2 (by decide)
private def down : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0
private abbrev leftMap := SSet.stdSimplex.{2}.map up
private abbrev rightMap := SSet.stdSimplex.{2}.map down
private abbrev joinMap := simplicialJoinBifunctor.map (leftMap ×ₘ rightMap)

private theorem leftNaturality :
    simplicialJoinInl _ _ ≫ joinMap = leftMap ≫ simplicialJoinInl _ (Δ[1] : SSet.{2}) :=
  simplicialJoinInl_naturality leftMap rightMap

private theorem rightNaturality :
    simplicialJoinInr _ _ ≫ joinMap = rightMap ≫ simplicialJoinInr (Δ[2] : SSet.{2}) _ :=
  simplicialJoinInr_naturality leftMap rightMap

-- A vertex gives a constant simplex on every augmented block, including the empty one.
-- Use functoriality so the witnesses do not need to unfold terminal augmentation.
private def pointSimplex (a : AugmentedSimplexCategory) :
    (terminalAugmentation.obj (Δ[0] : SSet.{2})).obj (op a) := by
  cases a with
  | star => rw [terminalAugmentation_empty]; exact PUnit.unit
  | of d =>
    rw [terminalAugmentation_obj_of]
    exact SSet.stdSimplex.objEquiv.symm (d.const ⦋0⦌ 0)

private def atVertex {n : ℕ} (i : Fin (n + 1)) (a : AugmentedSimplexCategory) :
    (terminalAugmentation.obj (Δ[n] : SSet.{2})).obj (op a) :=
  (terminalAugmentation.map (SSet.stdSimplex.map (vertex i))).app (op a) (pointSimplex a)

private theorem mapVertex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (j : Fin (n + 1))
    (h : vertex i ≫ f = vertex j) (a : AugmentedSimplexCategory) :
    (terminalAugmentation.map (SSet.stdSimplex.{2}.map f)).app (op a) (atVertex i a) =
      atVertex j a := by
  have eq := congrArg (fun t => terminalAugmentation.map (SSet.stdSimplex.{2}.map t)) h
  simp only [Functor.map_comp] at eq
  exact ConcreteCategory.congr_hom (CC := fun T : Type 2 ↦ T)
    (NatTrans.congr_app eq (op a)) (pointSimplex a)

private abbrev degree := op ⦋1⦌
private abbrev Cut := Fin (augmentedOrdinalSize (WithInitial.of ⦋1⦌) + 1)

private def cutPair {m n : ℕ} (k : Cut) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    simplicialJoinCutTerms (Δ[m] : SSet.{2}) Δ[n] degree k :=
  let b := augmentedOrdinalCutBlocks (WithInitial.of ⦋1⦌) k
  (atVertex i b.1, atVertex j b.2)

private abbrev input (k : Cut) := cutPair (m := 1) (n := 2) k 0 1
private abbrev output (k : Cut) := cutPair (m := 2) (n := 1) k 1 0

private abbrev CutEquations (k : Cut) : Prop :=
  simplicialJoinDegreeEquiv _ _ degree ⟨k, input k⟩ = simplicialJoinCutLeg _ _ degree k (input k) ∧
  joinMap.app degree (simplicialJoinDegreeEquiv _ _ degree ⟨k, input k⟩) =
    simplicialJoinDegreeEquiv _ _ degree ⟨k, output k⟩

private theorem cutEquations (k : Cut) : CutEquations k := by
  refine ⟨simplicialJoinDegreeEquiv_mk _ _ degree k (input k), ?_⟩
  rw [simplicialJoinDegreeEquiv_map]
  dsimp only [input, output, cutPair]
  rw [mapVertex up 0 1 (by rfl), mapVertex down 1 0 (by rfl)]

private abbrev CheckedCut (k : Cut) (l r : AugmentedSimplexCategory) : Prop :=
  augmentedOrdinalCutBlocks (WithInitial.of ⦋1⦌) k = (l, r) ∧ CutEquations k

-- Check the shapes as well as the two equations at ∅|01, 0|1, and 01|∅.
private theorem degreeOneCuts :
    CheckedCut 0 .star (.of ⦋1⦌) ∧ CheckedCut 1 (.of ⦋0⦌) (.of ⦋0⦌) ∧
      CheckedCut 2 (.of ⦋1⦌) .star :=
  ⟨⟨rfl, cutEquations 0⟩, ⟨rfl, cutEquations 1⟩, ⟨rfl, cutEquations 2⟩⟩

-- Fix the nonconstant edge (0,1) on the left and restrict the free triangle
-- (2,3,4) to its middle vertex. The resulting free vertex must be 3.
private abbrev diagram := SSet.stdSimplex.{2}.map firstEdge
private abbrev lift : (Δ[2] : SSet.{2}) ⟶ simplicialUndercategory diagram :=
  (simplicialUndercategoryHomEquiv diagram Δ[2]).symm ⟨joinIso, leftBlock⟩

private theorem underRestriction :
    simplicialJoinInr (Δ[1] : SSet.{2}) Δ[0] ≫
      (simplicialUndercategoryHomEquiv diagram Δ[0]
        (SSet.stdSimplex.map (vertex (n := 2) 1) ≫ lift)).val =
      SSet.stdSimplex.map (vertex (n := 4) 3) := by
  have extract : (simplicialUndercategoryHomEquiv diagram Δ[2] lift).val = joinIso :=
    congrArg Subtype.val ((simplicialUndercategoryHomEquiv diagram Δ[2]).apply_symm_apply _)
  rw [simplicialUndercategoryHomEquiv_naturality, extract, ← Category.assoc,
    simplicialJoinInr_naturality, Category.assoc, rightBlock, ← Functor.map_comp]
  rfl

#print axioms leftBlock
#print axioms rightBlock
#print axioms leftNaturality
#print axioms rightNaturality
#print axioms degreeOneCuts
#print axioms underRestriction

end

end SimplicialJoinWitness
