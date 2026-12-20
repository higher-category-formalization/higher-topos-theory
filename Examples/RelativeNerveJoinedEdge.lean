module

import HigherToposTheory.Chapter3.RelativeNerveJoinedEdge

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev F : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2))

-- The indexing arrow sends the point to the initial vertex of the walking
-- arrow, and the terminal-value edge is its nondegenerate forward edge.
private def edgeValue (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ F.obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ F.obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact 𝟙 I) j

set_option backward.isDefEq.respectTransparency false in
private def relativeEdge : Simplex F 1 where
  base := 𝟭 (Fin 2)
  value := edgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) :=
        stdSimplex.map_id _
      have hF : F.map (𝟙 i) = 𝟙 (F.obj i) := F.map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (edgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := j.isLt
        omega
      subst i
      subst j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫ 𝟙 I = 𝟙 P ≫ stdSimplex.δ 1
      rw [Category.comp_id, Category.id_comp]
      congr 1
      decide

-- Under the actual comparison the long triangle Hom has the opposite
-- forward edge as its joined edge, at the original target label.
example : coherentUnstraighteningJoinedEdge (ordinaryOppositeAugmentation (Fin 2))
      (ordinaryOppositePresheafDiagram F)
      (relativeOppositeEdge relativeEdge ≫ (relativeNerveToCoherentUnstraightening F).left) ≫
      eqToHom (congrArg (ordinaryOppositePresheaf F).value (relativeNerveJoinedEdge_label relativeEdge)) =
    (stdSimplex.opIso ⦋1⦌).inv := by
  rw [relativeNerveJoinedEdge_eq]
  change opEdgeMap (𝟙 I) = _
  rw [opEdgeMap, opFunctor.map_id, Category.comp_id]

example : relativeEdge.base.obj 0 ≠ relativeEdge.base.obj 1 := by decide
