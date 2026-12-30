module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitDiagram
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitEquivalence
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Concrete moving witness for HTT Remark 6.2.2.15

On the walking arrow `C = Δ[1]` with vertices `0, 1` and nonidentity edge `u : 0 ⟶ 1`, we take:
- the chaotic Grothendieck topology `J = chaoticInfinityGrothendieckTopology Δ[1]`,
- the strictly proper, nonempty covering sieve `S = {0 ⟶ 1} ⊊ Δ[1]_{/1}` on `1`
  (`u ∈ S`, `id_1 ∉ S`),
- the nonconstant presheaf `F : Δ[1]ᵒᵖ ⟶ spaces` sending `1 ↦ ∅` and `0 ↦ *`
  (`F(0) ≠ F(1)`).

We verify that the hypotheses of HTT Remark 6.2.2.15 are satisfied on this non-trivial moving
witness: the comparison diagram comparing `F(1) ⟶ F₀(id_1) ⟶ F†(1)` with the maps of limits over
`S` commutes, and the middle vertical comparison map `F₀(id_1) ⟶ lim_{D ∈ S} F₀(D)` is an
equivalence in `spaces`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.SieveLimitDiagram

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev a : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev b : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def u : C.Edge a b := ArrowHomotopyComparison.intervalEdge

private def J : InfinityGrothendieckTopology C :=
  chaoticInfinityGrothendieckTopology C

private def sieve : Sieve (HomotopyCategory.mk b) :=
  Sieve.generate (Presieve.singleton (HomotopyCategory.homMk u))

private def S : ObjectSieve b :=
  (sieveEquivObjectSieve b) sieve

private theorem u_mem_sieve : sieve (HomotopyCategory.homMk u) :=
  Sieve.le_generate _ _ _ (Presieve.singleton_self _)

private theorem no_reverse (f : HomotopyCategory.mk b ⟶ HomotopyCategory.mk a) : False := by
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
  let t := (stdSimplex.objEquiv e.edge).toOrderHom
  have h₀ : t 0 = 1 := congrArg stdSimplex.obj₀Equiv e.src_eq
  have h₁ : t 1 = 0 := congrArg stdSimplex.obj₀Equiv e.tgt_eq
  have h := t.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [h₀, h₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private theorem id_not_mem_sieve : ¬ sieve (𝟙 (HomotopyCategory.mk b)) := by
  rintro ⟨Z, f, g, hg, _⟩
  cases hg
  exact no_reverse f

private theorem sieve_iff_of_edge_eq {x₁ x₂ : C _⦋0⦌} (e₁ : C.Edge x₁ b) (e₂ : C.Edge x₂ b)
    (he : e₁.edge = e₂.edge) :
    sieve (HomotopyCategory.homMk e₁) ↔ sieve (HomotopyCategory.homMk e₂) := by
  have hx : x₁ = x₂ := by
    rw [← e₁.src_eq, ← e₂.src_eq, he]
  subst hx
  have hEdge : e₁ = e₂ := by
    cases e₁; cases e₂; cases he; rfl
  rw [hEdge]

/-- The sieve `S` on `1 ∈ Δ[1]` is nonempty: it contains the arrow `u : 0 ⟶ 1`. -/
example : S.obj (HomotopyCategory.mk (overcategoryVertex u)) := by
  refine (sieveEquivObjectSieve_apply_obj b sieve _).2 ?_
  exact (sieve_iff_of_edge_eq (overVertexEdgeStruct b (overcategoryVertex u)) u
    (overVertexEdgeStruct_overcategoryVertex u)).2 u_mem_sieve

/-- The sieve `S` on `1 ∈ Δ[1]` is strictly proper: it does not contain `id_1`. -/
example : ¬ S.obj (HomotopyCategory.mk (overcategoryVertex (Edge.id b))) := by
  intro hmem
  have h1 := (sieveEquivObjectSieve_apply_obj b sieve _).1 hmem
  have h2 := (sieve_iff_of_edge_eq (overVertexEdgeStruct b (overcategoryVertex (Edge.id b)))
    (Edge.id b) (overVertexEdgeStruct_overcategoryVertex (Edge.id b))).1 h1
  rw [HomotopyCategory.homMk_id] at h2
  exact id_not_mem_sieve h2

/-- The concrete nonconstant presheaf `F : Δ[1]ᵒᵖ ⟶ spaces` with `F(1) = ∅` and `F(0) = *`. -/
private def edgeCell : (nerve (Type 0)) _⦋1⦌ :=
  ComposableArrows.mk₁ (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit))

private def F_diag : (SSet.uliftFunctor.{1, 0}).obj C.op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1, 0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
    (uliftStdIso.{0, 1} ⦋1⦌).hom ≫
    SSet.yonedaEquiv.symm edgeCell ≫ discreteSpaces.{0}

private def F : (presheaves C) _⦋0⦌ :=
  (presheaves.vertexEquiv C).symm F_diag

private theorem eval_F_a :
    (presheaves.evaluation a).app (op ⦋0⦌) F = spaces.ofKan (discreteKan PUnit) := by
  rw [presheaves.evaluation_vertex, F, Equiv.apply_symm_apply]
  have h0 : ((SSet.uliftFunctor.{1, 0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
      (uliftStdIso.{0, 1} ⦋1⦌).hom).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm a)) =
      stdSimplex.obj₀Equiv.symm 1 := by
    ext i; fin_cases i; rfl
  have h1 : (SSet.yonedaEquiv.symm edgeCell).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm PUnit := by
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm edgeCell) =
        (nerve (Type 0)).δ (0 : Fin 2) edgeCell :=
      congrArg SSet.yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm edgeCell (0 : Fin 2)) |>.trans
        (Equiv.apply_symm_apply _ _)
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h2
    exact h2.trans (ComposableArrows.ext₀ rfl)
  change discreteSpaces.{0}.app (op ⦋0⦌)
    ((SSet.yonedaEquiv.symm edgeCell).app (op ⦋0⦌)
      (((SSet.uliftFunctor.{1, 0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
        (uliftStdIso.{0, 1} ⦋1⦌).hom).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm a)))) = _
  rw [h0, h1]
  exact discreteSpaces_vertex PUnit

private theorem eval_F_b :
    (presheaves.evaluation b).app (op ⦋0⦌) F = spaces.ofKan (discreteKan PEmpty) := by
  rw [presheaves.evaluation_vertex, F, Equiv.apply_symm_apply]
  have h0 : ((SSet.uliftFunctor.{1, 0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
      (uliftStdIso.{0, 1} ⦋1⦌).hom).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm b)) =
      stdSimplex.obj₀Equiv.symm 0 := by
    ext i; fin_cases i; rfl
  have h1 : (SSet.yonedaEquiv.symm edgeCell).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm PEmpty := by
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edgeCell) =
        (nerve (Type 0)).δ (1 : Fin 2) edgeCell :=
      congrArg SSet.yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm edgeCell (1 : Fin 2)) |>.trans
        (Equiv.apply_symm_apply _ _)
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h2
    exact h2.trans (ComposableArrows.ext₀ rfl)
  change discreteSpaces.{0}.app (op ⦋0⦌)
    ((SSet.yonedaEquiv.symm edgeCell).app (op ⦋0⦌)
      (((SSet.uliftFunctor.{1, 0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
        (uliftStdIso.{0, 1} ⦋1⦌).hom).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm b)))) = _
  rw [h0, h1]
  exact discreteSpaces_vertex PEmpty

/-- `F` is genuinely nonconstant: `F(0) = * ≠ ∅ = F(1)`. -/
example : (presheaves.evaluation a).app (op ⦋0⦌) F ≠ (presheaves.evaluation b).app (op ⦋0⦌) F := by
  rw [eval_F_a, eval_F_b]
  intro h
  have h1 := congrArg (fun X : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv X).obj.obj (op ⦋0⦌)) h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at h1
  change PUnit = PEmpty at h1
  exact PEmpty.elim (cast h1 PUnit.unit)

/-- Commutativity of the left and right squares and outer rectangle, plus the middle vertical
equivalence `F₀(id_1) ≃ lim_{D ∈ S} F₀(D)`, on this concrete nonconstant presheaf and proper
covering sieve. -/
example :
    ((SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id b)))).map
        (restrictToSieveLimit J S trivial F) ≫
      HomotopyCategory.homMk (overSieveLimitComparisonAt b S (sieveLimitPresheaf J S trivial F)) =
      HomotopyCategory.homMk (overSieveLimitComparisonAt b S
          ((restrict (simplicialOvercategoryProjection
            (SSet.const b : (Δ[0] : SSet.{0}) ⟶ C))).app (op ⦋0⦌) F)) ≫
        (SSet.mapHomotopyCategory (overSieveLimitFunctor b S)).map
          (restrictToSieveLimit J S trivial F)) ∧
    ((SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id b)))).map
        (HomotopyCategory.homMk (sieveLimitToPlus J S trivial F)) ≫
      HomotopyCategory.homMk (overSieveLimitComparisonAt b S
          ((restrict (simplicialOvercategoryProjection
            (SSet.const b : (Δ[0] : SSet.{0}) ⟶ C))).app
            (op ⦋0⦌) ((CoveringSievePlus.plus J).app (op ⦋0⦌) F))) =
      HomotopyCategory.homMk (overSieveLimitComparisonAt b S (sieveLimitPresheaf J S trivial F)) ≫
        (SSet.mapHomotopyCategory (overSieveLimitFunctor b S)).map
          (HomotopyCategory.homMk (sieveLimitToPlus J S trivial F))) ∧
    IsIso (HomotopyCategory.homMk
      (overSieveLimitComparisonAt b S (sieveLimitPresheaf J S trivial F))) ∧
    IsLimitDiagram (overSieveValueCone b S (sieveLimitPresheafOfSieve S F)) :=
  ⟨sieveLimitDiagram_leftSquare J S trivial F,
   sieveLimitDiagram_rightSquare J S trivial F,
   isIso_overSieveLimitComparisonAt_sieveLimitPresheaf J S trivial F,
   isLimitDiagram_overSieveValueCone_sieveLimitPresheafOfSieve S F⟩

end

end HigherToposTheory.Examples.SieveLimitDiagram
