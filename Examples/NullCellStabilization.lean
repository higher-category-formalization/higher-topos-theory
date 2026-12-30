module

import HigherToposTheory.Chapter5.NullCellStabilization

/-!
# Attaching two null 2-simplices to a nontrivial classified edge

Attach `Fin 2` null `2`-simplices at the initial vertex of `Δ[1]` over the classifying
space `BG (Multiplicative ℤ)`, equipped with the nonconstant map sending the `1`-simplex
to the generator `1 ∈ ℤ`. Verify finiteness, split retraction over the target, nontrivial
deck action on the lifted `2`-cells, and that the two attached `2`-cells form distinct
degree-`2` cycles killed by the extended map while the base `1`-simplex remains nontrivial.
-/

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.NullCellStabilization
open scoped Simplicial

namespace HigherToposTheory.NullCellStabilizationExample

private abbrev Deck := Multiplicative ℤ

private noncomputable def v0 : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.const 1 0 (op ⦋0⦌)

private noncomputable def deckGen : SingleObj.star Deck ⟶ SingleObj.star Deck :=
  Multiplicative.ofAdd (1 : ℤ)

private noncomputable def nonconstEdge : (Δ[1] : SSet.{0}) ⟶ BG Deck :=
  yonedaEquiv.symm (ComposableArrows.mk₁ deckGen)

private noncomputable abbrev K' : SSet.{0} :=
  nullCellStabilization (Δ[1] : SSet.{0}) v0 2 (Fin 2)

/-- The stabilized simplicial set `K'` is finite. -/
example : K'.Finite :=
  inferInstance

/-- The inclusion and collapse retraction split over the target `BG Deck`, while `extend`
remains nonconstant on the original `1`-simplex. -/
example :
    inclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫ retraction (Δ[1] : SSet.{0}) v0 2 (Fin 2) =
        𝟙 (Δ[1] : SSet.{0}) ∧
      inclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫
        extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) nonconstEdge = nonconstEdge ∧
      extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) nonconstEdge ≠
        SSet.const (nonconstEdge.app (op ⦋0⦌) v0) := by
  refine ⟨inclusion_comp_retraction _ _ _ _, inclusion_comp_extend _ _ _ _ _, ?_⟩
  intro hconst
  have hEdge := congrArg (fun φ : K' ⟶ BG Deck ↦
    φ.app (op ⦋1⦌) ((inclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2)).app (op ⦋1⦌)
      (RelativeDiskAttachment.topSimplex 1))) hconst
  have hlhs : (extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) nonconstEdge).app (op ⦋1⦌)
      ((inclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2)).app (op ⦋1⦌)
        (RelativeDiskAttachment.topSimplex 1)) =
      nonconstEdge.app (op ⦋1⦌) (RelativeDiskAttachment.topSimplex 1) :=
    congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ BG Deck ↦
      φ.app (op ⦋1⦌) (RelativeDiskAttachment.topSimplex 1))
      (inclusion_comp_extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) nonconstEdge)
  rw [hlhs] at hEdge
  have h1 := congrArg (fun c : ComposableArrows (SingleObj Deck) 1 ↦
    c.map' 0 1 (Nat.zero_le 1) (le_refl 1)) hEdge
  have hgen : (nonconstEdge.app (op ⦋1⦌) (RelativeDiskAttachment.topSimplex 1)).map'
      0 1 (Nat.zero_le 1) (le_refl 1) = Multiplicative.ofAdd (1 : ℤ) := by
    have hy : yonedaEquiv nonconstEdge = ComposableArrows.mk₁ deckGen := by
      unfold nonconstEdge
      exact Equiv.apply_symm_apply _ _
    exact congrArg (fun c : ComposableArrows (SingleObj Deck) 1 ↦
      c.map' 0 1 (Nat.zero_le 1) (le_refl 1)) hy
  rw [hgen] at h1
  have htriv : ((SSet.const (X := K') (nonconstEdge.app (op ⦋0⦌) v0)).app (op ⦋1⦌)
      ((inclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2)).app (op ⦋1⦌)
        (RelativeDiskAttachment.topSimplex 1))).map'
      0 1 (Nat.zero_le 1) (le_refl 1) = (1 : Deck) := rfl
  rw [htriv] at h1
  exact Int.one_ne_zero (congrArg Multiplicative.toAdd h1)

/-- The two attached `2`-cells give distinct lifted cover cells and move nontrivially under
the deck action. -/
example :
    let β' := retraction (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫ nonconstEdge
    let e := liftedCellNewSimplexEquiv (Δ[1] : SSet.{0}) v0 2 (Fin 2) β'
    let g := Multiplicative.ofAdd (1 : ℤ)
    e (0, 1) ≠ e (1, 1) ∧
      (simplicialCover.mulLeft β' g).app (op ⦋2⦌) (e (0, 1)).val.val ≠ (e (0, 1)).val.val := by
  dsimp only
  refine ⟨fun h ↦ by
    have h' := (liftedCellNewSimplexEquiv (Δ[1] : SSet.{0}) v0 2 (Fin 2)
      (retraction (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫ nonconstEdge)).injective h
    exact Fin.zero_ne_one (congrArg Prod.fst h'), ?_⟩
  rw [liftedCellNewSimplex_mulLeft, mul_one]
  intro h
  have h' := congrArg (fun x : _ × Deck ↦ Multiplicative.toAdd x.2) h
  simp only [liftedCellNewSimplexEquiv_val] at h'
  exact Int.one_ne_zero h'

/-- The two attached `2`-cells generate distinct degree-`2` cycles in the free stalk summand of
`C_*(K̃')` and are killed by `extend nonconstEdge` into `C_*(BG Deck)`. -/
example :
    let β := nonconstEdge
    attachedCellChain (Δ[1] : SSet.{0}) v0 2 (Fin 2) β 0 ≠
      attachedCellChain (Δ[1] : SSet.{0}) v0 2 (Fin 2) β 1 ∧
    (coverNormalizedChainComplex (retraction (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫ β)).d 2 1
      (attachedCellChain (Δ[1] : SSet.{0}) v0 2 (Fin 2) β 0) = 0 ∧
    (coverNormalizedChainComplexMap (extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) β) (𝟙 (BG Deck))).f 2
      (coverNormalizedSimplex (extend (Δ[1] : SSet.{0}) v0 2 (Fin 2) β ≫ 𝟙 (BG Deck))
        ((cell (Δ[1] : SSet.{0}) v0 2 (Fin 2) 0).app (op ⦋2⦌)
          (RelativeDiskAttachment.topSimplex 2), (1 : Deck)) 1) = 0 := by
  refine ⟨?_, attachedCellChain_d_eq_zero _ _ 2 _ (by omega) _ 0 1,
    extendMap_attachedCellChain _ _ 2 _ (by omega) nonconstEdge (𝟙 (BG Deck)) 0⟩
  intro h
  have h' := congrArg (coverNormalizedChainComplex_degreeEquiv
    (retraction (Δ[1] : SSet.{0}) v0 2 (Fin 2) ≫ nonconstEdge) 2) h
  rw [coverNormalizedChainComplex_degreeEquiv_attachedCellChain,
    coverNormalizedChainComplex_degreeEquiv_attachedCellChain] at h'
  have hval := congrArg (fun φ : _ →₀ MonoidAlgebra ℤ Deck ↦
    φ (cellNewSimplex (Δ[1] : SSet.{0}) v0 2 (Fin 2) 0).val) h'
  have hne : (cellNewSimplex (Δ[1] : SSet.{0}) v0 2 (Fin 2) 1).val ≠
      (cellNewSimplex (Δ[1] : SSet.{0}) v0 2 (Fin 2) 0).val := by
    intro heq
    have hcell : cellNewSimplexEquiv (Δ[1] : SSet.{0}) v0 2 (Fin 2) 1 =
        cellNewSimplexEquiv (Δ[1] : SSet.{0}) v0 2 (Fin 2) 0 := by
      rw [cellNewSimplexEquiv_apply, cellNewSimplexEquiv_apply]
      exact Subtype.ext heq
    exact Fin.zero_ne_one ((cellNewSimplexEquiv (Δ[1] : SSet.{0}) v0 2 (Fin 2)).injective hcell).symm
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at hval
  exact one_ne_zero hval

/-- In degree `1 ≠ 2`, the inclusion induces an isomorphism on cover homology. -/
example :
    IsIso (homologyMap (coverNormalizedInclusion (Δ[1] : SSet.{0}) v0 2 (Fin 2) nonconstEdge) 1) :=
  isIso_homologyMap_coverNormalizedInclusion _ _ 2 _ nonconstEdge 1 (by omega)

end HigherToposTheory.NullCellStabilizationExample
