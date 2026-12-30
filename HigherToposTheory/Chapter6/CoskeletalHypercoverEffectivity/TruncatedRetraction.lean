module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NerveIndex
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal

/-! The split map on the literal degree truncation in HTT 6.5.3.9. -/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev TruncatedSemiSimplexOpposite (n : ℕ) := (AsSmall.{u} (SemiTruncated n))ᵒᵖ

variable {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X)

/-- The restriction of the original degree-zero-to-diagonal map splits
via the modified indexing square when the zero-row comparison is pointwise
an equivalence. -/
theorem truncatedSplit [X.Quasicategory] (n : ℕ)
    (h : ∀ x, IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk ((liftedOpTrans.{u} (boundaryToZeroRow n)).app x)).map W))) :
    ∃ r : (diagramHo (TruncatedSemiSimplexOpposite.{u} n) W).obj (liftedOp.{u} (truncatedDiagonal n)) ⟶
      (diagramHo (TruncatedSemiSimplexOpposite.{u} n) W).obj (liftedOp.{u} (truncatedZeroRow n)),
      (diagramHo (TruncatedSemiSimplexOpposite.{u} n) W).map
        (liftedOpTrans.{u} (truncatedDiagonalToZeroRow n)) ≫ r = 𝟙 _ := by
  let T := diagramHo (TruncatedSemiSimplexOpposite.{u} n) W
  let a := T.map (liftedOpTrans.{u} (boundaryToDiagonal n))
  let b := T.map (liftedOpTrans.{u} (boundaryToZeroRow n))
  let ψ := T.map (liftedOpTrans.{u} (boundaryDiagonalToZeroRow n))
  let π := T.map (liftedOpTrans.{u} (boundaryZeroRowToDiagonal n))
  let θ := T.map (liftedOpTrans.{u} (truncatedDiagonalToZeroRow n))
  let : IsIso b := isIso_diagramHo_map_of_components W _ h
  have hs : θ ≫ a = b ≫ ψ := by
    simp only [θ, a, b, ψ, ← CategoryTheory.Functor.map_comp]
    congr 1
    apply NatTrans.ext
    funext x
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    exact congrArg (fun t ↦ t.app (AsSmall.down.obj x.unop)) (indexingSquare n)
  have hπ : ψ ≫ π = 𝟙 _ := by
    simp only [ψ, π, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    congr 1
    apply NatTrans.ext
    funext x
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    exact congrArg (fun t ↦ t.app (AsSmall.down.obj x.unop)) (boundarySplit n)
  exact ⟨a ≫ π ≫ inv b, by rw [← Category.assoc, hs, Category.assoc, reassoc_of% hπ,
    IsIso.hom_inv_id]⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
