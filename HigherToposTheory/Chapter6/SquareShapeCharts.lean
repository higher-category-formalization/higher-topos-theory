module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# Two charts of the square shape

The square shape `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ ⊗ Δ¹` has two models in the Book: `horn22LeftConeIsoSquare`, used by
`IsPullbackSquare` (HTT §4.4.2), and `cospanConeProductIso`, used by `arrowCoherentSquare` for the
squares of `Fun(Δ¹, C)`. `horn22LeftConeIsoSquare_hom_eq` shows that they differ by the swap of
the two coordinates. The module also names the vertices `(i, j)` of `Δ¹ ⊗ Δ¹`
(`squareShapeVertex`); `Chapter4/StrictKanPullbacks` uses them under the name `squareTensorVertex`.

It imports only `Chapter4/PushoutPasting` and `Chapter6/ArrowPullbacks`, so modules that need the
comparison need not import `Chapter6/SquareShapeComparison`, which re-exports it.

The private Book declarations `nerve_poset_join_hom_ext`, `nerveJoinIso_inl'`, `nerveJoinIso_inr'`,
`stdZeroIsoNerveDiscretePUnit` and `joinCospanNerveIsoSquare` of `Chapter4/PushoutPasting`, and the
triangle lemmas of `Chapter6/ArrowPullbacks`, are reused through `import all`. The formulas for
`horn22LeftConeIsoSquare` on the two parts of the join follow the computation in the proof of
`isPullbackSquare_iff_isPushoutSquare_op` there. They stay private; `Chapter6/SquareShapeComparison`
and `Chapter6/CechShiftedSquares` use them through `import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The vertex `(i, j)` of `Δ¹ ⊗ Δ¹`. -/
@[expose] def squareShapeVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

private theorem simplicialJoinInr_horn22LeftConeIsoSquare :
    simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']

private theorem simplicialJoinInl_horn22LeftConeIsoSquare :
    simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫
        nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']

@[reassoc]
private theorem simplicialJoinInl_cospanConeProductIso :
    simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        cospanConeProductIso.hom =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ squareTriangle 0 := by
  rw [← cospanConeProductIso_triangleZero, ← Category.assoc]
  congr 1
  unfold LeanFormalizations.Quasicategories.cospanConeTriangle
  change _ = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 _) _).trans
    (Category.id_comp _)).symm

/-- The two models of the square shape `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ ⊗ Δ¹` differ by the swap of the two
coordinates: `horn22LeftConeIsoSquare` sends `0 ↦ (1, 0)`, while `cospanConeProductIso`, used by
`arrowCoherentSquare`, sends `0 ↦ (0, 1)`. -/
theorem horn22LeftConeIsoSquare_hom_eq :
    horn22LeftConeIsoSquare.{u}.hom =
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) x) simplicialJoinInl_horn22LeftConeIsoSquare.{u}
    have h2 := congrArg (fun f ↦ (f ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      squareIsoNerve.hom).app (op ⦋0⦌) x) simplicialJoinInl_cospanConeProductIso.{u}
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ComposableArrows.ext₀ ?_
    refine Eq.trans (b := (⟨((0 : Fin 2), (0 : Fin 2))⟩ : SquarePoset.{u})) ?_ ?_
    · rfl
    · have hc : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ squareTriangle.{u} 0 ≫
          (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = SSet.const (squareShapeVertex 0 0) := by
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl
      have hc' := congrArg (fun f ↦ ((f ≫ squareIsoNerve.hom).app (op ⦋0⦌) x).obj 0) hc
      simp only [Category.assoc] at hc'
      exact hc'.symm
  · intro y
    obtain ⟨y, hy⟩ := y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩)
      simplicialJoinInr_horn22LeftConeIsoSquare.{u}
    refine h1.trans ?_
    -- the horn vertex as a vertex of one of the two edges of the horn
    have hedge : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ (horn 2 (2 : Fin 3) : SSet.{u})) (j : Fin 2)
        (hj : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = ⟨stdSimplex.obj₀Equiv.symm k, hy⟩)
        (a b : Fin 2)
        (hab : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ leg ≫
          productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
            SSet.const (squareShapeVertex a b))
        (hval : ((horn22IsoNerveCospan.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩).obj 0 =
            ⟨(a, b)⟩),
        ((horn22IsoNerveCospan.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩) =
        (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          (cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
            squareIsoNerve.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩ := by
      intro leg j hj a b hab hval
      refine ComposableArrows.ext₀ (hval.trans ?_)
      have hc' := congrArg (fun f ↦ ((f ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)).obj 0) hab
      simp only [Category.assoc] at hc'
      rw [← hj]
      exact hc'.symm
    fin_cases k
    · exact hedge SSet.horn₂₂.ι₀₂ 0 rfl 1 0 (by
        rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl
    · exact hedge SSet.horn₂₂.ι₁₂ 0 rfl 0 1 (by
        rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl
    · exact hedge SSet.horn₂₂.ι₀₂ 1 rfl 1 1 (by
        rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl

end

end HigherToposTheory
