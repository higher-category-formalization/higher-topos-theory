module

public import HigherToposTheory.Chapter7.WielandExchangeEndpoint
public import HigherToposTheory.Chapter7.WielandWalkTranspose

/-!
# Conjugation of the embedded shuffles

Conjugation interchanges the two coordinates before inclusion, so the
transpose formula for walks also applies in the symmetric group.
-/

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange

private theorem inclusion_swap :
    inclusion ≫ conjMap = nerveMap (Codiscrete.functorOfFun Prod.swap) ≫ inclusion := by
  ext n x : 4
  apply Codiscrete.equivFun.injective
  funext i
  exact embed_swap (Codiscrete.equivFun x i)

/-- Conjugating the embedded shuffle exchanges its horizontal and vertical step counts. -/
public theorem image_swap (n p : ℕ) (hp : p ≤ n) :
    image n p ≫ (N conjMap).f n = image n (n - p) := by
  have h : normalizedChainComplexMap inclusion R ≫ N conjMap =
      normalizedChainComplexMap (nerveMap (Codiscrete.functorOfFun Prod.swap)) R ≫
        normalizedChainComplexMap inclusion R := by
    let F := normalizedChainComplexFunctorObj R
    exact (F.map_comp inclusion conjMap).symm.trans
      ((congrArg F.map inclusion_swap).trans (F.map_comp _ _))
  have hn := HomologicalComplex.congr_hom h n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hn
  unfold image
  rw [Category.assoc, hn, ← Category.assoc, Walk.shuffle_transpose n p 0 hp]
  rfl

end HigherToposTheory.WielandTower.Exchange
