module

public import HigherToposTheory.Chapter7.WielandExchangeGroup
public import HigherToposTheory.Chapter7.WielandWalkTranslate

/-!
# Translation of shuffles in the symmetric group
-/

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange

/-- The inclusion intertwines translation of walks with left multiplication. -/
public theorem inclusion_translate (u : Walk.V) :
    Walk.translate u ≫ inclusion = inclusion ≫ L (embed u) := by
  ext n x : 4
  apply Codiscrete.equivFun.injective
  funext i
  exact embed_add u (Codiscrete.equivFun x i)

/-- The image of a shuffle starting at `v` is the translate of the image starting at zero. -/
public theorem image_translate (n p : ℕ) (v : Walk.V) :
    Walk.shuffle n p v ≫ (normalizedChainComplexMap inclusion R).f n =
      image n p ≫ (N (L (embed v))).f n := by
  have h := congrArg (normalizedChainComplexFunctorObj R).map (inclusion_translate v)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hf := HomologicalComplex.congr_hom h n
  simp only [HomologicalComplex.comp_f, normalizedChainComplexFunctorObj] at hf
  unfold image N
  rw [Category.assoc, ← hf, ← Category.assoc, Walk.shuffle_translate, add_zero]

end HigherToposTheory.WielandTower.Exchange
