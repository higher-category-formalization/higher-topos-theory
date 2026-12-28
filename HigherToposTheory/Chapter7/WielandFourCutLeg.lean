module

public import HigherToposTheory.Chapter7.WielandFourCutFamily
public import HigherToposTheory.Chapter7.WielandFourCutOuterMap
public import HigherToposTheory.Chapter7.WielandFourCutOuterZero

/-!
# Evaluating nested cuts on normalized chains

The extension on ordinary chains kills degenerate generators, so it factors
through normalization. The section used in `fourFamily` then recovers that factor.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis

/-- On every normalized generator, the family gives the nested cut of the simplex. -/
theorem four_leg {n : ℕ} (k s t : ℕ) (hn : k + (s + t) = n) (z x y : ZMod 2)
    (j : ℕ) (m : SimplexCategory) (a : (Δm m) _⦋j⦌) :
    (Δm m).ιNormalizedChainComplex (R := R) a ≫ fourFamily k s t hn z x y m j =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
        (fourCut k s t hn z x y (stdSimplex.objEquiv a))) := by
  let u := fourUniversal k s t hn z x y j
  have eval (b : (Δm m) _⦋j⦌) :
      (Δm m).ιChainComplex b ≫ spread u m =
        ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
          (fourCut k s t hn z x y (stdSimplex.objEquiv b))) := by
    rw [leg]
    apply ModuleCat.hom_ext
    change ((Tmap (stdSimplex.objEquiv b)).f (n + j)).hom.comp
      (LinearMap.toSpanSingleton (ZMod 2) _ (fourCut k s t hn z x y (𝟙 ⦋j⦌))) = _
    rw [LinearMap.comp_toSpanSingleton, four_map, Category.id_comp]
    rfl
  let v := fun b : (Δm m).nonDegenerate j => (Δm m).ιChainComplex b.val ≫ spread u m
  let c := (Δm m).isColimitCofanNormalizedChainComplex R j
  let g := Cofan.IsColimit.desc c v
  have h : spread u m = ((Δm m).toNormalizedChainComplex R).f j ≫ g := by
    apply chainComplex_hom_ext
    intro b
    rw [← Category.assoc, ιChainComplex_toNormalizedChainComplex_f]
    by_cases hb : b ∈ (Δm m).degenerate j
    · have hβ : ¬ Mono (stdSimplex.objEquiv b) := fun hm =>
        (stdSimplex.mem_nonDegenerate_iff_mono b).mpr hm hb
      rw [eval, four_zero k s t hn z x y _ hβ, LinearMap.toSpanSingleton_zero,
        (Δm m).ιNormalizedChainComplex_eq_zero b hb, zero_comp]
      rfl
    · exact (Cofan.IsColimit.fac c v ⟨b, hb⟩).symm
  rw [← eval a]
  change (Δm m).ιNormalizedChainComplex a ≫
    ((Δm m).fromNormalizedChainComplex R).f j ≫ spread u m = _
  rw [h, ← Category.assoc _ (((Δm m).toNormalizedChainComplex R).f j),
    fromNormalizedChainComplex_f_toNormalizedChainComplex_f, Category.id_comp,
    ← Category.assoc, ιChainComplex_toNormalizedChainComplex_f]

end HigherToposTheory.WielandTower.FourOp.Specialize
