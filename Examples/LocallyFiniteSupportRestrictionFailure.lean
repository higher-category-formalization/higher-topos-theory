module

import HigherToposTheory.Chapter7.LocallyFiniteSupportRestrictionFailure

/-!
# Counterexample to HTT Lemma 7.1.5.7 (nonempty closed subspace) and HTT Proposition 7.1.5.8 tower limit notation

Witnesses demonstrating:
1. On the discrete two-point space `X = Y = {false, true}` with nonempty closed subspace
   `X₀ = {true}` and `F(W) ≅ Λ[2, 1]`, the restriction map on the **full** slice mapping spaces
   `Map_{Top/Y}(X, |F|_Y) ⟶ Map_{Top/Y}(X₀, |F|_Y)` *is* a Kan fibration, whereas the restriction
   map on the **locally-finite-support** subcomplexes
   `Map⁰_{Top/Y}(X, |F|_Y) ⟶ Map⁰_{Top/Y}(X₀, |F|_Y)` fails the `Λ[2, 1]` lifting test.
2. On a nonconstant sequential direct limit `ℝ = ⋃_n [-n, n]`, the full slice mapping space
   `Map_{Top/ℝ}(ℝ, E)` is strictly isomorphic to the inverse limit
   `lim_n Map_{Top/ℝ}([-n, n], E)`.
3. On the constant closed tower `X_n = *` over a point, `Map⁰_{Top/*}(*, |F|_*)` embeds strictly
   properly into `Map_{Top/*}(*, |F|_*) ≅ lim_n Map_{Top/*}(X_n, |F|_*)`.
-/

open CategoryTheory HomotopicalAlgebra Limits Set SSet TopologicalSpace
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.LocallyFiniteSupportRestrictionFailure
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.LocallyFiniteSupportRestrictionFailure

noncomputable section

/-- Contrast on the discrete two-point space `X = Y = {false, true}` with nonempty closed subspace
`X₀ = {true}`: restriction on full mapping spaces is a Kan fibration, while restriction on `Map⁰`
fails lifting against `Λ[2, 1].ι`. -/
example :
    HomotopicalAlgebra.Fibration
      (sliceMappingPrecomp twoPointSupportData.{0}.obj twoPointClosedInclusion.{0}) ∧
    ¬ HasLiftingProperty Λ[2, 1].ι
      (locallyFiniteMapRestrict twoPointSupportData.{0} twoPointClosedInclusion.{0}) := by
  refine ⟨?_, not_hasLiftingProperty_twoPointClosedInclusion.{0}⟩
  have hDisc : DiscreteTopology (ULift.{0} Bool) :=
    ⟨TopologicalSpace.ext_iff.2 fun U ↦
      ⟨fun _ ↦ trivial, fun _ ↦ isOpen_induced_iff.2 ⟨ULift.down '' U, isOpen_discrete _,
        by ext x; simp⟩⟩⟩
  have hClopen : IsClopen twoPointClosedSubspace.{0} :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact fibration_sliceMappingPrecomp_of_isClopen twoPointOver.{0} twoPointSupportData.{0}.obj
    hClopen

/-- Moving (nonconstant) sequential direct limit witness: on `ℝ = ⋃_n [-n, n]`, the full slice
mapping space over `ℝ` is strictly isomorphic to the inverse limit of the stagewise mapping spaces
over `[-n, n]`. -/
private def closedBallTower : ℕ → Set (TopCat.of ℝ) :=
  fun n ↦ Set.Icc (-(n : ℝ)) (n : ℝ)

private theorem isSequentialDirectLimit_closedBallTower :
    IsSequentialDirectLimit closedBallTower := by
  refine ⟨fun m n hmn x hx ↦ ?_, ?_, fun U ↦ ?_⟩
  · have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, closedBallTower, mem_Icc]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩
  · refine ⟨fun h _ ↦ h.preimage continuous_subtype_val, fun h ↦ ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro x hxU
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    let k := n + 1
    have hxk : x ∈ Set.Ioo (-(k : ℝ)) (k : ℝ) := by
      have hk : (n : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      exact ⟨by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩
    have hSub : Set.Ioo (-(k : ℝ)) (k : ℝ) ⊆ closedBallTower k :=
      fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩
    obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.1 (h k)
    have hxV : x ∈ V := by
      have : (⟨x, hSub hxk⟩ : closedBallTower k) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hxU
      exact this
    filter_upwards [(hVo.inter isOpen_Ioo).mem_nhds ⟨hxV, hxk⟩] with y hy
    have : (⟨y, hSub hy.2⟩ : closedBallTower k) ∈ Subtype.val ⁻¹' U := hVU ▸ hy.1
    exact this

/-- For any space `E` over `ℝ`, `Map_{Top/ℝ}(ℝ, E) ≅ lim_n Map_{Top/ℝ}([-n, n], E)`. -/
example (E : Over (TopCat.of ℝ)) :
    Nonempty (sliceMappingSpace (Over.mk (𝟙 (TopCat.of ℝ))) E ≅
      limit (sliceMappingSpaceTower closedBallTower
        isSequentialDirectLimit_closedBallTower.mono E)) :=
  ⟨sliceMappingSpaceTowerLimitIso isSequentialDirectLimit_closedBallTower E⟩

/-- Constant-tower witness for the notation erratum in HTT Proposition 7.1.5.8:
`Map⁰ ↪ Map ≅ lim_n K(n)` is not an isomorphism of simplicial sets. -/
example :
    ∃ (X : TopCat.{0}) (_ : T2Space X) (_ : ParacompactSpace X)
      (A : ℕ → Set X) (hA : IsSequentialDirectLimit A) (_ : ∀ n, IsClosed (A n))
      (V : Type) (_ : LinearOrder V)
      (D : OrderedSupportData (paracompactOpens X) V),
      (∀ n, A n = Set.univ) ∧
      ¬ IsIso ((locallyFiniteMapSubcomplex D (Over.mk (𝟙 X))).ι ≫
        (sliceMappingSpaceTowerLimitIso hA D.obj).hom) := by
  obtain ⟨X, hT2, hPara, A, hA, hClosed, V, hLO, D, hConst, _, hNotIso⟩ :=
    not_isIso_locallyFiniteMapSubcomplex_ι_constantTower.{0}
  exact ⟨X, hT2, hPara, A, hA, hClosed, V, hLO, D, hConst, hNotIso⟩

end

end HigherToposTheory.Examples.LocallyFiniteSupportRestrictionFailure
