module

public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks

/-!
# HTT Lemma 5.4.5.7 for `IsKappaCompactObject`

`CompactObjectsHomotopyPullbacks` proves HTT Lemma 5.4.5.7 for the space-valued
compactness test `IsSmallKappaCompact`. This file restates it for the Book's
`HasSmallKappaFilteredColimits` and `IsKappaCompactObject`, on vertices.

Only `X` and `Y'` are assumed to admit small `κ`-filtered colimits, as in HTT.
The base `Y` need not admit them, and `IsKappaCompactObject` includes that
existence. So the hypothesis on the common image in `Y` keeps the
space-valued test, which needs no colimits in `Y`.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

/-- **HTT Lemma 5.4.5.7**, for `IsKappaCompactObject`. In a Joyal homotopy
Cartesian square whose two legs into the base preserve small `κ`-filtered
colimits, the apex admits small `κ`-filtered colimits when the two legs'
sources do. A vertex of the apex is `κ`-compact if its two projections are
`κ`-compact and their common image in the base passes the space-valued test. -/
theorem IsJoyalHomotopyCartesian.hasSmallKappaFilteredColimits_and_isKappaCompactObject
    {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {κ : Cardinal.{v}} (h : IsJoyalHomotopyCartesian a b p q) (hκ : κ.IsRegular)
    (hA : HasSmallKappaFilteredColimits.{u, v, shape} A κ)
    (hB : HasSmallKappaFilteredColimits.{u, v, shape} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u, v, shape} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u, v, shape} q κ) :
    HasSmallKappaFilteredColimits.{u, v, shape} P κ ∧
      ∀ x : P _⦋0⦌,
        IsKappaCompactObject.{u, v, shape} κ (a.app _ x) →
        IsKappaCompactObject.{u, v, shape} κ (b.app _ x) →
        IsSmallKappaCompact.{u, v, shape} (SSet.yonedaEquiv.symm (q.app _ (b.app _ x))) κ →
        IsKappaCompactObject.{u, v, shape} κ x := by
  obtain ⟨hP, hcpt⟩ := h.smallKappaFilteredColimits_and_compactObjects hκ
    ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).1 hA)
    ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).1 hB) hp hq
  have hP' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hP
  refine ⟨hP', fun x hxA hxB hxS ↦ ?_⟩
  let y : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm x
  have hy : SSet.yonedaEquiv y = x := SSet.yonedaEquiv.apply_symm_apply x
  have hyA : SSet.yonedaEquiv (y ≫ a) = a.app _ x := by rw [SSet.yonedaEquiv_comp, hy]
  have hyB : SSet.yonedaEquiv (y ≫ b) = b.app _ x := by rw [SSet.yonedaEquiv_comp, hy]
  have hyS : (y ≫ b) ≫ q = SSet.yonedaEquiv.symm (q.app _ (b.app _ x)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hyB]
  rw [← hy]
  refine (isSmallKappaCompact_iff_isKappaCompactObject hP' y).1 (hcpt y ?_ ?_ ?_)
  · exact (isSmallKappaCompact_iff_isKappaCompactObject hA (y ≫ a)).2 (hyA ▸ hxA)
  · exact (isSmallKappaCompact_iff_isKappaCompactObject hB (y ≫ b)).2 (hyB ▸ hxB)
  · rw [hyS]; exact hxS

end HigherToposTheory
