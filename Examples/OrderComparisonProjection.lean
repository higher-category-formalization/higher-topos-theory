module
import HigherToposTheory.Chapter7.OrderComparisonProjection

open Set
open HigherToposTheory.OrderComparisonFrontiers
open HigherToposTheory.OrderComparisonProjection
namespace OrderComparisonProjectionExamples
variable {M : Type*} [LinearOrder M]

/-- A moving coordinate interval has a witness exactly when its endpoints are strictly ordered. -/
example (gap : GapRealization M) :
    project {y : Option Bool → M | y (some false) < y none ∧ y none < y (some true)} =
      cut (.inl false) (.inl true) := by
  ext x
  constructor
  · rintro ⟨z,hx⟩
    exact lt_trans hx.1 hx.2
  · intro h
    change x false < x true at h
    classical
    obtain ⟨w,hw,hw'⟩ := gap {x false} {x true} (by simpa using h)
    exact ⟨w,hw (x false) (by simp),hw' (x true) (by simp)⟩

/-- A named repeated point has a witness even when the pure-gap branch cannot separate it. -/
example (c : M) :
    project {y : Option Bool → M | y none = y (some false) ∧ y none = c} = {x | x false = c} := by
  ext x
  constructor
  · rintro ⟨z,hx⟩
    exact hx.1.symm.trans hx.2
  · intro h
    exact ⟨c,h.symm,rfl⟩

/-- The gap condition cannot be silently used on a discrete order. -/
example : ¬ GapRealization ℕ := by
  intro h
  obtain ⟨w,hw,hw'⟩ := h {0} {1} (by simp)
  have h0 := hw 0 (by simp)
  have h1 := hw' 1 (by simp)
  omega

/-- Ranks of projected quantified loci are measured in the original ambient coordinates. -/
example [TopologicalSpace M] [OrderTopology M] (gap : GapRealization M)
    {s : Set (Option (Fin 3) → M)} (hs : PureFormula M (Option (Fin 3)) s)
    (k : Set (Fin 3 → M)) (hk : rank k ≠ 0) :
    rank (Subtype.val '' frontier ((Subtype.val : k → (Fin 3 → M)) ⁻¹' project s)) < rank k :=
  hs.existsVar.relative_rank_drop gap k hk
end OrderComparisonProjectionExamples
