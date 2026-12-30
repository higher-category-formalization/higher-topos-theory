module
public import HigherToposTheory.Chapter7.OrderComparisonProjection
public import Mathlib.Order.CountableDenseLinearOrder

/-! Specialize the finite-profile projection theorem using Mathlib's existing finite
strict-interpolation theorem. No hypothesis of countability is required. -/
@[expose] public section
open Set
open HigherToposTheory.OrderComparisonFrontiers
namespace HigherToposTheory.OrderComparisonProjection
variable {I M : Type*} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]

theorem dlo_gap : GapRealization M := Order.exists_between_finsets

theorem orderCut_project {s : Set (Option I → M)} (hs : OrderCut (Option I) M s) :
    OrderCut I M (project s) := orderCut_project_of_gap dlo_gap hs

theorem PureFormula.toOrderCut_of_dlo {s : Set (I → M)} (hs : PureFormula M I s) :
    OrderCut I M s := hs.toOrderCut dlo_gap

theorem PureFormula.relative_rank_drop_of_dlo [Fintype I] [TopologicalSpace M] [OrderTopology M]
    {s : Set (I → M)} (hs : PureFormula M I s) (k : Set (I → M)) (hk : rank k ≠ 0) :
    rank (Subtype.val '' frontier ((Subtype.val : k → (I → M)) ⁻¹' s)) < rank k :=
  hs.relative_rank_drop dlo_gap k hk

end HigherToposTheory.OrderComparisonProjection
