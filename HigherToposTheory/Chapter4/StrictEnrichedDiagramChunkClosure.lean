/-
The cardinal-indexed stage argument follows Mathlib's
CategoryTheory/Presentable/SharplyLT/Basic.lean (Joël Riou, Apache-2.0).
-/
module

public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.Logic.Small.Set
import Mathlib.Order.TransfiniteIteration
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Small closure under operations of bounded arity

The ordinal construction in HTT Lemma A.3.4.15 adjoins values of chosen
factorizations. A stage needs to contain the support of each input diagram.
The closure argument below separates this cardinal bound from the smallness
of a whole stage.
-/

public section

open CategoryTheory Limits

universe a w

namespace HigherToposTheory

variable {A : Type a} {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular]
  (step : Set A → Set A) (hstep : Monotone step) (hle : ∀ V, V ⊆ step V)
  (hsmall : ∀ (V : Set A), Small.{w} V → Small.{w} (step V))
  (hsupport : ∀ V x, x ∈ step V →
    ∃ T : Set A, T ⊆ V ∧ HasCardinalLT T κ ∧ x ∈ step T)

include hκ hstep hle hsmall hsupport in
/-- Close a small seed under the supplied closure step inside any stable
ambient set. The bound on supports uses a regular cardinal, while the
resulting closed set is small in its universe. -/
theorem exists_small_closed_under_bounded_support {U V : Set A}
    (hVU : V ⊆ U) (hU : step U ⊆ U) [Small.{w} V] :
    ∃ B : Set A, V ⊆ B ∧ B ⊆ U ∧ Small.{w} B ∧ step B ⊆ B := by
  let J := κ.ord.ToType
  have : Nonempty J := Cardinal.nonempty_ord_toType (c := κ) (Cardinal.IsRegular.ne_zero Fact.out)
  let := WellFoundedLT.toOrderBot J
  have : NoMaxOrder J := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let stage : J → Set A := fun j ↦ supTransfiniteIterate step j V
  have hmono : Monotone stage := supTransfiniteIterate_monotone V hle
  have hstage (j : J) : stage j ⊆ U ∧ Small.{w} (stage j) := by
    change supTransfiniteIterate step j V ⊆ U ∧ Small.{w} (supTransfiniteIterate step j V : Set A)
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      simpa [hj.eq_bot] using And.intro hVU (inferInstance : Small.{w} V)
    | succ j hj ih =>
      rw [supTransfiniteIterate_succ]
      exact ⟨(hstep ih.1).trans hU, hsmall _ ih.2⟩
    | isSuccLimit j hj ih =>
      rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
      let (k : Set.Iio j) : Small.{w} (stage k.val) := (ih k.val k.property).2
      exact ⟨Set.iUnion_subset (fun k ↦ (ih k.val k.property).1), inferInstance⟩
  let B := ⋃ j, stage j
  refine ⟨B, ?_, Set.iUnion_subset (fun j ↦ (hstage j).1), ?_, ?_⟩
  · have hbot : stage ⊥ = V := supTransfiniteIterate_bot step V
    exact hbot ▸ Set.subset_iUnion stage ⊥
  · let (j : J) : Small.{w} (stage j) := (hstage j).2
    infer_instance
  · intro x hx
    obtain ⟨T, hTB, hT, hxT⟩ := hsupport B x hx
    have hs (t : T) : ∃ j, t.val ∈ stage j := Set.mem_iUnion.mp (hTB t.property)
    choose j hj using hs
    let m := IsCardinalFiltered.max j hT
    have hm : T ⊆ stage m := fun t ht ↦
      hmono (leOfHom (IsCardinalFiltered.toMax j hT ⟨t, ht⟩)) (hj ⟨t, ht⟩)
    apply Set.mem_iUnion.mpr
    refine ⟨Order.succ m, ?_⟩
    change x ∈ (supTransfiniteIterate step (Order.succ m) V : Set A)
    rw [supTransfiniteIterate_succ]
    exact hstep hm hxT

include hκ hstep hle hsmall hsupport in
/-- The small closed stages inside a stable ambient set form a
`κ`-filtered inclusion poset. -/
theorem isCardinalFiltered_small_closed_subsets {U : Set A} (hU : step U ⊆ U) :
    IsCardinalFiltered { B : Set A // B ⊆ U ∧ Small.{w} B ∧ step B ⊆ B } κ := by
  refine ⟨fun {K} _ F _ ↦ ?_⟩
  let V := ⋃ k, (F.obj k).val
  let (k : K) : Small.{w} (F.obj k).val := (F.obj k).property.2.1
  have hVU : V ⊆ U := Set.iUnion_subset (fun k ↦ (F.obj k).property.1)
  obtain ⟨B, hVB, hBU, hB, hclosed⟩ :=
    exists_small_closed_under_bounded_support step hstep hle hsmall hsupport hVU hU
  exact ⟨{ pt := ⟨B, hBU, hB, hclosed⟩
           ι.app k := homOfLE ((Set.subset_iUnion (fun k ↦ (F.obj k).val) k).trans hVB) }⟩

include hκ hstep hle hsmall hsupport in
/-- Every ambient object lies in a small closed stage, using a singleton seed. -/
theorem iUnion_small_closed_subsets {U : Set A} (hU : step U ⊆ U) :
    (⋃ B : { B : Set A // B ⊆ U ∧ Small.{w} B ∧ step B ⊆ B }, B.val) = U := by
  apply Set.Subset.antisymm (Set.iUnion_subset (fun B ↦ B.property.1))
  intro x hx
  obtain ⟨B, hxB, hBU, hB, hclosed⟩ :=
    exists_small_closed_under_bounded_support step hstep hle hsmall hsupport
      (Set.singleton_subset_iff.mpr hx) hU
  exact Set.mem_iUnion.mpr ⟨⟨B, hBU, hB, hclosed⟩, hxB rfl⟩

end HigherToposTheory
