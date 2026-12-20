module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Refining an order along lower stages

At a limit in the proof of [HTT A.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=819)
(April 9, 2017, printed pp. 801–802), take the union of the compatible
refinements on the earlier lower stages. The inherited lower stages contain
the full strict predecessor set of each of their vertices.
-/

@[expose] public section

universe i w u

namespace HigherToposTheory

variable {I : Type i} [LinearOrder I] {A : Type w} [PartialOrder A]

/-- Compatible refinements of the orders on a nested lower cover of the original poset. -/
structure LowerStageOrderRefinement (stage : I → Set A) where
  monotone : Monotone stage
  isLower : ∀ j, IsLowerSet (stage j)
  cover : ∀ a, ∃ j, a ∈ stage j
  order : ∀ j, PartialOrder (stage j)
  refines {j} {a b : stage j} : (order j).le a b → a.val ≤ b.val
  compatible {j k} (h : j ≤ k) (a b : stage j) :
    (order j).le a b ↔
      (order k).le ⟨a, monotone h a.2⟩ ⟨b, monotone h b.2⟩

namespace LowerStageOrderRefinement

variable {stage : I → Set A} (R : LowerStageOrderRefinement stage)

/-- The original vertex set equipped below with the assembled refined order. -/
def Vertex (_ : LowerStageOrderRefinement stage) := A

/-- The refined vertices have the same underlying elements as the original poset. -/
def vertexEquiv : R.Vertex ≃ A := Equiv.refl A

/-- The subtype of a stage equipped with its given refined order. -/
def AtStage (_ : LowerStageOrderRefinement stage) (j : I) : Type w := stage j

instance (j : I) : PartialOrder (R.AtStage j) := R.order j

/-- The given stage order has the original stage subtype as its carrier. -/
def stageEquiv (j : I) : R.AtStage j ≃ stage j := Equiv.refl (stage j)

/-- Two original vertices are in the refinement when they have the comparison
in some common stage. -/
def comparable (a b : A) : Prop :=
  ∃ j, ∃ (ha : a ∈ stage j) (hb : b ∈ stage j), (R.order j).le ⟨a, ha⟩ ⟨b, hb⟩

theorem le_of_comparable {a b : A} (h : R.comparable a b) : a ≤ b := by
  obtain ⟨_, _, _, h⟩ := h
  exact R.refines h

theorem comparable_trans {a b c : A} (hab : R.comparable a b)
    (hbc : R.comparable b c) : R.comparable a c := by
  obtain ⟨j, ha, hb, hab⟩ := hab
  obtain ⟨k, hb', hc, hbc⟩ := hbc
  let m := max j k
  have hj : j ≤ m := le_max_left _ _
  have hk : k ≤ m := le_max_right _ _
  refine ⟨m, R.monotone hj ha, R.monotone hk hc, ?_⟩
  exact (R.order m).le_trans _ _ _ ((R.compatible hj ⟨a, ha⟩ ⟨b, hb⟩).1 hab)
    ((R.compatible hk ⟨b, hb'⟩ ⟨c, hc⟩).1 hbc)

instance : PartialOrder R.Vertex where
  le a b := R.comparable (R.vertexEquiv a) (R.vertexEquiv b)
  le_refl a := by
    obtain ⟨j, h⟩ := R.cover (R.vertexEquiv a)
    exact ⟨j, h, h, (R.order j).le_refl _⟩
  le_trans _ _ _ hab hbc := comparable_trans R hab hbc
  le_antisymm _ _ hab hba :=
    R.vertexEquiv.injective (le_antisymm (R.le_of_comparable hab) (R.le_of_comparable hba))

theorem le_iff_comparable (a b : R.Vertex) :
    a ≤ b ↔ R.comparable (R.vertexEquiv a) (R.vertexEquiv b) :=
  Iff.rfl

/-- The identity on the underlying vertices is monotone to the original order. -/
theorem monotone_vertexEquiv : Monotone R.vertexEquiv :=
  fun _ _ h ↦ R.le_of_comparable h

instance instWellFoundedLTVertex [WellFoundedLT A] : WellFoundedLT R.Vertex :=
  Subrelation.wf (fun {a b} (hab : a < b) ↦
    lt_of_le_of_ne (R.monotone_vertexEquiv hab.le)
      (fun heq ↦ (ne_of_lt hab) (R.vertexEquiv.injective heq)))
    (InvImage.wf R.vertexEquiv wellFounded_lt)

/-- Restricting the assembled relation to any stage recovers its given relation. -/
theorem comparable_iff_stage {j : I} (a b : stage j) :
    R.comparable a.val b.val ↔ (R.order j).le a b := by
  constructor
  · rintro ⟨k, ha, hb, h⟩
    rcases le_total k j with hkj | hjk
    · exact (R.compatible hkj ⟨a, ha⟩ ⟨b, hb⟩).1 h
    · exact (R.compatible hjk a b).2 h
  · intro h
    exact ⟨j, a.2, b.2, h⟩

/-- The same lower stage, in the global refinement. -/
def refinedStage (j : I) : Set R.Vertex :=
  {a | R.vertexEquiv a ∈ stage j}

theorem isLower_refinedStage (j : I) : IsLowerSet (R.refinedStage j) :=
  fun _ _ hab hb ↦ R.isLower j (R.monotone_vertexEquiv hab) hb

theorem monotone_refinedStage : Monotone R.refinedStage :=
  fun _ _ hij _ ha ↦ R.monotone hij ha

theorem cover_refinedStage (a : R.Vertex) : ∃ j, a ∈ R.refinedStage j :=
  R.cover (R.vertexEquiv a)

/-- The actual identification of the given stage order with the inherited global order. -/
def stageOrderIso (j : I) : R.AtStage j ≃o R.refinedStage j where
  toFun a := ⟨R.vertexEquiv.symm (R.stageEquiv j a).val, (R.stageEquiv j a).2⟩
  invFun a := (R.stageEquiv j).symm ⟨R.vertexEquiv a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    exact R.comparable_iff_stage (R.stageEquiv j a) (R.stageEquiv j b)

/-- The order comparison acts by the identity on original vertices. -/
theorem vertexEquiv_stageOrderIso (j : I) (a : R.AtStage j) :
    R.vertexEquiv (R.stageOrderIso j a).val = (R.stageEquiv j a).val :=
  rfl

/-- A strict predecessor of a retained vertex is already in its stage. This is
the identity on original vertices and preserves their refined comparisons. -/
def predecessorOrderIso (j : I) (a : R.AtStage j) :
    Set.Iio a ≃o Set.Iio (R.stageOrderIso j a).val where
  toFun b := ⟨(R.stageOrderIso j b.1).val, (R.stageOrderIso j).strictMono b.2⟩
  invFun b :=
    let b' : R.refinedStage j :=
      ⟨b.1, R.isLower_refinedStage j b.2.le (R.stageOrderIso j a).2⟩
    ⟨(R.stageOrderIso j).symm b', by
      have h : b' < R.stageOrderIso j a := b.2
      change (R.stageOrderIso j).symm b' < a
      simpa only [OrderIso.symm_apply_apply] using (R.stageOrderIso j).symm.strictMono h⟩
  left_inv b := Subtype.ext ((R.stageOrderIso j).symm_apply_apply b.1)
  right_inv b := by
    apply Subtype.ext
    exact congrArg (fun c : R.refinedStage j ↦ c.val) ((R.stageOrderIso j).apply_symm_apply
      ⟨b.1, R.isLower_refinedStage j b.2.le (R.stageOrderIso j a).2⟩)
  map_rel_iff' := by
    intro b c
    change R.stageOrderIso j b.1 ≤ R.stageOrderIso j c.1 ↔ b.1 ≤ c.1
    exact (R.stageOrderIso j).le_iff_le

theorem vertexEquiv_predecessorOrderIso (j : I) (a : R.AtStage j) (b : Set.Iio a) :
    R.vertexEquiv (R.predecessorOrderIso j a b).val = (R.stageEquiv j b.1).val :=
  rfl

/-- A strict predecessor smallness bound is the same in the stage and its refinement. -/
theorem hasCardinalLT_predecessors_iff (j : I) (a : R.AtStage j) (κ : Cardinal.{u}) :
    HasCardinalLT (Set.Iio a) κ ↔ HasCardinalLT (Set.Iio (R.stageOrderIso j a).val) κ :=
  hasCardinalLT_iff_of_equiv (R.predecessorOrderIso j a).toEquiv κ

end LowerStageOrderRefinement

end HigherToposTheory
