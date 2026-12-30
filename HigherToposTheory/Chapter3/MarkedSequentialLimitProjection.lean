module

public import HigherToposTheory.Chapter1.InverseLimitMatching

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category C] (F : ℕᵒᵖ ⥤ C)

/-- The actual map from a successor to its predecessor in an inverse tower. -/
abbrev sequentialPredecessorMap (n : ℕ) : F.obj (op (n + 1)) ⟶ F.obj (op n) :=
  F.map (homOfLE (Nat.le_succ n)).op

private theorem sequentialConeMaps_extend {Y : C}
    (d : ∀ n : ℕ, Y ⟶ F.obj (op n))
    (h : ∀ n : ℕ, d (n + 1) ≫ sequentialPredecessorMap F n = d n) :
    ∀ (m n : ℕ) (e : m ≤ n), d n ≫ F.map (homOfLE e).op = d m := by
  intro m n e
  induction n, e using Nat.le_induction with
  | base => simp
  | succ n e he =>
    have heq : (homOfLE (Nat.le_succ n)).op ≫ (homOfLE e).op =
        (homOfLE (e.trans (Nat.le_succ n))).op := Subsingleton.elim _ _
    rw [← heq, F.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ F.map (homOfLE e).op) (h n)).trans he

variable [HasLimit F]

/-- The map from a sequential inverse limit to its first object lifts
against every map that lifts against all the actual successor maps. -/
theorem hasLiftingProperty_sequentialLimitProjection {A B : C} (i : A ⟶ B)
    (h : ∀ n : ℕ, HasLiftingProperty i (sequentialPredecessorMap F n)) :
    HasLiftingProperty i (limit.π F (op 0)) := by
  refine ⟨fun {u v} s ↦ ?_⟩
  let D (n : ℕ) := {f : B ⟶ F.obj (op n) // i ≫ f = u ≫ limit.π F (op n)}
  have hn (n : ℕ) (f : D n) :
      ∃ g : D (n + 1), g.val ≫ sequentialPredecessorMap F n = f.val := by
    have sq : CommSq (u ≫ limit.π F (op (n + 1))) i (sequentialPredecessorMap F n) f.val := by
      constructor
      rw [Category.assoc, limit.w]
      exact f.property.symm
    obtain ⟨g⟩ := ((h n).sq_hasLift sq).exists_lift
    exact ⟨⟨g.l, g.fac_left⟩, g.fac_right⟩
  let d : ∀ n : ℕ, D n := Nat.rec ⟨v, s.w.symm⟩ (fun n f ↦ (hn n f).choose)
  have hd (n : ℕ) : (d (n + 1)).val ≫ sequentialPredecessorMap F n = (d n).val :=
    (hn n (d n)).choose_spec
  let c : Cone F :=
    ⟨B, { app := fun n ↦ (d n.unop).val
          naturality := fun {x y} f ↦ by
            change 𝟙 B ≫ (d y.unop).val = (d x.unop).val ≫ F.map f
            rw [Category.id_comp]
            have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
            rw [hf]
            exact (sequentialConeMaps_extend F (fun n ↦ (d n).val) hd y.unop x.unop
              (leOfHom f.unop)).symm }⟩
  refine CommSq.HasLift.mk' ⟨limit.lift F c, ?_, ?_⟩
  · apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.lift_π]
    exact (d n.unop).property
  · rw [limit.lift_π]
    rfl

/-- A sequential tower of trivial fibrations has a trivial-fibration
projection from its exact inverse limit to the first object. -/
theorem trivialFibration_sequentialLimitProjection [ModelCategory C]
    (h : ∀ n : ℕ, trivialFibrations C (sequentialPredecessorMap F n)) :
    trivialFibrations C (limit.π F (op 0)) := by
  rw [← cofibrations_rlp]
  intro A B i hi
  apply hasLiftingProperty_sequentialLimitProjection F i
  intro n
  rw [← cofibrations_rlp] at h
  exact h n i hi

end
end HigherToposTheory
