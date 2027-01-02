module

public import HigherToposTheory.Chapter1.ReedyCategory

/-!
# The strict Reedy order

[HTT Remark A.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853)
uses the transitive closure of the Reedy relation to select minimal objects.
The strict part is the relation of being joined by a nonempty chain of strict Reedy
steps. Adjoining equality gives the transitive closure of the original reflexive relation.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v

variable {J : Type u} [Category.{v} J]

/-- The strict Reedy order consists of nonempty chains of forward right and backward left steps. -/
abbrev reedyStrictClosure (left right : MorphismProperty J) : J → J → Prop :=
  Relation.TransGen (reedyStep left right)

/-- The strict Reedy closure is transitive. -/
theorem reedyStrictClosure_trans {left right : MorphismProperty J} {X Y Z : J}
    (hXY : reedyStrictClosure left right X Y) (hYZ : reedyStrictClosure left right Y Z) :
    reedyStrictClosure left right X Z :=
  hXY.trans hYZ

variable {left right : MorphismProperty J}

/-- Well-foundedness of the strict step passes to its transitive closure. -/
theorem wellFounded_reedyStrictClosure (h : WellFounded (reedyStep left right)) :
    WellFounded (reedyStrictClosure left right) :=
  h.transGen

/-- No object lies strictly below itself in the Reedy order. -/
theorem reedyStrictClosure_irrefl (h : WellFounded (reedyStep left right)) (X : J) :
    ¬ reedyStrictClosure left right X X :=
  (wellFounded_reedyStrictClosure h).irrefl.irrefl X

/-- Every nonempty set of Reedy objects has an element with no strict predecessor in the set. -/
theorem exists_reedyStrictClosure_minimal (h : WellFounded (reedyStep left right))
    {S : Set J} (hS : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, ¬ reedyStrictClosure left right Y X :=
  (wellFounded_reedyStrictClosure h).has_min S hS

section OriginalRelation

variable {left right : MorphismProperty J}

/-- The original relation before taking the transitive closure allows a forward
right map or a backward left map, including identities. -/
def reedyOneStepRelation (left right : MorphismProperty J) (X Y : J) : Prop :=
  (∃ f : X ⟶ Y, right f) ∨ ∃ g : Y ⟶ X, left g

/-- The identity in the right class gives the reflexive part of the relation. -/
theorem reedyOneStepRelation_refl (hF : IsOrthogonalFactorizationSystem left right) (X : J) :
    reedyOneStepRelation left right X X := by
  refine Or.inl ⟨𝟙 X, (hF.right_iff _).2 ?_⟩
  intro A B i _
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  exact ⟨g, ⟨by simpa using sq.w.symm, by simp⟩, fun d hd ↦ by simpa using hd.2⟩

/-- A comparison in the original relation has equal endpoints or is a strict step. -/
theorem reedyOneStepRelation_iff (hF : IsOrthogonalFactorizationSystem left right) {X Y : J} :
    reedyOneStepRelation left right X Y ↔ X = Y ∨ reedyStep left right X Y := by
  constructor
  · intro h
    by_cases he : X = Y
    · exact Or.inl he
    · exact Or.inr (reedyStep_iff.2 ⟨he, h⟩)
  · rintro (rfl | h)
    · exact reedyOneStepRelation_refl hF X
    · exact (reedyStep_iff.1 h).2

/-- The transitive closure of the original relation is equality or a chain
of strict steps. -/
theorem transGen_reedyOneStepRelation_iff (hF : IsOrthogonalFactorizationSystem left right)
    {X Y : J} : Relation.TransGen (reedyOneStepRelation left right) X Y ↔
      X = Y ∨ reedyStrictClosure left right X Y := by
  have hr : reedyOneStepRelation left right = Relation.ReflGen (reedyStep left right) := by
    funext a b
    apply propext
    simp only [reedyOneStepRelation_iff hF, Relation.reflGen_iff, eq_comm]
  rw [hr, Relation.transGen_reflGen, Relation.reflTransGen_iff_eq_or_transGen]
  exact or_congr eq_comm Iff.rfl

/-- HTT Remark A.2.9.2. The weak order is the transitive closure of the original
one-step relation. Its strict part is the closure of the original strict step. -/
@[expose, instance_reducible] def reedyObjectOrder (hF : IsOrthogonalFactorizationSystem left right)
    (hWF : WellFounded (reedyStep left right)) : PartialOrder J where
  le := Relation.TransGen (reedyOneStepRelation left right)
  lt := reedyStrictClosure left right
  le_refl X := .single (reedyOneStepRelation_refl hF X)
  le_trans _ _ _ h k := h.trans k
  le_antisymm X Y h k := by
    rcases (transGen_reedyOneStepRelation_iff hF).1 h with e | h
    · exact e
    · rcases (transGen_reedyOneStepRelation_iff hF).1 k with e | k
      · exact e.symm
      · exact (reedyStrictClosure_irrefl hWF X (h.trans k)).elim
  lt_iff_le_not_ge X Y := by
    constructor
    · intro h
      refine ⟨(transGen_reedyOneStepRelation_iff hF).2 (Or.inr h), ?_⟩
      intro k
      rcases (transGen_reedyOneStepRelation_iff hF).1 k with rfl | k
      · exact reedyStrictClosure_irrefl hWF _ h
      · exact reedyStrictClosure_irrefl hWF X (h.trans k)
    · rintro ⟨h, hn⟩
      rcases (transGen_reedyOneStepRelation_iff hF).1 h with rfl | h
      · exact (hn (.single (reedyOneStepRelation_refl hF _))).elim
      · exact h

/-- The strict part of the original Reedy object order is well-founded. -/
theorem reedyObjectOrder_wellFounded (hF : IsOrthogonalFactorizationSystem left right)
    (hWF : WellFounded (reedyStep left right)) :
    WellFounded (@LT.lt J (reedyObjectOrder hF hWF).toLT) :=
  wellFounded_reedyStrictClosure hWF

/-- Every nonempty set has a minimal object for the original Reedy order. -/
theorem exists_reedyObjectOrder_minimal (hF : IsOrthogonalFactorizationSystem left right)
    (hWF : WellFounded (reedyStep left right)) {S : Set J} (hS : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, @LE.le J (reedyObjectOrder hF hWF).toLE Y X → Y = X := by
  obtain ⟨X, hX, hmin⟩ := exists_reedyStrictClosure_minimal hWF hS
  refine ⟨X, hX, fun Y hY h ↦ ?_⟩
  exact ((transGen_reedyOneStepRelation_iff hF).1 h).elim id (fun hs ↦ (hmin Y hY hs).elim)

end OriginalRelation

namespace ReedyCategory

/-- The original one-step relation for the distinguished classes of a Reedy structure. -/
abbrev oneStepRelation (R : ReedyCategory J) : J → J → Prop :=
  reedyOneStepRelation R.left R.right

theorem oneStepRelation_refl (R : ReedyCategory J) (X : J) : R.oneStepRelation X X :=
  reedyOneStepRelation_refl R.factorizationSystem X

theorem oneStepRelation_iff (R : ReedyCategory J) {X Y : J} :
    R.oneStepRelation X Y ↔ X = Y ∨ reedyStep R.left R.right X Y :=
  reedyOneStepRelation_iff R.factorizationSystem

theorem transGen_oneStepRelation_iff (R : ReedyCategory J) {X Y : J} :
    Relation.TransGen R.oneStepRelation X Y ↔ X = Y ∨ reedyStrictClosure R.left R.right X Y :=
  transGen_reedyOneStepRelation_iff R.factorizationSystem

/-- The original object order for the distinguished classes of a Reedy structure. -/
abbrev objectOrder (R : ReedyCategory J) : PartialOrder J :=
  reedyObjectOrder R.factorizationSystem R.wellFounded_step

theorem objectOrder_wellFounded (R : ReedyCategory J) :
    WellFounded (@LT.lt J R.objectOrder.toLT) :=
  reedyObjectOrder_wellFounded R.factorizationSystem R.wellFounded_step

theorem exists_objectOrder_minimal (R : ReedyCategory J) {S : Set J} (hS : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, @LE.le J R.objectOrder.toLE Y X → Y = X :=
  exists_reedyObjectOrder_minimal R.factorizationSystem R.wellFounded_step hS

end ReedyCategory

end HigherToposTheory
