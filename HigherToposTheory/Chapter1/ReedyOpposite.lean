module

public import HigherToposTheory.Chapter1.ReedyCategory

/-!
# The opposite of a Reedy category

[HTT Example A.2.9.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853)
swaps the two factorization classes on the opposite category. The strict step has the
same direction on objects because the forward and backward classes are exchanged.
-/

public section

namespace HigherToposTheory

open CategoryTheory Opposite

universe u v

variable {J : Type u} [Category.{v} J]

/-- A square in the opposite category has a unique diagonal exactly when its reversed square
has a unique diagonal. The two diagonal equations are exchanged under `unop`. -/
theorem hasUniqueLiftingProperty_unop_iff {A B X Y : Jᵒᵖ} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔ HasUniqueLiftingProperty p.unop i.unop := by
  simp only [hasUniqueLiftingProperty_iff]
  have diagonal_iff {f : A ⟶ X} {g : B ⟶ Y} :
      (∃! d : B ⟶ X, i ≫ d = f ∧ d ≫ p = g) ↔
        ∃! d : X.unop ⟶ B.unop, p.unop ≫ d = g.unop ∧ d ≫ i.unop = f.unop := by
    refine (CategoryTheory.opEquiv B X).existsUnique_congr fun d ↦ ?_
    change (i ≫ d = f ∧ d ≫ p = g) ↔
      (p.unop ≫ d.unop = g.unop ∧ d.unop ≫ i.unop = f.unop)
    simp only [← unop_comp, Quiver.Hom.unop_inj.eq_iff, and_comm]
  exact ⟨fun h _ _ sq ↦ diagonal_iff.1 (h sq.op),
    fun h _ _ sq ↦ diagonal_iff.2 (h sq.unop)⟩

/-- The opposite factorization system reverses each factor and exchanges the two classes. -/
theorem IsOrthogonalFactorizationSystem.op {left right : MorphismProperty J}
    (h : IsOrthogonalFactorizationSystem left right) :
    IsOrthogonalFactorizationSystem right.op left.op where
  hasFactorization := by
    let := h.hasFactorization
    infer_instance
  left_iff i := by
    constructor
    · intro hi X Y p hp
      exact (hasUniqueLiftingProperty_unop_iff i p).2 ((h.right_iff _).1 hi _ hp)
    · intro H
      apply (h.right_iff i.unop).2
      intro X Y p hp
      exact (hasUniqueLiftingProperty_unop_iff i p.op).1 (H p.op hp)
  right_iff p := by
    constructor
    · intro hp X Y i hi
      exact (hasUniqueLiftingProperty_unop_iff i p).2 ((h.left_iff _).1 hp _ hi)
    · intro H
      apply (h.left_iff p.unop).2
      intro X Y i hi
      exact (hasUniqueLiftingProperty_unop_iff i.op p).1 (H i.op hi)

/-- The strict step on the opposite is the pullback of the original step along `unop`. -/
theorem reedyStep_op_iff {left right : MorphismProperty J} {X Y : Jᵒᵖ} :
    reedyStep right.op left.op X Y ↔ reedyStep left right X.unop Y.unop := by
  simp only [reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩
    · exact ⟨fun e ↦ hne (congrArg op e), Or.inr ⟨f.unop, hf⟩⟩
    · exact ⟨fun e ↦ hne (congrArg op e), Or.inl ⟨g.unop, hg⟩⟩
  · rintro ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩
    · exact ⟨fun e ↦ hne (congrArg unop e), Or.inr ⟨f.op, hf⟩⟩
    · exact ⟨fun e ↦ hne (congrArg unop e), Or.inl ⟨g.op, hg⟩⟩

/-- The Reedy structure on `Jᵒᵖ` with the opposite right and left classes, respectively. -/
@[expose, simps]
def ReedyCategory.op (r : ReedyCategory J) : ReedyCategory Jᵒᵖ where
  left := r.right.op
  right := r.left.op
  factorizationSystem := r.factorizationSystem.op
  iso_eqToHom f _ := by
    obtain ⟨e, h⟩ := r.iso_eqToHom f.unop
    refine ⟨congrArg Opposite.op e.symm, ?_⟩
    simpa only [Quiver.Hom.op_unop, eqToHom_op] using congrArg Quiver.Hom.op h
  wellFounded_step := Subrelation.wf (fun h ↦ reedyStep_op_iff.mp h)
    (InvImage.wf unop r.wellFounded_step)

end HigherToposTheory
