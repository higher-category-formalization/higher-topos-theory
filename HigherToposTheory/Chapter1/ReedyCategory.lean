module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.Order.WellFounded

/-!
# Reedy categories

This module formalizes [HTT Definition A.2.9.1](
https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853), using the relation whose steps are
individual forward right maps and backward left maps between
distinct objects.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v

variable {J : Type u} [Category.{v} J]

/-- Every commutative square with `i` on the left and `p` on the right has a unique lift. -/
def HasUniqueLiftingProperty {A B X Y : J} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ ⦃f : A ⟶ X⦄ ⦃g : B ⟶ Y⦄ (sq : CommSq f i p g), ∃! _ : sq.LiftStruct, True

/-- The criterion for unique lifting in terms of the diagonal of each square. -/
theorem hasUniqueLiftingProperty_iff {A B X Y : J} {i : A ⟶ B} {p : X ⟶ Y} :
    HasUniqueLiftingProperty i p ↔
      ∀ ⦃f : A ⟶ X⦄ ⦃g : B ⟶ Y⦄, CommSq f i p g →
        ∃! d : B ⟶ X, i ≫ d = f ∧ d ≫ p = g := by
  constructor
  · intro h f g sq
    obtain ⟨lift, _, unique⟩ := h sq
    exact ⟨lift.l, ⟨lift.fac_left, lift.fac_right⟩, fun d hd ↦
      congrArg CommSq.LiftStruct.l (unique ⟨d, hd.1, hd.2⟩ trivial)⟩
  · intro h f g sq
    obtain ⟨d, hd, unique⟩ := h sq
    exact ⟨⟨d, hd.1, hd.2⟩, trivial, fun lift _ ↦
      CommSq.LiftStruct.ext (unique lift.l ⟨lift.fac_left, lift.fac_right⟩)⟩

/-- An ordinary factorization system. Each class is the orthogonal of the other,
and every map factors as a left map followed by a right map. -/
structure IsOrthogonalFactorizationSystem (left right : MorphismProperty J) : Prop where
  hasFactorization : left.HasFactorization right
  left_iff {A B : J} (i : A ⟶ B) :
    left i ↔ ∀ ⦃X Y : J⦄ (p : X ⟶ Y), right p → HasUniqueLiftingProperty i p
  right_iff {X Y : J} (p : X ⟶ Y) :
    right p ↔ ∀ ⦃A B : J⦄ (i : A ⟶ B), left i → HasUniqueLiftingProperty i p

/-- All maps and the isomorphisms form an orthogonal factorization system. -/
theorem IsOrthogonalFactorizationSystem.top_isomorphisms :
    IsOrthogonalFactorizationSystem (⊤ : MorphismProperty J) (MorphismProperty.isomorphisms J) := by
  have liftIso {A B X Y : J} (i : A ⟶ B) (p : X ⟶ Y) [IsIso p] :
      HasUniqueLiftingProperty i p := by
    refine hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ ⟨g ≫ inv p, ⟨?_, by simp⟩, ?_⟩
    · rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · intro d hd
      rw [← hd.2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id _, trivial, inferInstance⟩⟩⟩, ?_, ?_⟩
  · exact fun i ↦ ⟨fun _ {_ _} p hp ↦ @liftIso _ _ _ _ i p hp, fun _ ↦ trivial⟩
  · intro X Y p
    refine ⟨fun hp {_ _} i _ ↦ @liftIso _ _ _ _ i p hp, fun h ↦ ?_⟩
    obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (h p trivial)
      (show CommSq (𝟙 _) p p (𝟙 _) from ⟨by simp⟩)
    exact ⟨⟨d, hd.1, hd.2⟩⟩

/-- The strict step `X ≺′ Y` of HTT Definition A.2.9.1. -/
def reedyStep (left right : MorphismProperty J) (X Y : J) : Prop :=
  X ≠ Y ∧ ((∃ f : X ⟶ Y, right f) ∨ ∃ g : Y ⟶ X, left g)

/-- A strict step is a forward right map or a backward left map between distinct objects. -/
theorem reedyStep_iff {left right : MorphismProperty J} {X Y : J} :
    reedyStep left right X Y ↔
      X ≠ Y ∧ ((∃ f : X ⟶ Y, right f) ∨ ∃ g : Y ⟶ X, left g) := (Iff.rfl)

/-- The well-foundedness condition of the source is equivalent to having no infinite descending
chain of strict steps. -/
theorem wellFounded_reedyStep_iff {left right : MorphismProperty J} :
    WellFounded (reedyStep left right) ↔
      IsEmpty { chain : ℕ → J // ∀ n, reedyStep left right (chain (n + 1)) (chain n) } :=
  wellFounded_iff_isEmpty_descending_chain

/-- A Reedy structure on the category `J`, in the sense of HTT Definition A.2.9.1. -/
structure ReedyCategory (J : Type u) [Category.{v} J] where
  left : MorphismProperty J
  right : MorphismProperty J
  factorizationSystem : IsOrthogonalFactorizationSystem left right
  iso_eqToHom {X Y : J} (f : X ⟶ Y) [IsIso f] : ∃ h : X = Y, f = eqToHom h
  wellFounded_step : WellFounded (reedyStep left right)

end HigherToposTheory
