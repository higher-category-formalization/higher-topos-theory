module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The factorization system of a Reedy category is data

[HTT Remark A.2.9.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853) (April 9, 2017,
printed p. 835) calls a category a Reedy category when a factorization system as in
Definition A.2.9.1 has been specified. In the Book, such a specification is a term
`R : ReedyCategory J` and every Reedy statement takes `R` as an argument.

A Reedy structure is determined by either of its two classes, since each class of an
orthogonal factorization system is the orthogonal of the other. The structure is not
determined by the category: a partial order whose strict order is well-founded in both
directions carries a direct structure, where every map is a right map, and an inverse
structure, where every map is a left map. These differ as soon as two objects are comparable.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v

section FactorizationSystem

variable {J : Type u} [Category.{v} J]

/-- In an orthogonal factorization system the right class is determined by the left class. -/
theorem IsOrthogonalFactorizationSystem.right_unique {left right right' : MorphismProperty J}
    (h : IsOrthogonalFactorizationSystem left right)
    (h' : IsOrthogonalFactorizationSystem left right') : right = right' := by
  ext X Y p
  rw [h.right_iff, h'.right_iff]

/-- In an orthogonal factorization system the left class is determined by the right class. -/
theorem IsOrthogonalFactorizationSystem.left_unique {left left' right : MorphismProperty J}
    (h : IsOrthogonalFactorizationSystem left right)
    (h' : IsOrthogonalFactorizationSystem left' right) : left = left' := by
  ext A B i
  rw [h.left_iff, h'.left_iff]

/-- The isomorphisms and all maps form an orthogonal factorization system. -/
theorem IsOrthogonalFactorizationSystem.isomorphisms_top :
    IsOrthogonalFactorizationSystem (MorphismProperty.isomorphisms J) (⊤ : MorphismProperty J) := by
  have liftIso {A B X Y : J} (i : A ⟶ B) (p : X ⟶ Y) [IsIso i] :
      HasUniqueLiftingProperty i p := by
    refine hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ ⟨inv i ≫ f, ⟨by simp, ?_⟩, ?_⟩
    · rw [Category.assoc, sq.w, IsIso.inv_hom_id_assoc]
    · intro d hd
      rw [← hd.1, IsIso.inv_hom_id_assoc]
  refine ⟨⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp _, inferInstance, trivial⟩⟩⟩, ?_, ?_⟩
  · intro A B i
    refine ⟨fun hi {_ _} p _ ↦ @liftIso _ _ _ _ i p hi, fun h ↦ ?_⟩
    obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (h i trivial)
      (show CommSq (𝟙 _) i i (𝟙 _) from ⟨by simp⟩)
    exact ⟨⟨d, hd.1, hd.2⟩⟩
  · exact fun p ↦ ⟨fun _ {_ _} i hi ↦ @liftIso _ _ _ _ i p hi, fun _ ↦ trivial⟩

end FactorizationSystem

namespace ReedyCategory

variable {J : Type u} [Category.{v} J]

/-- Two Reedy structures with the same left class are equal. -/
theorem ext_left {R S : ReedyCategory J} (h : R.left = S.left) : R = S := by
  obtain ⟨left, right, fs, _, _⟩ := R
  obtain ⟨left', right', fs', _, _⟩ := S
  subst h
  obtain rfl := fs.right_unique fs'
  rfl

/-- Two Reedy structures with the same right class are equal. -/
theorem ext_right {R S : ReedyCategory J} (h : R.right = S.right) : R = S := by
  obtain ⟨left, right, fs, _, _⟩ := R
  obtain ⟨left', right', fs', _, _⟩ := S
  subst h
  obtain rfl := fs.left_unique fs'
  rfl

/-- A Reedy structure is determined by its left class. -/
theorem ext_left_iff {R S : ReedyCategory J} : R = S ↔ R.left = S.left :=
  ⟨fun h ↦ h ▸ rfl, ext_left⟩

/-- A Reedy structure is determined by its right class. -/
theorem ext_right_iff {R S : ReedyCategory J} : R = S ↔ R.right = S.right :=
  ⟨fun h ↦ h ▸ rfl, ext_right⟩

end ReedyCategory

section PartialOrder

variable (P : Type u) [PartialOrder P]

/-- An isomorphism in a partial order is an identity, as condition (1) of HTT Definition A.2.9.1
asks. -/
theorem iso_eqToHom_of_partialOrder {X Y : P} (f : X ⟶ Y) [IsIso f] :
    ∃ h : X = Y, f = eqToHom h :=
  ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩

/-- In a partial order, a strict step of the isomorphisms and all maps is a strict inequality. -/
theorem reedyStep_isomorphisms_top_iff {X Y : P} :
    reedyStep (MorphismProperty.isomorphisms P) ⊤ X Y ↔ X < Y := by
  rw [reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, -⟩ | ⟨g, hg⟩⟩
    · exact lt_of_le_of_ne (leOfHom f) hne
    · have : IsIso g := hg
      exact absurd (iso_eqToHom_of_partialOrder P g).1.symm hne
  · intro h
    exact ⟨ne_of_lt h, Or.inl ⟨homOfLE h.le, trivial⟩⟩

/-- In a partial order, a strict step of all maps and the isomorphisms is a reversed strict
inequality. -/
theorem reedyStep_top_isomorphisms_iff {X Y : P} :
    reedyStep ⊤ (MorphismProperty.isomorphisms P) X Y ↔ Y < X := by
  rw [reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, hf⟩ | ⟨g, -⟩⟩
    · have : IsIso f := hf
      exact absurd (iso_eqToHom_of_partialOrder P f).1 hne
    · exact lt_of_le_of_ne (leOfHom g) (Ne.symm hne)
  · intro h
    exact ⟨(ne_of_lt h).symm, Or.inr ⟨homOfLE h.le, trivial⟩⟩

/-- The direct Reedy structure on a partial order with well-founded strict order: the left maps
are the isomorphisms, which are identities, and every map is a right map. -/
@[expose, simps]
def ReedyCategory.ofWellFoundedLT [WellFoundedLT P] : ReedyCategory P where
  left := MorphismProperty.isomorphisms P
  right := ⊤
  factorizationSystem := IsOrthogonalFactorizationSystem.isomorphisms_top
  iso_eqToHom f _ := iso_eqToHom_of_partialOrder P f
  wellFounded_step := Subrelation.wf
    (fun h ↦ (reedyStep_isomorphisms_top_iff P).mp h) wellFounded_lt

/-- The inverse Reedy structure on a partial order whose reversed strict order is well-founded:
every map is a left map, and the right maps are the isomorphisms, which are identities. -/
@[expose, simps]
def ReedyCategory.ofWellFoundedGT [WellFoundedGT P] : ReedyCategory P where
  left := ⊤
  right := MorphismProperty.isomorphisms P
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom f _ := iso_eqToHom_of_partialOrder P f
  wellFounded_step := Subrelation.wf
    (fun h ↦ (reedyStep_top_isomorphisms_iff P).mp h) wellFounded_gt

variable {P}

/-- Two comparable distinct objects make the direct and the inverse Reedy structures on the same
partial order differ, so a Reedy structure is not determined by its category. -/
theorem ReedyCategory.ofWellFoundedLT_ne_ofWellFoundedGT [WellFoundedLT P] [WellFoundedGT P]
    {X Y : P} (h : X < Y) : ReedyCategory.ofWellFoundedLT P ≠ ReedyCategory.ofWellFoundedGT P := by
  intro e
  have hleft := congrArg ReedyCategory.left e
  have : (ReedyCategory.ofWellFoundedGT P).left (homOfLE h.le) := trivial
  rw [← hleft] at this
  have : IsIso (homOfLE h.le) := this
  exact ne_of_lt h (iso_eqToHom_of_partialOrder P (homOfLE h.le)).1

end PartialOrder

end HigherToposTheory
