module

public import HigherToposTheory.Chapter2.OrdinaryCorrespondences
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# The collage of the constant one-point correspondence

[HTT Remark 2.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115)
(April 2017, printed p. 97) identifies this collage with the ordinary categorical join.
The comparison also identifies their projections to `[1]` and restricts to the full fibers.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherToposTheory.OrdinaryCorrespondence

variable (C : Type v) (D : Type w) [Category.{u} C] [Category.{u} D]

/-- The correspondence with one point at every pair of objects. -/
def onePoint : Correspondence C D := (Functor.const _).obj (PUnit.{u + 1} : Type u)

variable {C D}

/-- The unique forward mixed arrow of the one-point collage. -/
def onePointEdge (c : C) (d : D) :
    CollageHom (onePoint C D) (Sum.inl c) (Sum.inr d) :=
  PUnit.unit

variable (C D)

/-- The comparison sends each side to the matching join inclusion. -/
def onePointToJoin : Collage (onePoint C D) ⥤ Join C D where
  obj
    | .inl c => Join.left c
    | .inr d => Join.right d
  map := by
    rintro (c | d) (c' | d') f
    · exact (Join.inclLeft C D).map f
    · exact Join.edge c d'
    · exact PEmpty.elim f
    · exact (Join.inclRight C D).map f
  map_id := by rintro (c | d) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

/-- The inverse comparison sends the join edge to the one-point mixed arrow. -/
def joinToOnePoint : Join C D ⥤ Collage (onePoint C D) where
  obj
    | .left c => Sum.inl c
    | .right d => Sum.inr d
  map f := Join.homInduction (fun _ _ f => f) (fun _ _ f => f) onePointEdge f
  map_id := by rintro (c | d) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals first
    | rfl
    | exact (Join.false_of_right_to_left f).elim
    | exact (Join.false_of_right_to_left g).elim

variable {C D}

@[simp]
theorem onePointToJoin_map_left {x y : C} (f : x ⟶ y) :
    (onePointToJoin C D).map (X := Sum.inl x) (Y := Sum.inl y) f = (Join.inclLeft C D).map f :=
  rfl

@[simp]
theorem onePointToJoin_map_right {x y : D} (f : x ⟶ y) :
    (onePointToJoin C D).map (X := Sum.inr x) (Y := Sum.inr y) f = (Join.inclRight C D).map f :=
  rfl

@[simp]
theorem onePointToJoin_map_edge (c : C) (d : D) :
    (onePointToJoin C D).map (X := Sum.inl c) (Y := Sum.inr d) (onePointEdge c d) = Join.edge c d :=
  rfl

@[simp]
theorem joinToOnePoint_map_left {x y : C} (f : x ⟶ y) :
    (joinToOnePoint C D).map ((Join.inclLeft C D).map f) =
      (show CollageHom (onePoint C D) (Sum.inl x) (Sum.inl y) from f) :=
  rfl

@[simp]
theorem joinToOnePoint_map_right {x y : D} (f : x ⟶ y) :
    (joinToOnePoint C D).map ((Join.inclRight C D).map f) =
      (show CollageHom (onePoint C D) (Sum.inr x) (Sum.inr y) from f) :=
  rfl

@[simp]
theorem joinToOnePoint_map_edge (c : C) (d : D) :
    (joinToOnePoint C D).map (Join.edge c d) = onePointEdge c d :=
  rfl

variable (C D)

theorem onePointToJoin_comp_joinToOnePoint :
    onePointToJoin C D ⋙ joinToOnePoint C D = 𝟭 _ := by
  refine Functor.hext (by rintro (c | d) <;> rfl) ?_
  rintro (c | d) (c' | d') f
  all_goals first | rfl | exact PEmpty.elim f

theorem joinToOnePoint_comp_onePointToJoin :
    joinToOnePoint C D ⋙ onePointToJoin C D = 𝟭 _ := by
  refine Functor.hext (by rintro (c | d) <;> rfl) ?_
  intro x y f
  cases f using Join.homInduction <;> rfl

/-- HTT Remark 2.3.1.1. The collage of the one-point correspondence is the categorical join. -/
def onePointJoinEquivalence : Collage (onePoint C D) ≌ Join C D :=
  CategoryTheory.Equivalence.mk (onePointToJoin C D) (joinToOnePoint C D)
    (eqToIso (onePointToJoin_comp_joinToOnePoint C D).symm)
    (eqToIso (joinToOnePoint_comp_onePointToJoin C D))

/-- The ordinal projection of the join, constant on each side. -/
def joinProjection : Join C D ⥤ Fin 2 :=
  Join.mkFunctor ((Functor.const C).obj 0) ((Functor.const D).obj 1)
    { app := fun _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

@[simp]
theorem joinProjection_obj_left (c : C) :
    (joinProjection C D).obj (Join.left c) = 0 := rfl

@[simp]
theorem joinProjection_obj_right (d : D) :
    (joinProjection C D).obj (Join.right d) = 1 := rfl

@[simp]
theorem joinProjection_map_edge (c : C) (d : D) :
    (joinProjection C D).map (Join.edge c d) = homOfLE (show (0 : Fin 2) ≤ 1 by decide) := rfl

/-- The comparison commutes with the projections to the two-object ordinal. -/
theorem onePointJoinEquivalence_over :
    (onePointJoinEquivalence C D).functor ⋙ joinProjection C D = projection (onePoint C D) := by
  refine Functor.ext (by rintro (c | d) <;> rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The comparison on strict fibers. At `0` and `1` it transports the existing
`leftFiberEquivalence` and `rightFiberEquivalence` to the join. -/
def onePointJoinFiberEquivalence (i : Fin 2) :
    Fiber (projection (onePoint C D)) i ≌ Fiber (joinProjection C D) i := by
  let Q : ObjectProperty (Join C D) := fun x => (joinProjection C D).obj x = i
  letI : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h => (le_antisymm (leOfHom ((joinProjection C D).map e.hom))
      (leOfHom ((joinProjection C D).map e.inv))).symm.trans h⟩
  apply (onePointJoinEquivalence C D).congrFullSubcategory (Q := Q)
  funext x
  change (((onePointJoinEquivalence C D).functor ⋙ joinProjection C D).obj x = i) =
    ((projection (onePoint C D)).obj x = i)
  rw [onePointJoinEquivalence_over]

end HigherToposTheory.OrdinaryCorrespondence
