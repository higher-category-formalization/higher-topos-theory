module

import HigherToposTheory.Chapter4.SimplicialAbelianComponents
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel

/-!
# Components of a two-term simplicial abelian group

For an additive homomorphism `bdy : M →+ G`, the simplicial abelian group below
has `n`-simplices consisting of a base value in `G` and a sequence of `n + 1`
coordinates in `M` whose first coordinate is zero. In degree one a coordinate
step `t` changes the starting vertex by `bdy t`. In the integral example
with differential multiplication by two, the actual vertices 0 and 2 have
the same component, whereas 0 and 1 lie in distinct components.

Adapted from [Yonoha's verified implementation handoff for Hub #3780](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3780#issuecomment-7977453513).
-/

open CategoryTheory Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialAbelianComponents

open HigherToposTheory.SimplicialAbelianComponents

universe u

variable {M G : Type u} [AddCommGroup M] [AddCommGroup G]

/-- The normalized coordinate strings in degree `n` have first entry zero. -/
def Steps (n : ℕ) : AddSubgroup (Fin (n + 1) → M) where
  carrier := {w | w 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := show x 0 + y 0 = 0 by rw [hx, hy, add_zero]
  neg_mem' {x} hx := show -(x 0) = 0 by rw [hx, neg_zero]

/-- A simplex consists of a starting vertex and a normalized coordinate string. -/
abbrev Cells (M G : Type u) [AddCommGroup M] [AddCommGroup G] (n : ℕ) :=
  G × Steps (M := M) n

/-- Pull back the coordinate string, subtracting its new first entry and translating the start
by the differential of that entry. -/
def restrictSteps (bdy : M →+ G) {l n : ℕ} (α : Fin (l + 1) → Fin (n + 1)) :
    Cells M G n →+ Cells M G l where
  toFun x := (x.1 + bdy (x.2.1 (α 0)), ⟨fun i ↦ x.2.1 (α i) - x.2.1 (α 0), sub_self _⟩)
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · change x.1 + y.1 + bdy (x.2.1 (α 0) + y.2.1 (α 0)) = _
      rw [map_add]
      change _ = (x.1 + bdy (x.2.1 (α 0))) + (y.1 + bdy (y.2.1 (α 0)))
      abel
    · apply Subtype.ext
      funext i
      change (x.2.1 (α i) + y.2.1 (α i)) - (x.2.1 (α 0) + y.2.1 (α 0)) = _
      change _ = (x.2.1 (α i) - x.2.1 (α 0)) + (y.2.1 (α i) - y.2.1 (α 0))
      abel

/-- The simplicial abelian group of strings for an additive differential `M →+ G`. -/
def twoTerm (bdy : M →+ G) : SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (Cells M G n.unop.len)
  map f := AddCommGrpCat.ofHom (restrictSteps bdy f.unop.toOrderHom)
  map_id n := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · change x.1 + bdy (x.2.1 0) = x.1
      rw [show x.2.1 0 = 0 from x.2.2, map_zero, add_zero]
    · apply Subtype.ext
      funext i
      change x.2.1 i - x.2.1 0 = x.2.1 i
      rw [show x.2.1 0 = 0 from x.2.2, sub_zero]
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · change x.1 + bdy (x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom 0))) =
        (x.1 + bdy (x.2.1 (f.unop.toOrderHom 0))) +
        bdy (x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) - x.2.1 (f.unop.toOrderHom 0))
      rw [map_sub]
      abel
    · apply Subtype.ext
      funext i
      change x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom i)) -
        x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) =
        (x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom i)) - x.2.1 (f.unop.toOrderHom 0)) -
        (x.2.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) - x.2.1 (f.unop.toOrderHom 0))
      abel

/-- The original vertex with given starting value. -/
def vertex (bdy : M →+ G) (x : G) : vertexGroup (twoTerm bdy) := (x, 0)

lemma zero_degree_steps_eq_zero (z : Steps (M := M) 0) : z = 0 := by
  apply Subtype.ext
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  exact z.2

lemma vertex_ext (bdy : M →+ G) {x y : vertexGroup (twoTerm bdy)} (h : x.1 = y.1) : x = y :=
  Prod.ext h ((zero_degree_steps_eq_zero x.2).trans (zero_degree_steps_eq_zero y.2).symm)

/-- The edge starting at `x` with coordinate step `t`. -/
def edgeFromStep (bdy : M →+ G) (x : G) (t : M) : edgeGroup (twoTerm bdy) :=
  (x, ⟨fun i ↦ if i = 0 then 0 else t, show (if (0 : Fin 2) = 0 then 0 else t) = 0 by simp⟩)

/-- Two vertices are connected exactly when their difference is an image of the differential. -/
theorem twoTerm_components_iff (bdy : M →+ G) (x y : G) :
    SSet.π₀.mk (X := underlyingSSet (twoTerm bdy)) (vertex bdy x) = SSet.π₀.mk (vertex bdy y) ↔
    ∃ t : M, bdy t = y - x := by
  rw [components_iff, ← edge_iff]
  constructor
  · rintro ⟨e⟩
    let w : edgeGroup (twoTerm bdy) := e.edge
    have h₁ : (face (twoTerm bdy) 1 w).1 = x := congrArg Prod.fst e.src_eq
    have h₀ : (face (twoTerm bdy) 0 w).1 = y := congrArg Prod.fst e.tgt_eq
    change w.1 + bdy (w.2.1 0) = x at h₁
    change w.1 + bdy (w.2.1 1) = y at h₀
    rw [show w.2.1 0 = 0 from w.2.2, map_zero, add_zero] at h₁
    refine ⟨w.2.1 1, ?_⟩
    rw [← h₁, ← h₀, add_sub_cancel_left]
  · rintro ⟨t, ht⟩
    refine ⟨SSet.Edge.mk (X := underlyingSSet (twoTerm bdy)) (edgeFromStep bdy x t) ?_ ?_⟩
    · apply vertex_ext bdy
      change x + bdy (if (0 : Fin 2) = 0 then 0 else t) = x
      simp
    · apply vertex_ext bdy
      change x + bdy (if (1 : Fin 2) = 0 then 0 else t) = y
      simp [ht]

def twice : ℤ →+ ℤ := AddMonoidHom.id ℤ + AddMonoidHom.id ℤ

/-- The even-connected vertices really are different vertices of the simplicial set. -/
theorem even_vertices_distinct : vertex twice 0 ≠ vertex twice 2 := by
  intro h
  have he : (0 : ℤ) = 2 := congrArg Prod.fst h
  omega

/-- The actual vertices 0 and 2 have the same component. -/
theorem even_connected :
    SSet.π₀.mk (X := underlyingSSet (twoTerm twice)) (vertex twice 0) = SSet.π₀.mk (vertex twice 2) :=
  (twoTerm_components_iff twice 0 2).2 ⟨1, by decide⟩

/-- The actual vertices 0 and 1 have distinct components. -/
theorem odd_separate :
    SSet.π₀.mk (X := underlyingSSet (twoTerm twice)) (vertex twice 0) ≠ SSet.π₀.mk (vertex twice 1) := by
  intro e
  obtain ⟨t, ht⟩ := (twoTerm_components_iff twice 0 1).1 e
  change t + t = 1 - 0 at ht
  omega

end HigherToposTheory.Examples.SimplicialAbelianComponents
