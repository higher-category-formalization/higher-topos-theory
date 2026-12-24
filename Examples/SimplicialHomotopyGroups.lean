module

import HigherToposTheory.Foundations.SimplicialHomotopyGroups
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# A nontrivial simplicial fundamental group

For a group `G`, the nerve `BG` of the one-object category `SingleObj G` has a unique vertex.
Each `g : G` gives a pointed edge `edge g`. Reading off the arrow of a pointed edge is invariant
under the homotopy relation defining `SimplicialHomotopyGroup`, so it descends to a map
`π₁(BG) → G` sending the class of `edge g` to `g`. In particular, `edge g` is not homotopic to the
constant edge when `g ≠ 1`, and distinct group elements give distinct classes.
-/

open CategoryTheory Simplicial SSet HigherToposTheory

namespace HigherToposTheory.Examples.SimplicialHomotopyGroups

variable (G : Type) [Group G]

/-- The nerve of the one-object category of `G`. -/
abbrev BG : SSet := nerve (SingleObj G)

/-- The unique vertex of `BG`. -/
def pt : (BG G) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)

lemma eq_pt (a : (BG G) _⦋0⦌) : a = pt G := ComposableArrows.ext₀ rfl

variable {G}

/-- The pointed edge of `BG` given by a group element. -/
def edge (g : G) : (BG G).PtSimplex 1 (pt G) where
  map := yonedaEquiv.symm (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g))
  comm := by
    refine boundary.hom_ext (fun i ↦ ?_)
    apply yonedaEquiv.injective
    exact (eq_pt G _).trans (eq_pt G _).symm

/-- The arrow of a pointed edge, as a group element. -/
def arrow (p : (BG G).PtSimplex 1 (pt G)) : G := (yonedaEquiv p.map).map' 0 1

lemma arrow_edge (g : G) : arrow (edge g) = g := by
  simp [arrow, edge]
  rfl

lemma arrow_const : arrow (RelativeMorphism.const : (BG G).PtSimplex 1 (pt G)) = 1 := by
  simp only [arrow]
  exact (yonedaEquiv (const (pt G) : Δ[1] ⟶ BG G)).map_id 0

lemma arrow_eq_of_relStruct {p q : (BG G).PtSimplex 1 (pt G)}
    (r : p.RelStruct q (Fin.last 1)) : arrow p = arrow q := by
  have hp : yonedaEquiv p.map = (BG G).δ 1 (yonedaEquiv r.map) := by
    rw [← r.δ_castSucc_map, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have hq : yonedaEquiv q.map = (BG G).δ 2 (yonedaEquiv r.map) := by
    rw [← r.δ_succ_map, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have h₀ : yonedaEquiv (const (pt G) : Δ[1] ⟶ BG G) = (BG G).δ 0 (yonedaEquiv r.map) := by
    rw [← r.δ_map_of_lt 0 (by decide), stdSimplex.yonedaEquiv_δ_comp]
  let y : ComposableArrows (SingleObj G) 2 := yonedaEquiv r.map
  have e₁ : arrow p = y.map' 0 2 := by
    rw [arrow, hp]
    rfl
  have e₂ : arrow q = y.map' 0 1 := by
    rw [arrow, hq]
    rfl
  have e₃ : (y.map' 1 2 : G) = 1 := by
    have := arrow_const (G := G)
    rw [arrow, RelativeMorphism.const_map, h₀] at this
    exact this
  rw [e₁, e₂, y.map'_comp 0 1 2, SingleObj.comp_as_mul]
  change (y.map' 1 2 : G) * _ = _
  rw [e₃, one_mul]

/-- The arrow of a pointed edge descends to the simplicial fundamental group of `BG`. -/
def arrowπ : SimplicialHomotopyGroup (BG G) 1 (pt G) → G :=
  Quot.lift arrow (fun _ _ ⟨r⟩ ↦ arrow_eq_of_relStruct r)

@[simp]
lemma arrowπ_mk (p : (BG G).PtSimplex 1 (pt G)) :
    arrowπ (SimplicialHomotopyGroup.mk p) = arrow p := rfl

/-- Distinct group elements give distinct homotopy classes of edges of `BG`. -/
theorem mk_edge_injective :
    Function.Injective (fun g : G ↦ SimplicialHomotopyGroup.mk (edge g)) := by
  intro g h e
  simpa [arrow_edge] using congrArg arrowπ e

/-- An edge of `BG` given by `g ≠ 1` is not homotopic to the constant edge. -/
theorem mk_edge_ne_one {g : G} (hg : g ≠ 1) :
    SimplicialHomotopyGroup.mk (edge g) ≠ (1 : SimplicialHomotopyGroup (BG G) 1 (pt G)) := by
  intro e
  apply hg
  have := congrArg arrowπ e
  rwa [arrowπ_mk, arrow_edge, SimplicialHomotopyGroup.one_def, arrowπ_mk, arrow_const] at this

/-- A concrete instance: the generator of `ℤ/2` gives a nontrivial class in `π₁(B(ℤ/2))`. -/
example : SimplicialHomotopyGroup.mk (edge (Multiplicative.ofAdd (1 : ZMod 2))) ≠
    (1 : SimplicialHomotopyGroup (BG (Multiplicative (ZMod 2))) 1 (pt _)) :=
  mk_edge_ne_one (by decide)

end HigherToposTheory.Examples.SimplicialHomotopyGroups
