module

public import HigherToposTheory.Chapter7.TowerBasepointTransport
import all HigherToposTheory.Chapter1.RelativeCubicalLifting

/-!
# Extending cube boundaries after a transition

The degree calculation in HTT Warning 7.2.2.31 (April 2017, printed p. 737)
kills individual based homotopy classes after restriction. We need to extend
a given unbased boundary at a later stage. Normalize the boundary first, then
choose a stage using only the single class on its top face.
-/

public section

open CategoryTheory
open scoped unitInterval

universe u v w

namespace HigherToposTheory

open RelativeCube

variable {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{u}) (b : ∀ n, F.obj n)
  (h₀ : ∀ (n : J) (x : F.obj n), ∃ (m : J) (e : n ⟶ m), Joined (F.map e x) (b m))
  (hk : ∀ (n : J) (j : ℕ) (a : GenLoop (Fin j) (F.obj n) (b n)),
    ∃ (m : J) (e : n ⟶ m), GenLoop.Homotopic (postcomposeGenLoop (F.map e).hom a) GenLoop.const)

include h₀ hk in
/-- Any map out of the boundary of a positive-dimensional cube extends over
the cube after one transition. The stage depends on the boundary map. -/
theorem eventually_exists_cube_extension (n : J) (j : ℕ)
    (a : C(Cube.boundary (Fin (j + 1)), F.obj n)) :
    ∃ (m : J) (e : n ⟶ m) (g : C(Fin (j + 1) → I, F.obj m)),
      ∀ z : Cube.boundary (Fin (j + 1)), g z = F.map e (a z) := by
  obtain ⟨A, x, start, box⟩ := normalize a
  let v : C(Fin j → I, F.obj n) :=
    ⟨fun z ↦ A (1, ⟨Fin.cons 1 z, top z⟩),
      A.continuous.comp (continuous_const.prodMk
        ((cons_cont continuous_const continuous_id).subtype_mk _))⟩
  have hv (z : Fin j → I) (hz : z ∈ Cube.boundary (Fin j)) : v z = x :=
    box ⟨_, top z⟩ (.inr (by simpa only [Fin.tail_cons] using hz))
  obtain ⟨m, e, ⟨H⟩⟩ := eventually_homotopic_const_of_pointed_tower F b h₀ hk n j
    (x := x) ⟨v, hv⟩
  -- The reversed nullhomotopy fills the normalized cube, with the top
  -- face prescribed by v and the other faces fixed at the image of x.
  let c : C(Fin (j + 1) → I, F.obj m) :=
    ⟨fun z ↦ H.symm (z 0, Fin.tail z), H.symm.continuous.comp
      ((continuous_apply 0).prodMk tail_cont)⟩
  have hc (z : Cube.boundary (Fin (j + 1))) : c z = F.map e (A (1, z)) := by
    change H.symm (z.val 0, Fin.tail z.val) = _
    rcases cases_boundary z.prop with ht | hb
    · rw [ht, H.symm.apply_one]
      change F.map e (A (1, ⟨Fin.cons 1 (Fin.tail z.val), _⟩)) = _
      refine congrArg (F.map e) (congrArg A (Prod.ext rfl (Subtype.ext ?_)))
      change (Fin.cons 1 (Fin.tail z.val) : Fin (j + 1) → I) = z.val
      rw [← ht, Fin.cons_self_tail]
    · rw [box z hb]
      rcases hb with hz | hz
      · rw [hz, H.symm.apply_zero]
        rfl
      · exact H.symm.eq_fst _ hz
  -- Move the filler back along the original normalization, so the
  -- restriction agrees strictly with the specified transition of a.
  let r : C(I × Cube.boundary (Fin (j + 1)), F.obj m) :=
    ⟨fun z ↦ F.map e (A (σ z.1, z.2)), by fun_prop⟩
  obtain ⟨g, _, hg⟩ := cube_boundary_hep c r (by
    intro z
    change F.map e (A (σ 0, z)) = _
    rw [unitInterval.symm_zero, hc])
  refine ⟨m, e, g.curry 1, fun z ↦ (hg 1 z).trans ?_⟩
  change F.map e (A (σ 1, z)) = _
  rw [unitInterval.symm_one, start]

end HigherToposTheory
