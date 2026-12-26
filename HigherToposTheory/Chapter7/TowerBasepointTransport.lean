module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.Category.TopCat.Basic
import all HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-!
# Changing basepoints in a tower of spaces

In the tower argument of [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755)
(April 2017, printed p. 737), one first tests eventual nullity on cubes at
chosen basepoints. If each point eventually lies in the path component of
the chosen point, this suffices for cubes at arbitrary points.
-/

public section

open CategoryTheory

universe u v w

namespace HigherToposTheory

/-- Moving the constant cube along the given path shows that transport
preserves its class. Injectivity of transport then reflects nullity. -/
private theorem homotopic_const_of_transport {K : Type u} [TopologicalSpace K] {x y : K}
    {j : ℕ} (γ : Path x y) (a : GenLoop (Fin j) K x)
    (h : GenLoop.Homotopic (GenLoop.transport γ a) GenLoop.const) :
    GenLoop.Homotopic a GenLoop.const := by
  have H : GenLoop.HomotopyAlong γ (GenLoop.const : GenLoop (Fin j) K x) GenLoop.const :=
    { toFun t := γ t.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left _ := γ.source
      map_one_left _ := γ.target
      map_boundary _ _ _ := rfl }
  suffices he : (⟦a⟧ : HomotopyGroup (Fin j) K x) = ⟦GenLoop.const⟧ from Quotient.exact he
  apply (homotopyGroupEquivOfPath (N := Fin j) γ).injective
  exact Quotient.sound (h.trans H.homotopic_transport)

/-- Pass to a stage with a path to the chosen point and transport the cube
along it. At a stage where this transported cube becomes null, use the
image of the path to recover nullity at the original image point. The
argument works in degree zero, for an arbitrary indexing category, and
requires no compatibility of the chosen points with the transition maps. -/
theorem eventually_homotopic_const_of_pointed_tower
    {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{u}) (b : ∀ n, F.obj n)
    (h₀ : ∀ (n : J) (x : F.obj n),
      ∃ (m : J) (e : n ⟶ m), Joined (F.map e x) (b m))
    (hk : ∀ (n : J) (j : ℕ) (a : GenLoop (Fin j) (F.obj n) (b n)),
      ∃ (m : J) (e : n ⟶ m), GenLoop.Homotopic (postcomposeGenLoop (F.map e).hom a) GenLoop.const)
    (n : J) (j : ℕ) {x : F.obj n} (a : GenLoop (Fin j) (F.obj n) x) :
    ∃ (m : J) (e : n ⟶ m), GenLoop.Homotopic (postcomposeGenLoop (F.map e).hom a) GenLoop.const := by
  obtain ⟨m, e, ⟨γ⟩⟩ := h₀ n x
  obtain ⟨l, f, hf⟩ := hk m j (GenLoop.transport γ (postcomposeGenLoop (F.map e).hom a))
  rw [GenLoop.postcompose_transport] at hf
  refine ⟨l, e ≫ f, ?_⟩
  rw [F.map_comp]
  exact homotopic_const_of_transport (γ.map (F.map f).hom.continuous) _ hf

end HigherToposTheory
