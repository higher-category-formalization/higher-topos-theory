module

public import HigherToposTheory.Chapter7.EventualCubeExtension
public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter1.SingularKanComplex

/-!
# Strict singular fillers at a later stage

The cubical extension used for the Wieland tower in HTT Warning 7.2.2.31
(April 2017, printed p. 737) gives a filler over the prescribed simplicial
boundary, by naturality of the realization–singular adjunction.
-/

public section

open CategoryTheory SSet
open scoped unitInterval

universe u v w

namespace HigherToposTheory

/-- Extend one given positive-dimensional singular cube boundary, after
applying a transition of the diagram. -/
theorem eventually_exists_singular_cube_extension
    {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{u}) (b : ∀ n, F.obj n)
    (h₀ : ∀ (n : J) (x : F.obj n), ∃ (m : J) (e : n ⟶ m), Joined (F.map e x) (b m))
    (hk : ∀ (n : J) (j : ℕ) (a : GenLoop (Fin j) (F.obj n) (b n)),
      ∃ (m : J) (e : n ⟶ m), GenLoop.Homotopic (postcomposeGenLoop (F.map e).hom a) GenLoop.const)
    (n : J) (j : ℕ) (a : (simplicialCubeBoundary (j + 1) : SSet.{u}) ⟶
      TopCat.toSSet.obj (F.obj n)) :
    ∃ (m : J) (e : n ⟶ m) (g : simplicialCube (j + 1) ⟶ TopCat.toSSet.obj (F.obj m)),
      (simplicialCubeBoundary (j + 1)).ι ≫ g = a ≫ TopCat.toSSet.map (F.map e) := by
  let B := simplicialCubeBoundary.{u} (j + 1)
  let D := simplicialCube.{u} (j + 1)
  let h := RealizedBooleanCube.boundaryHomeo.{u} (j + 1)
  let y := (sSetTopAdj.homEquiv (B : SSet) (F.obj n)).symm a
  let f : C(Cube.boundary (Fin (j + 1)), F.obj n) := y.hom.comp h.symm
  obtain ⟨m, e, g, hg⟩ := eventually_exists_cube_extension F b h₀ hk n j f
  let G : toTop.obj D ⟶ F.obj m :=
    TopCat.ofHom (g.comp (RealizedBooleanCube.homeo (j + 1)))
  have hf : toTop.map B.ι ≫ G = y ≫ F.map e := by
    ext z
    change g (RealizedBooleanCube.homeo (j + 1) (toTop.map B.ι z)) = F.map e (y z)
    rw [← RealizedBooleanCube.boundaryHomeo_apply]
    refine (hg (h z)).trans ?_
    exact congrArg (fun w ↦ F.map e (y w)) (h.symm_apply_apply z)
  refine ⟨m, e, (sSetTopAdj.homEquiv D (F.obj m)) G, ?_⟩
  change B.ι ≫ (sSetTopAdj.homEquiv D (F.obj m)) G = _
  rw [← Adjunction.homEquiv_naturality_left, hf, Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ TopCat.toSSet.map (F.map e)) (Equiv.apply_symm_apply _ a)

end HigherToposTheory
