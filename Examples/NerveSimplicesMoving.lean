module

import HigherToposTheory.Chapter2.NerveSimplices

open CategoryTheory HigherToposTheory NerveSimplices
open scoped Simplicial

namespace NerveSimplicesMovingTests

-- Three maps in the non-thin category of types. In particular, neither
-- adjacent composite commutes with its reversed composite.
private abbrev A : Type := Fin 3

private def f : A ⟶ A := ↾fun i ↦ i + 1
private def g : A ⟶ A := ↾fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2
private def h : A ⟶ A := ↾fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0

private theorem fg_ne_gf : f ≫ g ≠ g ≫ f := by
  intro e
  have he := ConcreteCategory.congr_hom e (0 : A)
  change (0 : A) = 2 at he
  exact (by decide : (0 : A) ≠ 2) he

private theorem gh_ne_hg : g ≫ h ≠ h ≫ g := by
  intro e
  have he := ConcreteCategory.congr_hom e (0 : A)
  change (2 : A) = 1 at he
  exact (by decide : (2 : A) ≠ 1) he

private abbrev tet : (Δ[3] : SSet.{1}) ⟶ nerve (Type 0) := tetrahedron f g h

example : SSet.stdSimplex.δ (0 : Fin 4) ≫ tet = triangle g h :=
  tetrahedron_face123 f g h

example : SSet.stdSimplex.δ (1 : Fin 4) ≫ tet = triangle (f ≫ g) h :=
  tetrahedron_face023 f g h

example : SSet.stdSimplex.δ (2 : Fin 4) ≫ tet = triangle f (g ≫ h) :=
  tetrahedron_face013 f g h

example : SSet.stdSimplex.δ (3 : Fin 4) ≫ tet = triangle f g :=
  tetrahedron_face012 f g h

-- Reversing the order of either composite is genuinely detected by the
-- corresponding long face, using the actual nerve edge maps.
example : SSet.stdSimplex.δ (1 : Fin 4) ≫ tet ≠ triangle (g ≫ f) h := by
  intro e
  have he := (tetrahedron_face023 f g h).symm.trans e
  have hed : edge (f ≫ g) = edge (g ≫ f) := by
    simpa only [triangle_face01] using
      congrArg (SSet.stdSimplex.δ (2 : Fin 3) ≫ ·) he
  exact fg_ne_gf (eq_of_edge_eq hed)

example : SSet.stdSimplex.δ (2 : Fin 4) ≫ tet ≠ triangle f (h ≫ g) := by
  intro e
  have he := (tetrahedron_face013 f g h).symm.trans e
  have hed : edge (g ≫ h) = edge (h ≫ g) := by
    simpa only [triangle_face12] using
      congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) he
  exact gh_ne_hg (eq_of_edge_eq hed)

-- The comparison under a genuinely moving functor is not a constant or
-- identity action. It changes the first coordinate and keeps the second.
private def double : Type ⥤ Type where
  obj X := X × Bool
  map a := ↾fun z ↦ (a z.1, z.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    rfl

example : (double.map f) (0, true) = (1, true) := rfl

example : triangle f g ≫ nerveMap double = triangle (double.map f) (double.map g) :=
  triangle_map double f g

end NerveSimplicesMovingTests
