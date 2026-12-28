module

public import HigherToposTheory.Chapter7.WielandOpBase

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

theorem Tmap_id (m : SimplexCategory) : Tmap (𝟙 m) = 𝟙 (T m) := by
  simp only [Tmap, K.map_id, id_tensorHom_id]

theorem Tmap_comp {m l r : SimplexCategory} (f : m ⟶ l) (g : l ⟶ r) :
    Tmap (f ≫ g) = Tmap f ≫ Tmap g := by
  simp only [Tmap, K.map_comp, tensorHom_comp_tensorHom]

/-- The two pairs of normalized simplex chains on which four-output operations take values. -/
noncomputable def outputs : SimplexCategory ⥤ Target where
  obj := T
  map := Tmap
  map_id := Tmap_id
  map_comp := Tmap_comp

end HigherToposTheory.WielandTower.FourOp
