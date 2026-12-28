module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandTowerKan

/-!
# Relative cylinder composition in the Wieland tower

The Kan target lets us compare two representatives obtained from the same
loop while keeping the ends and basepoint fixed. The comparison works for
any fixed subcomplex of the source.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.RelCylinder

variable {X Y : SSet.{0}} {A : X.Subcomplex} {f g i : X ⟶ Y}

-- The tower relation records stationarity at the second endpoint.
private theorem iff_rel : RelCylinder A f g ↔ Rel A f g := by
  constructor
  · intro h
    have e := h.agree
    obtain ⟨H, h₀, h₁, hA⟩ := h
    exact ⟨H, h₀, h₁, by rw [hA, e]⟩
  · rintro ⟨H, h₀, h₁, hA⟩
    have e : A.ι ≫ f = A.ι ≫ g := by
      rw [← h₀, ← ι₀_comp_assoc, hA, ι₀_fst_assoc]
    exact ⟨H, h₀, h₁, by rw [hA, e]⟩

variable [Y.KanComplex]

/-- Reverse a cylinder while keeping its restriction to `A` fixed. -/
theorem symm_kan (h : RelCylinder A f g) : RelCylinder A g f :=
  iff_rel.mpr (rel_symmetric A (iff_rel.mp h))

/-- Compose two cylinders stationary on the same subcomplex. -/
theorem trans_kan (h : RelCylinder A f g) (k : RelCylinder A g i) : RelCylinder A f i :=
  iff_rel.mpr (rel_transitive A (iff_rel.mp h) (iff_rel.mp k))

/-- Compare the endpoints of two relative cylinders with a common start. -/
theorem symm_trans_kan (h : RelCylinder A f g) (k : RelCylinder A f i) : RelCylinder A g i :=
  h.symm_kan.trans_kan k

end HigherToposTheory.WielandTower.RelCylinder
