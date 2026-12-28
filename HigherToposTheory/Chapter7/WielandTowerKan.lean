module

public import HigherToposTheory.Chapter7.WielandTowerRelative
public import HigherToposTheory.Chapter7.WielandTowerHorn
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Relative homotopy at Kan stages of the Wieland tower

To recover a single cylinder from equality of relative homotopy classes,
we need symmetry and transitivity before passing to the quotient. Both
follow by filling the outer horn formed by two cylinders starting at the
same map. The gluing and endpoint calculations follow the private cylinder
arguments in `HigherToposTheory.Chapter2.MinimalInnerFibrations`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

universe u

variable {X Y : SSet.{u}} [Y.KanComplex]

/-- The missing edge of the filled horn joins the two final maps relative to `A`. -/
private theorem rel_of_common_source (A : X.Subcomplex) {f g k : X ⟶ Y}
    (p : Rel A f g) (q : Rel A f k) : Rel A g k := by
  obtain ⟨P, p₀, p₁, pa⟩ := p
  obtain ⟨Q, q₀, q₁, qa⟩ := q
  have agree : A.ι ≫ g = A.ι ≫ k := by
    have e := congrArg (ι₀ ≫ ·) pa
    simp only [ι₀_comp_assoc, p₀, ι₀_fst_assoc] at e
    rw [← e, ← q₀, ← ι₀_comp_assoc, qa, ι₀_fst_assoc]
  have vertex : X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
    ext : 1
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
        SSet.comp_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have compat : (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ P =
      (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ Q := by
    rw [vertex, Category.assoc, Category.assoc, p₀, q₀]
  let sq := horn₂₀.isPushout.map (tensorLeft X)
  let h := sq.desc P Q compat
  have hp : X ◁ horn₂₀.ι₀₁ ≫ h = P := sq.inl_desc _ _ _
  have hq : X ◁ horn₂₀.ι₀₂ ≫ h = Q := sq.inr_desc _ _ _
  have ha : A.ι ▷ _ ≫ h = fst _ _ ≫ A.ι ≫ k := by
    apply (horn₂₀.isPushout.map (tensorLeft (A : SSet))).hom_ext
    · change (A : SSet) ◁ horn₂₀.ι₀₁ ≫ A.ι ▷ _ ≫ h =
        (A : SSet) ◁ horn₂₀.ι₀₁ ≫ fst _ _ ≫ A.ι ≫ k
      rw [whisker_exchange_assoc, hp, pa, agree, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · change (A : SSet) ◁ horn₂₀.ι₀₂ ≫ A.ι ▷ _ ≫ h =
        (A : SSet) ◁ horn₂₀.ι₀₂ ≫ fst _ _ ≫ A.ι ≫ k
      rw [whisker_exchange_assoc, hq, qa, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  obtain ⟨T, ht, ta⟩ := extend_horn A 0 h k ha
  have edge (j : Δ[1] ⟶ (horn 2 0 : SSet.{u})) :
      X ◁ (j ≫ (horn 2 0).ι) ≫ T = X ◁ j ≫ h := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ht]
  refine ⟨X ◁ stdSimplex.δ 0 ≫ T, ?_, ?_, ?_⟩
  · have e : ι₀ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (X ◁ stdSimplex.δ (2 : Fin 3)) := by
      ext : 1
      · simp
      · simp only [ι₀, ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
        rfl
    rw [← Category.assoc, e, Category.assoc, ← horn.ι_ι 0 2 (by decide), edge, hp, p₁]
  · have e : ι₁ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (X ◁ stdSimplex.δ (1 : Fin 3)) := by
      ext : 1
      · simp
      · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
        rfl
    rw [← Category.assoc, e, Category.assoc, ← horn.ι_ι 0 1 (by decide), edge, hq, q₁]
  · rw [← whisker_exchange_assoc, ta, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- Reverse a relative cylinder by pairing it with the constant cylinder at its source. -/
theorem rel_symmetric (A : X.Subcomplex) {f g : X ⟶ Y} (p : Rel A f g) : Rel A g f :=
  rel_of_common_source A p ⟨fst _ _ ≫ f, by simp, by simp, by simp⟩

/-- Compose two relative cylinders in a Kan target. -/
theorem rel_transitive (A : X.Subcomplex) {f g k : X ⟶ Y}
    (p : Rel A f g) (q : Rel A g k) : Rel A f k :=
  rel_of_common_source A (rel_symmetric A p) q

end HigherToposTheory.WielandTower
