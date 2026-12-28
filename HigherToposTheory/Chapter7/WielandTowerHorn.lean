module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Relative horn filling for the Wieland tower

To compose or reverse relative homotopies in a Kan stage of the tower for
HTT Warning 7.2.2.31, fill a triangle while keeping the given subcomplex fixed.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

universe u

/-- Extend a family of horns to triangles, preserving its prescribed value on `A`. -/
theorem extend_horn {X Y : SSet.{u}} [Y.KanComplex] (A : X.Subcomplex) (i : Fin 3)
    (h : X ⊗ (Λ[2, i] : SSet) ⟶ Y) (g : X ⟶ Y)
    (hr : A.ι ▷ _ ≫ h = fst _ _ ≫ A.ι ≫ g) :
    ∃ H : X ⊗ Δ[2] ⟶ Y, X ◁ Λ[2, i].ι ≫ H = h ∧ A.ι ▷ _ ≫ H = fst _ _ ≫ A.ι ≫ g := by
  let B := horn.{u} 2 i
  let side := fst (A : SSet) Δ[2] ≫ A.ι ≫ g
  have agree : A.ι ▷ (B : SSet) ≫ h = (A : SSet) ◁ B.ι ≫ side := by
    rw [hr]
    simp [side, B]
  let p := Subcomplex.unionProd.isPushout A B
  let partialMap := p.desc h side agree
  have sq : CommSq partialMap (A.unionProd B).ι (terminal.from Y) (terminal.from _) :=
    ⟨by simp⟩
  have an := anodyneExtensions_unionProd_ι A B (.horn_ι (n := 2) i)
  have hl := an (terminal.from Y) ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  obtain ⟨f⟩ := (hl.sq_hasLift sq).exists_lift
  refine ⟨f.l, ?_, ?_⟩
  · simpa only [← Category.assoc, Subcomplex.unionProd.ι₁_ι] using
      (congrArg (Subcomplex.unionProd.ι₁ A B ≫ ·) f.fac_left).trans (p.inl_desc h side agree)
  · simpa only [← Category.assoc, Subcomplex.unionProd.ι₂_ι, side] using
      (congrArg (Subcomplex.unionProd.ι₂ A B ≫ ·) f.fac_left).trans (p.inr_desc h side agree)

end HigherToposTheory.WielandTower
