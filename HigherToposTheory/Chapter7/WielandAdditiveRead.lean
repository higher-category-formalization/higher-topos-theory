module

public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Additivity of the coordinates of a Wieland attachment

A visible upper coordinate has positive degree. After lowering degrees we
retain additivity even in degree zero, so it survives pointed precomposition
without any connectedness assumption.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

variable {X Y : SSet.{0}} {I : ℕ → Type} [∀ k, AddCommGroup (I k)]
    (m : ℕ → ℕ) (x : X _⦋0⦌)

local notation "D" => (fun a : Σ k, I k => m (Sigma.fst a))

/-- The pointed coordinate classes are additive in each positive degree. -/
@[expose] def GradeAdditive (g : X ⟶ gem D) (hg : g.app _ x = gemPoint _) : Prop :=
  ∀ k, 0 < m k → ∀ i j : I k,
    pointRep x (g ≫ gemProjection D ⟨k, i + j⟩) (congrFun hg ⟨k, i + j⟩) =
      pointRep x (g ≫ gemProjection D ⟨k, i⟩) (congrFun hg ⟨k, i⟩) +
      pointRep x (g ≫ gemProjection D ⟨k, j⟩) (congrFun hg ⟨k, j⟩)

/-- The pointed coordinate classes are additive in every grade, including degree zero. -/
@[expose] def AllAdditive (g : X ⟶ gem D) (hg : g.app _ x = gemPoint _) : Prop :=
  ∀ k, ∀ i j : I k,
    pointRep x (g ≫ gemProjection D ⟨k, i + j⟩) (congrFun hg ⟨k, i + j⟩) =
      pointRep x (g ≫ gemProjection D ⟨k, i⟩) (congrFun hg ⟨k, i⟩) +
      pointRep x (g ≫ gemProjection D ⟨k, j⟩) (congrFun hg ⟨k, j⟩)

variable {m} {x} {g : X ⟶ gem (fun a : Σ k, I k => m a.1)} {hg : g.app _ x = gemPoint _}

/-- Restrict additivity to the grades visible before lowering degrees. -/
theorem AllAdditive.visible (h : AllAdditive m x g hg) : GradeAdditive m x g hg :=
  fun k _ => h k

/-- Pointed precomposition preserves additivity in every grade. -/
theorem AllAdditive.pullback (h : AllAdditive m x g hg) (f : Y ⟶ X) (y : Y _⦋0⦌)
    (hf : f.app _ y = x) :
    AllAdditive m y (f ≫ g) ((congrArg (g.app _) hf).trans hg) := by
  intro k i j
  let p := pointPullLinear (RelativeMorphism.ofSimplex₀ f y x hf) (m k)
  exact (congrArg p (h k i j)).trans (map_add p _ _)

end HigherToposTheory.WielandTower.AdditiveAttachment
