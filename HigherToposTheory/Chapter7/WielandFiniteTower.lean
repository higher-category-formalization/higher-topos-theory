module

public import HigherToposTheory.Chapter7.WielandTowerInduction
public import HigherToposTheory.Chapter7.WielandFiniteGEM
public import HigherToposTheory.Chapter7.WielandMappingFiber
public import HigherToposTheory.Chapter7.WielandPathEndpoints

/-!
# Towers of mapping path fibers with locally finite coefficients

The compactness argument for the Sullivan route to HTT Warning 7.2.2.31
requires degreewise finite stages. Each stage may have its own family of
Eilenberg–MacLane factors, with no uniform bound on the generator degrees.
-/

@[expose] public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandTower

/-- Paths from the image of a simplex to the zero vertex of the product. -/
noncomputable abbrev gemFiber {X : SSet.{0}} {ι : Type} {d : ι → ℕ}
    (f : X ⟶ gem d) : SSet.{0} :=
  fiberOf f (gemPoint d) (pathStart (gem d)) (pathEnd (gem d))

/-- Taking a mapping path fiber preserves degreewise finiteness. -/
theorem finite_gemFiber {X : SSet.{0}} {ι : Type} {d : ι → ℕ}
    (hd : LocallyFinite d) (f : X ⟶ gem d)
    (hX : ∀ k, Finite (X.obj k)) (k : SimplexCategoryᵒᵖ) :
    Finite ((gemFiber f).obj k) :=
  finite_fiberOf f (gemPoint d) (pathStart (gem d)) (pathEnd (gem d)) hX
    (finite_paths (gem d) (finite_gem hd)) k

/-- The successor can be given up to isomorphism. The finiteness
conclusion depends only on the objects of the tower. -/
theorem finite_gemTower (F : ℕᵒᵖ ⥤ SSet.{0})
    (h₀ : ∀ k, Finite ((F.obj (op 0)).obj k))
    {ι : ℕ → Type} (d : ∀ n, ι n → ℕ) (hd : ∀ n, LocallyFinite (d n))
    (f : ∀ n, F.obj (op n) ⟶ gem (d n))
    (e : ∀ n, F.obj (op (n + 1)) ≅ gemFiber (f n)) :
    ∀ j k, Finite ((F.obj j).obj k) := by
  apply finite_stages F h₀
  intro n h k
  have := finite_gemFiber (hd n) (f n) h k
  exact Finite.of_injective ((e n).hom.app k) fun x y hxy => by
    simpa using congrArg ((e n).inv.app k) hxy

end HigherToposTheory.WielandTower
