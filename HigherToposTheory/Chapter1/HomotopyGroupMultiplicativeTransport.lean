module

public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import all HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-! # Multiplicative change of basepoint

The Book's path equivalence respects the group structure in positive degree,
including the fundamental group. This lets one test elementwise prime-power
torsion at a chosen point in a path-connected coefficient space.

The collar and path-space calculation adapts the
[Wieland verification fixture](https://github.com/windshower/higher-topos-theory/blob/1ecccd10c7a1e0cb238d7e990de4c6376080ccbc/verification/Wieland/proofs/BasepointTorsion.lean)
for [HTT Warning 7.2.2.31, printed p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754).
-/

open scoped unitInterval Topology Topology.Homotopy

namespace HigherToposTheory

noncomputable section

variable {X : Type*} [TopologicalSpace X] {x y : X}
variable {N : Type*} {γ : Path x y}

/-- A moving-basepoint homotopy is a cube of paths with constant boundary value γ. -/
private def pathCube {f : Ω^ N X x} {g : Ω^ N X y} (H : GenLoop.HomotopyAlong γ f g) :
    Ω^ N C(I, X) γ.toContinuousMap :=
  ⟨(H.toHomotopy.toContinuousMap.comp (.prodSwap : C((I^N) × I, I × (I^N)))).curry,
    fun z hz ↦ ContinuousMap.ext fun t ↦ H.map_boundary t z hz⟩

/-- Concatenate two moving-basepoint homotopies in a cube coordinate while the
time parameter follows the same path in each factor. -/
private def homotopyAlongTransAt [DecidableEq N] (i : N)
    {f₀ f₁ : Ω^ N X x} {g₀ g₁ : Ω^ N X y}
    (H : GenLoop.HomotopyAlong γ f₀ g₀) (J : GenLoop.HomotopyAlong γ f₁ g₁) :
    GenLoop.HomotopyAlong γ (_root_.GenLoop.transAt i f₀ f₁) (_root_.GenLoop.transAt i g₀ g₁) := by
  let r := _root_.GenLoop.transAt i (pathCube H) (pathCube J)
  refine { toContinuousMap := r.val.uncurry.comp (.prodSwap : C(I × (I^N), (I^N) × I))
           map_zero_left := ?_
           map_one_left := ?_
           map_boundary := ?_ }
  · intro z
    change (r z) 0 = _root_.GenLoop.transAt i f₀ f₁ z
    simp only [r, _root_.GenLoop.transAt, _root_.GenLoop.coe_copy]
    split
    · exact H.toHomotopy.map_zero_left _
    · exact J.toHomotopy.map_zero_left _
  · intro z
    change (r z) 1 = _root_.GenLoop.transAt i g₀ g₁ z
    simp only [r, _root_.GenLoop.transAt, _root_.GenLoop.coe_copy]
    split
    · exact H.toHomotopy.map_one_left _
    · exact J.toHomotopy.map_one_left _
  · intro t z hz
    exact congrArg (fun q : C(I, X) ↦ q t) (r.property z hz)

public section

/-- Changing basepoint along γ preserves the group product in every positive degree,
with Mathlib's ordering of the two concatenated cubes. -/
theorem homotopyGroupEquivOfPath_mul (γ : Path x y) (j : ℕ) (a b : π_ (j + 1) X x) :
    homotopyGroupEquivOfPath γ (a * b) =
      homotopyGroupEquivOfPath γ a * homotopyGroupEquivOfPath γ b := by
  refine Quotient.inductionOn₂ a b ?_
  intro f g
  let i : Fin (j + 1) := 0
  refine (congrArg (homotopyGroupEquivOfPath γ) (HomotopyGroup.mul_spec (i := i) (p := f) (q := g))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)
    (p := GenLoop.transport γ f) (q := GenLoop.transport γ g)).symm
  exact Quotient.sound ((homotopyAlongTransAt i (GenLoop.collarHomotopyAlong γ g)
    (GenLoop.collarHomotopyAlong γ f)).homotopic_transport.symm)

/-- The multiplicative equivalence has the original Book path-transport as its
underlying equivalence. -/
@[expose] def homotopyGroupMulEquivOfPath (γ : Path x y) (j : ℕ) : π_ (j + 1) X x ≃* π_ (j + 1) X y where
  toEquiv := homotopyGroupEquivOfPath γ
  map_mul' := homotopyGroupEquivOfPath_mul γ j

@[simp] theorem homotopyGroupMulEquivOfPath_toEquiv (γ : Path x y) (j : ℕ) :
    (homotopyGroupMulEquivOfPath γ j).toEquiv = (homotopyGroupEquivOfPath γ :
      π_ (j + 1) X x ≃ π_ (j + 1) X y) := rfl

/-- Naturality as an equality of homomorphisms, also for spaces in different universes. -/
theorem homotopyGroupMulEquivOfPath_naturality {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (γ : Path x y) (j : ℕ) :
    (homotopyGroupMap F y j).comp (homotopyGroupMulEquivOfPath γ j).toMonoidHom =
      (homotopyGroupMulEquivOfPath (γ.map F.continuous) j).toMonoidHom.comp
        (homotopyGroupMap F x j) := by
  exact MonoidHom.ext (homotopyGroupMap_equivOfPath F γ j)

/-- The same exponent annihilates a class before and after basepoint change. -/
theorem homotopyGroupEquivOfPath_pow_eq_one_iff (γ : Path x y) (j m : ℕ) (a : π_ (j + 1) X x) :
    (homotopyGroupEquivOfPath γ a) ^ m = 1 ↔ a ^ m = 1 := by
  let e := homotopyGroupMulEquivOfPath γ j
  change e a ^ m = 1 ↔ _
  rw [← map_pow, ← map_one e]
  exact e.injective.eq_iff

/-- Along a specified path, every element killed by a power of p at x gives the
same torsion condition at y. The exponent may depend on the element. -/
theorem pPowerTorsion_of_path (p j : ℕ) (γ : Path x y)
    (hx : ∀ a : π_ (j + 1) X x, ∃ k : ℕ, a ^ (p ^ k) = 1) :
    ∀ b : π_ (j + 1) X y, ∃ k : ℕ, b ^ (p ^ k) = 1 := by
  let e := homotopyGroupMulEquivOfPath γ j
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨k, hk⟩ := hx a
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- On a path-connected space the p-power torsion assumption of Wieland's
warning in all positive degrees can be tested at one chosen point. -/
theorem pPowerTorsion_all_basepoints_iff [PathConnectedSpace X] (p : ℕ) (x : X) :
    (∀ y : X, ∀ j : ℕ, ∀ b : π_ (j + 1) X y, ∃ k : ℕ, b ^ (p ^ k) = 1) ↔
      ∀ j : ℕ, ∀ a : π_ (j + 1) X x, ∃ k : ℕ, a ^ (p ^ k) = 1 :=
  ⟨fun h ↦ h x, fun hx y j ↦ pPowerTorsion_of_path p j (PathConnectedSpace.somePath x y) (hx j)⟩

end
end
end HigherToposTheory
