module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandSingleDegree

/-!
# Controls for the cochain equations in Strom's Theorem 19

The differential is indexed by its target. Thus the same nonzero identity
is a boundary in degree two and a nonboundary in degree zero. The target
here is concentrated in degree zero, outside the positive tensor family.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution.CochainControl

/-- Lift the generator in degree zero. Instability kills its positive squares. -/
theorem projective : Projective (single 0) := by
  intro A B p hp f
  obtain ⟨a, ha⟩ := hp 0 (f.map 0 (singleClass 0))
  let lift : ∀ k, (single 0).grade k →ₗ[ZMod 2] A.grade k
    | 0 => (singleEquiv 0).toLinearMap.smulRight a
    | _ + 1 => 0
  refine ⟨⟨lift, ?_⟩, ?_⟩
  · intro i k x
    cases i with
    | zero => simp only [Nat.add_zero, SquareAction.sq_zero]
    | succ i =>
      change 0 = A.sq (i + 1) k (lift k x)
      cases k with
      | zero => exact (A.unstable (Nat.succ_pos i) _).symm
      | succ k => exact (map_zero (A.sq (i + 1) (k + 1))).symm
  · intro k x
    cases k with
    | zero =>
      change p.map 0 (singleEquiv 0 x • a) = f.map 0 x
      rw [map_smul, ha, ← map_smul]
      congr 1
      apply (singleEquiv 0).injective
      rw [map_smul, singleEquiv_singleClass, smul_eq_mul, mul_one]
    | succ k =>
      have := single_off 0 (k + 1) (Nat.succ_ne_zero k)
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]

def identity : (single 0).Hom (single 0) where
  map _ := LinearMap.id
  comm_sq _ _ _ := rfl

def zeroMap : (single 0).Hom (single 0) where
  map _ := 0
  comm_sq i n _ := (map_zero ((single 0).sq i n)).symm

/-- The identity augmentation followed by contractible pairs in degrees
`(1, 2), (3, 4), …`. -/
def resolution : Resolution (single 0) where
  P _ := single 0
  aug := identity
  d s := if s % 2 = 0 then zeroMap else identity
  projective _ := projective
  onto _ := fun x => ⟨x, rfl⟩
  at_zero := by simp [Function.Exact, identity, zeroMap, Set.mem_range, eq_comm]
  exact := by
    intro s k
    by_cases h : s % 2 = 0
    · have hs : (s + 1) % 2 ≠ 0 := by omega
      simp [h, hs, Function.Exact, identity, zeroMap]
    · have hs : (s + 1) % 2 = 0 := by omega
      simp [h, hs, Function.Exact, identity, zeroMap, Set.mem_range, eq_comm]

/-- Both the cocycle and its primitive take the generator to itself. -/
theorem degree_two :
    resolution.Cycle 2 identity ∧ resolution.Boundary 2 identity ∧
    identity.map 0 (singleClass 0) ≠ 0 ∧
    ∃ g : (resolution.P 1).Hom (single 0), g.map 0 (singleClass 0) ≠ 0 ∧
      ∀ k x, g.map k ((resolution.d 1).map k x) = identity.map k x :=
  ⟨fun _ _ => rfl, ⟨identity, fun _ _ => rfl⟩, singleClass_ne_zero 0,
    identity, singleClass_ne_zero 0, fun _ _ => rfl⟩

/-- Without a restriction on the target the degree-zero conclusion fails. -/
theorem degree_zero :
    resolution.Cycle 0 identity ∧ ¬ resolution.Boundary 0 identity :=
  ⟨fun _ _ => rfl, fun h => singleClass_ne_zero 0 (h 0 (singleClass 0))⟩

end HigherToposTheory.WielandUnstableSquares.TensorResolution.CochainControl
