module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Exact.Basic

/-!
# Quotients of unstable modules

For the bounded resolution in the Wieland example (HTT Warning 7.2.2.31),
we quotient the target of a square-compatible map by its image in each degree.
The construction also works when the map is not injective.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M N : UnstableModule} (i : M.Hom N)

/-- The degreewise cokernel with the induced unstable module structure.
The image is stable under squares because `i` commutes with them. -/
def coker : UnstableModule where
  grade k := N.grade k ⧸ LinearMap.range (i.map k)
  sq a k := (i.map k).range.mapQ (i.map (k + a)).range (N.sq a k) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.sq a k x, i.comm_sq a k x⟩)
  sq_zero k x := by
    obtain ⟨y, rfl⟩ := (i.map k).range.mkQ_surjective x
    exact congrArg (i.map k).range.mkQ (N.sq_zero k y)
  unstable := by
    intro a k h x
    obtain ⟨y, rfl⟩ := (i.map k).range.mkQ_surjective x
    exact (congrArg (i.map (k + a)).range.mkQ (N.unstable h y)).trans (map_zero _)
  adem := by
    intro a b h k x
    obtain ⟨y, rfl⟩ := (i.map k).range.mkQ_surjective x
    have e := congrArg (i.map (k + b + a)).range.mkQ (N.adem a b h k y)
    simp only [map_sum, map_smul] at e
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    clear e
    generalize_proofs
    generalize k + b + a = d at *
    subst d
    rfl

/-- The canonical projection commutes with squares by construction. -/
def quotientMap : N.Hom (coker i) where
  map k := (i.map k).range.mkQ
  comm_sq _ _ _ := rfl

/-- Every class has a representative in the same degree. -/
theorem quotientMap_surjective (k : ℕ) : Function.Surjective ((quotientMap i).map k) :=
  (i.map k).range.mkQ_surjective

/-- The kernel of the projection is the image in each degree. -/
theorem quotientMap_exact (k : ℕ) : Function.Exact (i.map k) ((quotientMap i).map k) :=
  LinearMap.exact_map_mkQ_range (i.map k)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
