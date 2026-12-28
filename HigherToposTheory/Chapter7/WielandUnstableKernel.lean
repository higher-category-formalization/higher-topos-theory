module

public import HigherToposTheory.Chapter7.CyclicNervePolynomial
public import Mathlib.Algebra.Exact.Basic

/-!
# Kernels of unstable module maps

In the projective resolution for the Sullivan argument in HTT Warning 7.2.2.31,
the kernel of each surjection supplies the next module to resolve.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M N : UnstableModule} (f : M.Hom N)

/-- The degreewise kernel inherits the squares and Adem relations of the source. -/
def kerObj : UnstableModule :=
  let K : SquareAction := {
    grade k := LinearMap.ker (f.map k)
    sq i k := (M.sq i k).restrict (by
      intro x hx
      rw [LinearMap.mem_ker, f.comm_sq, LinearMap.mem_ker.mp hx, map_zero])
    sq_zero k x := Subtype.ext (M.sq_zero k x.val)
    unstable h x := Subtype.ext (M.unstable h x.val) }
  let incl : K.Hom M.toSquareAction :=
    ⟨fun k => (LinearMap.ker (f.map k)).subtype, fun _ _ _ => rfl⟩
  ⟨K, reflectAdem (N := M) incl (fun _ => Submodule.subtype_injective _)⟩

/-- The inclusion commutes with squares by restriction. -/
def kerIn : (kerObj f).Hom M where
  map k := (LinearMap.ker (f.map k)).subtype
  comm_sq _ _ _ := rfl

/-- The kernel inclusion is injective in every degree. -/
theorem kerIn_injective (k : ℕ) : Function.Injective ((kerIn f).map k) :=
  Submodule.subtype_injective _

/-- The kernel inclusion is exact with the original map in every degree. -/
theorem kerIn_exact (k : ℕ) : Function.Exact ((kerIn f).map k) (f.map k) :=
  LinearMap.exact_subtype_ker_map (f.map k)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
