module

public import HigherToposTheory.Chapter7.WielandUnstableSum

/-!
# Maps out of direct sums of unstable modules

For the free unstable module on graded generators in the approach to HTT
Warning 7.2.2.31, maps out of the sum are determined by their restrictions
to the individual free modules on one generator.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open scoped Classical

variable {ι : Type} (P : ι → UnstableModule) (N : UnstableModule)

private theorem sumMap_ext (k d : ℕ)
    (u v : (moduleSum P).grade k →ₗ[ZMod 2] N.grade d)
    (h : ∀ i x, u ((sumIn P i).map k x) = v ((sumIn P i).map k x)) : u = v :=
  DirectSum.linearMap_ext (ZMod 2) (M := fun i => (P i).grade k)
    fun i => LinearMap.ext (h i)

/-- Assemble maps from the summands into a single map of unstable modules. -/
noncomputable def sumLift (f : ∀ i, (P i).Hom N) : (moduleSum P).Hom N :=
  let u : ∀ k, (moduleSum P).grade k →ₗ[ZMod 2] N.grade k :=
    fun k => DirectSum.toModule (ZMod 2) ι _ fun i => (f i).map k
  { map := u
    comm_sq := by
      intro a k x
      have hu (i : ι) (d : ℕ) (y : (P i).grade d) :
          u d ((sumIn P i).map d y) = (f i).map d y :=
        DirectSum.toModule_lof (ZMod 2) (M := fun j => (P j).grade d)
          (φ := fun j => (f j).map d) i y
      refine LinearMap.congr_fun (sumMap_ext P N k (k + a)
        ((u (k + a)).comp ((moduleSum P).sq a k))
        ((N.sq a k).comp (u k)) ?_) x
      intro i y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (sumIn P i).comm_sq,
        hu, hu, (f i).comm_sq] }

/-- Restricting the assembled map recovers the given map on each summand. -/
theorem sumLift_in (f : ∀ i, (P i).Hom N) (i : ι) (k : ℕ) (x : (P i).grade k) :
    (sumLift P N f).map k ((sumIn P i).map k x) = (f i).map k x :=
  DirectSum.toModule_lof (ZMod 2) (M := fun j => (P j).grade k) (φ := fun j => (f j).map k) i x

/-- Maps out of the sum agree if they agree on every summand. -/
theorem sum_ext (f g : (moduleSum P).Hom N)
    (h : ∀ i k x, f.map k ((sumIn P i).map k x) = g.map k ((sumIn P i).map k x))
    (k : ℕ) (x : (moduleSum P).grade k) : f.map k x = g.map k x :=
  LinearMap.congr_fun (sumMap_ext P N k k (f.map k) (g.map k) fun i => h i k) x

end HigherToposTheory.WielandUnstableSquares.TensorResolution
