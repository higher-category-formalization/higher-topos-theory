module

public import HigherToposTheory.Chapter7.WielandGeneratorLift
public import HigherToposTheory.Chapter7.WielandSumLift
import HigherToposTheory.Chapter7.WielandGeneratorUnique
import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Free unstable modules on graded generators

For the projective resolutions used in the Sullivan argument for HTT Warning
7.2.2.31, take one summand for each generator, including when degrees repeat.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {ι : Type}

/-- The free unstable module with one generator in degree `d i` for each `i`. -/
noncomputable abbrev freeOn (d : ι → ℕ) := moduleSum (fun i => freeOne (d i))

/-- The distinguished generator of the summand indexed by `i`. -/
noncomputable def freeGen (d : ι → ℕ) (i : ι) : (freeOn d).grade (d i) :=
  (sumIn (fun j => freeOne (d j)) i).map (d i) (generator (d i))

/-- Extend a family of homogeneous elements to a morphism of unstable modules. -/
noncomputable def freeLift (d : ι → ℕ) (M : UnstableModule) (x : ∀ i, M.grade (d i)) :
    (freeOn d).Hom M :=
  sumLift (fun i => freeOne (d i)) M (fun i => liftOne (d i) M (x i))

/-- The extension takes each generator to its prescribed value. -/
theorem freeLift_gen (d : ι → ℕ) (M : UnstableModule) (x : ∀ i, M.grade (d i)) (i : ι) :
    (freeLift d M x).map (d i) (freeGen d i) = x i :=
  (sumLift_in (fun j => freeOne (d j)) M (fun j => liftOne (d j) M (x j)) i (d i)
    (generator (d i))).trans (liftOne_generator (d i) M (x i))

/-- Two morphisms from the free module agreeing on the generators agree in every grade. -/
theorem free_ext (d : ι → ℕ) (M : UnstableModule) (f g : (freeOn d).Hom M)
    (h : ∀ i, f.map (d i) (freeGen d i) = g.map (d i) (freeGen d i))
    (k : ℕ) (x : (freeOn d).grade k) : f.map k x = g.map k x := by
  refine sum_ext (fun i => freeOne (d i)) M f g ?_ k x
  intro i l y
  let inclusion := sumIn (fun j => freeOne (d j)) i
  exact generator_ext (d i) (BrownGitler.precomp inclusion f)
    (BrownGitler.precomp inclusion g) (h i) l y

end HigherToposTheory.WielandUnstableSquares.TensorResolution
