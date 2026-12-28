module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Homotopy rigidity for maps from the mod-two cyclic nerve

Each coordinate is determined by its value on the alternating simplex, even in degree zero.
-/

public section

open CategoryTheory Limits
open HigherToposTheory.ClassifyingSteenrod HigherToposTheory.SimplicialEilenbergMacLane

namespace HigherToposTheory.WielandTower

/-- Homotopic maps from the cyclic nerve to a product of cocycle complexes are equal. -/
theorem cyclic_homotopy_eq {ι : Type} {d : ι → ℕ} {f g : B2 ⟶ gem d}
    (h : SSet.Homotopy f g) : f = g := by
  refine Fan.IsLimit.hom_ext (gemIsLimit d) f g fun i ↦ ?_
  have hi : SSet.Homotopy (f ≫ gemProjection d i) (g ≫ gemProjection d i) :=
    SSet.RelativeMorphism.Homotopy.postcomp h
      (SSet.RelativeMorphism.botEquiv.symm (gemProjection d i)) (by simp)
  change f ≫ gemProjection d i = g ≫ gemProjection d i
  rw [cocycle_eq_smul_barCocycle2 (f ≫ gemProjection d i), evalAlt_eq_of_homotopy hi,
    ← cocycle_eq_smul_barCocycle2]

/-- A pointed homotopy class of maps from the cyclic nerve has a unique representative. -/
theorem cyclic_rel_eq {ι : Type} {d : ι → ℕ} {f g : PMap b2 (gemPoint d)}
    (h : f.Homotopy g) : f = g := by
  apply SSet.RelativeMorphism.ext
  apply cyclic_homotopy_eq
  refine ⟨h.h, h.h₀, h.h₁, ?_⟩
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨_, hx⟩, _⟩
  exact hx.elim

end HigherToposTheory.WielandTower
