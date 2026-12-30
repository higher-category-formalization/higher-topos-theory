module

import Examples.CoherentGlobalSections
import all Examples.CoherentGlobalSections
import HigherToposTheory.Chapter7.CoherentSpaceProperGlobalSections
import Mathlib.Topology.Order
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.QuasiSeparated

/-!
# Proper global sections on coherent spaces

Instances of [HTT Corollary 7.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798)
(`HigherToposTheory.CoherentSpaceProperGlobalSections`): for a coherent space `X`, the global
sections geometric morphism `Γ : Shv(X) ⟶ 𝒮` is proper (HTT Definition 7.3.1.4).

* The Sierpiński space is finite, hence coherent, and not Hausdorff, so HTT Corollary 7.3.4.11 for
  compact Hausdorff spaces does not apply to it.
* An infinite set with the cofinite topology is Noetherian, hence coherent, and not Hausdorff.
* The linear order `WithTop ℕ` with the initial segments as open subsets is coherent but not
  Noetherian.
-/

open CategoryTheory TopologicalSpace
open HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CoherentSpaceProperGlobalSections

namespace HigherToposTheory.Examples.CoherentSpaceProperGlobalSections

noncomputable section

/-- **Finite spaces.** For every finite space `X`, `Γ : Shv(X) ⟶ 𝒮` is proper. -/
theorem isProperGeometricMorphism_finite (X : Type) [TopologicalSpace X] [Finite X] :
    IsProperGeometricMorphism (SheafToposProducts.sheafGlobalSectionsGeometricMorphism
      (ULift.{1} X) isInfinityTopos_spaces.{0}) :=
  isProperGeometricMorphism_sheafGlobalSections _

/-- **The Sierpiński space** `Prop`, which is coherent but not Hausdorff. -/
example : IsProperGeometricMorphism (SheafToposProducts.sheafGlobalSectionsGeometricMorphism
    (ULift.{1} Prop) isInfinityTopos_spaces.{0}) :=
  isProperGeometricMorphism_finite Prop

/-- The Sierpiński space is not Hausdorff: every neighbourhood of `False` contains `True`. -/
example : ¬ T2Space Prop := fun h ↦ by
  have hd : Disjoint (nhds True) (nhds False) :=
    t2Space_iff_disjoint_nhds.1 h (show True ≠ False from fun e ↦ cast e trivial)
  rw [nhds_true, nhds_false, disjoint_top] at hd
  exact Filter.NeBot.ne inferInstance hd

/-- **The cofinite topology.** For every set `α`, every geometric morphism
`Shv(α_cofinite) ⟶ 𝒮` is proper. -/
theorem isProperGeometricMorphism_cofinite (α : Type)
    (p : GeometricMorphism.{0, 1}
      (sheavesOfSpace (ULift.{1} (CofiniteTopology α)) spaces.{0} : SSet.{1}) spaces.{0}) :
    IsProperGeometricMorphism p := by
  have h := (Homeomorph.ulift.{1, 0} (X := CofiniteTopology α)).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isProperGeometricMorphism_of_sheavesOfSpace_to_spaces _ p

/-- **A coherent space that is not Noetherian.** The initial segments of `WithTop ℕ`. -/
example : IsProperGeometricMorphism (SheafToposProducts.sheafGlobalSectionsGeometricMorphism
    (ULift.{1} (Topology.WithLowerSet (WithTop ℕ))) isInfinityTopos_spaces.{0}) := by
  have h := (Homeomorph.ulift.{1, 0} (X := Topology.WithLowerSet (WithTop ℕ))).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isProperGeometricMorphism_sheafGlobalSections _

end

end HigherToposTheory.Examples.CoherentSpaceProperGlobalSections
