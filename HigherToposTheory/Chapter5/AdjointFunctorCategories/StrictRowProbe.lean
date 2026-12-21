module

public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

public abbrev I := (Δ[1] : SSet.{u})
public abbrev prismOver (P : SSet.{u}) := Over.mk (fst I P)

/-- A whole row with fixed right functor in its actual interval correspondence.
The parameter can be any simplicial set, including the whole boundary. -/
public def strictRowProbe {C D P : SSet.{u}} (g : D ⟶ C)
    (U : I ⊗ P ⟶ C) (l : P ⟶ D)
    (h : leftCylinderEndpoint 1 P ≫ U = l ≫ g) :
    prismOver P ⟶ totalOver g :=
  (probeEquiv g _).symm
    { base := U
      label := (colored (prismOver P)).ι ≫ snd I P ≫ l
      comm := by
        apply (cancel_epi (finalCylinderEndpointIso P).hom).1
        rw [finalCylinderEndpointIso_hom_ι_assoc, Category.assoc, finalCylinderEndpointIso_hom_ι_assoc,
          leftCylinderEndpoint, Category.assoc, lift_snd_assoc, Category.id_comp]
        exact h }

public theorem strictRowProbe_sourceCoordinate {C D P : SSet.{u}} (g : D ⟶ C)
    (U : I ⊗ P ⟶ C) (l : P ⟶ D)
    (h : leftCylinderEndpoint 1 P ≫ U = l ≫ g) :
    (strictRowProbe g U l h).left ≫ sourceCoordinate g = U := by
  rw [← probeEquiv_base_eq_comp_sourceCoordinate]
  simp only [strictRowProbe, Equiv.apply_symm_apply]

/-- Changing the row parameter keeps the original source and target probes. -/
public theorem strictRowProbe_naturality {C D P Q : SSet.{u}} (g : D ⟶ C)
    (U : I ⊗ P ⟶ C) (l : P ⟶ D) (i : Q ⟶ P)
    (h : leftCylinderEndpoint 1 P ≫ U = l ≫ g)
    (hi : leftCylinderEndpoint 1 Q ≫ I ◁ i ≫ U = (i ≫ l) ≫ g) :
    (I ◁ i) ≫ (strictRowProbe g U l h).left =
      (strictRowProbe g ((I ◁ i) ≫ U) (i ≫ l) hi).left := by
  let w : prismOver Q ⟶ prismOver P := Over.homMk (I ◁ i) (whiskerLeft_fst _ _)
  have e : w ≫ strictRowProbe g U l h =
      strictRowProbe g ((I ◁ i) ≫ U) (i ≫ l) hi := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base]
      simp only [strictRowProbe, Equiv.apply_symm_apply]
      rfl
    · rw [probeEquiv_precomp_label]
      simp only [strictRowProbe, Equiv.apply_symm_apply, coloredMap_ι_assoc]
      change (colored (prismOver Q)).ι ≫ (I ◁ i) ≫ snd I P ≫ l =
        (colored (prismOver Q)).ι ≫ snd I Q ≫ i ≫ l
      rw [whiskerLeft_snd_assoc]
  exact congrArg Over.Hom.left e


/-- Extract the actual left family from the final-color label of a prism
over a fixed right correspondence, retaining its source coordinate. -/
public theorem strictRowProbe_recover {C D P : SSet.{u}} (g : D ⟶ C)
    (v : prismOver P ⟶ totalOver g) :
    ∃ (l : P ⟶ D) (h : leftCylinderEndpoint 1 P ≫ v.left ≫ sourceCoordinate g = l ≫ g),
      v = strictRowProbe g (v.left ≫ sourceCoordinate g) l h := by
  let q := probeEquiv g _ v
  let l := (finalCylinderEndpointIso P).hom ≫ q.label
  have hb : q.base = v.left ≫ sourceCoordinate g := probeEquiv_base_eq_comp_sourceCoordinate g v
  have h : leftCylinderEndpoint 1 P ≫ v.left ≫ sourceCoordinate g = l ≫ g := by
    rw [← hb, ← finalCylinderEndpointIso_hom_ι_assoc, q.comm, Category.assoc]
  refine ⟨l, h, ?_⟩
  apply probeEquiv_ext g
  · simpa only [strictRowProbe, Equiv.apply_symm_apply] using hb
  · simp only [strictRowProbe, Equiv.apply_symm_apply]
    apply (cancel_epi (finalCylinderEndpointIso P).hom).1
    change l = (finalCylinderEndpointIso P).hom ≫ (colored (prismOver P)).ι ≫ snd I P ≫ l
    rw [finalCylinderEndpointIso_hom_ι_assoc, leftCylinderEndpoint, lift_snd_assoc, Category.id_comp]

end
end HigherToposTheory.AdjointFunctorCategories
