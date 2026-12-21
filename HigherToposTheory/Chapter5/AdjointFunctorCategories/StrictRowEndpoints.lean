module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.StrictRowProbe
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.StrictRowProbe
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.StrictUnit

import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false


/-- The prescribed bottom face of a row lift gives its source coordinate
and forces its restriction in the zero fiber. -/
theorem strictRowProbe_zero {C D P : SSet.{u}} (g : D ⟶ C) (U : I ⊗ (C ⊗ P) ⟶ C)
    (l : C ⊗ P ⟶ D) (h : leftCylinderEndpoint 1 (C ⊗ P) ≫ U = l ≫ g)
    (h₀ : leftCylinderEndpoint 0 (C ⊗ P) ≫ U = fst C P) :
    leftCylinderEndpoint 0 (C ⊗ P) ≫ (strictRowProbe g U l h).left = fst C P ≫ (correspondence g).sourceInclusion := by
  let f : constantProbe (C ⊗ P) 0 ⟶ prismOver (C ⊗ P) :=
    Over.homMk (leftCylinderEndpoint 0 _) (by simp [leftCylinderEndpoint, color])
  have e : f ≫ strictRowProbe g U l h = constantProbeMap (fst C P) 0 ≫ sourceOver g := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, probeEquiv_sourceOver]
      simp only [strictRowProbe, Equiv.apply_symm_apply]
      exact h₀
    · exact ((colored_zero (C ⊗ P)).symm ▸ Subcomplex.isInitialBot).hom_ext _ _
  exact congrArg Over.Hom.left e

/-- The terminal parameter is the actual label, and is uniquely determined
by the map of prisms. -/
theorem strictRowProbe_label_injective {C D P : SSet.{u}} (g : D ⟶ C)
    {U U' : I ⊗ P ⟶ C} {l l' : P ⟶ D} {h h'}
    (e : (strictRowProbe g U l h).left = (strictRowProbe g U' l' h').left) : l = l' := by
  have e' : strictRowProbe g U l h = strictRowProbe g U' l' h' := Over.OverMorphism.ext e
  have e'' := congrArg (fun v ↦ (finalCylinderEndpointIso P).hom ≫ (probeEquiv g _ v).label) e'
  simpa only [strictRowProbe, Equiv.apply_symm_apply, finalCylinderEndpointIso_hom_ι_assoc,
    leftCylinderEndpoint, lift_snd_assoc, Category.id_comp] using e''

theorem strictRowProbe_one {C D P : SSet.{u}} (g : D ⟶ C) (U : I ⊗ P ⟶ C)
    (l : P ⟶ D) (h : leftCylinderEndpoint 1 P ≫ U = l ≫ g) :
    leftCylinderEndpoint 1 P ≫ (strictRowProbe g U l h).left =
      l ≫ (correspondence g).targetInclusion := by
  let f : constantProbe P 1 ⟶ prismOver P :=
    Over.homMk (leftCylinderEndpoint 1 P) (lift_fst _ _)
  have e : f ≫ strictRowProbe g U l h = constantProbeMap l 1 ≫ targetOver g := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, probeEquiv_targetOver]
      simp only [strictRowProbe, Equiv.apply_symm_apply]
      exact h
    · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, probeEquiv_targetOver]
      simp only [strictRowProbe, Equiv.apply_symm_apply, coloredMap_ι_assoc]
      change (colored (constantProbe P 1)).ι ≫ leftCylinderEndpoint 1 P ≫ snd I P ≫ l =
        (colored (constantProbe P 1)).ι ≫ l ≫ 𝟙 D
      simp only [leftCylinderEndpoint, lift_snd_assoc, Category.comp_id]
      exact congrArg ((colored (constantProbe P 1)).ι ≫ ·) (Category.id_comp l)
  exact congrArg Over.Hom.left e

theorem strictRowProbe_ext {C D P : SSet.{u}} (g : D ⟶ C)
    (v w : prismOver P ⟶ totalOver g)
    (hU : v.left ≫ sourceCoordinate g = w.left ≫ sourceCoordinate g)
    (h₁ : leftCylinderEndpoint 1 P ≫ v.left = leftCylinderEndpoint 1 P ≫ w.left) :
    v = w := by
  obtain ⟨l, hl, el⟩ := strictRowProbe_recover g v
  obtain ⟨r, hr, er⟩ := strictRowProbe_recover g w
  rw [el, er, strictRowProbe_one, strictRowProbe_one] at h₁
  have e : l = r := by
    apply (cancel_mono (correspondence g).target).1
    apply pullback.hom_ext
    · exact h₁
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [el, er]
  congr 1

theorem rowSourceInclusion_over {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).sourceInclusion ≫ (totalOver g).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := Over.w (sourceOver g)

theorem row_isCocartesianFibration {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C}
    (F : (correspondence g).Cylinder (correspondence g).sourceInclusion
      (f ≫ (correspondence g).targetInclusion))
    (hF : ∀ x, IsCocartesianEdge (totalOver g).hom
      (IntervalCorrespondence.intervalEdge x ≫ F.hom)) :
    IsCocartesianFibration (totalOver g).hom := by
  let : InnerFibration (correspondence g).projection := innerFibration_totalOver g
  exact (correspondence g).isCocartesianFibration_of_associatedLeft ⟨F, hF⟩

end

end HigherToposTheory.AdjointFunctorCategories
