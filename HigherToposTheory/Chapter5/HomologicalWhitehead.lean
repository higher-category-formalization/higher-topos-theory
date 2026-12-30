module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import HigherToposTheory.Chapter5.RealizedMappingCylinder
public import LeanFormalizations.Topology.BasedRelativeCubes

import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import LeanFormalizations.Topology.PointedRelativeExactness
import LeanFormalizations.Topology.RelativeHurewiczDetectionProof

/-!
# Homological Whitehead for simply connected realizations

Work in the actual source subspace of the realized mapping cylinder. Relative vanishing
in the first possible degree gives vanishing of all relative homotopy groups when the map
is an integral homology isomorphism. The cylinder projection recovers the original map.
-/

public section

open CategoryTheory Limits SSet
open scoped Topology

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

open RealizedMappingCylinder

private theorem homotopyMap_eq_book (X : BasedTopPair.{u}) (n : ℕ) :
    (X.homotopyMap (N := Fin (n + 1))) =
      (HigherToposTheory.homotopyGroupMap X.pair.map.hom X.basepoint n : _ → _) := by
  funext b
  induction b using Quotient.inductionOn with
  | h p =>
    rw [BasedTopPair.homotopyMap_mk, HigherToposTheory.homotopyGroupMap_mk]
    rfl

/-- The topological pair consisting of the realized mapping cylinder and its actual source
subspace, based at a point of that subspace. -/
abbrev basedCylinderRange {A B : SSet.{u}} (f : A ⟶ B) (a : sourceSubspace f) :
    BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (sourceSubspace f), a⟩

/-- The degree-one relative homotopy of the actual cylinder source subspace is trivial. -/
theorem cylinderRange_relativeDegreeOne {A B : SSet.{u}} (f : A ⟶ B)
    [PathConnectedSpace (sourceSubspace f)] [SimplyConnectedSpace (toTop.obj (mappingCylinder f))]
    (a : sourceSubspace f) : Subsingleton (RelHomotopySet (Fin 0) (basedCylinderRange f a)) := by
  have h₀ : Subsingleton (HomotopyGroup (Fin 0) (sourceSubspace f) a) :=
    HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  have h₁ : Subsingleton (HomotopyGroup (Option (Fin 0)) (toTop.obj (mappingCylinder f)) a.val) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton
  apply RelHomotopySet.subsingleton_of_injective_of_surjective
  · intro a b _
    exact h₀.elim a b
  · intro b
    exact ⟨default, h₁.elim _ b⟩

/-- Specialize the Shared detector to the actual source subspace of the realized cylinder. -/
theorem firstNonzeroRelativeVanishing_cylinderRange :
    ∀ {A B : SSet.{u}} (f : A ⟶ B),
    SimplyConnectedSpace (SSet.toTop.obj (mappingCylinder f)) →
    SimplyConnectedSpace (sourceSubspace f) →
    ∀ n : ℕ, 0 < n →
      (∀ k < n, ∀ a : sourceSubspace f,
        Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange f a))) →
      IsZero ((singularSubsetPair (sourceSubspace f)).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) →
      ∀ a : sourceSubspace f, Subsingleton (RelHomotopySet (Fin n) (basedCylinderRange f a)) := by
  intro A B f hY hB n hn hLower hH a
  let := hY
  exact _root_.firstNonzeroRelativeVanishing
    (SSet.toTop.obj (mappingCylinder f)) (RealizedMappingCylinder.sourceSubspace f)
    inferInstance hB n hn hLower hH a

private theorem cylinderRange_relativeHomotopy_subsingleton
    {A B : SSet.{u}} (f : A ⟶ B)
    [SimplyConnectedSpace (SSet.toTop.obj (mappingCylinder f))]
    [SimplyConnectedSpace (sourceSubspace f)]
    (h : ∀ n, IsZero ((singularSubsetPair (sourceSubspace f)).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) n))
    (n : ℕ) (a : sourceSubspace f) :
    Subsingleton (RelHomotopySet (Fin n) (basedCylinderRange f a)) := by
  revert a
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact cylinderRange_relativeDegreeOne f
    | succ n => exact firstNonzeroRelativeVanishing_cylinderRange f inferInstance inferInstance (n + 1) (Nat.succ_pos n) ih (h _)

private theorem cylinderRange_inclusion_isWeakHomotopyEquivalence
    {A B : SSet.{u}} (f : A ⟶ B)
    [PathConnectedSpace (SSet.toTop.obj (mappingCylinder f))]
    [PathConnectedSpace (sourceSubspace f)]
    (h : ∀ (n : ℕ) (a : sourceSubspace f),
      Subsingleton (RelHomotopySet (Fin n) (basedCylinderRange f a))) :
    IsWeakHomotopyEquivalence
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(sourceSubspace f, SSet.toTop.obj (mappingCylinder f))) := by
  refine ⟨Function.bijective_of_subsingleton' _, fun a n ↦ ?_⟩
  have hb := RelHomotopySet.bijective_homotopyMap_of_subsingleton n (h n a) (h (n + 1) a)
  rw [homotopyMap_eq_book] at hb
  exact hb

/-- Integral homology detects a weak equivalence on the actual map of simply connected
simplicial realizations. -/
theorem simplyConnectedHomologicalWhitehead {A B : SSet.{u}} (f : A ⟶ B)
    (hA : SimplyConnectedSpace (toTop.obj A)) (hB : SimplyConnectedSpace (toTop.obj B))
    (hf : ∀ n, IsIso (SSet.homologyMap f (AddCommGrpCat.of (ULift.{u} ℤ)) n)) :
    simplicialGeometricWeakEquivalences f := by
  let := hA
  let := hB
  let := simplyConnectedSpace_cylinder f
  let := simplyConnectedSpace_sourceSubspace f
  have hzero := isZero_singularSubsetPair_homology f _ hf
  have hi := cylinderRange_inclusion_isWeakHomotopyEquivalence f
    (cylinderRange_relativeHomotopy_subsingleton f hzero)
  let e : SSet.toTop.obj A ≃ₜ sourceSubspace f :=
    TopCat.homeoOfIso (realizationSourceIsoRange (mappingCylinderPair f))
  let H := e.toHomotopyEquiv
  have he : IsWeakHomotopyEquivalence H.toFun :=
    isWeakHomotopyEquivalence_of_homotopyInverse H.toFun H.invFun
      H.left_inv.some H.right_inv.some
  have hs : IsWeakHomotopyEquivalence (source f).hom := by
    have hSource : (source f).hom = (⟨Subtype.val, continuous_subtype_val⟩ :
        C(sourceSubspace f, SSet.toTop.obj (mappingCylinder f))).comp H.toFun := by
      ext a
      exact (realizationSourceIsoRange_hom_val (mappingCylinderPair f) a).symm
    rw [hSource]
    exact hi.comp he
  change IsWeakHomotopyEquivalence (SSet.toTop.map f).hom
  rw [← source_comp_projection f]
  exact (projection_isWeakHomotopyEquivalence f).comp hs

end

end HigherToposTheory.WallBoundary
