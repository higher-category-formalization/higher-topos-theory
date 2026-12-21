module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RelativeRowRestriction

import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.AdjointFunctorCategories

/-- Replace two cylinder comparisons by categorical-anodyne inclusions into
a common cylinder, preserving their original maps and common source. -/
theorem commonCylinderUnder {C P R M : SSet.{u}}
    (s : C ⟶ P) (t : C ⟶ R) [Mono s] [Mono t]
    (p : P ⟶ M) (r : R ⟶ M)
    (hp : categoricalEquivalences p) (hr : categoricalEquivalences r)
    (h : s ≫ p = t ≫ r) :
    ∃ (Q : SSet.{u}) (i : P ⟶ Q) (j : R ⟶ Q) (q : Q ⟶ M),
      categoricalAnodyneExtensions i ∧ categoricalAnodyneExtensions j ∧
      s ≫ i = t ≫ j ∧ i ≫ q = p ∧ j ≫ q = r ∧
      (monomorphisms SSet.{u}).rlp q := by
  let b := pushout.desc p r h
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp b
  let i := pushout.inl s t ≫ F.i
  let j := pushout.inr s t ≫ F.i
  let : Mono F.i := F.hi
  let : Mono (pushout.inl s t) :=
    IsStableUnderCobaseChange.of_isPushout (P := monomorphisms SSet.{u})
      (IsPushout.of_hasPushout s t) (show (monomorphisms SSet.{u}) t from inferInstanceAs (Mono t))
  let : Mono (pushout.inr s t) :=
    IsStableUnderCobaseChange.of_isPushout (P := monomorphisms SSet.{u})
      (IsPushout.of_hasPushout s t).flip (show (monomorphisms SSet.{u}) s from inferInstanceAs (Mono s))
  have mi : Mono i := mono_comp (pushout.inl s t) F.i
  have mj : Mono j := mono_comp (pushout.inr s t) F.i
  have hP : i ≫ F.p = p := by
    change (pushout.inl s t ≫ F.i) ≫ F.p = p
    rw [Category.assoc, F.fac, pushout.inl_desc]
  have hR : j ≫ F.p = r := by
    change (pushout.inr s t ≫ F.i) ≫ F.p = r
    rw [Category.assoc, F.fac, pushout.inr_desc]
  have hQ := categoricalEquivalence_of_rlp_monomorphisms F.hp
  refine ⟨F.Z, i, j, F.p, ⟨mi, ?_⟩, ⟨mj, ?_⟩, ?_, hP, hR, F.hp⟩
  · exact categoricalEquivalences.of_postcomp i F.p hQ (hP.symm ▸ hp)
  · exact categoricalEquivalences.of_postcomp j F.p hQ (hR.symm ▸ hr)
  · exact pushout.condition_assoc _

end HigherToposTheory.AdjointFunctorCategories
