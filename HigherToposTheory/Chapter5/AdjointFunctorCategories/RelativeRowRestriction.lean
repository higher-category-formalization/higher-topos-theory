module

public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (vertexFiberMap)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

private abbrev Pt := (Δ[0] : SSet.{u})

/-- Maps whose restriction to the given copy of C is literally x. -/
abbrev fixedRestriction {C P X : SSet.{u}} (s : C ⟶ P) (x : ((ihom C).obj X) _⦋0⦌) :=
  pullback ((pre s).app X) (SSet.const (X := Pt) x)

private theorem restriction_comm {C P Q X : SSet.{u}} (s : C ⟶ P) (j : P ⟶ Q) :
    (pre j).app X ≫ (pre s).app X = (pre (s ≫ j)).app X := by
  simp only [pre_map, NatTrans.comp_app]

/-- Restriction along j in the actual strict fibers at the same vertex. -/
def fixedRestrictionMap {C P Q X : SSet.{u}} (s : C ⟶ P) (j : P ⟶ Q)
    (x : ((ihom C).obj X) _⦋0⦌) : fixedRestriction (s ≫ j) x ⟶ fixedRestriction s x :=
  vertexFiberMap ((pre (s ≫ j)).app X) ((pre s).app X) ((pre j).app X)
    (restriction_comm s j) (SSet.const x)

theorem fixedRestrictionMap_rlp {C P Q X : SSet.{u}} [X.Quasicategory]
    (s : C ⟶ P) (j : P ⟶ Q) (hj : categoricalAnodyneExtensions j)
    (x : ((ihom C).obj X) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (fixedRestrictionMap s j x) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_vertexFiberMap _ _ _ (restriction_comm s j) (SSet.const x)) hj.rlp_pre

/-- A fixed-restriction vertex over a common cylinder is initial on one
side exactly when it is initial on the other side. The two inclusions
under the given copy of C must be categorical anodyne. -/
theorem initial_fixedRestriction_via_common {C P R Q X : SSet.{u}} [X.Quasicategory]
    (s : C ⟶ P) (t : C ⟶ R) (i : P ⟶ Q) (j : R ⟶ Q)
    (h : s ≫ i = t ≫ j) (hi : categoricalAnodyneExtensions i) (hj : categoricalAnodyneExtensions j)
    (x : ((ihom C).obj X) _⦋0⦌)
    (v : (fixedRestriction (s ≫ i) x) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (fixedRestriction s x) ((fixedRestrictionMap s i x).app _ v) ↔
      LeanFormalizations.Quasicategories.IsInitial (fixedRestriction t x) ((fixedRestrictionMap t j x).app _ (h ▸ v)) := by
  have hKanP : trivialKanFibrations (fixedRestrictionMap s i x) := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact fixedRestrictionMap_rlp s i hi x
  have hKanR : trivialKanFibrations (fixedRestrictionMap t j x) := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact fixedRestrictionMap_rlp t j hj x
  have hq (a b : C ⟶ Q) (eq : a = b) (w : (fixedRestriction a x) _⦋0⦌) :
      LeanFormalizations.Quasicategories.IsInitial (fixedRestriction a x) w ↔
        LeanFormalizations.Quasicategories.IsInitial (fixedRestriction b x) (eq ▸ w) := by
    subst b
    rfl
  exact (isInitial_iff_of_trivialKanFibrations hKanP v).symm.trans
    ((hq _ _ h v).trans (isInitial_iff_of_trivialKanFibrations hKanR (h ▸ v)))

end
end HigherToposTheory.AdjointFunctorCategories
