module

public import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
public import HigherToposTheory.Chapter7.EilenbergMacLaneDelooping

/-!
# Connected pointed objects and group objects of an ∞-topos (HTT Lemma 7.2.2.11)

Let `X` be an ∞-topos. Write `p : Fun(Δ¹, X) ⟶ X^{Δᵒᵖ}` for the functor that takes a morphism to
the underlying groupoid of its Čech nerve (`cechUnderlyingGroupoid`).
[HTT Lemma 7.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=745) (printed p. 727) has
two parts.

1. The functor `p` restricts to an equivalence from the connected pointed objects of `X` to
   `Grp(X)`: `IsInfinityTopos.isCategoricalEquivalence_connectedPointed_groupObjects`.
2. For `n ≥ 1` the essential image of `p|EM_n(X)` is the essential image of the composition
   `Grp(EM_{n-1}(X)) ⊆ Grp(X_*) ⟶ Grp(X)`:
   `IsInfinityTopos.essImage_eilenbergMacLaneObjects_eq_groupObjects`.

`ConnectedPointedObjects` and `EilenbergMacLaneGroupObjects`, which come from the draft pull request
higher-category-formalization/higher-topos-theory#1480 by ochachacha, prove both parts under the
hypothesis that every groupoid object is effective. For an ∞-topos this hypothesis is a theorem
(`SiteSheafUniversalProperty.giraud`), so here it is removed.

In part (2) the ∞-category `Grp(EM_m(X))` is the ∞-category of group objects of the ∞-category
`EM_m(X)`. The composition is `eilenbergMacLaneGroupObjectsToGrp`. It takes a group object of
`EM_m(X)` to the simplicial object of the targets `x` of its terms `1 ⟶ x`
(`eilenbergMacLaneGroupObjectsToGrp_ι`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The composition `Grp(EM_m(C)) ⊆ Grp(C_*) ⟶ Grp(C)` of HTT Lemma 7.2.2.11(2): the inclusion
followed by the functor which forgets the base points. -/
def eilenbergMacLaneGroupObjectsToGrp {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    (groupObjects (eilenbergMacLaneObjects C m : SSet.{u}) : SSet.{u}) ⟶
      (groupObjects C : SSet.{u}) :=
  letI := hC.quasicategory
  groupObjectsEilenbergMacLaneComparison hC m ≫
    Subcomplex.homOfLE (eilenbergMacLaneGroupObjects_le_groupObjects C m) ≫
      groupObjectsForget C hC.admitsFiniteColimits_op

/-- As a functor to simplicial objects of `C`, the composition `Grp(EM_m(C)) ⟶ Grp(C)` is
postcomposition with the functor `EM_m(C) ⟶ C` that takes `1 ⟶ x` to `x`. -/
theorem eilenbergMacLaneGroupObjectsToGrp_ι {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneGroupObjectsToGrp hC m ≫ (groupObjects C).ι =
      (groupObjects _).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m) ≫
          pointedObjectsTarget C) := by
  have := hC.quasicategory
  have h := groupObjectsEilenbergMacLaneComparison_ι hC m
  rw [eilenbergMacLaneGroupObjectsToGrp, Category.assoc, Category.assoc, groupObjectsForget_ι,
    Subcomplex.homOfLE_ι_assoc, ← Category.assoc, h, Category.assoc, Functor.map_comp]

/-- The functor `p` of HTT Lemma 7.2.2.11 on connected pointed objects, with values in the group
objects, is the restriction of `p : Fun(Δ¹, C) ⟶ C^{Δᵒᵖ}`. -/
theorem cechUnderlyingGroupoidConnectedPointedToGroupObjects_ι {C : SSet.{u}}
    (hC : ConnectivityAmbient C) :
    letI := hC.quasicategory
    cechUnderlyingGroupoidConnectedPointedToGroupObjects hC ≫ (groupObjects C).ι =
      (connectedPointedObjects C).ι ≫ cechUnderlyingGroupoid C hC.hasZeroTruncationLimits := by
  have := hC.quasicategory
  exact cechUnderlyingGroupoidSubcomplex_ι _ _ _ _

section InfinityTopos

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **HTT Lemma 7.2.2.11(1).** For an ∞-topos `X` the functor `p`, which takes a morphism to the
underlying groupoid of its Čech nerve, restricts to an equivalence of ∞-categories from the
connected pointed objects of `X` to `Grp(X)`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_connectedPointed_groupObjects :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidConnectedPointedToGroupObjects hX.connectivityAmbient) :=
  hX.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_groupObjects
    (SiteSheafUniversalProperty.giraud hX).2.2.2

/-- **HTT Lemma 7.2.2.11(2).** Let `X` be an ∞-topos and `n ≥ 1`. The essential image of the
restriction to `EM_n(X)` of `p : Fun(Δ¹, X) ⟶ X^{Δᵒᵖ}` coincides with the essential image of the
composition `Grp(EM_{n-1}(X)) ⊆ Grp(X_*) ⟶ Grp(X)`. Both are taken in `X^{Δᵒᵖ}`, of which `Grp(X)`
is a full subcategory. -/
theorem IsInfinityTopos.essImage_eilenbergMacLaneObjects_eq_groupObjects {n : ℕ} (hn : 1 ≤ n) :
    letI := hX.connectivityAmbient.quasicategory
    (mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫
        cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits)).essImage =
      (mapHomotopyCategory (eilenbergMacLaneGroupObjectsToGrp hX.connectivityAmbient (n - 1) ≫
        (groupObjects X).ι)).essImage := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  ext y
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have h := hX.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m y
  have hiso := isIso_groupObjectsEilenbergMacLaneComparison hC m
  constructor
  · rintro ⟨v, ⟨e⟩⟩
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
    obtain ⟨H, ⟨e'⟩⟩ := h.1 ⟨v.1, mem_eilenbergMacLaneObjects_iff.1 v.2, ⟨e⟩⟩
    obtain ⟨H, rfl⟩ : ∃ H', (groupObjectsEilenbergMacLaneComparison hC m).app (op ⦋0⦌) H' = H :=
      ⟨(inv (groupObjectsEilenbergMacLaneComparison hC m)).app (op ⦋0⦌) H,
        ConcreteCategory.congr_hom (congr_app
          (IsIso.inv_hom_id (groupObjectsEilenbergMacLaneComparison hC m)) (op ⦋0⦌)) H⟩
    exact ⟨HomotopyCategory.mk H, ⟨e'⟩⟩
  · rintro ⟨H, ⟨e⟩⟩
    obtain ⟨H, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective H
    obtain ⟨v, hv, ⟨e'⟩⟩ := h.2
      ⟨(groupObjectsEilenbergMacLaneComparison hC m).app (op ⦋0⦌) H, ⟨e⟩⟩
    exact ⟨HomotopyCategory.mk ⟨v, mem_eilenbergMacLaneObjects_iff.2 hv⟩, ⟨e'⟩⟩

end InfinityTopos

end

end HigherToposTheory
