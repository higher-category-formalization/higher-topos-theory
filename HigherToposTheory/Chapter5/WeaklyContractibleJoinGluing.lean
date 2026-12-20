module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter1.WeakContractibility

import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins

/-!
# Gluing joins along a weakly contractible simplicial set

[HTT Lemma 5.4.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=457)
(April 2017, printed pp. 439–440). The comparison from the pushout of
`A ⋆ B` and `B ⋆ C` over `B` into `(A ⋆ B) ⋆ C` is a categorical
equivalence if `B` is weakly contractible.

The proof uses Lemma 4.2.3.6 to make `B ⟶ A ⋆ B` right anodyne and
Lemma 2.1.2.3 to join that map with `∅ ⟶ C`. The span in the latter
lemma identifies with the gluing span by the right unit isomorphisms.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-- The gluing comparison `(A ⋆ B) ⊔[B] (B ⋆ C) ⟶ (A ⋆ B) ⋆ C`. -/
noncomputable def simplicialJoinGluingMap (A B C : SSet.{u}) :
    pushout (simplicialJoinInr A B) (simplicialJoinInl B C) ⟶
      simplicialJoin (simplicialJoin A B) C :=
  pushout.desc (simplicialJoinInl (simplicialJoin A B) C)
    (simplicialJoinBifunctor.map (simplicialJoinInr A B ×ₘ 𝟙 C))
    (by rw [simplicialJoinInl_naturality])

@[reassoc (attr := simp)]
theorem simplicialJoinGluingMap_inl (A B C : SSet.{u}) :
    pushout.inl (simplicialJoinInr A B) (simplicialJoinInl B C) ≫
      simplicialJoinGluingMap A B C = simplicialJoinInl (simplicialJoin A B) C :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem simplicialJoinGluingMap_inr (A B C : SSet.{u}) :
    pushout.inr (simplicialJoinInr A B) (simplicialJoinInl B C) ≫
      simplicialJoinGluingMap A B C =
        simplicialJoinBifunctor.map (simplicialJoinInr A B ×ₘ 𝟙 C) :=
  pushout.inr_desc _ _ _

open LeanFormalizations.Quasicategories (rightFibrations) in
private theorem isRightAnodyne_simplicialJoinInr_of_weaklyContractible
    (A B : SSet.{u}) (hB : IsWeaklyContractible B) :
    IsRightAnodyne (simplicialJoinInr A B) := by
  let e := simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial B
  have h : e.hom ≫ simplicialJoinBifunctor.map (initial.to A ×ₘ 𝟙 B) =
      simplicialJoinInr A B := by
    simp [e, simplicialJoinInr_naturality]
  rw [← h, isRightAnodyne_iff_rightAnodyneExtensions]
  exact rightFibrations.llp.comp_mem _ _
    (MorphismProperty.of_isIso _ e.hom)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialJoin_map_of_weaklyContractible (initial.to A) hB))

/-- The gluing comparison of HTT Lemma 5.4.5.10 is inner anodyne. -/
theorem innerAnodyneExtensions_simplicialJoinGluingMap (A B C : SSet.{u})
    (hB : IsWeaklyContractible B) : SSet.innerAnodyneExtensions (simplicialJoinGluingMap A B C) := by
  let j := simplicialJoinInr A B
  let k := initial.to C
  let eB := simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial B
  let eAB := simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial (simplicialJoin A B)
  have po : IsPushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (⊥_ SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
      (eAB.inv ≫ pushout.inl j (simplicialJoinInl B C))
      (pushout.inr j (simplicialJoinInl B C)) := by
    refine (IsPushout.of_hasPushout j (simplicialJoinInl B C)).of_iso
      eB eAB (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [eB, eAB, simplicialJoinInl_naturality]
    · simp [eB, simplicialJoinInl_naturality]
    · simp
    · simp
  exact innerAnodyneExtensions_of_isPushout_rightAnodyne_join j
    (isRightAnodyne_simplicialJoinInr_of_weaklyContractible A B hB) k po
    (by
      rw [Category.assoc, simplicialJoinGluingMap_inl, ← cancel_epi eAB.hom]
      rw [eAB.hom_inv_id_assoc]
      simp [eAB, simplicialJoinInl_naturality])
    (simplicialJoinGluingMap_inr A B C)

/-- HTT Lemma 5.4.5.10 for the canonical gluing map and geometric weak contractibility. -/
theorem isCategoricalEquivalence_simplicialJoinGluingMap (A B C : SSet.{u})
    (hB : IsWeaklyContractible B) :
    SimplicialMap.IsCategoricalEquivalence (simplicialJoinGluingMap A B C) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_simplicialJoinGluingMap A B C hB)

end HigherToposTheory
