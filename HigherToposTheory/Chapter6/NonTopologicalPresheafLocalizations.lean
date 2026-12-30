module

public import HigherToposTheory.Chapter6.NonTopologicalLocalizations
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence
public import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
public import HigherToposTheory.Chapter7.SheafLimitEquivalence

import HigherToposTheory.Chapter6.TopologicalLocalModelHypercompletion
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.MonomorphismClassLocalization
import all HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization

/-!
# A left exact localization of presheaves which comes from no Grothendieck topology

[HTT Remark 6.1.0.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=548) (April 9, 2017,
printed p. 530) asks for a description of the left exact localizations of `P(C)`, for a small
∞-category `C`:

> We will introduce a theory of Grothendieck topologies on ∞-categories in §6.2.2 and show that
> every Grothendieck topology on `C` determines a left exact localization of `P(C)`. However, it
> turns out that not every ∞-topos arises via this construction.

The first sentence is HTT Proposition 6.2.2.7
(`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves`). This module proves the
second one, for a fixed small ∞-category `C`.

## Main results

Let `J` be a Grothendieck topology on a small ∞-category `C`. The hypercomplete `J`-sheaves are the
objects of `P(C)` with the property `hypercompleteSiteSheafProperty J`.

* `exists_isAccessibleLeftExactLocalization_hypercompleteSiteSheaves`: the hypercomplete sheaves
  form an accessible left exact localization of `P(C)`, hence an ∞-topos
  (`isInfinityTopos_hypercompleteSiteSheaves`).
* `exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff`: the hypercomplete `J`-sheaves
  are the `J'`-sheaves for some Grothendieck topology `J'` on `C` if and only if `Shv_J(C)` is
  hypercomplete.
* `exists_accessibleLeftExactLocalization_presheaves_forall_siteSheafProperty_ne`: there are a small
  ∞-category `C` and an accessible left exact localization of `P(C)`, stable under equivalence,
  which is not `Shv_J(C)` for any Grothendieck topology `J` on `C`.

The example is `C = N(Opens X)` for the coherent space `X` of HTT Counterexample 6.5.4.5, with the
hypercomplete sheaves on `X`
(`forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_sequences`). The same holds for every
topological space whose ∞-topos of sheaves is not hypercomplete
(`forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space`).

## Scope

The full subcategories here are stable under equivalence, so the result says that the localization
`Shv(X)^∧` of `P(C)` is not equivalent, as a localization of `P(C)`, to the sheaves for a topology
on `C`. This answers the question of the remark about the left exact localizations of `P(C)`. The
sentence quoted above can also be read as saying that some ∞-topos is not equivalent to the sheaves
on any small ∞-category with a Grothendieck topology. That statement is not addressed here.

## Proof

By HTT Proposition 6.2.2.7 the `J'`-sheaves are a topological localization of `P(C)`. The
hypercomplete `J`-sheaves are a cotopological localization of the topological localization
`Shv_J(C)`, so by the uniqueness of this factorization (HTT Remark 6.5.2.20) they are topological
only if `Shv_J(C)` is hypercomplete. See `HigherToposTheory.Chapter6.NonTopologicalLocalizations`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) :=
  isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))

/-- **Sheafification is an accessible left exact topological localization.** For a Grothendieck
topology `J` on a small ∞-category `C`, the inclusion of the `J`-sheaves into `P(C)` has a left
adjoint which is left exact, accessible and topological (HTT Proposition 6.2.2.7 and Corollary
6.2.1.6). -/
theorem exists_isAccessibleLeftExactLocalization_siteSheaves (J : InfinityGrothendieckTopology C) :
    ∃ L : presheaves C ⟶ (siteSheaves J : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (siteSheafProperty J) L ∧
        IsTopologicalLocalization.{u + 1, u} L := by
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hX : IsInfinityTopos.{u, u + 1} (presheaves C) := isInfinityTopos_presheaves C
  obtain ⟨L, hL, hW⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  have htop : IsTopologicalLocalization.{u + 1, u} L :=
    ⟨isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL, hW⟩
  have hLex : IsLeftExact L := htop.isLeftExact hX
  -- The sheaves are the objects which are local for the monomorphisms inverted by `L`.
  have hEq : topologicalPart L = siteSheafProperty J := by
    refine le_antisymm (fun z hz f hf ↦ hz f ⟨?_, isMonomorphism_of_mem_coveringMonos J hf⟩)
      (le_topologicalPart hL)
    exact (mem_invertedArrows_iff_sees hL f).2 fun y hy ↦ hy f hf
  have key : ∀ {Q : ObjectProperty (presheaves C).HomotopyCategory}, topologicalPart L = Q →
      ∃ L₁ : presheaves C ⟶ (fullSubcategory (presheaves C) Q : SSet.{u + 1}),
        IsAccessibleLeftExactLocalization Q L₁ ∧ IsTopologicalLocalization.{u + 1, u} L₁ := by
    rintro Q rfl
    obtain ⟨L₁, -, hacc, htop₁⟩ := hX.exists_topologicalLocalization_localObjectsFor
      Set.inter_subset_right (hLex.isPullbackStable_invertedMonomorphisms hX)
    exact ⟨L₁, hacc, htop₁⟩
  exact key hEq

/-- **The hypercomplete sheaves.** The objects of `P(C)` which are `J`-sheaves and are hypercomplete
as objects of the ∞-topos `Shv_J(C)`. The full subcategory of `P(C)` on these objects is
`Shv_J(C)^∧`. -/
@[expose] def hypercompleteSiteSheafProperty (J : InfinityGrothendieckTopology C) :
    ObjectProperty (presheaves C).HomotopyCategory :=
  hypercompleteObjectsOver (siteSheafProperty J)

instance isClosedUnderIsomorphisms_hypercompleteSiteSheafProperty
    (J : InfinityGrothendieckTopology C) :
    (hypercompleteSiteSheafProperty J).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_hypercompleteObjectsOver

/-- A hypercomplete sheaf is a sheaf. -/
theorem hypercompleteSiteSheafProperty_le (J : InfinityGrothendieckTopology C) :
    hypercompleteSiteSheafProperty J ≤ siteSheafProperty J :=
  hypercompleteObjectsOver_le _

/-- The hypercomplete sheaves, as objects of `Shv_J(C)`, are its hypercomplete objects. -/
theorem restrictObjectProperty_hypercompleteSiteSheafProperty (J : InfinityGrothendieckTopology C) :
    restrictObjectProperty (hypercompleteSiteSheafProperty J) (siteSheafProperty J) =
      hypercompleteObjects (siteSheaves J : SSet.{u + 1}) :=
  restrictObjectProperty_hypercompleteObjectsOver _

/-- **Hypercomplete sheaves are a left exact localization of presheaves.** For a Grothendieck
topology `J` on a small ∞-category `C`, the inclusion of the hypercomplete `J`-sheaves into `P(C)`
has a left exact accessible left adjoint. -/
theorem exists_isAccessibleLeftExactLocalization_hypercompleteSiteSheaves
    (J : InfinityGrothendieckTopology C) :
    ∃ L : presheaves C ⟶
        (fullSubcategory (presheaves C) (hypercompleteSiteSheafProperty J) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (hypercompleteSiteSheafProperty J) L :=
  let ⟨_, hL₁, _⟩ := exists_isAccessibleLeftExactLocalization_siteSheaves J
  hL₁.exists_hypercompleteObjectsOver (isInfinityTopos_presheaves C)

/-- The hypercomplete sheaves on a small ∞-category with a Grothendieck topology form an ∞-topos. -/
theorem isInfinityTopos_hypercompleteSiteSheaves (J : InfinityGrothendieckTopology C) :
    IsInfinityTopos.{u, u + 1}
      (fullSubcategory (presheaves C) (hypercompleteSiteSheafProperty J) : SSet.{u + 1}) :=
  let ⟨_, hL⟩ := exists_isAccessibleLeftExactLocalization_hypercompleteSiteSheaves J
  hL.isInfinityTopos (isInfinityTopos_presheaves C)

/-- **The hypercomplete sheaves are a topological localization only if every sheaf is
hypercomplete.** -/
theorem isTopologicalReflectiveSubcategory_hypercompleteSiteSheafProperty_iff
    (J : InfinityGrothendieckTopology C) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (hypercompleteSiteSheafProperty J) ↔
      hypercompletion (siteSheaves J : SSet.{u + 1}) = ⊤ :=
  let ⟨_, hL₁, htop⟩ := exists_isAccessibleLeftExactLocalization_siteSheaves J
  hL₁.isTopological_hypercompleteObjectsOver_iff (isInfinityTopos_presheaves C) htop

/-- **HTT Remark 6.1.0.7, for one topology.** Let `J` be a Grothendieck topology on a small
∞-category `C`. The hypercomplete `J`-sheaves are the `J'`-sheaves for some Grothendieck topology
`J'` on `C` if and only if `Shv_J(C)` is hypercomplete. In that case `J' = J`
(`eq_of_siteSheafProperty_eq_hypercompleteSiteSheafProperty`). -/
theorem exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff
    (J : InfinityGrothendieckTopology C) :
    (∃ J' : InfinityGrothendieckTopology C,
        siteSheafProperty J' = hypercompleteSiteSheafProperty J) ↔
      hypercompletion (siteSheaves J : SSet.{u + 1}) = ⊤ := by
  rw [← isTopologicalReflectiveSubcategory_hypercompleteSiteSheafProperty_iff]
  exact ⟨fun ⟨J', h⟩ ↦ h ▸ isTopologicalReflectiveSubcategory_siteSheaves J',
    fun h ↦ exists_siteSheafProperty_eq _ h⟩

/-- If the hypercomplete `J`-sheaves are the `J'`-sheaves, then `J' = J`. -/
theorem eq_of_siteSheafProperty_eq_hypercompleteSiteSheafProperty
    {J J' : InfinityGrothendieckTopology C}
    (h : siteSheafProperty J' = hypercompleteSiteSheafProperty J) : J' = J :=
  siteSheafProperty_injective (h.trans (hypercompleteObjectsOver_eq_of_hypercompletion_eq_top
    ((exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff J).1 ⟨J', h⟩)))

/-- **HTT Remark 6.1.0.7, the negative form.** If `Shv_J(C)` is not hypercomplete, then the left
exact localization `Shv_J(C)^∧` of `P(C)` is not the localization determined by a Grothendieck
topology on `C`. -/
theorem forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty
    {J : InfinityGrothendieckTopology C}
    (hne : hypercompletion (siteSheaves J : SSet.{u + 1}) ≠ ⊤)
    (J' : InfinityGrothendieckTopology C) :
    siteSheafProperty J' ≠ hypercompleteSiteSheafProperty J := fun h ↦
  hne ((exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff J).1 ⟨J', h⟩)

/-! ### Topological spaces -/

/-- The site `N(Opens X)` of a topological space `X` has a hypercomplete ∞-topos of sheaves if and
only if the ∞-topos `Shv(X)` of HTT Definition 7.3.3.1 is hypercomplete. -/
theorem hypercompletion_siteSheaves_openGrothendieckTopology_eq_top_iff (X : Type u)
    [TopologicalSpace X] :
    hypercompletion (siteSheaves (openGrothendieckTopology X) : SSet.{u + 1}) = ⊤ ↔
      hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ := by
  let : (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [siteSheaves_eq_sheavesOnSite]
  exact hypercompletion_eq_top_iff_of_iso (sheavesOnSiteIsoSheavesOfSpaceULift X)

/-- **HTT Remark 6.1.0.7, for a topological space.** Let `X` be a topological space such that the
∞-topos `Shv(X)` is not hypercomplete. Then the left exact localization `Shv(X)^∧` of
`P(N(Opens X))` is not the localization determined by a Grothendieck topology on `N(Opens X)`. -/
theorem forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space {X : Type u}
    [TopologicalSpace X]
    (hne : hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ≠ ⊤)
    (J : InfinityGrothendieckTopology (nerve (Opens X))) :
    siteSheafProperty J ≠ hypercompleteSiteSheafProperty (openGrothendieckTopology X) :=
  forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty
    (fun h ↦ hne ((hypercompletion_siteSheaves_openGrothendieckTopology_eq_top_iff X).1 h)) J

/-- **HTT Remark 6.1.0.7, for the space of HTT Counterexample 6.5.4.5.** Let `X` be the product of
countably many copies of the space with three points of that counterexample. The hypercomplete
sheaves on `X` are not the sheaves for any Grothendieck topology on `N(Opens X)`. -/
theorem forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_sequences
    (J : InfinityGrothendieckTopology (nerve (Opens ThreePointSpace.Sequences.{u}))) :
    siteSheafProperty J ≠
      hypercompleteSiteSheafProperty (openGrothendieckTopology ThreePointSpace.Sequences.{u}) :=
  forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space
    hypercompletion_sheavesOfSpace_sequences_ne_top.{u} J

/-- **HTT Remark 6.1.0.7, the second assertion for a fixed `C`.** Not every left exact localization
of presheaves comes from a Grothendieck topology: there are a small ∞-category `C` and an
accessible left exact localization of `P(C)`, stable under equivalence, which is not `Shv_J(C)` for
any Grothendieck topology `J` on `C`. -/
theorem exists_accessibleLeftExactLocalization_presheaves_forall_siteSheafProperty_ne :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (P : ObjectProperty (presheaves C).HomotopyCategory)
      (L : presheaves C ⟶ (fullSubcategory (presheaves C) P : SSet.{u + 1})),
      P.IsClosedUnderIsomorphisms ∧ IsAccessibleLeftExactLocalization P L ∧
        ∀ J : InfinityGrothendieckTopology C, siteSheafProperty J ≠ P :=
  let ⟨L, hL⟩ := exists_isAccessibleLeftExactLocalization_hypercompleteSiteSheaves
    (openGrothendieckTopology ThreePointSpace.Sequences.{u})
  ⟨nerve (Opens ThreePointSpace.Sequences.{u}), inferInstance, _, L, inferInstance, hL,
    forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_sequences⟩

end

end HigherToposTheory
