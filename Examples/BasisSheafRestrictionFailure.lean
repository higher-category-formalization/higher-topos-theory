module

import HigherToposTheory.Chapter7.BasisSheafRestrictionFailure
import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf

/-!
# Examples for HTT Warning 7.1.1.4 (basis sheaf restriction failure)

Concrete positive and negative witnesses exercising
`HigherToposTheory.Chapter7.BasisSheafRestrictionFailure`:

1. **Failure on `PseudoSphereSpace.{0}` with `pseudoSphereSmallestOpenBasis.{0}`**:
   - The smallest open neighbourhoods form a topological basis not closed under binary
     intersections, with `sheavesOfBasis = ⊤`, yet `pseudoSphereBasisRestriction` fails to be a
     categorical equivalence or an equivalence of homotopy categories.
   - Two explicit non-isomorphic sheaves of spaces become isomorphic after restriction to the basis.
2. **Failure of naive restriction to preserve `IsBasisSheaf`**:
   - On `pseudoSphereExtendedBasis.{0} = insert ⊤ pseudoSphereSmallestOpenBasis.{0}`, a sheaf of
     spaces on `PseudoSphereSpace.{0}` fails `IsBasisSheaf` after literal restriction.
3. **Positive contrasts**:
   - On the same space `PseudoSphereSpace.{0}` with `B = Set.univ`, `basisRestriction` is an
     isomorphism and categorical equivalence.
   - On the discrete two-point space `ULift.{1} Bool` with the proper intersection-closed basis
     `{⊥, {true}, {false}}` (omitting `⊤`), `basisRestriction` is a trivial Kan fibration and a
     categorical equivalence.
   - The induced Grothendieck topology axioms (`IsBasisCoveringSieve`) hold even on the
     non-intersection-closed basis `pseudoSphereSmallestOpenBasis.{0}`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.BasisSheafRestrictionFailure
  Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.BasisSheafRestrictionFailure

-- 1. Negative witness (HTT Warning 7.1.1.4): on `PseudoSphereSpace.{0}` with the non-intersection-
-- closed basis of smallest open neighbourhoods, `Shv(B; spaces) = Fun(N(Bᵒᵖ), spaces)` and
-- `pseudoSphereBasisRestriction` is neither a categorical equivalence nor a homotopy-category
-- equivalence.
example :
    Opens.IsBasis pseudoSphereSmallestOpenBasis.{0} ∧
    IsTopologicalBasis ((SetLike.coe : Opens PseudoSphereSpace.{0} → Set _) ''
      pseudoSphereSmallestOpenBasis.{0}) ∧
    (¬ ∀ V ∈ pseudoSphereSmallestOpenBasis.{0}, ∀ W ∈ pseudoSphereSmallestOpenBasis.{0},
      V ⊓ W ∈ pseudoSphereSmallestOpenBasis.{0}) ∧
    sheavesOfBasis PseudoSphereSpace.{0} pseudoSphereSmallestOpenBasis.{0} spaces.{0} = ⊤ ∧
    ¬ SimplicialMap.IsCategoricalEquivalence pseudoSphereBasisRestriction.{0} ∧
    ¬ SSet.categoricalEquivalences pseudoSphereBasisRestriction.{0} ∧
    ¬ (SSet.mapHomotopyCategory pseudoSphereBasisRestriction.{0}).IsEquivalence :=
  ⟨isBasis_pseudoSphereSmallestOpenBasis.{0},
    isTopologicalBasis_pseudoSphereSmallestOpenBasis.{0},
    not_inter_closed_pseudoSphereSmallestOpenBasis.{0},
    sheavesOfBasis_eq_top_of_forall_mem_coveringSieve
      mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis spaces.{0},
    not_isCategoricalEquivalence_pseudoSphereBasisRestriction.{0},
    not_categoricalEquivalences_pseudoSphereBasisRestriction.{0},
    not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction.{0}⟩

-- 2. Negative witness: sheaves of spaces on `PseudoSphereSpace.{0}` cannot be recovered up to
-- equivalence from their restrictions to `pseudoSphereSmallestOpenBasis.{0}`.
example :
    ∃ F T : (sheavesOfSpace PseudoSphereSpace.{0} spaces.{0} : SSet.{1}) _⦋0⦌,
      IsEmpty (HomotopyCategory.mk F ≅ HomotopyCategory.mk T) ∧
      Nonempty (HomotopyCategory.mk (pseudoSphereBasisRestriction.{0}.app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk (pseudoSphereBasisRestriction.{0}.app (op ⦋0⦌) T)) :=
  exists_nonIso_sheaves_with_iso_basisRestriction.{0}

-- 3. Negative witness: on the extended basis `insert ⊤ pseudoSphereSmallestOpenBasis.{0}`
-- (still a basis, still not closed under binary intersections), literal precomposition does not
-- even preserve `IsBasisSheaf`.
example :
    Opens.IsBasis pseudoSphereExtendedBasis.{0} ∧
    ∃ F : (sheavesOfSpace PseudoSphereSpace.{0} spaces.{0} : SSet.{1}) _⦋0⦌,
      ¬ IsBasisSheaf pseudoSphereExtendedBasis.{0}
        (basisInclusion pseudoSphereExtendedBasis.{0} ≫ sheafDiagram F) :=
  ⟨isBasis_pseudoSphereExtendedBasis.{0}, exists_sheaf_not_isBasisSheaf_extendedBasis.{0}⟩

-- 4. Positive contrast on the exact same space `PseudoSphereSpace.{0}`: with `B = Set.univ`,
-- `basisRestriction` is an isomorphism of simplicial sets and a categorical equivalence.
example :
    IsIso (basisRestriction (X := PseudoSphereSpace.{0}) (Set.univ : Set (Opens _)) spaces.{0}
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed (fun _ _ _ _ ↦ trivial) hF)) ∧
    SimplicialMap.IsCategoricalEquivalence
      (basisRestriction (X := PseudoSphereSpace.{0}) (Set.univ : Set (Opens _)) spaces.{0}
        (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed (fun _ _ _ _ ↦ trivial) hF)) :=
  ⟨isIso_basisRestriction_univ PseudoSphereSpace.{0} spaces.{0},
    isCategoricalEquivalence_basisRestriction_univ PseudoSphereSpace.{0} spaces.{0}⟩

-- 5. Positive contrast on a concrete proper intersection-closed basis: on the discrete two-point
-- space `ULift.{1} Bool`, the proper basis `{⊥, {true}, {false}}` (omitting `⊤`) is closed under
-- binary intersections, and `basisRestriction` is a trivial Kan fibration and a categorical
-- equivalence.
private def boolProperBasis : Set (Opens (ULift.{1} Bool)) :=
  {⊥, ⟨{ULift.up true}, isOpen_discrete _⟩, ⟨{ULift.up false}, isOpen_discrete _⟩}

private theorem top_notMem_boolProperBasis :
    (⊤ : Opens (ULift.{1} Bool)) ∉ boolProperBasis := by
  rintro (h | h | h)
  · have hmem : ULift.up.{1} true ∈ (⊥ : Opens (ULift.{1} Bool)) := h ▸ trivial
    exact hmem
  · have hmem : ULift.up.{1} false ∈ (⟨{ULift.up true}, isOpen_discrete _⟩ : Opens _) :=
      h ▸ trivial
    exact Bool.noConfusion (congrArg ULift.down hmem)
  · have hmem : ULift.up.{1} true ∈ (⟨{ULift.up false}, isOpen_discrete _⟩ : Opens _) :=
      h ▸ trivial
    exact Bool.noConfusion (congrArg ULift.down hmem)

private theorem isBasis_boolProperBasis : Opens.IsBasis boolProperBasis :=
  Opens.isBasis_iff_nbhd.2 fun {_} x hx ↦ by
    cases hb : x.down with
    | true =>
      have hxEq : x = ULift.up true := ULift.ext hb
      exact ⟨⟨{ULift.up true}, isOpen_discrete _⟩, .inr (.inl rfl), hxEq,
        fun y hy ↦ (show y = x from hy.trans hxEq.symm) ▸ hx⟩
    | false =>
      have hxEq : x = ULift.up false := ULift.ext hb
      exact ⟨⟨{ULift.up false}, isOpen_discrete _⟩, .inr (.inr rfl), hxEq,
        fun y hy ↦ (show y = x from hy.trans hxEq.symm) ▸ hx⟩

private theorem inter_closed_boolProperBasis :
    ∀ V ∈ boolProperBasis, ∀ W ∈ boolProperBasis, V ⊓ W ∈ boolProperBasis := by
  rintro V (rfl | rfl | rfl) W (rfl | rfl | rfl)
  · left; exact bot_inf_eq _
  · left; exact bot_inf_eq _
  · left; exact bot_inf_eq _
  · left; exact inf_bot_eq _
  · right; left; exact inf_idem _
  · left
    ext x
    simp only [Opens.coe_inf, Set.mem_inter_iff, Opens.coe_mk, Set.mem_singleton_iff,
      Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact Bool.noConfusion (congrArg ULift.down (h1.symm.trans h2))
  · left; exact inf_bot_eq _
  · left
    ext x
    simp only [Opens.coe_inf, Set.mem_inter_iff, Opens.coe_mk, Set.mem_singleton_iff,
      Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact Bool.noConfusion (congrArg ULift.down (h1.symm.trans h2))
  · right; right; exact inf_idem _

example :
    (⊤ : Opens (ULift.{1} Bool)) ∉ boolProperBasis ∧
    trivialKanFibrations (basisRestriction boolProperBasis spaces.{0}
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed inter_closed_boolProperBasis hF)) ∧
    SimplicialMap.IsCategoricalEquivalence (basisRestriction boolProperBasis spaces.{0}
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed inter_closed_boolProperBasis hF)) :=
  ⟨top_notMem_boolProperBasis,
    trivialKanFibrations_basisRestriction_spaces isBasis_boolProperBasis inter_closed_boolProperBasis,
    isCategoricalEquivalence_basisRestriction_spaces isBasis_boolProperBasis
      inter_closed_boolProperBasis⟩

-- 6. Positive contrast (Grothendieck topology axioms): even on the non-intersection-closed basis
-- `pseudoSphereSmallestOpenBasis.{0}`, the induced covering sieves satisfy maximal-sieve,
-- pullback-stability, and transitivity.
example (U W : pseudoSphereSmallestOpenBasis.{0}) (hWU : W ≤ U)
    (S : Set pseudoSphereSmallestOpenBasis.{0})
    (hS : IsBasisCoveringSieve pseudoSphereSmallestOpenBasis.{0} U S) :
    IsBasisCoveringSieve pseudoSphereSmallestOpenBasis.{0} U {V | V ≤ U} ∧
    IsBasisCoveringSieve pseudoSphereSmallestOpenBasis.{0} W {V | V ≤ W ∧ V ∈ S} ∧
    U ∈ S :=
  ⟨isBasisCoveringSieve_maximal _ U,
    isBasisCoveringSieve_pullback isBasis_pseudoSphereSmallestOpenBasis.{0} hWU hS,
    mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis U S hS⟩

end HigherToposTheory.Examples.BasisSheafRestrictionFailure
