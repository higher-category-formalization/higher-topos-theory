module

import HigherToposTheory.Chapter7.WielandCohomologicalDimension
import HigherToposTheory.Chapter7.WielandOrbitProducts

/-!
# Examples for Wieland's cohomological dimension

Adapted from [windshower's examples](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandDimension).
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.ToposClassicalCohomologyComparison
open HigherToposTheory.WielandProfiniteSite
open WielandCohomologicalDimension
open scoped Simplicial

namespace Examples.WielandCohomologicalDimension

noncomputable section

/-- The sites differ in their binary products even though restriction is an equivalence. -/
theorem originalOrbitSite_distinguished_from_finiteSite (p : ℕ) [Fact p.Prime] :
    (∀ {m n : ℕ}, n ≤ m → 0 < n →
      ¬ HasBinaryProduct (⟨m⟩ : WielandObj p) (⟨n⟩ : WielandObj p)) ∧
    HasFiniteLimits (FiniteSite p) ∧
    SSet.categoricalEquivalences (SieveComponents.finiteSheafOrbitRestriction p) ∧
    IsLocalic.{0, 1} 1 (wielandInfinitySheaves p : SSet.{1}) :=
  ⟨fun h hn ↦ not_hasBinaryProduct_orbits h hn,
    finiteSite_hasFiniteLimits p,
    SieveComponents.categoricalEquivalences_finiteSheafOrbitRestriction p,
    SieveComponents.isLocalic_wielandInfinitySheaves p⟩

/-- Transport a nonzero degree-two class to an internal abelian group object. -/
theorem wielandInfinitySheaves_nontrivial_H2_witness (p : ℕ) [Fact p.Prime]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    letI : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
      siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
    letI : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
      siteSheafToposDiscreteBraided (wielandTopology p)
    (∃ A : CommGrp (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})),
      Nontrivial (abelianCohomologySet (isInfinityTopos_wielandInfinitySheaves p) t 2 A)) ∧
    ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) ∧
    ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((0 : ℕ) : WithBot ℕ) := by
  let hC : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
  let hB : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    siteSheafToposDiscreteBraided (wielandTopology p)
  refine ⟨?_, not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht, fun h0 ↦
    not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht (h0.mono (by decide))⟩
  obtain ⟨F, hF⟩ := wielandSheaf_nontrivial_H2 p
  let e := commGrpDiscSiteEquivSheafAddCommGrp (wielandTopology p)
  let A : CommGrp (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    e.inverse.obj F
  have hNT : Nontrivial (Sheaf.H (e.functor.obj A) 2) :=
    (((forget AddCommGrpCat.{0}).mapIso
      ((Sheaf.functorH (wielandTopology p) 2).mapIso (e.counitIso.app F))).toEquiv.nontrivial_congr).2 hF
  have hULift : Nontrivial (ULift.{1} (Sheaf.H (e.functor.obj A) 2)) :=
    Equiv.ulift.nontrivial
  exact ⟨A, (@wielandInfinitySheavesCohomologyEquiv p _ hC hB t ht 2 A).nontrivial⟩

/-- At the prime two, the final object supplied by the topos comparison also witnesses
the failure of the dimension-zero bound. -/
theorem wieland_two_localic_and_not_dimension_zero :
    let C := (wielandInfinitySheaves 2 : SSet.{1})
    IsLocalic.{0, 1} 1 C ∧
      ∃ t : C _⦋0⦌, IsFinal C t ∧ ¬ HasCohomologicalDimensionLE C t ((0 : ℕ) : WithBot ℕ) := by
  have h := unconditional_warning_7_2_2_31_topos_clauses 2
  obtain ⟨t, ht, _⟩ := h.2.2.2.2.2.1
  exact ⟨h.2.1, t, ht, (wielandInfinitySheaves_nontrivial_H2_witness 2 ht).2.2⟩

/-- Object assignment of the non-sheaf presheaf on `WielandObj p`: `Bool` at level `0` and
`PUnit` at positive levels. -/
def nonSheafObj (n : ℕ) : Type 0 :=
  match n with
  | Nat.zero => Bool
  | Nat.succ _ => PUnit.{1}

/-- Transition map for `nonSheafWielandPresheaf`. -/
def nonSheafMap {a b : ℕ} (h : a ≤ b) : nonSheafObj a → nonSheafObj b :=
  match a, b, h with
  | Nat.zero, Nat.zero, _ => id
  | _, Nat.succ _, _ => fun _ ↦ PUnit.unit
  | Nat.succ n, Nat.zero, h => absurd h (Nat.not_succ_le_zero n)

private theorem nonSheafMap_id (a : ℕ) (h : a ≤ a) (x : nonSheafObj a) :
    nonSheafMap h x = x := by
  cases a with
  | zero => rfl
  | succ _ => cases x; rfl

private theorem nonSheafMap_comp {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : a ≤ c)
    (x : nonSheafObj a) :
    nonSheafMap h3 x = nonSheafMap h2 (nonSheafMap h1 x) := by
  cases a with
  | zero =>
    cases b with
    | zero => cases c <;> rfl
    | succ _ =>
      cases c with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ _ => rfl
  | succ _ =>
    cases b with
    | zero => exact absurd h1 (Nat.not_succ_le_zero _)
    | succ _ =>
      cases c with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ _ => rfl

/-- A concrete ordinary presheaf on `WielandObj p` taking `Bool` at level `0` and `PUnit` at
positive levels `≥ 1`. -/
def nonSheafWielandPresheaf (p : ℕ) [Fact p.Prime] : (WielandObj p)ᵒᵖ ⥤ Type 0 where
  obj U := nonSheafObj U.unop.level
  map {U V} f := TypeCat.ofHom (nonSheafMap (le_of_hom f.unop))
  map_id U := by
    ext x
    exact nonSheafMap_id U.unop.level (le_of_hom (𝟙 U).unop) x
  map_comp {U V W} f g := by
    ext x
    exact nonSheafMap_comp (le_of_hom f.unop) (le_of_hom g.unop) (le_of_hom (f ≫ g).unop) x

/-- Restriction along the first orbit cover identifies the two distinct sections. -/
theorem nonSheafWielandPresheaf_not_isSheaf (p : ℕ) [Fact p.Prime] :
    ¬ Presieve.IsSheaf (wielandTopology p) (nonSheafWielandPresheaf p) := by
  intro h
  have hinj := ((isSheaf_wielandTopology_iff (nonSheafWielandPresheaf p)).1 h
    (m := 1) (n := 0) (by decide)).1
  have heq : (nonSheafWielandPresheaf p).map (proj (p := p) (by decide : 0 ≤ 1)).op false =
      (nonSheafWielandPresheaf p).map (proj (p := p) (by decide : 0 ≤ 1)).op true := rfl
  exact Bool.false_ne_true (hinj heq)

end

end Examples.WielandCohomologicalDimension
