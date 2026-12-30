module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafCompactness
public import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration
public import HigherToposTheory.Chapter6.SheafPushforwardCriterion
public import HigherToposTheory.Chapter7.ReflectiveTopos

import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence

/-!
# Sheaves on a site form an ∞-topos once sheafification is left exact

[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed p. 579) says that for a small ∞-category `C` with a Grothendieck topology
`J`, the sheaves `Shv(C) ⊆ P(C)` form a topological localization of `P(C)` and in particular an
∞-topos. The printed proof shows that sheafification is left exact, and the rest is formal. This
file proves the formal part, the clause "in particular, `Shv(C)` is an ∞-topos":

- `isSiteSheaf_colimitConeApex`: sheaves are closed under small `κ`-filtered colimits in `P(C)` when
  the sources and targets of the covering monomorphisms are `κ`-compact.
- `isInfinityTopos_siteSheaves_of_isLeftExact`: if sheafification `P(C) → Shv(C)` is left exact,
  then `Shv(C)` is an ∞-topos (HTT Definition 6.1.0.4). The localization is accessible because the
  sheaves are the local objects for the small set `coveringMonos J`, whose sources and targets are
  `κ`-compact for some regular `κ`.
- `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact`: both
  conclusions of HTT Proposition 6.2.2.7 from left exactness of sheafification.

Left exactness of sheafification is not proved here. `TransfinitePlusSheaf` reduces it to the
remaining inputs of the printed proof, and
`HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus` states both conclusions
under those inputs.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LocalEquivalences

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-- Sheaves for `J` are closed under small `κ`-filtered colimits in `P(C)` as soon as the sources
and targets of the covering monomorphisms are `κ`-compact. -/
theorem isSiteSheaf_colimitConeApex {κ : Cardinal.{u}}
    (hκ : ∀ f ∈ coveringMonos J,
      IsKappaCompactObject.{u + 1, u, u} κ (edgeSource f) ∧
        IsKappaCompactObject.{u + 1, u, u} κ (edgeTarget f))
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ presheaves C) (hq : IsColimitDiagram q)
    (h : ∀ k : K _⦋0⦌, IsSiteSheaf J ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsSiteSheaf J (colimitConeApex q) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hS : ∀ f ∈ coveringMonos J, ∀ i : Fin 2,
      IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    intro f hf i
    fin_cases i
    · exact (hκ f hf).1
    · exact (hκ f hf).2
  have hapex : colimitConeApex q = q.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    unfold colimitConeApex simplicialRightConeVertex
    exact SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) q
  rw [hapex]
  exact isLocal_colimit_of_compact hS hK hq h

/-- A regular cardinal `κ` for which the sources and targets of all covering monomorphisms are
`κ`-compact (HTT Corollary 5.3.4.15, via `exists_common_compact_cardinal_presheaves`). -/
private theorem exists_compact_ends_coveringMonos :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ f ∈ coveringMonos J,
      IsKappaCompactObject.{u + 1, u, u} κ (edgeSource f) ∧
        IsKappaCompactObject.{u + 1, u, u} κ (edgeTarget f) := by
  let := small_coveringMonos J
  let e := equivShrink.{u} (coveringMonos J)
  obtain ⟨κ, hκ, h⟩ := exists_common_compact_cardinal_presheaves
    (Sum.elim (fun f ↦ edgeSource (e.symm f).1) (fun f ↦ edgeTarget (e.symm f).1) :
      Shrink.{u} (coveringMonos J) ⊕ Shrink.{u} (coveringMonos J) → (presheaves C) _⦋0⦌)
  refine ⟨κ, hκ, fun f hf ↦ ⟨?_, ?_⟩⟩
  · simpa only [Sum.elim_inl, Equiv.symm_apply_apply] using h (.inl (e ⟨f, hf⟩))
  · simpa only [Sum.elim_inr, Equiv.symm_apply_apply] using h (.inr (e ⟨f, hf⟩))

/-- **HTT Proposition 6.2.2.7, "in particular" clause.** Let `C` be a small ∞-category with a
Grothendieck topology `J`. If sheafification `P(C) → Shv(C)` is left exact, then `Shv(C)` is an
∞-topos. -/
theorem isInfinityTopos_siteSheaves_of_isLeftExact (hJ : IsLeftExactSheafification J) :
    IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL, hlex⟩ := hJ
  obtain ⟨κ, hκ, hcpt⟩ := exists_compact_ends_coveringMonos (J := J)
  refine isInfinityTopos_of_reflection (SheafPushforwardCriterion.presheavesIso C) hL hlex
    (trivialKanFibrations.of_isIso (𝟙 _)) (printedPresheaves_admitsSmallColimits C)
    (fun {x y} e hx ↦ ?_) hκ fun hK q hq hk ↦ isSiteSheaf_colimitConeApex hcpt hK q hq hk
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y => exact isLocal_of_iso e hx

/-- **HTT Proposition 6.2.2.7 (from left exactness of sheafification).** If sheafification is
left exact, then `Shv(C) ⊆ P(C)` is a topological localization and `Shv(C)` is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    (hJ : IsLeftExactSheafification J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  ⟨isTopologicalReflectiveSubcategory_siteSheaves_of_isLeftExact hJ,
    isInfinityTopos_siteSheaves_of_isLeftExact hJ⟩

end

end HigherToposTheory
