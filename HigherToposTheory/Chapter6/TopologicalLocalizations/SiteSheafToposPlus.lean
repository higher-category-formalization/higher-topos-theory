module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf

import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# HTT Proposition 6.2.2.7 from the remaining inputs of the printed proof

The printed proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed pp. 582–583) shows that sheafification is left exact using the transfinite
plus construction. `TransfinitePlusSheaf` reduces this to stability of the transfinite plus
construction (`PlusStable J κ`) and the filler of HTT Remark 6.2.2.15 (`PlusFiller J`). This file
adds:

- `plusUnitAt_naturality`: the plus unit `u : 𝟙 ⟶ (·)†` of HTT Remark 6.2.2.13 is natural in the
  homotopy category of `P(C)`.
- `plusFiller_of_plusInvertsCoveringMonos`: the filler `x : j(C) ⟶ U†` of HTT Remark 6.2.2.15
  exists as soon as the plus construction carries each covering monomorphism `i : U ⟶ j(C)` to an
  equivalence `i† : U† ⟶ j(C)†` (`PlusInvertsCoveringMonos J`): take `x = (i†)⁻¹ ∘ u_{j(C)}`.
- `isMonomorphism_plus_map_coveringEdge`: the plus construction carries each covering
  monomorphism `i : U ⟶ j(C)` to a monomorphism `i† : U† ⟶ j(C)†` (HTT Remark 6.2.2.11 and HTT
  Proposition 5.5.6.16).
- `plusFiller_iff_plusUnitFactors`: since `i†` is a monomorphism, the second identity `x ∘ i ≃ u_U`
  of the filler is automatic, so `PlusFiller J` is equivalent to the factorization of the unit
  `u_{j(C)} : j(C) ⟶ j(C)†` through `i†` (`PlusUnitFactors J`). By the Yoneda lemma this is a
  statement about one point of `j(C)†(C)`: the point `u_{j(C)}(id_C)` lifts to `U†(C)`.
- `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable`,
  `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts`
  and
  `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_factors`:
  both conclusions of HTT Proposition 6.2.2.7 from these inputs.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-! ### The filler of HTT Remark 6.2.2.15 -/

variable (J) in
/-- **Naturality of the plus unit** `u : 𝟙 ⟶ (·)†` (HTT Remark 6.2.2.13) in the homotopy category
of `P(C)`: for an edge `e : a ⟶ b`, `u_b ∘ e ≃ e† ∘ u_a`. -/
theorem plusUnitAt_naturality {a b : (presheaves C) _⦋0⦌} (e : Edge a b) :
    ho e ≫ ho (CoveringSievePlus.plusUnitAt J b) =
      ho (CoveringSievePlus.plusUnitAt J a) ≫ ho (e.map (CoveringSievePlus.plus J)) := by
  let η := PlusDiagonalAux.edgeHomotopy (CoveringSievePlus.plusUnit J)
  have hη (x : (presheaves C) _⦋0⦌) : CoveringSievePlus.plusUnitAt J x =
      Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x :=
    PlusDiagonalAux.evalFunctionEdge_eq _ x
  have h₁ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)
  have h₂ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)
  rw [hη, hη]
  exact h₁.trans h₂.symm

variable (J) in
/-- The plus construction inverts the covering monomorphisms: for every covering monomorphism
`i : U ⟶ j(C)`, the edge `i† : U† ⟶ j(C)†` is an equivalence in `P(C)`. -/
@[expose] def PlusInvertsCoveringMonos : Prop :=
  ∀ i ∈ coveringMonos J, IsIso (ho ((coveringEdge i).map (CoveringSievePlus.plus J)))

/-- **HTT Remark 6.2.2.15, from the plus construction inverting covering monomorphisms.** If
`i† : U† ⟶ j(C)†` is an equivalence, then `x = (i†)⁻¹ ∘ u_{j(C)} : j(C) ⟶ U†` satisfies
`i† ∘ x ≃ u_{j(C)}` and `x ∘ i ≃ u_U`. -/
theorem plusFiller_of_plusInvertsCoveringMonos (h : PlusInvertsCoveringMonos J) :
    PlusFiller J := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro i hi
  have := h i hi
  obtain ⟨x, hx⟩ : ∃ x : Edge (edgeTarget i)
      ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource i)),
      ho x = ho (CoveringSievePlus.plusUnitAt J (edgeTarget i)) ≫
        inv (ho ((coveringEdge i).map (CoveringSievePlus.plus J))) :=
    exists_edge_of_homotopyCategory_hom (ho (CoveringSievePlus.plusUnitAt J (edgeTarget i)) ≫
      inv (ho ((coveringEdge i).map (CoveringSievePlus.plus J))))
  refine ⟨x, ?_, ?_⟩
  · rw [hx, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [hx, ← Category.assoc, plusUnitAt_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]

/-- If every covering monomorphism is already an equivalence in `P(C)` (for instance, for the
trivial topology), then the plus construction inverts the covering monomorphisms. -/
theorem plusInvertsCoveringMonos_of_isEquivalenceEdge
    (h : ∀ i ∈ coveringMonos J, IsEquivalenceEdge i) : PlusInvertsCoveringMonos J := by
  intro i hi
  have : IsIso (ho (coveringEdge i)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv i)) _ rfl (h i hi)
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact Functor.map_isIso _ _

/-! ### Reduction of the filler to a factorization of the unit -/

private theorem isMonomorphism_of_edge_eq' {X : SSet.{u + 1}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge)
    (hf : IsMonomorphism f) : IsMonomorphism f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  exact Edge.ext h ▸ hf

variable (J) in
/-- The plus construction carries every covering monomorphism `i : U ⟶ j(C)` to a monomorphism
`i† : U† ⟶ j(C)†`: the plus construction is left exact (HTT Remark 6.2.2.11), and left exact
functors preserve monomorphisms (HTT Proposition 5.5.6.16). -/
theorem isMonomorphism_plus_map_coveringEdge {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hi : i ∈ coveringMonos J) :
    IsMonomorphism ((coveringEdge i).map (CoveringSievePlus.plus J)) := by
  have h₀ := isMonomorphism_of_mem_coveringMonos J hi
  have hm : IsMonomorphism (coveringEdge i) := isMonomorphism_of_edge_eq' (f' := coveringEdge i)
    (show (Edge.mk' (SSet.yonedaEquiv i)).edge = (coveringEdge i).edge from rfl) h₀
  exact (isLeftExact_plus J).isTruncatedMorphism_map (fun K hK d ↦
    have : K.Finite := hK
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (IsInfinityTopos.admitsFiniteColimits_op
        (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C)))) K d)
    (-1) _ hm

variable (J) in
/-- The plus unit at a representable factors through the plus construction of each covering
monomorphism: for every covering monomorphism `i : U ⟶ j(C)` there is `x : j(C) ⟶ U†` with
`i† ∘ x ≃ u_{j(C)}` in the homotopy category of `P(C)`. By the Yoneda lemma, this says that the
point `u_{j(C)}(id_C)` of `j(C)†(C)` lifts along `i† : U†(C) ⟶ j(C)†(C)` up to homotopy. -/
@[expose] def PlusUnitFactors : Prop :=
  ∀ i ∈ coveringMonos J,
    ∃ x : Edge (edgeTarget i) ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource i)),
      ho x ≫ ho ((coveringEdge i).map (CoveringSievePlus.plus J)) =
        ho (CoveringSievePlus.plusUnitAt J (edgeTarget i))

/-- **HTT Remark 6.2.2.15, reduced to a factorization of the unit.** If `u_{j(C)}` factors as
`i† ∘ x`, then `x` is the filler: `i† ∘ (x ∘ i) ≃ u_{j(C)} ∘ i ≃ i† ∘ u_U` by naturality of the
unit, and `i†` is a monomorphism, so `x ∘ i ≃ u_U`. -/
theorem plusFiller_of_plusUnitFactors (h : PlusUnitFactors J) : PlusFiller J := by
  intro i hi
  obtain ⟨x, hx⟩ := h i hi
  refine ⟨x, hx, ?_⟩
  apply IsTruncatedMorphism.homMk_cancel (isMonomorphism_plus_map_coveringEdge J hi)
  rw [Category.assoc, hx, plusUnitAt_naturality]

/-- The filler of HTT Remark 6.2.2.15 exists if and only if the plus unit at each representable
`j(C)` factors through `i†` for every covering monomorphism `i : U ⟶ j(C)`. -/
theorem plusFiller_iff_plusUnitFactors : PlusFiller J ↔ PlusUnitFactors J :=
  ⟨fun h i hi ↦ (h i hi).imp fun _ hx ↦ hx.1, plusFiller_of_plusUnitFactors⟩

/-! ### Assembly -/

/-- **HTT Proposition 6.2.2.7 (from the two remaining inputs of the printed proof).** If the
transfinite plus construction is stable at `κ` (`PlusStable J κ`) and the filler of HTT Remark
6.2.2.15 exists (`PlusFiller J`), then `Shv(C) ⊆ P(C)` is a topological localization and `Shv(C)`
is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable
    {κ : Cardinal.{u}} (hS : PlusStable J κ) (hF : PlusFiller J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    (isLeftExactSheafification_of_plusStable hS (plusDiagonal_of_plusFiller hF))

/-- **HTT Proposition 6.2.2.7 (from stability of the transfinite plus construction and the plus
construction inverting covering monomorphisms).** -/
theorem
    isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts
    {κ : Cardinal.{u}} (hS : PlusStable J κ) (hI : PlusInvertsCoveringMonos J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable hS
    (plusFiller_of_plusInvertsCoveringMonos hI)

/-- **HTT Proposition 6.2.2.7 (from stability of the transfinite plus construction and the
factorization of the plus unit at representables through `i†`).** -/
theorem
    isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_factors
    {κ : Cardinal.{u}} (hS : PlusStable J κ) (hU : PlusUnitFactors J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable hS
    (plusFiller_of_plusUnitFactors hU)

end

end HigherToposTheory
