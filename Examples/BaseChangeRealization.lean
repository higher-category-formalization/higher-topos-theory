module

import HigherToposTheory.Chapter7.BaseChangeRealization
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Instances.Rat

/-!
# Base change for the relative realization along `ℚ ⟶ *`

* [HTT Proposition 7.1.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=722) for the
  projection from `ℚ` to a point and the constant presheaf with value `Δ^ℕ`. This is the
  situation at the beginning of HTT §7.1.5: the comparison goes from `ℚ ⊗ Δ^ℕ` to the product
  `ℚ × |Δ^ℕ|`. The space `ℚ` is not locally compact and `Δ^ℕ` is not locally finite, so the
  topology of the product need not be the colimit topology of `ℚ ⊗ Δ^ℕ`.
* The erratum to HTT Lemma 7.1.5.2: over a point the whole mapping space is a Kan complex, and
  the subcomplex of the simplices with locally finite support need not be one.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory.BaseChangeRealization HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

namespace HigherToposTheory.Examples.BaseChangeRealization

noncomputable section

/-- The rational numbers, a paracompact space which is not locally compact. -/
private abbrev rationals : TopCat.{0} := TopCat.of ℚ

private abbrev point : TopCat.{0} := TopCat.of PUnit

private def projection : rationals ⟶ point :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- Every simplex of `Δ^ℕ` is supported on the whole base. -/
private abbrev fullSupport (Z : TopCat.{0}) (_ : Finset ℕ) : paracompactOpens Z :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

/-- The constant presheaf with value `Δ^ℕ`. -/
private abbrev constantInfiniteSimplex (Z : TopCat.{0}) : (paracompactOpens Z)ᵒᵖ ⥤ SSet.{0} :=
  cellularPresheafOfSupport (fullSupport Z) fun _ ↦ le_rfl

/-- Every value of the presheaf is `Δ^ℕ`. -/
example (Z : TopCat.{0}) (W : (paracompactOpens Z)ᵒᵖ) :
    IsIso ((cellularPresheafOfSupport_ι (fullSupport Z) fun _ ↦ le_rfl).app W) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, fun _ _ ↦ trivial⟩, rfl⟩⟩

/-- The inverse image of the constant presheaf is constant with the same value. -/
example : Nonempty ((pullbackPresheaf projection).obj (constantInfiniteSimplex point) ≅
    constantInfiniteSimplex rationals) :=
  ⟨lanCellularIso projection (fullSupport point) fun _ ↦ le_rfl⟩

/-- The comparison `ℚ ⊗ Δ^ℕ ⟶ ℚ × |Δ^ℕ|` is a weak equivalence on the sections over every open
subset of `ℚ` which is a countable union of closed sets. -/
example (W : paracompactOpens rationals) :
    simplicialGeometricWeakEquivalences (relativeSingularPostcomp
      (baseChangeComparison projection (constantInfiniteSimplex point)) W.1) := by
  have h := isWeakEquivalence_baseChangeComparison_cellular projection (fullSupport point)
    (fun _ ↦ le_rfl) rfl
  let := spacesOverBaseModelCategory rationals (paracompactOpens rationals)
  rw [weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences] at h
  exact h W

/-- For support data as in the counterexample to HTT Lemma 7.1.5.2, the whole mapping space is a
Kan complex and the subcomplex of the simplices with locally finite support is not. -/
example : ∃ (Y : TopCat.{0}) (V : Type) (_ : LinearOrder V)
    (D : OrderedSupportData (paracompactOpens Y) V) (p : Over Y),
    (sliceMappingSpace p D.obj).KanComplex ∧
      ¬ (locallyFiniteMapSubcomplex D p : SSet.{0}).KanComplex := by
  obtain ⟨Y, _, _, p, _, _, V, _, U, hAnti, hTop, h⟩ :=
    not_kanComplex_locallyFiniteSliceMappingSpace.{0}
  let D : OrderedSupportData (paracompactOpens Y) V :=
    ⟨U, fun _ _ h ↦ hAnti h, congrArg Subtype.val hTop⟩
  refine ⟨Y, V, _, D, p, sliceMappingSpace_kanComplex p _, ?_⟩
  rw [← locallyFiniteSliceMappingSpace_orderedSupportData]
  exact h

end

end HigherToposTheory.Examples.BaseChangeRealization
