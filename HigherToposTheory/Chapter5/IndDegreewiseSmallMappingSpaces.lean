module

public import HigherToposTheory.Chapter5.CompactPresheaves
public import HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories

import LeanFormalizations.Quasicategories.KanHomotopyCategory
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices

/-!
# Degreewise small mapping spaces of printed presheaves and Ind-objects

Two helpers used by the accessibility and presentability modules:

* `isSmallKappaCompact_const_iff_isKappaCompactVertex`: a vertex is `κ`-compact exactly when the
  constant diagram at it is small `κ`-compact.
* `small_rightMappingSpace_printedPresheaves` and `small_rightMappingSpace_indObjects`: right
  mapping spaces of the printed presheaf quasicategory and of the original Ind-category are small
  in every simplicial degree in the presheaf value universe.

The compact Ind-objects themselves and HTT Lemma 5.4.2.4 are in
`HigherToposTheory.Chapter5.CompactIndIdempotentCompletion`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff Idem KanHomotopyCategory)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

theorem isSmallKappaCompact_const_iff_isKappaCompactVertex {D : SSet.{w}}
    [D.Quasicategory] (x : D _⦋0⦌) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{w, v, u} (SSet.const x) κ ↔ IsKappaCompactVertex.{u, v, w} κ x := by
  constructor
  · intro h I hsmall hI c hc
    let : I.Quasicategory := hI.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const x) c).1 (h hI c hc)
  · intro h I hsmall hI c hc
    let : I.Quasicategory := hI.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const x) c).2 (h hI c hc)

open LeanFormalizations.Quasicategories (simplicialJoinStdIso) in
set_option backward.isDefEq.respectTransparency false in
/-- The maps in each simplicial degree between two printed presheaves are
small in the universe of the original base. Their two restrictions fix all
vertices of the uncurried diagram. -/
theorem small_rightMappingSpace_printedPresheaves {A : SSet.{u}}
    (x y : (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  rintro ⟨⟨n⟩⟩
  let I := (Δ[n] : SSet.{u + 1})
  let K := simplicialRightCone I
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let Q := {c : K ⟶ printedPresheaves A //
    simplicialRightConeDiagram.app I ≫ c = SSet.const x ∧
    simplicialRightConePoint.app I ≫ c = SSet.const y}
  let e : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋n⦌ ≃ Q :=
    SSet.yonedaEquiv.symm.trans (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y)
  suffices hQ : Small.{u} Q from small_of_injective e.injective
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} O := fun d ↦
      small_of_injective (ULift.down_injective : Function.Injective
        (ULift.down : ULift.{u+1} (A.op.obj d) → A.op.obj d))
    let : FunctorToTypes.Small.{u} K := fun d ↦ small_of_injective
      (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.injective)
    let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦ inferInstanceAs (Small.{u} (O.obj d × K.obj d))
    have hc (c : Q) (t : K _⦋0⦌) : c.val.app (op ⦋0⦌) t = c₀.val.app (op ⦋0⦌) t := by
      rcases simplicialJoin_vertex_mem_range I (Δ[0] : SSet.{u + 1}) t with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom (congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom (congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let v : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ := (uncurry c₀.val).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices v
    let encode (c : Q) : {g : O ⊗ K ⟶ spaces.{u} // ∀ t : (O ⊗ K) _⦋0⦌, g.app (op ⦋0⦌) t = v t} :=
      ⟨uncurry c.val, fun ⟨s, t⟩ ↦ by
        change (uncurry c.val).app (op ⦋0⦌) (s,t) = (uncurry c₀.val).app (op ⦋0⦌) (s,t)
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    exact small_of_injective (f := encode) fun _ _ h ↦ Subtype.ext (uncurry_injective (congrArg Subtype.val h))
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun q _ _ ↦ isEmptyElim q

variable (C : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
/-- Right mapping spaces in the original Ind-category are degreewise small
in the presheaf value universe. -/
theorem small_rightMappingSpace_indObjects (κ : Cardinal.{v})
    (x y : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    FunctorToTypes.Small.{u} (rightMappingSpace x y) := by
  let g := (indObjects C κ).ι
  let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y
  have : IsIso b := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have h := small_rightMappingSpace_printedPresheaves (g.app _ x) (g.app _ y)
  intro d
  let := h d
  exact small_of_injective ((((rightMappingSpaceIso x y) ≪≫ asIso b).app d).toEquiv.injective)

end

end HigherToposTheory
