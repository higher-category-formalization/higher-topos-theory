module

import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

/-- The vertices of a discrete nerve may live in a large universe, but each
small selection spans an essentially small full subcategory. -/
example (V : Type u) (S : Set ((nerve (Discrete V)) _⦋0⦌)) (hS : Small.{v} S) :
    IsEssentiallySmallQuasicategory.{v}
      (fullSubcategory (nerve (Discrete V))
        (fun x => HomotopyCategory.objEquiv x ∈ S)).toSSet := by
  apply (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall
    (nerve (Discrete V))).mp ?_ S hS
  intro x y
  let a : Discrete V := nerveEquiv x
  let b : Discrete V := nerveEquiv y
  have ex : nerveEquiv.symm a = x := nerveEquiv.symm_apply_apply x
  have ey : nerveEquiv.symm b = y := nerveEquiv.symm_apply_apply y
  let M := ordinaryNerveRightMappingSpace a b
  have hs : FunctorToTypes.Small.{v} M := by
    intro d
    let : Small.{v} ((ordinaryNerveHomConstant a b).obj d) := by
      change Small.{v} (ULift.{u} (a ⟶ b))
      exact small_of_injective (f := fun _ => (0 : ℕ)) (fun _ _ _ => Subsingleton.elim _ _)
    exact small_of_injective (CategoryTheory.injective_of_mono
      ((ordinaryNerveRightMappingIso a b).hom.app d))
  let hk : M.KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  have he : simplicialGeometricWeakEquivalences (𝟙 M) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (by infer_instance)
  have hM : IsEssentiallySmallSpace.{v} M := ⟨M, hs, hk, 𝟙 M, he⟩
  exact congrArg₂ (HigherToposTheory.rightMappingSpace (C := nerve (Discrete V))) ex ey ▸ hM
