module

public import HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable [ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})

include hC hW in
/-- Rowwise geometric weak equivalence induces an absolute Cartesian
equivalence on the exact flat-weight marked diagonal. -/
theorem weakEquivalence_flatWeightedDiagonalMap {X Y : SimplicialObject SSet.{u}} {f : X ⟶ Y}
    (hf : ∀ d, simplicialGeometricWeakEquivalences (f.app d)) : WeakEquivalence (flatWeightedDiagonalMap f) := by
  let _ := mixedMarkedRealization_weakEquivalence flatAdjunction hC hW
    (fun n ↦ inferInstanceAs (Mono (SSet.boundary n).ι)) hf
  exact weakEquivalence_of_precomp_of_fac (mixedFlatRealizationDiagonalIso_naturality f).symm

include hC hW in
/-- Rowwise geometric weak equivalence induces an absolute Cartesian
equivalence on the exact sharp-weight marked diagonal. -/
theorem weakEquivalence_sharpDiagonalMap {X Y : SimplicialObject SSet.{u}} {f : X ⟶ Y}
    (hf : ∀ d, simplicialGeometricWeakEquivalences (f.app d)) :
    WeakEquivalence (sharp.map (markedBarDiagonalFunctor.map f)) := by
  let _ := mixedMarkedRealization_weakEquivalence sharpCoreAdjunction hC hW
    (fun n ↦ inferInstanceAs (Mono (SSet.boundary n).ι)) hf
  exact weakEquivalence_of_precomp_of_fac (mixedSharpRealizationDiagonalIso_naturality f).symm

include hC hW in
/-- A rowwise absolute comparison on both pieces gives the comparison
on the original union of diagonal markings. -/
theorem weakEquivalence_mixedDiagonalMarkingMap {U V : Arrow (SimplicialObject SSet.{u})} (f : U ⟶ V)
    (hf : ∀ d, simplicialGeometricWeakEquivalences (f.left.app d))
    (hg : ∀ d, simplicialGeometricWeakEquivalences (f.right.app d)) :
    WeakEquivalence (mixedDiagonalMarkingFunctor.map f) := by
  let a := flatWeightedDiagonalMap f.left
  let b := sharp.map (markedBarDiagonalFunctor.map f.left)
  let c := flatWeightedDiagonalMap f.right
  let : WeakEquivalence a := weakEquivalence_flatWeightedDiagonalMap hC hW hf
  let : WeakEquivalence b := weakEquivalence_sharpDiagonalMap hC hW hf
  let : WeakEquivalence c := weakEquivalence_flatWeightedDiagonalMap hC hW hg
  let P := mixedDiagonalMarkingFunctor.map f
  have h₀ : flatWeightedDiagonalToSharp U.left ≫ b = a ≫ flatWeightedDiagonalToSharp V.left := by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ markedBarDiagonalFunctor.map f.left = markedBarDiagonalFunctor.map f.left ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  have h₁ : flatWeightedDiagonalMap U.hom ≫ c = a ≫ flatWeightedDiagonalMap V.hom := by
    apply MarkedSSet.hom_ext
    change markedBarDiagonalFunctor.map U.hom ≫ markedBarDiagonalFunctor.map f.right =
      markedBarDiagonalFunctor.map f.left ≫ markedBarDiagonalFunctor.map V.hom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, f.w]
  have h₂ : mixedDiagonalCoreChart U.hom ≫ P = b ≫ mixedDiagonalCoreChart V.hom := by
    apply MarkedSSet.hom_ext
    change markedBarDiagonalFunctor.map U.hom ≫ markedBarDiagonalFunctor.map f.right =
      markedBarDiagonalFunctor.map f.left ≫ markedBarDiagonalFunctor.map V.hom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, f.w]
  have h₃ : mixedDiagonalFullChart U.hom ≫ P = c ≫ mixedDiagonalFullChart V.hom := by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ markedBarDiagonalFunctor.map f.right = markedBarDiagonalFunctor.map f.right ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  exact weakEquivalence_of_comparison_between_homotopyPushouts
    (isHomotopyPushout_mixedDiagonalMarking hC U.hom)
    (isHomotopyPushout_mixedDiagonalMarking hC V.hom) h₀ h₁ h₂ h₃

include hC in
/-- A rowwise monomorphism on the full diagram gives a cofibration on
the exact union of markings. -/
theorem cofibration_mixedDiagonalMarkingMap {U V : Arrow (SimplicialObject SSet.{u})} (f : U ⟶ V)
    (hf : ∀ d, Mono (f.right.app d)) :
    Cofibration (mixedDiagonalMarkingFunctor.map f) := by
  apply (cofibration_iff _).2
  rw [hC]
  change Mono (markedBarDiagonalFunctor.map f.right)
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  change Mono ((f.right.app d).app d)
  exact (NatTrans.mono_iff_mono_app _).1 (hf d) d

end

end HigherToposTheory.MarkedSSet
