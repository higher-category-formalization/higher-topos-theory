module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerDensityComparison
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Comparison at the universal bisimplex

Use the identity comparison functor for representable frames. The universal
simplex of bidegree (1,1) has distinct faces in both directions.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SimplexCategory SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerDensityComparisonExample

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private abbrev F := representableFrame SimplexCategory
private abbrev X := F.obj (⦋1⦌, ⦋1⦌)
private abbrev S := (singular F).obj X

private def x : ((S).obj (op ⦋1⦌)).obj (op ⦋1⦌) := ULift.up (𝟙 X)

open CategoryTheory.Prod in
private theorem moving :
    ((S).obj (op ⦋1⦌)).δ 0 x ≠ ((S).obj (op ⦋1⦌)).δ 1 x ∧
    (((S).map (δ (0 : Fin 2)).op).app (op ⦋1⦌)) x ≠
      (((S).map (δ (1 : Fin 2)).op).app (op ⦋1⦌)) x := by
  have : (F).Faithful := by unfold F representableFrame; infer_instance
  constructor
  · intro e
    have h : (F).map (𝟙 ⦋1⦌ ×ₘ δ (0 : Fin 2)) ≫ 𝟙 X =
        (F).map (𝟙 ⦋1⦌ ×ₘ δ (1 : Fin 2)) ≫ 𝟙 X := congrArg ULift.down e
    rw [Category.comp_id, Category.comp_id] at h
    exact zero_ne_one (δ_injective (congrArg Prod.snd ((F).map_injective h)))
  · intro e
    have h : (F).map (δ (0 : Fin 2) ×ₘ 𝟙 ⦋1⦌) ≫ 𝟙 X =
        (F).map (δ (1 : Fin 2) ×ₘ 𝟙 ⦋1⦌) ≫ 𝟙 X := congrArg ULift.down e
    rw [Category.comp_id, Category.comp_id] at h
    exact zero_ne_one (δ_injective (congrArg Prod.fst ((F).map_injective h)))

private def e : realization F ≅ 𝟭 _ := realizationIso (𝟭 _)

private theorem quillen : IsQuillenAdjunction (adjunction F) where
  map_cofibration _ _ f h := ((cofibrations _).arrow_mk_iso_iff
    (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).2 h
  map_trivialCofibration _ _ f h := ((trivialCofibrations _).arrow_mk_iso_iff
    (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).2 h

private theorem comparison : IsIso (simplexMap (P := S) x) := by
  let : (realization F).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  let ε := (adjunction F).counit.app X
  have h := homEquiv_apply F ε (P := S) x
  erw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h
  change x.down = _ at h
  obtain ⟨i, hi⟩ := realization_simplexMap F (P := S) x
  have : IsIso ((realization F).map (simplexMap (P := S) x)) := by
    apply (isIso_comp_right_iff _ ε).1
    erw [hi, Category.assoc, ← h]
    change IsIso (i.hom ≫ 𝟙 X)
    infer_instance
  exact isIso_of_reflects_iso _ (realization F)

private theorem counit {P : SimplexCategoryᵒᵖ ⥤ SSet.{0}} [IsCofibrant P]
    (p : P ⟶ S) (hp : trivialFibrations _ p) :
    WeakEquivalence (derivedCounit F p) := by
  let := comparison
  exact derivedCounit_of_simplexComparison F quillen (𝟭 _) (𝟙 _) (fun _ _ _ h ↦ h)
    (fun Z _ ↦ inferInstanceAs (WeakEquivalence (𝟙 ((singular F).obj Z))))
    (c := ⦋1⦌) (n := ⦋1⦌) (𝟙 X) inferInstance
    (inferInstanceAs (WeakEquivalence (simplexMap (P := S) x))) p hp

end

end DuggerDensityComparisonExample
