module

public import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
public import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Sections of filtered diagrams of Kan fibrations

For the evaluation in HTT Warning 7.2.2.31 (April 2017, printed p. 737)
the section is the inclusion of constant loops. Over a fixed Kan complex,
a compatible section is a geometric weak equivalence on filtered colimits
exactly when the colimit of each diagram of evaluation fibers is weakly
contractible. We use actual pullback presentations of the fibers.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
  {X : SSet.{u}} {F : J ⥤ SSet.{u}}

namespace FilteredEvaluation

private def fixedIso (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] (X : SSet.{u}) :
    colimit ((Functor.const J).obj X) ≅ X :=
  let : IsConnected J := CategoryTheory.IsFiltered.isConnected J
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone J X)

private theorem ι_fixedIso (i : J) :
    colimit.ι ((Functor.const J).obj X) i ≫ (fixedIso J X).hom = 𝟙 X := by
  let : IsConnected J := CategoryTheory.IsFiltered.isConnected J
  exact (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (isColimitConstCocone J X) i

private theorem fixedIso_naturality {Y : SSet.{u}} (v : Y ⟶ X) :
    colimMap ((Functor.const J).map v) ≫ (fixedIso J X).hom = (fixedIso J Y).hom ≫ v := by
  apply colimit.hom_ext
  intro i
  change colimit.ι _ i ≫ colim.map ((Functor.const J).map v) ≫ _ = _
  rw [colimit.ι_map_assoc, ι_fixedIso, ← Category.assoc, ι_fixedIso]
  simp

private theorem fiber_colimit {P : J ⥤ SSet.{u}} (a : P ⟶ F)
    (p : F ⟶ (Functor.const J).obj X) (y : X _⦋0⦌)
    (pb : ∀ i, IsPullback (a.app i) (stdSimplex.isTerminalObj₀.from _) (p.app i)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) :
    IsPullback (colimMap a) (stdSimplex.isTerminalObj₀.from _)
      (colimMap p ≫ (fixedIso J X).hom) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) := by
  let t : P ⟶ (Functor.const J).obj (Δ[0] : SSet.{u}) :=
    { app := fun _ ↦ stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have h : IsPullback a t p ((Functor.const J).map (SSet.const y)) :=
    IsPullback.of_forall_isPullback_app pb
  exact (isPullback_colimMap_of_filtered h).of_iso (Iso.refl _) (Iso.refl _)
    (fixedIso J _) (fixedIso J X) (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by simp) (fixedIso_naturality _)


/-- The induced map of the section is a weak equivalence exactly when all
the strict fiber colimits are weakly contractible. Here `p` is evaluation,
`s` is its section, and `a y` is the inclusion of the given fiber diagram. -/
theorem section_weak_iff [X.KanComplex]
    (p : F ⟶ (Functor.const J).obj X) (s : (Functor.const J).obj X ⟶ F)
    (hs : s ≫ p = 𝟙 _) (hp : ∀ i, Fibration (p.app i))
    (P : X _⦋0⦌ → J ⥤ SSet.{u}) (a : ∀ y, P y ⟶ F)
    (pb : ∀ y i, IsPullback ((a y).app i) (stdSimplex.isTerminalObj₀.from _) (p.app i)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialGeometricWeakEquivalences (colimMap s) ↔
      ∀ y, IsWeaklyContractible (colimit (P y)) := by
  let q := colimMap p ≫ (fixedIso J X).hom
  have : Fibration (colimMap p) := fibration_colimMap_of_filtered p hp
  have : Fibration q := by unfold q; infer_instance
  have : (colimit F).KanComplex := isFibrant_of_fibration q
  have h : simplicialGeometricWeakEquivalences (colimMap s ≫ q) := by
    have he : colimMap s ≫ colimMap p = 𝟙 _ := by
      change colim.map s ≫ colim.map p = _
      rw [← Functor.map_comp, hs]
      exact colim.map_id _
    unfold q
    rw [← Category.assoc, he, Category.id_comp]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hs' : simplicialGeometricWeakEquivalences (colimMap s) ↔
      simplicialGeometricWeakEquivalences q :=
    ⟨fun h' ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ h' h,
      fun h' ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ h' h⟩
  rw [hs', simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
    isTruncatedKanMap_iff_of_fibration]
  apply forall_congr'
  intro y
  have hpb := fiber_colimit (a y) p y (pb y)
  simpa only [IsHomotopyTruncated, ite_eq_left (le_refl _)] using
    (isWeaklyContractible_iff_of_iso hpb.isoPullback).symm

end FilteredEvaluation

end

end HigherToposTheory
