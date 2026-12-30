module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
public import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-! # Connected-component reduction for finite models of compact spaces

For [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440),
compactness passes to the actual connected-component subcomplexes. Finite models of those
components assemble into a finite model of the original Kan complex.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex mem_componentSubcomplex_obj_zero
  toKanHomotopyCategory)
open scoped Simplicial Topology

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_simplicial_component_retraction (X : SSet.{u}) (c : π₀ X) :
    ∃ r : X ⟶ (componentSubcomplex (· = c) : SSet.{u}),
      (componentSubcomplex (· = c)).ι ≫ r = 𝟙 _ := by
  classical
  obtain ⟨v, hv⟩ := π₀.mk_surjective c
  let a : (componentSubcomplex (· = c) : SSet.{u}) _⦋0⦌ :=
    ⟨v, (mem_componentSubcomplex_obj_zero (· = c) v).2 hv⟩
  let d : (∐ fun i : π₀ X ↦ (componentSubcomplex (· = i) : SSet.{u})) ⟶
      (componentSubcomplex (· = c) : SSet.{u}) :=
    Sigma.desc fun i ↦
      if h : i = c then eqToHom (by rw [h]) else SSet.const a
  refine ⟨(componentSubcomplexCoproductIso X).inv ≫ d, ?_⟩
  rw [← sigma_ι_componentSubcomplexCoproductIso_hom X c,
    Category.assoc, Iso.hom_inv_id_assoc]
  change Sigma.ι _ c ≫ d = 𝟙 _
  rw [Sigma.ι_comp_desc]
  simp

/-- Each actual connected component of a compact Kan space is compact. -/
theorem isCompactObject_spaces_ofKan_component (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (c : π₀ X.obj) :
    IsCompactObject.{u + 1, u} (spaces.ofKan (kanComponent X c)) := by
  let L := toKanHomotopyCategory.{u}
  obtain ⟨r, hr⟩ := exists_simplicial_component_retraction X.obj c
  obtain ⟨K, hK, ⟨s⟩⟩ := (isCompactObject_spaces_iff X).1 hX
  let : K.Finite := hK
  let t : Retract (L.obj (componentSubcomplex (· = c) : SSet.{u})) (L.obj X.obj) :=
    ⟨L.map (componentSubcomplex (· = c)).ι, L.map r, by
      rw [← L.map_comp, hr, L.map_id]⟩
  exact isCompactObject_spaces_of_retract_finite (kanComponent X c) K (t.trans s)

/-- Finite models of the actual components of a compact Kan space give a finite model of the
original Kan space, including when it is empty. -/
theorem exists_finite_originalKan_model_of_component_models (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (h : ∀ c : π₀ X.obj, ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ (kanComponent X c).obj,
      simplicialGeometricWeakEquivalences f) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f := by
  classical
  let : X.obj.KanComplex := X.property
  let : Finite (π₀ X.obj) := finite_π₀_of_isCompactObject_spaces X hX
  choose K hK f hf using h
  let (c : π₀ X.obj) : (K c).Finite := hK c
  let e (c : π₀ X.obj) :
      ContinuousMap.HomotopyEquiv (toTop.obj (K c)) (toTop.obj (kanComponent X c).obj) :=
    realizedWhitehead (toTop.map (f c)) (hf c)
  let eSource := (TopCat.homeoOfIso (PreservesCoproduct.iso toTop K)).toHomotopyEquiv
  let eTarget := (TopCat.homeoOfIso (realizationComponentCoproductIso X.obj)).toHomotopyEquiv
  let eTotal := (eSource.trans (sigmaHomotopyEquiv e)).trans eTarget
  obtain ⟨g, hg, _⟩ := exists_originalKan_weakEquivalence_of_realization eTotal
  exact ⟨∐ K, inferInstance, g, hg⟩

end

end HigherToposTheory
