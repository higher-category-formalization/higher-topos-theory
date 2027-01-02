module

import HigherToposTheory.Chapter7.HeytingDuality

/-!
# Examples and controls for the Heyting duality (HTT Remark 7.2.4.1)

Exercises `HigherToposTheory.Chapter7.HeytingDuality`.

- **The morphism condition is not automatic.** The constant map from the Sierpiński space to its
  closed point is continuous and spectral, but it is not a Heyting map: for the open point `U`,
  the pseudocomplement `U ⇨ ∅` is empty, while the pseudocomplement of the empty preimage of `U`
  is the whole space. So the duality cannot use all continuous maps, or all spectral maps, as
  morphisms of sober Heyting spaces.
- **Contrast.** The constant map to the open point is a Heyting map.
- **The lifting criterion on a Hausdorff space.** On `Bool` every point is its own only
  generization, so every self-map is a Heyting map.
- **The duality on an object and a morphism.** `Bool` is an object of `SoberHeytingSpace`, and
  the duality sends negation to inverse image along negation.
-/

open TopologicalSpace Topology CategoryTheory HigherToposTheory

universe u

namespace HigherToposTheory.HeytingDualityExamples

open SierpinskiTwo

/-- The constant map to the closed point of the Sierpiński space. -/
def constClosed : SierpinskiTwo.{u} → SierpinskiTwo.{u} := fun _ ↦ closedPt

/-- The constant map to the open point of the Sierpiński space. -/
def constOpen : SierpinskiTwo.{u} → SierpinskiTwo.{u} := fun _ ↦ openPt

theorem isSpectralMap_const (y : SierpinskiTwo.{u}) :
    IsSpectralMap (fun _ : SierpinskiTwo.{u} ↦ y) where
  toContinuous := continuous_const
  isCompact_preimage_of_isOpen _ _ _ := (Set.toFinite _).isCompact

theorem isOpen_singleton_openPt : IsOpen ({openPt} : Set SierpinskiTwo.{u}) := by
  have h := frontier_openPt.{u}
  by_contra hNot
  have hInt : interior ({openPt} : Set SierpinskiTwo.{u}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hEq : x = openPt := interior_subset hx
    subst hEq
    exact hNot (by
      have hSub : interior ({openPt} : Set SierpinskiTwo.{u}) = {openPt} :=
        Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hx)
      rw [← hSub]
      exact isOpen_interior)
  have hOpenMem : (openPt : SierpinskiTwo.{u}) ∈ frontier ({openPt} : Set SierpinskiTwo.{u}) := by
    rw [frontier, hInt, Set.sdiff_empty]
    exact subset_closure rfl
  rw [h] at hOpenMem
  exact openPt_ne_closedPt hOpenMem

theorem closedPt_mem_closure_openPt :
    (closedPt : SierpinskiTwo.{u}) ∈ closure ({openPt} : Set SierpinskiTwo.{u}) := by
  have h : (closedPt : SierpinskiTwo.{u}) ∈ frontier ({openPt} : Set SierpinskiTwo.{u}) := by
    rw [frontier_openPt]
    rfl
  exact h.1

/-- The constant map to the closed point is spectral. -/
theorem isSpectralMap_constClosed : IsSpectralMap constClosed.{u} :=
  isSpectralMap_const closedPt

/-- **Negative control.** The constant map to the closed point is not a Heyting map. -/
theorem not_isHeytingMap_constClosed : ¬ IsHeytingMap constClosed.{u} := by
  intro hf
  have hEq := hf.preimage_interior_union_compl (U := {openPt}) (V := ∅)
    isOpen_singleton_openPt (Set.finite_singleton _).isCompact isOpen_empty isCompact_empty
  have hPre : constClosed.{u} ⁻¹' {openPt} = ∅ :=
    Set.preimage_const_of_notMem fun h ↦ openPt_ne_closedPt (Set.mem_singleton_iff.mp h).symm
  have hMem : (closedPt : SierpinskiTwo.{u}) ∈
      interior (constClosed.{u} ⁻¹' ∅ ∪ (constClosed.{u} ⁻¹' {openPt})ᶜ) := by
    rw [hPre]
    simp
  rw [← hEq, Set.mem_preimage, Set.empty_union, interior_compl] at hMem
  exact hMem closedPt_mem_closure_openPt

/-- **Positive control.** The constant map to the open point is a Heyting map. -/
theorem isHeytingMap_constOpen : IsHeytingMap constOpen.{u} := by
  refine (isSpectralMap_const openPt).isHeytingMap_of_subset fun U V _ _ hVo _ x hx ↦ ?_
  rw [Set.mem_preimage]
  rcases interior_subset hx with hV | hU
  · exact (interior_maximal Set.subset_union_left hVo) hV
  · have hNot : (openPt : SierpinskiTwo.{u}) ∉ U := hU
    refine interior_maximal ?_ isOpen_singleton_openPt rfl
    rintro _ rfl
    exact Or.inr hNot

/-- Inverse image along the constant map to the open point is a homomorphism of Heyting
algebras. -/
example :
    letI := isHeytingSpace.{u}
    HeytingHom (CompactOpens SierpinskiTwo.{u}) (CompactOpens SierpinskiTwo.{u}) :=
  letI := isHeytingSpace.{u}
  CompactOpens.comap isHeytingMap_constOpen

/-- On `Bool` the lifting criterion holds trivially, so every self-map is a Heyting map. -/
theorem isHeytingMap_bool (f : Bool → Bool) : IsHeytingMap f :=
  (isHeytingMap_iff_forall_specializes_lift
    ⟨continuous_of_discreteTopology, fun _ _ _ ↦ (Set.toFinite _).isCompact⟩).2
    fun x _ hy ↦ ⟨x, specializes_rfl, hy.eq.symm⟩

/-- Negation as a morphism of sober Heyting spaces. -/
def notHom : SoberHeytingSpace.of Bool ⟶ SoberHeytingSpace.of Bool :=
  ⟨not, isHeytingMap_bool not⟩

/-- The duality sends negation to inverse image along negation. -/
example (U : CompactOpens Bool) :
    (SoberHeytingSpace.heytingDuality.functor.map notHom).unop U =
      CompactOpens.comap (isHeytingMap_bool not) U :=
  rfl

/-- The unit of the duality at `Bool` sends a point to its neighbourhood prime filter. -/
example (b : Bool) :
    (SoberHeytingSpace.heytingDuality.unit.app (SoberHeytingSpace.of Bool)).toFun b =
      HeytingSpectrum.nhdsFilter b :=
  rfl

/-- The spectrum of a homomorphism of Heyting algebras is a morphism of sober Heyting spaces. -/
noncomputable example {L M : Type u} [HeytingAlgebra L] [HeytingAlgebra M] (h : HeytingHom L M) :
    SoberHeytingSpace.of (HeytingSpectrum M) ⟶ SoberHeytingSpace.of (HeytingSpectrum L) :=
  SoberHeytingSpace.heytingDuality.inverse.map (HeytAlg.ofHom h).op

end HigherToposTheory.HeytingDualityExamples
