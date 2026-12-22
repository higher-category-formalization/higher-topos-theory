module

public import HigherToposTheory.Chapter2.BergnerEquivalenceLifting
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter3.EnrichedModel.LocalFibrations

/-!
# Local fibrations of simplicial categories

[HTT Definition A.3.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879)
for simplicial sets with the Kan–Quillen model structure and the Cartesian product.
Locally fibrant means that every mapping object is a Kan complex. A vertex of a mapping
object is an equivalence exactly when its component is invertible in the ordinary
component category. Local fibrations are the functors satisfying Bergner's two
conditions (F1) and (F2), and fibrations and fibrant objects of the Bergner model
structure satisfy the conditions on mapping objects.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u o p

namespace HigherToposTheory.EnrichedModel

attribute [local instance] kanQuillenModelCategory

/-- The weak homotopy equivalences are stable under products with a simplicial set. -/
theorem isMonoidal_weakEquivalences_kan : (weakEquivalences SSet.{u}).IsMonoidal := by
  change simplicialGeometricWeakEquivalences.{u}.IsMonoidal
  infer_instance

attribute [local instance] isMonoidal_weakEquivalences_kan

variable {C : Type o} {D : Type p} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

variable (C) in
/-- A simplicial category is locally fibrant exactly when its mapping objects are
Kan complexes. -/
theorem isLocallyFibrant_kan_iff :
    IsLocallyFibrant SSet.{u} C ↔ ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex :=
  Iff.rfl

/-- A vertex of a mapping object is an equivalence exactly when it represents an
isomorphism in the category of components. -/
theorem isEnrichedEquivalence_kan_iff {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    IsEnrichedEquivalence (homotopyBase SSet.{u}) (SSet.const (X := 𝟙_ SSet.{u}) a) ↔
      IsIso (homMk a) :=
  (SimplicialFunctor.isIso_homMk_iff_isIso_localizedVertex a).symm

/-- The quasi-fibration condition on homotopy categories agrees with isomorphism
lifting for the functor on categories of components. -/
theorem isIsofibration_homotopyFunctor_kan_iff (F : EnrichedFunctor SSet.{u} C D) :
    OrdinaryCat.IsIsofibration (homotopyFunctor (homotopyBase SSet.{u}) F) ↔
      SimplicialFunctor.ComponentIsoLifting F := by
  let eC := SimplicialFunctor.geometricComponentComparisonFullyFaithful.{u} C
  let eD := SimplicialFunctor.geometricComponentComparisonFullyFaithful.{u} D
  constructor
  · intro h x y i
    obtain ⟨x', hx, j, hj⟩ := h (homotopyObject _ x) (homotopyObject _ y)
      ((SimplicialFunctor.geometricComponentComparison D).mapIso i)
    let z : C := x'
    have hz : F.obj z = y := hx
    subst hz
    refine ⟨z, rfl, eC.preimageIso j, eD.map_injective ?_⟩
    refine (SimplicialFunctor.geometricComponentComparison_map F _).trans ?_
    refine (congrArg _ (eC.map_preimage j.hom)).trans ?_
    exact (Category.comp_id _).symm.trans hj
  · intro h
    have key (x : C) (y : D) (i : homotopyObject (homotopyBase SSet.{u}) (F.obj x) ≅
        homotopyObject (homotopyBase SSet.{u}) y) :
        ∃ (x' : C) (hx : F.obj x' = y)
          (j : homotopyObject (homotopyBase SSet.{u}) x ≅
            homotopyObject (homotopyBase SSet.{u}) x'),
          (homotopyFunctor (homotopyBase SSet.{u}) F).map j.hom ≫
            eqToHom (congrArg (homotopyObject (homotopyBase SSet.{u}) (C := D)) hx) = i.hom := by
      obtain ⟨x', rfl, j, hj⟩ := h x y
        (eD.preimageIso (X := of.{u} (F.obj x)) (Y := of.{u} y) i)
      refine ⟨x', rfl, (SimplicialFunctor.geometricComponentComparison C).mapIso j, ?_⟩
      refine (Category.comp_id _).trans
        ((SimplicialFunctor.geometricComponentComparison_map F _).symm.trans ?_)
      exact (congrArg _ hj).trans (eD.map_preimage i.hom)
    intro x y i
    obtain ⟨x', hx, j, hj⟩ := key (show C from x) (show D from y) i
    exact ⟨homotopyObject _ x', congrArg (homotopyObject _ (C := D)) hx, j, hj⟩

/-- Local fibrations of simplicial categories in terms of categories of components. -/
theorem isLocalFibration_kan_iff (F : EnrichedFunctor SSet.{u} C D) :
    IsLocalFibration (homotopyBase SSet.{u}) F ↔
      HasHomFibrations F ∧ SimplicialFunctor.ComponentIsoLifting F :=
  ⟨fun h ↦ ⟨h.1, (isIsofibration_homotopyFunctor_kan_iff F).1 h.2⟩,
    fun h ↦ ⟨h.1, (isIsofibration_homotopyFunctor_kan_iff F).2 h.2⟩⟩

/-- Local fibrations of simplicial categories are the functors satisfying the
conditions (F1) and (F2) of Bergner's theorem, for an arbitrary target. -/
theorem isLocalFibration_kan_iff_strictEquivalenceLifting (F : EnrichedFunctor SSet.{u} C D) :
    IsLocalFibration (homotopyBase SSet.{u}) F ↔
      HasHomFibrations F ∧ SimplicialFunctor.StrictEquivalenceLifting F :=
  (isLocalFibration_kan_iff F).trans (and_congr_right fun h ↦
    SimplicialFunctor.componentIsoLifting_iff_strictEquivalenceLifting F h)

section Bergner

open JoyalBergner

variable [ModelCategory SmallSimplicialCategory.{u}]

/-- Fibrations of the Bergner model structure satisfy condition (i). -/
theorem hasHomFibrations_of_bergner_fibration
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    {A B : SmallSimplicialCategory.{u}} (P : A ⟶ B) [Fibration P] :
    HasHomFibrations (V := SSet.{u}) P :=
  fibration_hom_of_bergner hC hW P

/-- Fibrant objects of the Bergner model structure are locally fibrant. -/
theorem isLocallyFibrant_of_bergner_isFibrant
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (A : SmallSimplicialCategory.{u}) [IsFibrant A] : IsLocallyFibrant SSet.{u} A :=
  locallyKan_of_isFibrant hC hW A

end Bergner

end HigherToposTheory.EnrichedModel
