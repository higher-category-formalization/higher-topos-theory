module

public import HigherToposTheory.Chapter1.KanFibrationComponentLifting
public import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Bergner's equivalence-lifting condition

For a simplicial functor that is a Kan fibration on each hom, the strict
vertex-lifting condition in [Bergner Theorem 1.1 (F2), pp. 2–3]
(https://math.ucr.edu/~jbergner/SimplicialCategoryMCRev.pdf) is equivalent to
isomorphism lifting in its actual component category. Its equivalence vertices
are the invertible point classes in the monoidal Kan–Quillen localization,
as in [HTT Remark A.3.2.25, p. 865](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=883).
The proof uses the prescribed original vertex and works for arbitrary target
hom simplicial sets.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory

/-- The actual monoidal simplicial localization localizes the weak equivalences
of the Kan–Quillen model structure. -/
theorem simplicialGeometric_isLocalization_kanQuillen :
    letI := kanQuillenModelCategory.{u}
    (L).IsLocalization (weakEquivalences SSet.{u}) := by
  let := kanQuillenModelCategory.{u}
  change (L).IsLocalization simplicialGeometricWeakEquivalences
  infer_instance

namespace SimplicialFunctor

variable {C : Type v} {D : Type w}
  [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- The original vertex as a morphism from the unit of the actual localization. -/
@[expose] noncomputable def localizedVertex {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    ForgetEnrichment.of H (show simplicialGeometricHomotopyEnrichment C from x) ⟶
      ForgetEnrichment.of H (show simplicialGeometricHomotopyEnrichment C from y) :=
  ForgetEnrichment.homOf H
    (Functor.LaxMonoidal.ε L ≫ (L).map (SSet.const (X := 𝟙_ SSet.{u}) a))

/-- The comparison sends a represented component to the localized original vertex. -/
theorem geometricComponentComparison_map_homMk {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (geometricComponentComparison C).map (homMk a) = localizedVertex a := by
  change ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment C)
    (X := show simplicialGeometricHomotopyEnrichment C from x)
    (Y := show simplicialGeometricHomotopyEnrichment C from y)
    (geometricHomEquiv x y (homMk a)) = _
  exact congrArg (ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment C)
    (X := show simplicialGeometricHomotopyEnrichment C from x)
    (Y := show simplicialGeometricHomotopyEnrichment C from y)) (geometricHomEquiv_homMk a)

/-- The vertex represents an isomorphism in components exactly when its original
localized point is invertible. This applies to non-Kan hom simplicial sets. -/
theorem isIso_homMk_iff_isIso_localizedVertex {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    IsIso (homMk a) ↔ IsIso (localizedVertex a) := by
  rw [← geometricComponentComparison_map_homMk]
  let := (geometricComponentComparisonFullyFaithful C).reflectsIsomorphisms
  exact (isIso_iff_of_reflects_iso (homMk a) (geometricComponentComparison C)).symm

/-- The functor on localized original vertices uses the original enriched hom map. -/
theorem localizedVertex_map (P : EnrichedFunctor SSet.{u} C D)
    {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (simplicialGeometricHomotopyFunctor P).forget.map (localizedVertex a) =
      localizedVertex ((P.map x y).app _ a) := by
  let point := ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment D)
    (X := show simplicialGeometricHomotopyEnrichment D from P.obj x)
    (Y := show simplicialGeometricHomotopyEnrichment D from P.obj y)
  change point ((Functor.LaxMonoidal.ε L ≫ (L).map (SSet.const (X := 𝟙_ SSet.{u}) a)) ≫
      (L).map (P.map x y)) =
    point (Functor.LaxMonoidal.ε L ≫
      (L).map (SSet.const (X := 𝟙_ SSet.{u}) ((P.map x y).app (op ⦋0⦌) a)))
  exact congrArg point (by rw [Category.assoc, ← Functor.map_comp, SSet.const_comp])

variable (P : EnrichedFunctor SSet.{u} C D)

/-- The actual ordinary component functor lifts isomorphisms with a prescribed source. -/
@[expose] def ComponentIsoLifting : Prop :=
  ∀ (x : C) (y : D) (i : of.{u} (P.obj x) ≅ of.{u} y),
    ∃ (x' : C) (h : P.obj x' = y) (j : of.{u} x ≅ of.{u} x'),
      cast (congrArg (fun z : D ↦ of.{u} (P.obj x) ⟶ of.{u} z) h)
        ((componentFunctor P).map j.hom) = i.hom

/-- The original functor lifts equivalence vertices over their prescribed target.
The vertex equation includes the transport along the lifted endpoint equality. -/
@[expose] def StrictEquivalenceLifting : Prop :=
  ∀ (x : C) (y : D) (a : (P.obj x ⟶[SSet.{u}] y) _⦋0⦌), IsIso (homMk a) →
    ∃ (x' : C) (h : P.obj x' = y) (b : (x ⟶[SSet.{u}] x') _⦋0⦌),
      IsIso (homMk b) ∧
        cast (congrArg (fun z : D ↦ (P.obj x ⟶[SSet.{u}] z) _⦋0⦌) h)
          ((P.map x x').app (op ⦋0⦌) b) = a

/-- For homwise Kan fibrations, ordinary isomorphism lifting and strict
equivalence-vertex lifting agree over arbitrary simplicial categories. -/
theorem componentIsoLifting_iff_strictEquivalenceLifting
    (hP : ∀ x y : C, Fibration (P.map x y)) :
    ComponentIsoLifting P ↔ StrictEquivalenceLifting P := by
  constructor
  · intro lift x y a ha
    obtain ⟨x', h, j, hj⟩ := lift x y (asIso (homMk a))
    subst y
    let := hP x x'
    change mapπ₀ (P.map x x') j.hom = π₀.mk a at hj
    obtain ⟨b, hb, hc⟩ := liftVertexInComponent (P.map x x') j.hom hj
    change homMk b = j.hom at hc
    exact ⟨x', rfl, b, by rw [hc]; infer_instance, hb⟩
  · intro lift x y i
    obtain ⟨a, ha⟩ := homMk_surjective (P.obj x) y i.hom
    obtain ⟨x', h, b, hb, he⟩ := lift x y a (by rw [ha]; infer_instance)
    subst y
    change (P.map x x').app (op ⦋0⦌) b = a at he
    refine ⟨x', rfl, asIso (homMk b), ?_⟩
    change (componentFunctor P).map (homMk b) = i.hom
    rw [componentFunctor_map_homMk, he]
    exact ha

/-- In the Kan–Quillen localization, the strict test uses invertibility of the
unchanged source and target vertices as point classes. -/
theorem componentIsoLifting_iff_localizedVertexLifting
    (hP : ∀ x y : C, Fibration (P.map x y)) :
    ComponentIsoLifting P ↔
      ∀ (x : C) (y : D) (a : (P.obj x ⟶[SSet.{u}] y) _⦋0⦌), IsIso (localizedVertex a) →
        ∃ (x' : C) (h : P.obj x' = y) (b : (x ⟶[SSet.{u}] x') _⦋0⦌),
          IsIso (localizedVertex b) ∧
            cast (congrArg (fun z : D ↦ (P.obj x ⟶[SSet.{u}] z) _⦋0⦌) h)
              ((P.map x x').app (op ⦋0⦌) b) = a := by
  rw [componentIsoLifting_iff_strictEquivalenceLifting P hP]
  unfold StrictEquivalenceLifting
  simp only [isIso_homMk_iff_isIso_localizedVertex]

end SimplicialFunctor
end HigherToposTheory
