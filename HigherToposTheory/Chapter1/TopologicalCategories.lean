module

public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Topological categories

A topological category is enriched over compactly generated weakly Hausdorff
spaces, with the cartesian monoidal structure. Enriched functors form the
ordinary category of topological categories in HTT Definition 1.1.1.6.
-/

public section

open CategoryTheory Limits
open scoped MonoidalCategory Topology

universe u v

namespace HigherToposTheory

/-- The one-point space as an object of CG. -/
@[expose]
def cgPoint : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of PUnit.{u + 1}, isWeakHausdorff_of_t2 PUnit.{u + 1}⟩

/-- The one-point space is terminal in CG. -/
def cgPointIsTerminal : IsTerminal (cgPoint : CompactlyGeneratedWeakHausdorff.{u}) := by
  refine IsTerminal.ofUniqueHom (fun X ↦ cgHom (ContinuousMap.const X.obj PUnit.unit)) ?_
  intro X f
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- CG is cartesian monoidal with the one-point unit and the compactly generated
product of two spaces. -/
noncomputable instance cgCartesianMonoidal :
    CartesianMonoidalCategory CompactlyGeneratedWeakHausdorff.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone cgPoint, cgPointIsTerminal⟩
    (fun X Y ↦ ⟨cgBinaryFan X Y, cgBinaryFanIsLimit X Y⟩)

/-- The tensor of two CG spaces has the compactly generated product topology. -/
theorem cgTensor_eq (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    X ⊗ Y = cgProduct X Y := rfl

/-- The cartesian monoidal unit of CG is the one-point space. -/
theorem cgTensorUnit_eq :
    𝟙_ (CompactlyGeneratedWeakHausdorff.{u}) = cgPoint := rfl

/-- A category enriched over CG, as in HTT Definition 1.1.1.6. The object type
and the carriers of hom spaces may lie in different universes. -/
structure TopologicalCategory.{w, o} where
  /-- The objects of the topological category. -/
  Obj : Type o
  /-- The hom spaces, identities, and continuous composition over CG. -/
  [enrichment : EnrichedCategory CompactlyGeneratedWeakHausdorff.{w} Obj]

namespace TopologicalCategory

instance : CoeSort TopologicalCategory.{u, v} (Type v) := ⟨Obj⟩

instance (C : TopologicalCategory.{u, v}) : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} C :=
  C.enrichment

/-- The category of topological categories has enriched functors as morphisms. -/
noncomputable instance instCategory : Category TopologicalCategory.{u, v} where
  Hom C D := EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D
  id C := EnrichedFunctor.id _ C
  comp F G := EnrichedFunctor.comp _ F G
  id_comp F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.id, EnrichedFunctor.comp])
  comp_id F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.id, EnrichedFunctor.comp])
  assoc F G H := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, Category.assoc])

private noncomputable def twoObjects : TopologicalCategory.{0, 0} where
  Obj := Fin 2
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

example :
    let F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} twoObjects twoObjects := 𝟙 twoObjects
    F.obj (0 : Fin 2) ≠ F.obj (1 : Fin 2) := by
  change (0 : Fin 2) ≠ 1
  decide

end TopologicalCategory

end HigherToposTheory
