module

public import HigherToposTheory.Chapter1.TopologicalCategories
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Strong equivalences of topological categories

HTT Definition 1.1.3.1 uses the ordinary category underlying the enrichment.
Its arrows are maps from the one-point tensor unit into the hom spaces.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherToposTheory

/-- Both inclusions from CG through compactly generated spaces into topological
spaces are fully faithful. Thus the continuous inverse of the given map
also defines a morphism in CG. -/
theorem cg_isIso_iff_isHomeomorph {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsHomeomorph (ConcreteCategory.hom f.hom) := by
  let inclusion := (ObjectProperty.ι _ : CompactlyGeneratedWeakHausdorff.{u} ⥤
    CompactlyGenerated.{u, u}) ⋙ CompactlyGenerated.compactlyGeneratedToTop
  exact (isIso_iff_of_reflects_iso f inclusion).symm.trans
    (TopCat.isIso_iff_isHomeomorph (inclusion.map f))

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

/-- HTT Definition 1.1.3.1. The hom maps are isomorphisms in CG, and each
target object is isomorphic to an image in the underlying ordinary category. -/
def IsStrongEquivalence (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) : Prop :=
  (∀ x y : C, IsIso (F.map x y)) ∧
    ∀ d : D, ∃ x : C, Nonempty (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} d ≅
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} (F.obj x))

/-- The pointwise topological formulation uses the actual maps induced by F. -/
theorem isStrongEquivalence_iff (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    IsStrongEquivalence F ↔
      (∀ x y : C, IsHomeomorph (ConcreteCategory.hom (F.map x y).hom)) ∧
        ∀ d : D, ∃ x : C, Nonempty (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} d ≅
          ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} (F.obj x)) := by
  simp only [IsStrongEquivalence, cg_isIso_iff_isHomeomorph]

theorem isStrongEquivalence_id (C : TopologicalCategory.{u, v}) :
    IsStrongEquivalence (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} C) :=
  ⟨fun x y ↦ inferInstanceAs (IsIso (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y))),
    fun d ↦ ⟨d, ⟨Iso.refl _⟩⟩⟩

private noncomputable def indiscrete (α : Type) : TopologicalCategory.{0, 0} where
  Obj := α
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

private noncomputable def inclusionOfPoint :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} (indiscrete Unit) (indiscrete (Fin 2)) where
  obj _ := (0 : Fin 2)
  map _ _ := 𝟙 cgPoint
  map_id _ := cgPointIsTerminal.hom_ext _ _
  map_comp _ _ _ := cgPointIsTerminal.hom_ext _ _

-- The second object is isomorphic to the first, but is not in the image.
example : IsStrongEquivalence inclusionOfPoint ∧ ¬ Function.Surjective inclusionOfPoint.obj := by
  refine ⟨⟨fun _ _ ↦ inferInstanceAs (IsIso (𝟙 (cgPoint.{0}))), ?_⟩, ?_⟩
  · intro d
    exact ⟨(), ⟨{
      hom := cgPointIsTerminal.from _
      inv := cgPointIsTerminal.from _
      hom_inv_id := cgPointIsTerminal.hom_ext _ _
      inv_hom_id := cgPointIsTerminal.hom_ext _ _ }⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := h (1 : Fin 2)
    exact (by decide : (0 : Fin 2) ≠ 1) hx

end TopologicalCategory

end HigherToposTheory
