module

public import HigherToposTheory.Chapter7.HypercoverExInfinity
public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-!
# The coherent hypercover index

Apply Ex∞ to the mapping fibers over the original representable. The enriched unit
retains strict refinements, and the completed fibers give a coherent nerve.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace HigherToposTheory.CoherentHypercoverIndex

open LeanFormalizations.Quasicategories
open HypercoverIndex LocalModelStructure
open HypercoverExInfinity hiding terminalComparison

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X}

local instance diagramEnrichment :
    EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
  diagramSimplicialEnrichment Cᵒᵖ

/-- Keep the objects and arrows of the original augmented hypercover index. -/
abbrev KanIndex (A : ObjectClass J X) := Completed.{u} (Index A)

/-- The original augmentation as an object of the completed index. -/
abbrev complete (a : Index A) : KanIndex A := a

/-- The completed hom includes into Ex∞ of the original ambient mapping set. -/
abbrev project (a b : Index A) :=
  exInfinity.map (inclusion a b)

theorem id_project (a : Index A) :
    eId SSet.{u} (complete a) ≫ project a a =
      Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map (eId SSet.{u} a.obj.left) := by
  change (Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map (eId SSet.{u} a)) ≫
    exInfinity.map (inclusion a a) = _
  rw [Category.assoc, ← Functor.map_comp, id_inclusion]

theorem comp_project (a b c : Index A) :
    eComp SSet.{u} (complete a) (complete b) (complete c) ≫ project a c =
      (project a b ⊗ₘ project b c) ≫
        (prodComparisonIso exInfinity _ _).inv ≫
          exInfinity.map (eComp SSet.{u} a.obj.left b.obj.left c.obj.left) := by
  change (Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (eComp SSet.{u} a b c)) ≫
    exInfinity.map (inclusion a c) = _
  rw [Category.assoc, ← Functor.map_comp, comp_inclusion, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc, tensorComparison]

/-- Ex∞ preserves the actual fixed-augmentation pullback, with the basepoint the image of
the original augmentation under the stage-zero unit. -/
theorem project_isPullback (a b : Index A) :
    IsPullback (project a b) (toUnit _)
      (exInfinity.map (simplicialPresheafMappingPostcomp a.obj.left b.obj.hom))
      (eHomEquiv SSet.{u} a.obj.hom ≫ exInfinityUnit.app _) := by
  have hh := exInfinity.map_isPullback (isPullback_hom a b)
  refine hh.of_iso' (Iso.refl _) (Iso.refl _) (Functor.Monoidal.εIso exInfinity)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, Functor.Monoidal.εIso_hom, ← unitAtTerminal]
    exact (exInfinityUnit.naturality (eHomEquiv SSet.{u} a.obj.hom)).symm

/-- The chosen refinement acts on completed homs through the original presheaf map. -/
theorem refinement_project {a b : Index A} (r : a ⟶ b) (c : Index A) :
    eHomWhiskerRight SSet.{u} (C := KanIndex A)
        (X := complete a) (X' := complete b) r (complete c) ≫ project a c =
      project b c ≫ exInfinity.map (simplicialPresheafMappingPrecomp c.obj.left r.hom.left) := by
  calc
    _ = exInfinity.map (eHomWhiskerRight SSet.{u} r c) ≫ project a c :=
      congrArg (fun g => g ≫ project a c) (precomp r c)
    _ = _ := by rw [← Functor.map_comp, precomp_inclusion, Functor.map_comp]

/-- On vertices, the unit is the original strict arrow followed by the actual Ex∞ unit. -/
def completedVertex (a b : Index A) :
    (a ⟶ b) ≃ ((complete a) ⟶[SSet.{u}] (complete b)) _⦋0⦌ :=
  letI := isIso_exInfinityUnit_app_zero (a ⟶[SSet.{u}] b)
  (vertexEquiv a b).trans
    (asIso ((exInfinityUnit.app (a ⟶[SSet.{u}] b)).app (op ⦋0⦌))).toEquiv

theorem completedVertex_eq_unit {a b : Index A} (f : a ⟶ b) :
    completedVertex a b f =
      ((unit (D := Index A)).map a b).app (op ⦋0⦌) (vertexEquiv a b f) := rfl

theorem completedVertex_project {a b : Index A} (f : a ⟶ b) :
    (project a b).app (op ⦋0⦌) (completedVertex a b f) =
      (exInfinityUnit.app _).app (op ⦋0⦌)
        (simplicialPresheafMappingVertexEquiv a.obj.left b.obj.left f.hom.left) := by
  change ((exInfinityUnit.app (a ⟶[SSet.{u}] b) ≫ project a b).app (op ⦋0⦌))
    (vertexEquiv a b f) = _
  rw [← exInfinityUnit.naturality (inclusion a b)]
  change (exInfinityUnit.app _).app (op ⦋0⦌)
    ((inclusion a b).app (op ⦋0⦌) (vertexEquiv a b f)) = _
  rw [vertexEquiv_inclusion]

theorem unit_weakEquivalence (a b : Index A) :
    simplicialGeometricWeakEquivalences ((unit (D := Index A)).map a b) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (isIso_toKanHomotopyCategory_map_exInfinityUnit _)

theorem unit_componentEssSurj :
    (SimplicialComponents.componentFunctor (unit (D := Index A))).EssSurj := by
  constructor
  intro b
  exact ⟨SimplicialComponents.of (show Index A from b), ⟨Iso.refl _⟩⟩

/-- The original-to-completed unit is an equivalence in the Book's geometric homotopy
enrichment at the original site universe. -/
theorem unit_geometricEquivalence :
    EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor (unit (D := Index A))) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  refine ⟨(SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).2 ?_,
    unit_componentEssSurj⟩
  intro a b
  exact isIso_toKanHomotopyCategory_map_exInfinityUnit _

/-- The coherent nerve lives at the object universe, one above the mapping fibers. -/
abbrev IndexNerve (A : ObjectClass J X) : SSet.{u + 1} := SimplicialNerve (KanIndex A)

private instance : ∀ a b : KanIndex A, (a ⟶[SSet.{u}] b).KanComplex :=
  HypercoverExInfinity.kan_hom

instance (A : ObjectClass J X) : (IndexNerve A).Quasicategory :=
  SimplicialNerve.quasicategory _

end

end HigherToposTheory.CoherentHypercoverIndex
