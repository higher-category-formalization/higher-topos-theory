module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedPreimages
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.StronglySaturatedSpaceTensor
import all HigherToposTheory.Chapter5.ProductPreservingPresheaves
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Morphisms between cones over one diagram

Let `c` and `c'` be two cones over the same diagram `K ⟶ X` in an ∞-category. A morphism from `c`
to `c'` which is constant on the base is a map `K ⋆ Δ¹ ⟶ X` whose two restrictions to `K ⋆ Δ⁰` are
`c` and `c'`. We record which edge `f` of `X` such a morphism induces between the apexes
(`IsConeMorphism c c' f`). The notion serves to compare colimit cones:

* `IsColimitDiagram.exists_isConeMorphism`: a colimit cone has a morphism to every other cone over
  the same diagram;
* `IsConeMorphism.isColimitDiagram_iff`: if `c` is a colimit cone, then `c'` is a colimit cone
  exactly when `f` is an equivalence.

Functors and the universe lift preserve these morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K X Y : SSet.{u}}

/-- The edge `f` is induced on the apexes by a morphism from the cone `c` to the cone `c'` which is
constant on the common base. -/
@[expose] def IsConeMorphism (c c' : simplicialRightCone K ⟶ X) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Prop :=
  ∃ T : Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X,
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T = c ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T = c' ∧
        Quasicategories.simplicialJoinInr K Δ[1] ≫ T = f

namespace IsConeMorphism

variable {c c' : simplicialRightCone K ⟶ X} {f : (Δ[1] : SSet.{u}) ⟶ X}

private theorem inr_face (i : Fin 2) (T : Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X) :
    Quasicategories.simplicialJoinInr K Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ T =
        stdSimplex.δ i ≫ Quasicategories.simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ T :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T)
    (Quasicategories.simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ i))).trans
      (Category.assoc _ _ _))

/-- The induced edge starts at the apex of the first cone. -/
theorem source (h : IsConeMorphism c c' f) :
    stdSimplex.δ (1 : Fin 2) ≫ f = Quasicategories.simplicialJoinInr K Δ[0] ≫ c := by
  obtain ⟨T, rfl, -, rfl⟩ := h
  exact (inr_face 1 T).symm

/-- The induced edge ends at the apex of the second cone. -/
theorem target (h : IsConeMorphism c c' f) :
    stdSimplex.δ (0 : Fin 2) ≫ f = Quasicategories.simplicialJoinInr K Δ[0] ≫ c' := by
  obtain ⟨T, -, rfl, rfl⟩ := h
  exact (inr_face 0 T).symm

/-- The two cones lie over the same diagram. -/
theorem diagram_eq (h : IsConeMorphism c c' f) :
    simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ c' := by
  obtain ⟨T, rfl, rfl, -⟩ := h
  have hi (i : Fin 2) : Quasicategories.simplicialJoinInl K Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ T =
        Quasicategories.simplicialJoinInl K (Δ[1] : SSet.{u}) ≫ T :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T)
      ((Quasicategories.simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ i)).trans
        (Category.id_comp _)))
  exact (hi 1).trans (hi 0).symm

/-- Functors preserve morphisms of cones. -/
theorem comp (h : IsConeMorphism c c' f) (F : X ⟶ Y) :
    IsConeMorphism (c ≫ F) (c' ≫ F) (f ≫ F) := by
  obtain ⟨T, rfl, rfl, rfl⟩ := h
  exact ⟨T ≫ F, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm,
    (Category.assoc _ _ _).symm⟩

private theorem face_liftJoin (i : Fin 2)
    (T : Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialJoinBifunctor.map
        (𝟙 ((SSet.uliftFunctor.{v, u}).obj K) ×ₘ stdSimplex.δ i) ≫
      (uliftJoinStdIso.{u, v} K ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map T =
        (uliftJoinStdIso.{u, v} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ T) := by
  have h := uliftJoinStdIso_naturality.{u, v} K (SimplexCategory.δ i)
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc]
  refine Eq.symm ((Iso.inv_comp_eq _).2 ?_)
  exact h

/-- The universe lift preserves morphisms of cones. -/
theorem liftCone (h : IsConeMorphism c c' f) :
    IsConeMorphism (IndAmbient.liftCone.{u, v} c) (IndAmbient.liftCone.{u, v} c')
      (uliftStdMapEquiv.{u, v} ⦋1⦌ X f) := by
  obtain ⟨T, rfl, rfl, rfl⟩ := h
  refine ⟨(uliftJoinStdIso.{u, v} K ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map T, ?_, ?_, ?_⟩
  · refine (face_liftJoin _ _).trans ?_
    rw [IndAmbient.liftCone]
  · refine (face_liftJoin _ _).trans ?_
    rw [IndAmbient.liftCone]
  · refine (Category.assoc _ _ _).symm.trans ?_
    rw [uliftStdMapEquiv_apply, Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((Iso.inv_comp_eq _).2 (IndAmbient.liftJoinStdIso_inr.{u, v} K ⦋1⦌)).symm

variable [X.Quasicategory]

/-- If the first cone is a colimit cone, then an object sees the second cone as a colimit cone
exactly when it sees the induced edge as an equivalence. -/
theorem sectionSpaceRestriction_iff (h : IsConeMorphism c c' f) (hc : IsColimitDiagram c)
    (z : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction
      (Quasicategories.simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) c') ↔
          IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  obtain ⟨T, rfl, rfl, rfl⟩ := h
  exact (LocalizationMorphismColimits.joinInterval_test_iff T z
    ((LocalizationMorphismColimits.isColimitDiagram_iff_test _).1 hc z)).trans
      (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge z _)

/-- A cone which receives a morphism from a colimit cone is a colimit cone exactly when the induced
edge between the apexes is an equivalence. -/
theorem isColimitDiagram_iff (h : IsConeMorphism c c' f) (hc : IsColimitDiagram c) :
    IsColimitDiagram c' ↔ IsEquivalenceEdge f := by
  refine ((LocalizationMorphismColimits.isColimitDiagram_iff_test _).trans
    (forall_congr' fun z ↦ h.sectionSpaceRestriction_iff hc z)).trans
      ⟨fun H ↦ LocalEquivalences.isEquivalenceEdge_of_isLocalEquivalence_empty fun z _ ↦ H z,
    fun H z ↦ isLocalEquivalence_empty_of_equivalenceEdge H z fun _ h ↦ h.elim⟩

end IsConeMorphism

/-- A colimit cone has a morphism to every cone over the same diagram. -/
theorem IsColimitDiagram.exists_isConeMorphism [X.Quasicategory]
    {c c' : simplicialRightCone K ⟶ X} (hc : IsColimitDiagram c)
    (h : simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ c') :
    ∃ f, IsConeMorphism c c' f := by
  obtain ⟨T, hT, hT'⟩ := LocalizationMorphismColimits.exists_joinInterval c c' hc h
  exact ⟨_, T, hT, hT', rfl⟩

end

end HigherToposTheory
