module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The simplex associated to the chain `0 ⟶ 1 ⟶ 2 ⟶ 3` moves in
both factors. Its two twisted vertices are `0 ⟶ 3` and `1 ⟶ 2`.
-/

open CategoryTheory CategoryTheory.SimplicialThickening Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.TwistedYoneda
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

noncomputable section

private abbrev X := nerve (Fin 4)

private def moving : (twistedArrow X) _⦋1⦌ :=
  (𝟭 (Fin 4) : ComposableArrows (Fin 4) 3)

example :
    ((twistedArrowSource X).app (op ⦋1⦌) moving).obj 0 = (0 : Fin 4) ∧
    ((twistedArrowSource X).app (op ⦋1⦌) moving).obj 1 = (1 : Fin 4) :=
  ⟨rfl, rfl⟩

example :
    (SSet.opObjEquiv ((twistedArrowTarget X).app (op ⦋1⦌) moving)).obj 0 = (2 : Fin 4) ∧
    (SSet.opObjEquiv ((twistedArrowTarget X).app (op ⦋1⦌) moving)).obj 1 = (3 : Fin 4) :=
  ⟨rfl, rfl⟩

private abbrev x₀ : Index.{0} 1 := ⟨0⟩
private abbrev x₁ : Index.{0} 1 := ⟨1⟩
private abbrev rightEnd : Index.{0} 2 := ⟨2⟩

private def shortPath : SimplicialThickening.Path (old x₀) rightEnd :=
  { I := {old x₀, rightEnd}
    left_le := by
      intro k h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact le_rfl
      · decide
    le_right := by
      intro k h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · decide
      · exact le_rfl }

example : (reflectedPath shortPath).I = ({⟨0⟩, ⟨3⟩} : Set (TwistedIndex.{0} 1)) := by
  have h : oldPart shortPath = {x₀} := by
    ext k
    change old k ∈ ({old x₀, rightEnd} : Set (Index.{0} 2)) ↔ k ∈ ({x₀} : Set (Index.{0} 1))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact old_injective 1 h
      · exact (old_ne_tip k h).elim
    · rintro rfl
      exact Or.inl rfl
  change source '' oldPart shortPath ∪ target '' oldPart shortPath = _
  rw [h, Set.image_singleton, Set.image_singleton]
  rfl

example :
    (reflectedPath (SimplicialThickening.Path.Icc (i := old x₀) (j := rightEnd)
      (by decide))).I = Set.univ := by
  ext k
  constructor
  · intro _
    trivial
  · intro _
    have h₀ : x₀ ∈ oldPart (SimplicialThickening.Path.Icc (i := old x₀) (j := rightEnd)
        (by decide)) := by
      rw [oldPart, Set.mem_preimage, SimplicialThickening.Path.Icc_I]
      exact ⟨le_rfl, by decide⟩
    have h₁ : x₁ ∈ oldPart (SimplicialThickening.Path.Icc (i := old x₀) (j := rightEnd)
        (by decide)) := by
      rw [oldPart, Set.mem_preimage, SimplicialThickening.Path.Icc_I]
      exact ⟨by decide, by decide⟩
    obtain ⟨k⟩ := k
    fin_cases k
    · exact Or.inl ⟨x₀, h₀, rfl⟩
    · exact Or.inl ⟨x₁, h₁, rfl⟩
    · exact Or.inr ⟨x₁, h₁, rfl⟩
    · exact Or.inr ⟨x₀, h₀, rfl⟩

private abbrev movingLift : (LiftValues.obj (twistedArrow X)).obj (op ⦋1⦌) := ULift.up moving

-- The two-variable label is read from the very same moving simplex in the cone.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
example :
    (originalToPointExtensions X ≫ leftJoinExtensionsProjection rightSpacesPoint.{0}).app
      (op ⦋1⦌) movingLift =
    (LiftValues.map (twistedArrowProjection X) ≫ rightYonedaLabel X ≫
      (simplicialNerveOppositeIso KanCat.{0}).hom).app (op ⦋1⦌) movingLift := by
  rw [originalToPointExtensions_projection]
