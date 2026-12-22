module

import HigherToposTheory.Chapter4.StrictEnrichedDiagramChunkExistence
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
A two-object seed in simplicial sets, an enriched diagram from the point to a
two-point simplicial set, and the diagonal and fold families on that diagram.
The unit test also factors the simplicial fold with its original nonmonic
coproduct map.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial MonoidalClosed SSet.modelCategoryQuillen

namespace HigherToposTheory.StrictEnrichedDiagramChunkExistenceExample

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev point : SSet.{0} := Δ[0]
private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool

private def seed : ObjectProperty SSet.{0} :=
  fun X ↦ X ∈ ({point, twoPoints} : Set SSet.{0})

private instance : ObjectProperty.Small.{0} seed :=
  inferInstanceAs (Small.{0} ({point, twoPoints} : Set SSet.{0}))

private def ambientChoices : ChunkFactorizations SSet.{0} :=
  ⟨factorizationData _ _, factorizationData _ _⟩

private abbrev fold (D : Type*) [Category* D] (Y : D) : FiniteFan D false :=
  ⟨2, Y, fun _ ↦ Y, fun _ ↦ 𝟙 Y⟩

private abbrev diagonal (D : Type*) [Category* D] (Y : D) : FiniteFan D true :=
  ⟨2, Y, fun _ ↦ Y, fun _ ↦ 𝟙 Y⟩

private theorem fold_not_mono : ¬ Mono (fold SSet.{0} point).coproductMap := by
  intro hm
  have h :
      Sigma.ι (fold SSet.{0} point).branch 0 = Sigma.ι (fold SSet.{0} point).branch 1 := by
    apply (cancel_mono (fold SSet.{0} point).coproductMap).mp
    simp [FiniteFan.coproductMap, fold]
  let distinguish : ∐ (fold SSet.{0} point).branch ⟶ twoPoints :=
    Sigma.desc (fun j ↦ SSet.yonedaEquiv.symm (decide (j = 1)))
  have h' := congrArg (fun f ↦ f ≫ distinguish) h
  change (Sigma.ι (fun _ : Fin 2 ↦ point) 0 ≫ Sigma.desc _) =
      (Sigma.ι (fun _ : Fin 2 ↦ point) 1 ≫ Sigma.desc _) at h'
  simp only [Sigma.ι_comp_desc] at h'
  apply Bool.false_ne_true
  exact congrArg (fun f : point ⟶ twoPoints ↦ SSet.yonedaEquiv f) h'

/-- The unit test handles the nonmonic fold and keeps the factorization's
middle object in the same essential image as the seed. -/
example :
    let p := fold SSet.{0} point
    let d := ambientChoices.coproduct p.coproductMap
    ¬ Mono p.coproductMap ∧ cofibrations SSet.{0} d.i ∧ trivialFibrations SSet.{0} d.p ∧
      ∃ V : ObjectProperty SSet.{0}, seed ≤ V ∧ ObjectProperty.Small.{0} V ∧ V d.Z ∧
        (V.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage =
          (seed.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage := by
  let C : Empty → SmallSimplicialCategory.{0} := Empty.elim
  let T (t : Empty) : EnrichedTensors SSet.{0} SSet.{0} := nomatch t
  let M (t : Empty) : ProjectiveModel (C t) (T t) := nomatch t
  obtain ⟨V, hUV, hV, hunit, _, hess⟩ :=
    exists_small_simultaneous_factorization_closed (T := T) C M ambientChoices
      (fun t ↦ nomatch t) seed
  exact ⟨fold_not_mono, (ambientChoices.coproduct _).hi, (ambientChoices.coproduct _).hp,
    V, hUV, hV, hunit false _ (hUV _ (by simp [seed])) (fun _ ↦ hUV _ (by simp [seed])), hess⟩

private abbrev Test : SmallSimplicialCategory.{0} :=
  discreteSimplicialCategory (Cat.of (Fin 2))

private def edge : point ⟶ twoPoints := SSet.yonedaEquiv.symm false

private def diagram : EnrichedFunctorCategory SSet.{0} Test SSet.{0} :=
  EnrichedFunctorCategory.of (ordinaryFunctorEnriched (ComposableArrows.mk₁ edge))

private theorem diagram_center (j : Test) : seed (diagram.toEnrichedFunctor.obj j) := by
  change Fin 2 at j
  change seed ((ComposableArrows.mk₁ edge).obj j)
  fin_cases j <;> simp [seed, CategoryTheory.ComposableArrows.mk₁]

/-- In the literal projective model, both finite family operations close the
same stage. Each middle diagram carries a componentwise weak equivalence to
the original diagram, with the stated direction in each clause. -/
example {T : EnrichedTensors SSet.{0} SSet.{0}} (M : ProjectiveModel Test T) :
    let := M.model
    let F : ChunkFactorizations (EnrichedFunctorCategory SSet.{0} Test SSet.{0}) :=
      ⟨factorizationData _ _, factorizationData _ _⟩
    let p := F.product ((diagonal _ diagram).productMap)
    let q := F.coproduct ((fold _ diagram).coproductMap)
    ∃ V : ObjectProperty SSet.{0}, seed ≤ V ∧ ObjectProperty.Small.{0} V ∧
      (∀ j : Test, V (p.Z.toEnrichedFunctor.obj j) ∧ V (q.Z.toEnrichedFunctor.obj j) ∧
        weakEquivalences SSet.{0} (component p.i j) ∧
        weakEquivalences SSet.{0} (component q.p j)) ∧
      (V.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage =
        (seed.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage := by
  let := M.model
  let F : ChunkFactorizations (EnrichedFunctorCategory SSet.{0} Test SSet.{0}) :=
    ⟨factorizationData _ _, factorizationData _ _⟩
  let C : Unit → SmallSimplicialCategory.{0} := fun _ ↦ Test
  obtain ⟨V, hUV, hV, _, hD, hess⟩ :=
    exists_small_simultaneous_factorization_closed (T := fun _ ↦ T) C (fun _ ↦ M)
      ambientChoices (fun _ ↦ F) seed
  have hd (j : Test) : V (diagram.toEnrichedFunctor.obj j) := hUV _ (diagram_center j)
  have hp := hD () true (diagonal _ diagram) hd (fun _ ↦ hd)
  have hq := hD () false (fold _ diagram) hd (fun _ ↦ hd)
  have hpi := (F.product (diagonal _ diagram).productMap).hi.2
  have hqp := (F.coproduct (fold _ diagram).coproductMap).hp.2
  rw [M.weakEquivalences_eq] at hpi hqp
  exact ⟨V, hUV, hV, fun j ↦ ⟨hp j, hq j, hpi j, hqp j⟩, hess⟩

end

end HigherToposTheory.StrictEnrichedDiagramChunkExistenceExample
