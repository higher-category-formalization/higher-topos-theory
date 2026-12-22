module

import HigherToposTheory.Chapter4.StrictEnrichedDiagramSimplicialChunk
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Fintype.Card

/-!
A two-object seed in simplicial sets, an enriched diagram from the point to a
two-point simplicial set, and the diagonal and fold families on that diagram.
The unit test also factors the simplicial fold with its original nonmonic
coproduct map.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SimplicialArrowFactorization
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

private abbrev threePoints : SSet.{0} := (Functor.const _).obj (Fin 3)

private theorem not_seed_of_three_vertices {X : SSet.{0}} (e : Fin 3 → (point ⟶ X))
    (he : Function.Injective e) : ¬ seed X := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · subst X
    exact (by decide : (0 : Fin 3) ≠ 1) (he (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · have hX : X = twoPoints := Set.mem_singleton_iff.mp h
    subst X
    let equiv : (point ⟶ twoPoints) ≃ Bool := SSet.yonedaEquiv
    have hcard := Fintype.card_le_of_injective (equiv ∘ e) (equiv.injective.comp he)
    exact (by decide : ¬ 3 ≤ 2) (by simpa only [Fintype.card_fin, Fintype.card_bool] using hcard)

private theorem three_vertices_of_mono {X : SSet.{0}}
    (f : (∐ fun _ : Fin 3 ↦ point) ⟶ X) [Mono f] : ¬ seed X := by
  let branch : Fin 3 → SSet.{0} := fun _ ↦ point
  let distinguish : ∐ branch ⟶ threePoints := Sigma.desc fun j ↦ SSet.yonedaEquiv.symm j
  apply not_seed_of_three_vertices (fun j ↦ Sigma.ι branch j ≫ f)
  intro j k h
  have hι := (cancel_mono f).mp h
  have hv := congrArg (fun g : point ⟶ ∐ branch ↦ SSet.yonedaEquiv (g ≫ distinguish)) hι
  simpa [distinguish] using hv

private abbrev walking : Arrows SSet.{0} := arrowDiagram edge

private instance : IsLocallyPresentable.{0} SSet.{0} :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩

private instance : IsSmall.{0} SSet.modelCategoryQuillen.I.{0} := isSmall_ofHoms _

private theorem boundary_rlp :
    SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]

private def model (T : EnrichedTensors SSet.{0} SSet.{0}) (R : EnrichedCotensors SSet.{0} SSet.{0})
    (hT : T.IsModelCompatible) : ProjectiveModel Test T :=
  projectiveModel Test T R hT SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    boundary_rlp SSet.modelCategoryQuillen.fibrations_eq.symm

/-- The enriched simultaneous closure strictly enlarges the two-object seed
while preserving its essential image in the original localization. It contains
the middles of the projective diagonal and fold and corestricts the enriched
coproduct factorization along the original arrow from one point to two. -/
example (T : EnrichedTensors SSet.{0} SSet.{0}) (R : EnrichedCotensors SSet.{0} SSet.{0})
    (hT : T.IsModelCompatible) :
    let M := model T R hT
    let := M.model
    let p := diagonal _ diagram
    let q := fold _ diagram
    let Y : Fin 2 → Arrows SSet.{0} := fun _ ↦ walking
    ∃ V : ObjectProperty SSet.{0}, seed ≤ V ∧ (∃ X, V X ∧ ¬ seed X) ∧
      (V.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage =
        (seed.ι ⋙ (weakEquivalences SSet.{0}).Q).essImage ∧
      (∃ (dp : MapFactorizationData (trivialCofibrations _) (fibrations _) p.productMap)
         (dq : MapFactorizationData (cofibrations _) (trivialFibrations _) q.coproductMap),
        diagramsIn Test V dp.Z ∧ diagramsIn Test V dq.Z) ∧
      ∃ d : FamilyFactorization (cofibrations SSet.{0}) (trivialFibrations SSet.{0})
        (familyCoproductMap R 2 Y walking (fun _ ↦ 𝟙 walking)),
        ∃ hd : ∀ x, V (d.middle.toEnrichedFunctor.obj x),
          (middleIn V d hd).map .source .target = d.middle.toEnrichedFunctor.map .source .target := by
  let M := model T R hT
  let := M.model
  obtain ⟨V, hUV, _, ⟨K₀⟩, hK, hess⟩ := exists_small_simultaneous_simplicial_chunks
    (fun _ : Unit ↦ Test) T R hT SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    boundary_rlp SSet.modelCategoryQuillen.fibrations_eq.symm seed
  obtain ⟨K⟩ := hK ()
  have hpoint : V point := hUV _ (by simp [seed])
  let p : FiniteFan SSet.{0} false := ⟨3, point, fun _ ↦ point, fun _ ↦ 𝟙 point⟩
  let d := K₀.factorCoproduct p hpoint (fun _ ↦ hpoint)
  have : Mono d.val.i := (SSet.modelCategoryQuillen.cofibration_iff _).mp
    ((cofibration_iff _).mpr d.val.hi)
  have hin (x : Test) : V (diagram.toEnrichedFunctor.obj x) := hUV _ (diagram_center x)
  let dd := K.factorProduct (diagonal _ diagram) hin (fun _ ↦ hin)
  let df := K.factorCoproduct (fold _ diagram) hin (fun _ ↦ hin)
  have hw (x : WalkingArrowIndex.{0}) : V (walking.toEnrichedFunctor.obj x) := by
    cases x
    · exact hpoint
    · change V twoPoints
      exact hUV _ (by simp [seed])
  let dw := K₀.factorCoproductFamily 2 (fun _ ↦ walking) walking R
    (fun _ ↦ 𝟙 walking) hw (fun _ ↦ hw)
  exact ⟨V, hUV, ⟨d.val.Z, d.property, three_vertices_of_mono d.val.i⟩, hess,
    ⟨dd.val, df.val, dd.property, df.property⟩, ⟨dw.val, dw.property, rfl⟩⟩

end

end HigherToposTheory.StrictEnrichedDiagramChunkExistenceExample
