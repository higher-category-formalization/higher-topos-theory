module

import HigherToposTheory.Chapter7.OrdinalToposNotProSpace
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents

/-!
# Examples for HTT Remark 7.1.6.13

Discriminating positive controls and the `[0, ω₁)` counterexample for
[HTT Remark 7.1.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017 IAS edition, printed p. 716, PDF p. 734):

1. **Discrete Boolean positive control (`DiscreteBoolSpace`)**:
   - The discrete two-point space `ULift.{u + 1} Bool` has a clopen basis, so
     `isAlgebraic_sheafGlobalSections_of_clopenBasis` yields algebraicity of
     `Γ : Shv(ULift Bool) ⟶ 𝒮`.
   - Unlike `[0, ω₁)`, `DiscreteBoolSpace` admits an explicit closed embedding into a product of
     discrete spaces.
   - `spacesSliceSubterminalOrderIso` on `spaces.ofKan (discreteKan (ULift Bool))` separates the
     two component singletons `{false}` and `{true}` and strictly orders `{false} < univ`.
2. **Ordinal counterexample (`OrdinalSpace = [0, ω₁)`)**:
   - Exercises `exists_isClopen_mem_le_ordinalSpace`, `isAlgebraic_sheafGlobalSections_ordinalSpace`,
     `isAlgebraic_of_ordinalSpace`, `not_categoricalEquivalence_ordinalSpace_printedLocalSystems`,
     and the full combined statement `htt_7_1_6_13` at a symbolic universe `u`.

## Attribution

- Ordinal witness `[0, ω₁)` and closed-embedding obstruction: **Yonoha** in Hub `#4069`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8024519043`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8038101907`),
  mounted by **ochachacha** (Hub `#4671`, `#4744`).
- Native higher-topos proof architecture (Boolean gluing + geometric-image algebraicity,
  preserved `RTop` limit cone pair-lifting, and closed-embedding extraction): **u9lyfish** in Hub
  `#4069`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8130816845`).
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape
  HigherToposTheory.CellLikeShapeEquivalence HigherToposTheory.ProperGeometricMorphisms
  Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.OrdinalToposNotProSpace

noncomputable section

/-- Two-point discrete space in `Type (u + 1)` used as a positive control. -/
abbrev DiscreteBoolSpace : Type (u + 1) :=
  ULift.{u + 1} Bool

local instance : TopologicalSpace DiscreteBoolSpace.{u} := ⊥

local instance : DiscreteTopology DiscreteBoolSpace.{u} := ⟨rfl⟩

/-- **Positive control 1**: `Γ : Shv(ULift Bool) ⟶ 𝒮` is algebraic via the clopen-basis theorem. -/
theorem isAlgebraic_sheafGlobalSections_discreteBool :
    (sheafGlobalSectionsGeometricMorphism DiscreteBoolSpace.{u}).IsAlgebraic := by
  refine isAlgebraic_sheafGlobalSections_of_clopenBasis fun W x hx ↦ ?_
  let U : Opens DiscreteBoolSpace.{u} := ⟨{x}, isOpen_discrete {x}⟩
  refine ⟨U, ⟨isClosed_discrete {x}, U.isOpen⟩, rfl, ?_⟩
  intro y hy
  exact hy.symm ▸ hx

/-- **Positive control 2**: in contrast to `[0, ω₁)`, `DiscreteBoolSpace` admits a closed embedding
into a dependent product of discrete spaces. -/
theorem exists_closedEmbedding_discreteBool_discreteProduct :
    ∃ q : DiscreteBoolSpace.{u} → (PUnit.{u + 2} → Bool),
      @Topology.IsClosedEmbedding _ _ _ (Pi.topologicalSpace (t₂ := fun _ ↦ ⊥)) q := by
  let : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  let q : DiscreteBoolSpace.{u} → (PUnit.{u + 2} → Bool) := fun x _ ↦ x.down
  refine ⟨q, ?_⟩
  have hCont : Continuous q := continuous_pi fun _ ↦ continuous_of_discreteTopology
  have hInj : Function.Injective q := fun _ _ hxy ↦
    ULift.ext (congrFun hxy PUnit.unit)
  have hInd : Topology.IsInducing q := by
    refine ⟨TopologicalSpace.ext_iff.2 fun s ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨fun _ ↦ ⟨(fun z : PUnit.{u + 2} → Bool ↦ z PUnit.unit) ⁻¹' { b | ULift.up b ∈ s },
      (isOpen_discrete _).preimage (continuous_apply PUnit.unit), by ext x; rfl⟩,
      fun ⟨_, _, h⟩ ↦ h ▸ isOpen_discrete _⟩
  have hClosed : IsClosed (Set.range q) := by
    have hEq : Set.range q = Set.univ := by
      ext z
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ULift.up (z PUnit.unit), funext fun _ ↦ rfl⟩⟩
    rw [hEq]
    exact isClosed_univ
  exact ⟨⟨hInd, hInj⟩, hClosed⟩

/-- **Positive control 3**: `spacesSliceSubterminalOrderIso` on the two-point discrete space
strictly separates the two component singletons and strictly orders `{false} < univ`. -/
theorem spacesSliceSubterminalOrderIso_bool_discriminates :
    let K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
    let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let iso := spacesSliceSubterminalOrderIso K
    let cFalse : π₀ (spaces.vertexEquiv K).obj :=
      π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up false)
    let cTrue : π₀ (spaces.vertexEquiv K).obj :=
      π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up true)
    iso.symm {cFalse} ≠ iso.symm {cTrue} ∧
    iso.symm {cFalse} < iso.symm Set.univ := by
  let K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let iso := spacesSliceSubterminalOrderIso K
  let cFalse : π₀ (spaces.vertexEquiv K).obj :=
    π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up false)
  let cTrue : π₀ (spaces.vertexEquiv K).obj :=
    π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up true)
  have hNe : cFalse ≠ cTrue := by
    intro h
    have hVal := congrArg (π₀DiscreteKanEquiv (ULift.{u} Bool)) h
    simp only [cFalse, cTrue] at hVal
    cases hVal
  refine ⟨?_, ?_⟩
  · intro hEq
    have hSet : ({cFalse} : Set _) = {cTrue} := iso.symm.injective hEq
    exact hNe (Set.singleton_eq_singleton_iff.1 hSet)
  · rw [OrderIso.lt_iff_lt]
    refine ⟨Set.subset_univ _, fun hSub ↦ ?_⟩
    exact hNe.symm (Set.mem_singleton_iff.1 (hSub (Set.mem_univ cTrue)))

/-- **Ordinal witness**: `[0, ω₁)` has a clopen basis, algebraic global sections, and fails to be
categorically equivalent to the limit apex of any Pro-space local-systems diagram. -/
theorem ordinalSpace_witness
    (F : spaces.{u} ⟶ spaces.{u})
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hψ : ClassifiesCartesianFibration (EtaleSliceFibration.targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)) :
    (sheafGlobalSectionsGeometricMorphism OrdinalSpace.{u}).IsAlgebraic ∧
    (∀ p : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}) spaces.{u}, p.IsAlgebraic) ∧
    (¬ ∃ e : (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶ vertexCarrier P.apex.1,
      SSet.categoricalEquivalences e) ∧
    (¬ ∃ e : vertexCarrier P.apex.1 ⟶ (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences e) :=
  ⟨isAlgebraic_sheafGlobalSections_ordinalSpace.{u},
    isAlgebraic_of_ordinalSpace.{u},
    (not_categoricalEquivalence_ordinalSpace_printedLocalSystems F ψ hψ P).1,
    (not_categoricalEquivalence_ordinalSpace_printedLocalSystems F ψ hψ P).2⟩

/-- Clopen basis discriminator on `OrdinalSpace.{u}` at the zero ordinal `0 ∈ [0, ω₁)`. -/
theorem ordinalSpace_zero_clopen_neighborhood (W : Opens OrdinalSpace.{u})
    (h0 : (⟨0, Ordinal.omega_pos 1⟩ : OrdinalSpace.{u}) ∈ W) :
    ∃ U : Opens OrdinalSpace.{u}, IsClopen (U : Set OrdinalSpace.{u}) ∧
      (⟨0, Ordinal.omega_pos 1⟩ : OrdinalSpace.{u}) ∈ U ∧ U ≤ W :=
  exists_isClopen_mem_le_ordinalSpace W ⟨0, Ordinal.omega_pos 1⟩ h0

/-- Full **HTT Remark 7.1.6.13** instantiated at a symbolic universe `u`. -/
example := @htt_7_1_6_13.{u}

end

end HigherToposTheoryExamples.OrdinalToposNotProSpace
