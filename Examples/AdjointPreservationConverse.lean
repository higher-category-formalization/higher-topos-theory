module

import HigherToposTheory.Chapter5.AdjointPreservationConverse
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Moving examples for adjoint preservation converses (HTT Remarks 5.2.3.6 and 5.5.1.5)

1. **Moving presentable poset adjunction**: the direct-image and inverse-image functors between
   complete lattices `Set Bool` and `Set (Fin 3)` induced by a nonconstant map `Bool → Fin 3`
   witness both the right-adjoint and left-adjoint converses on presentable posets.
2. **Moving presentable `∞`-category example**: evaluation at the vertex `0` on
   `printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0}` is a nonconstant small-colimit-preserving
   functor between presentable `∞`-categories, hence admits a right adjoint by
   `exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable`.
3. **Failure without set-theoretic hypotheses**: `nerve (Ordinal.{0}) ⟶ Δ[0]` (cocomplete,
   locally small, preserves all colimits, no right adjoint) and `nerve (Ordinal.{0}ᵒᵈ) ⟶ Δ[0]`
   (complete, locally small, preserves all limits, no left adjoint), together with the
   non-presentability witnesses `nerve (Ordinal.{0})` and `nerve (ULift.{1} (ULift.{0} ℕ))`.
-/

open CategoryTheory Opposite Order SSet
open HigherToposTheory HigherToposTheory.AdjointPreservationConverse
open scoped Simplicial

namespace HigherToposTheoryExamples.AdjointPreservationConverse

noncomputable section

/-- Nonconstant map `Bool → Fin 3` sending `false ↦ 0` and `true ↦ 1`. -/
def stepMap (b : Bool) : Fin 3 :=
  if b then 1 else 0

/-- Direct image `Set Bool →o Set (Fin 3)` along `stepMap`. -/
def imageOrderHom : Set Bool →o Set (Fin 3) :=
  OrderHom.mk (Set.image stepMap) fun _ _ h ↦ Set.image_mono h

/-- Inverse image `Set (Fin 3) →o Set Bool` along `stepMap`. -/
def preimageOrderHom : Set (Fin 3) →o Set Bool :=
  OrderHom.mk (Set.preimage stepMap) fun _ _ h ↦ Set.preimage_mono h

/-- `imageOrderHom` is nonconstant: `∅` and `{false}` have distinct images. -/
theorem imageOrderHom_nonconstant :
    imageOrderHom ∅ ≠ imageOrderHom {false} := by
  intro h
  have hmem : (0 : Fin 3) ∈ imageOrderHom {false} := ⟨false, rfl, rfl⟩
  rw [← h] at hmem
  obtain ⟨b, hb, -⟩ := hmem
  exact Set.notMem_empty b hb

/-- `preimageOrderHom` is nonconstant: `∅` and `{0}` have distinct preimages. -/
theorem preimageOrderHom_nonconstant :
    preimageOrderHom ∅ ≠ preimageOrderHom {0} := by
  intro h
  have hmem : false ∈ preimageOrderHom {0} := Set.mem_singleton 0
  rw [← h] at hmem
  exact Set.notMem_empty _ hmem

/-- The nerve of `imageOrderHom` admits a right adjoint (witnessed by `preimageOrderHom`) and
preserves all small colimits. -/
theorem imageNerve_hasRightAdjoint_and_preservesSmallColimits :
    (∃ G, IsQuasicategoryLeftAdjoint (nerveMap imageOrderHom.monotone.functor) G) ∧
      PresheafAmbient.PreservesSmallColimits.{0, 0} (nerveMap imageOrderHom.monotone.functor) := by
  have hAdj : IsQuasicategoryLeftAdjoint (nerveMap imageOrderHom.monotone.functor)
      (nerveMap preimageOrderHom.monotone.functor) :=
    (isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection
      imageOrderHom preimageOrderHom).2 (fun _ _ ↦ Set.image_subset_iff)
  have hEx : ∃ G, IsQuasicategoryLeftAdjoint (nerveMap imageOrderHom.monotone.functor) G :=
    ⟨_, hAdj⟩
  exact ⟨hEx, (exists_rightAdjoint_nerve_iff_preservesSmallColimits _).1 hEx⟩

/-- The nerve of `preimageOrderHom` admits a left adjoint and preserves all small limits. -/
theorem preimageNerve_hasLeftAdjoint_and_preservesSmallLimits :
    (∃ F, IsQuasicategoryLeftAdjoint F (nerveMap preimageOrderHom.monotone.functor)) ∧
      PreservesSmallLimits.{0, 0} (nerveMap preimageOrderHom.monotone.functor) := by
  have hAdj : IsQuasicategoryLeftAdjoint (nerveMap imageOrderHom.monotone.functor)
      (nerveMap preimageOrderHom.monotone.functor) :=
    (isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection
      imageOrderHom preimageOrderHom).2 (fun _ _ ↦ Set.image_subset_iff)
  have hEx : ∃ F, IsQuasicategoryLeftAdjoint F (nerveMap preimageOrderHom.monotone.functor) :=
    ⟨_, hAdj⟩
  exact ⟨hEx, (exists_leftAdjoint_nerve_iff_preservesSmallLimits _).1 hEx⟩

/-- Moving example on a non-thin presentable `∞`-category: evaluation at vertex `0` on
`printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0}` is nonconstant and preserves all small
colimits, hence admits a right adjoint. -/
theorem evalZero_printedPresheaves_arrow_exists_rightAdjoint :
    let v : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}).op) _⦋0⦌ :=
      ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
    let ev : printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0} := evalAtVertex v spaces.{0}
    (∃ x y, ev.app (op ⦋0⦌) x ≠ ev.app (op ⦋0⦌) y) ∧
      ∃ G : spaces.{0} ⟶ printedPresheaves (Δ[1] : SSet.{0}),
        IsQuasicategoryLeftAdjoint ev G := by
  intro v ev
  have hPresP : IsPresentableQuasicategory.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) :=
    isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{0})
  have hLocS : IsLocallySmallQuasicategory.{0, 1} spaces.{0} :=
    (isPresentableQuasicategory_iff_isIndAccessible.2
      isIndAccessible_and_admitsSmallColimits_spaces.{0}).1.1
  have hColim : PresheafAmbient.PreservesSmallColimits.{0} ev := fun {K} _ q hq ↦
    (isColimitDiagram_functorSpaces_iff q).1 hq v
  refine ⟨?_, (exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable hPresP hLocS ev).2
    hColim⟩
  let x₀ : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan (PEmpty : Type 0))))
  let x₁ : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan onePointSpace.{0}))
  refine ⟨x₀, x₁, ?_⟩
  have hx₀ : ev.app (op ⦋0⦌) x₀ = spaces.ofKan (discreteKan (PEmpty : Type 0)) :=
    evalAtVertex_functionSpaceVertexEquiv _ v
  have hx₁ : ev.app (op ⦋0⦌) x₁ = spaces.ofKan onePointSpace.{0} :=
    evalAtVertex_functionSpaceVertexEquiv _ v
  rw [hx₀, hx₁]
  intro hEq
  have hObj := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hEq
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hObj
  exact PEmpty.elim (cast hObj.symm PUnit.unit)

/-- Concrete `Ordinal.{0}` and `ℕ` witnesses for the necessity of set-theoretic / presentability
hypotheses (HTT Remarks 5.2.3.6 and 5.5.1.5). -/
theorem ordinal_and_nat_counterexample_witnesses :
    IsLocallySmallQuasicategory.{0, 1} (nerve (Ordinal.{0})) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve (Ordinal.{0})) ∧
      PresheafAmbient.PreservesSmallColimits.{0, 1}
        (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{0}))) ∧
      (¬ ∃ G, IsQuasicategoryLeftAdjoint
        (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{0}))) G) ∧
      AdmitsSmallLimits.{1, 0} (nerve (Ordinal.{0}ᵒᵈ)) ∧
      PreservesSmallLimits.{0, 1}
        (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{0}ᵒᵈ))) ∧
      (¬ ∃ F, IsQuasicategoryLeftAdjoint F
        (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{0}ᵒᵈ)))) ∧
      ¬ IsPresentableQuasicategory.{0, 1} (nerve (Ordinal.{0})) ∧
      ¬ IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} (ULift.{0} ℕ))) :=
  ⟨isLocallySmallQuasicategory_nerve_partialOrder (Ordinal.{0}),
    admitsSmallColimits_nerve_ordinal.{0},
    preservesSmallColimits_toTerminal _,
    not_exists_rightAdjoint_nerve_ordinal_toTerminal.{0},
    admitsSmallLimits_nerve_ordinalDual.{0},
    preservesSmallLimits_toTerminal _,
    not_exists_leftAdjoint_nerve_ordinalDual_toTerminal.{0},
    not_isPresentableQuasicategory_nerve_ordinal.{0},
    not_isPresentableQuasicategory_nerve_nat.{0}⟩

end

end HigherToposTheoryExamples.AdjointPreservationConverse
