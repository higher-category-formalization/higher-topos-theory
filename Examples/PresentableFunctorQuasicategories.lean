module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Examples: presentable functor quasicategories

The nerve of the natural numbers gives an infinite small shape. The walking-arrow example
checks an actual pointwise colimit at smallness universe `0` in ambient universe `2`.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private theorem small_nerve_nat :
    FunctorToTypes.Small.{0} (nerve (ULift.{1} ℕ)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{0} (ComposableArrows (ULift.{1} ℕ) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{1} ℕ) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

/-- Sequences of spaces form a presentable quasicategory. -/
example : IsPresentableQuasicategory.{0, 1} ((ihom (nerve (ULift.{1} ℕ))).obj spaces.{0}) :=
  have := small_nerve_nat
  isPresentableQuasicategory_spaces.functorQuasicategory

/-- Presheaves of spaces on a small quasicategory `A`, indexed by sequences, form a presentable
quasicategory. -/
example (A : SSet.{0}) :
    IsPresentableQuasicategory.{0, 1}
      ((ihom (nerve (ULift.{1} ℕ))).obj (printedPresheaves A)) :=
  have := small_nerve_nat
  (isPresentableQuasicategory_printedPresheaves A).functorQuasicategory

/-- Accessibility alone already passes to sequences, with an explicit rank. -/
example : ∃ τ : Cardinal.{0}, Cardinal.aleph0 < τ ∧
    IsKappaAccessibleQuasicategory.{1, 0, 0} ((ihom (nerve (ULift.{1} ℕ))).obj spaces.{0}) τ := by
  have := small_nerve_nat
  obtain ⟨-, κ, hκ⟩ := isPresentableQuasicategory_spaces.{0}.1
  obtain ⟨τ, hlt, -, hτ⟩ := hκ.exists_functorQuasicategory (K := nerve (ULift.{1} ℕ))
  exact ⟨τ, lt_of_le_of_lt (Cardinal.IsRegular.aleph0_le hκ.1.isRegular) hlt, hτ⟩

private abbrev liftToTwo := SSet.uliftFunctor.{2, 1}
private abbrev wideShape := liftToTwo.obj (Δ[1] : SSet.{1})
private abbrev wideSpaces := liftToTwo.obj spaces.{0}

private def emptyToPointEdge : (Δ[1] : SSet.{1}) ⟶ nerve (Type 0) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (TypeCat.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})))

private def emptyToPoint : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  emptyToPointEdge ≫ discreteSpaces.{0}

set_option backward.isDefEq.respectTransparency false in
private theorem emptyToPoint_endpoints_ne :
    yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint) ≠
      yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ emptyToPoint) := by
  intro h
  have h₀ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ emptyToPointEdge) =
      nerveEquiv.symm (PEmpty : Type 0) := by
    rw [emptyToPointEdge, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  have h₁ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ emptyToPointEdge) =
      nerveEquiv.symm (PUnit : Type 0) := by
    rw [emptyToPointEdge, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  simp only [emptyToPoint, ← Category.assoc, SSet.yonedaEquiv_comp _ discreteSpaces,
    h₀, h₁, discreteSpaces_vertex] at h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hType := congrArg (fun A : KanCat.{0} ↦ A.obj _⦋0⦌) hKan
  exact (cast hType.symm (PUnit.unit : PUnit.{1})).elim

/-- The diagram of constant arrows on `∅ ⟶ *` is moving at every evaluation. It has a
colimit on the original functor object, whose evaluations are colimits. -/
example :
    let p := liftToTwo.map emptyToPoint ≫ FunctorAccessibility.constantDiagramMap wideShape wideSpaces
    let s₀ : wideShape _⦋0⦌ := ULift.up (yonedaEquiv (stdSimplex.δ (1 : Fin 2)))
    let s₁ : wideShape _⦋0⦌ := ULift.up (yonedaEquiv (stdSimplex.δ (0 : Fin 2)))
    (∀ s : wideShape _⦋0⦌,
      (p ≫ evalAtVertex s wideSpaces).app (op ⦋0⦌) s₀ ≠
        (p ≫ evalAtVertex s wideSpaces).app (op ⦋0⦌) s₁) ∧
    ∃ q : simplicialRightCone wideShape ⟶ (ihom wideShape).obj wideSpaces,
      simplicialRightConeDiagram.app wideShape ≫ q = p ∧ IsColimitDiagram q ∧
        ∀ s : wideShape _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex s wideSpaces) := by
  dsimp only
  let : wideSpaces.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff spaces.{0}).2 inferInstance
  let : FunctorToTypes.Small.{0} wideShape := fun d ↦
    let : Finite ((Δ[1] : SSet.{1}).obj d) :=
      Finite.of_injective _ stdSimplex.objEquiv.injective
    inferInstanceAs (Small.{0} (ULift.{2} ((Δ[1] : SSet.{1}).obj d)))
  have hC : IsPresentableQuasicategory.{0, 2} wideSpaces :=
    (IsPresentableQuasicategory.ulift_iff.{0, 1} spaces.{0}).2 isPresentableQuasicategory_spaces
  have hInd := (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{0, 2} _).1 hC
  let : ((ihom wideShape).obj wideSpaces).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hX := (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{0, 2} _).2
    (hInd.functorQuasicategory.{0, 2} (K := wideShape))
  constructor
  · intro s
    rw [Category.assoc, FunctorAccessibility.constantDiagramMap_eval, Category.comp_id]
    intro h
    change ULift.up (emptyToPoint.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)))) =
      ULift.up (emptyToPoint.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)))) at h
    exact emptyToPoint_endpoints_ne (by
      simpa only [SSet.yonedaEquiv_comp] using ULift.up.inj h)
  · obtain ⟨q, hq, hColim⟩ := hX.2
      (liftToTwo.map emptyToPoint ≫ FunctorAccessibility.constantDiagramMap wideShape wideSpaces)
    exact ⟨q, hq, hColim,
      (isColimitDiagram_functorSimplicialSet_iff q (fun s ↦ hC.2 (_ ≫ evalAtVertex s _))).1 hColim⟩
