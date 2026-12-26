module

import HigherToposTheory.Chapter6.TopologicalLocalModelHypercompletion
import HigherToposTheory.Chapter7.SmallestNeighborhoodsHypercomplete

/-!
# Positive and negative witnesses for HTT Remark 6.5.0.1

These examples exercise `HigherToposTheory.Chapter6.TopologicalLocalModelHypercompletion` on four
non-discrete topological spaces contrasting finite-dimensional / smallest-neighborhood hypercomplete
spaces with infinite-dimensional non-hypercomplete spaces:

1. **Positive witness 1 (`ThreePointSpace`, non-discrete, non-Hausdorff)**: every point of the
   three-point space `S = {generic, left, right}` has a smallest open neighborhood, so `Shv(S)` is
   hypercomplete (`hypercompletion_eq_top_of_smallest_nhds`). By
   `exists_topologicalLocalModelStructure_hypercompletion_ulift` and
   `exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete`, the Brown–Joyal–
   Jardine local model structure `M` on `(Opens S)ᵒᵖ ⥤ SSet.{u}` exists and its coherent nerve
   `bifibrantNerve M` is categorically equivalent to both `Shv(S)^∧` and `Shv(S)`.
2. **Positive witness 2 (`IntervalU = ULift [0, 1]`, compact Hausdorff of covering dimension 1)**:
   `Shv([0, 1])` is hypercomplete (`hypercompletion_sheavesOfSpace_interval_eq_top`), so the
   Brown–Joyal–Jardine local model structure on `(Opens IntervalU.{u})ᵒᵖ ⥤ SSet.{u}` models both
   `Shv([0, 1])^∧` and `Shv([0, 1])`.
3. **Negative witness 1 (`ThreePointSpace.Sequences = ℕ → S`, coherent space of HTT 6.5.4.5)**:
   passing from `S` to the countable product `S^ℕ` destroys hypercompleteness. By
   `exists_topologicalLocalModelStructure_hypercompletion_ulift` and
   `topologicalLocalModel_vs_sheaves_coherent_sequences`, the Brown–Joyal–Jardine local model
   structure `M` on `(Opens S^ℕ)ᵒᵖ ⥤ SSet.{u}` exists and models `Shv(S^ℕ)^∧`, is **not**
   categorically equivalent to `Shv(S^ℕ)`, and separates the behavior of `Shv(S^ℕ)` (whose global
   sections functor commutes with small filtered colimits) from `Shv(S^ℕ)^∧` (whose global sections
   functor does not, and whose only compact objects are initial).
4. **Negative witness 2 (`HilbertCubeU = ULift [0, 1]^ℕ`, compact metrizable space of HTT
   6.5.4.2)**: passing from `[0, 1]` to the Hilbert cube `Q = [0, 1]^ℕ` destroys hypercompleteness.
   By `exists_topologicalLocalModelStructure_hypercompletion_ulift` and
   `topologicalLocalModel_vs_sheaves_hilbertCube_properBaseChange`, the local model structure `M`
   on `(Opens Q)ᵒᵖ ⥤ SSet.{u}` exists and models `Shv(Q)^∧`, is **not** categorically equivalent
   to `Shv(Q)`, and separates proper base change on `Shv(-)` (which holds along `{0} ↪ [0, 1]` for
   `Q × [0, 1] ⟶ [0, 1]`) from `Shv(-)^∧` (where it fails).
5. **Downstream visibility check**: verifies `hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift`
   and its canonical inclusion-compatibility equations from a normal downstream `module`.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.LocalModelStructure
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.TopologicalLocalModelHypercompletion

private theorem isOpen_singleton_generic :
    IsOpen ({ThreePointSpace.generic.{u}} : Set ThreePointSpace.{u}) := by
  have hEq : ({ThreePointSpace.generic.{u}} : Set ThreePointSpace.{u}) =
      {ThreePointSpace.generic, ThreePointSpace.left} ∩
        {ThreePointSpace.generic, ThreePointSpace.right} := by
    ext t
    cases t <;> simp
  rw [hEq]
  exact ThreePointSpace.isOpen_generic_left.inter ThreePointSpace.isOpen_generic_right

private def openGeneric : Opens ThreePointSpace.{u} :=
  ⟨{ThreePointSpace.generic}, isOpen_singleton_generic⟩

private def openLeft : Opens ThreePointSpace.{u} :=
  ⟨{ThreePointSpace.generic, ThreePointSpace.left}, ThreePointSpace.isOpen_generic_left⟩

private def openRight : Opens ThreePointSpace.{u} :=
  ⟨{ThreePointSpace.generic, ThreePointSpace.right}, ThreePointSpace.isOpen_generic_right⟩

private theorem hypercompletion_sheavesOfSpace_threePointSpace_eq_top :
    hypercompletion
        (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.{u}) spaces.{u} : SSet.{u + 1}) = ⊤ := by
  let B : Set (Opens ThreePointSpace.{u}) := {openGeneric, openLeft, openRight}
  have hB : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    cases x with
    | generic =>
      refine ⟨openGeneric, Or.inl rfl, rfl, fun t ht ↦ ?_⟩
      cases ht
      exact hx
    | left =>
      refine ⟨openLeft, Or.inr (Or.inl rfl), Or.inr rfl, fun t ht ↦ ?_⟩
      rcases ht with rfl | rfl
      · exact ThreePointSpace.generic_mem_of_isOpen U.isOpen hx
      · exact hx
    | right =>
      refine ⟨openRight, Or.inr (Or.inr rfl), Or.inr rfl, fun t ht ↦ ?_⟩
      rcases ht with rfl | rfl
      · exact ThreePointSpace.generic_mem_of_isOpen U.isOpen hx
      · exact hx
  have hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B := by
    have hGL : openGeneric.{u} ⊓ openLeft = openGeneric := by
      apply Opens.ext; ext t; cases t <;> simp [openGeneric, openLeft]
    have hGR : openGeneric.{u} ⊓ openRight = openGeneric := by
      apply Opens.ext; ext t; cases t <;> simp [openGeneric, openRight]
    have hLR : openLeft.{u} ⊓ openRight = openGeneric := by
      apply Opens.ext; ext t; cases t <;> simp [openGeneric, openLeft, openRight]
    rintro U (rfl | rfl | rfl) V (rfl | rfl | rfl)
    · simp only [inf_idem]; exact Or.inl rfl
    · rw [hGL]; exact Or.inl rfl
    · rw [hGR]; exact Or.inl rfl
    · rw [inf_comm, hGL]; exact Or.inl rfl
    · simp only [inf_idem]; exact Or.inr (Or.inl rfl)
    · rw [hLR]; exact Or.inl rfl
    · rw [inf_comm, hGR]; exact Or.inl rfl
    · rw [inf_comm, hLR]; exact Or.inl rfl
    · simp only [inf_idem]; exact Or.inr (Or.inr rfl)
  have hsmall : ∀ U ∈ B, ∃ y ∈ U, ∀ V : Opens ThreePointSpace.{u}, y ∈ V → U ≤ V := by
    rintro U (rfl | rfl | rfl)
    · refine ⟨ThreePointSpace.generic, rfl, fun V hV t ht ↦ ?_⟩
      cases ht; exact hV
    · refine ⟨ThreePointSpace.left, Or.inr rfl, fun V hV t ht ↦ ?_⟩
      rcases ht with rfl | rfl
      · exact ThreePointSpace.generic_mem_of_isOpen V.isOpen hV
      · exact hV
    · refine ⟨ThreePointSpace.right, Or.inr rfl, fun V hV t ht ↦ ?_⟩
      rcases ht with rfl | rfl
      · exact ThreePointSpace.generic_mem_of_isOpen V.isOpen hV
      · exact hV
  exact hypercompletion_eq_top_of_smallest_nhds hB hinf hsmall

/-- **Positive witness 1 (`ThreePointSpace`).** On the non-discrete, non-Hausdorff three-point
space `S`, `Shv(S)` is hypercomplete, so the Brown–Joyal–Jardine local model structure `M` on
`(Opens S)ᵒᵖ ⥤ SSet.{u}` models both `Shv(S)^∧` and `Shv(S)` itself. -/
example :
    ∃ M : ModelCategory ((Opens ThreePointSpace.{u})ᵒᵖ ⥤ SSet.{u}),
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion
              (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.{u}) spaces.{u} : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      (∃ F : bifibrantNerve M ⟶
          (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.{u}) spaces.{u} : SSet.{u + 1}),
        SSet.categoricalEquivalences F) := by
  obtain ⟨M, hMcof, hMw, -, -, -, hHypEquiv, -, -⟩ :=
    exists_topologicalLocalModelStructure_hypercompletion_ulift ThreePointSpace.{u}
  exact ⟨M, hHypEquiv,
    (exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete
      (Homeomorph.ulift.{u + 1, u}) M hMcof hMw).2
      hypercompletion_sheavesOfSpace_threePointSpace_eq_top.{u}⟩

/-- **Positive witness 2 (`IntervalU = ULift [0, 1]`).** On the unit interval `[0, 1]`, `Shv([0, 1])`
is hypercomplete, so the Brown–Joyal–Jardine local model structure `M` on
`(Opens IntervalU.{u})ᵒᵖ ⥤ SSet.{u}` models both `Shv([0, 1])^∧` and `Shv([0, 1])`. -/
example :
    ∃ M : ModelCategory ((Opens IntervalU.{u})ᵒᵖ ⥤ SSet.{u}),
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion
              (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      (∃ F : bifibrantNerve M ⟶
          (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}),
        SSet.categoricalEquivalences F) := by
  obtain ⟨M, hMcof, hMw, -, -, -, hHypEquiv, -, -⟩ :=
    exists_topologicalLocalModelStructure_hypercompletion_ulift IntervalU.{u}
  exact ⟨M, hHypEquiv,
    (exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete
      (Homeomorph.ulift.{u + 1, u}) M hMcof hMw).2
      hypercompletion_sheavesOfSpace_interval_eq_top.{u}⟩

/-- **Negative witness 1 (`ThreePointSpace.Sequences = ℕ → ThreePointSpace`).**
Passing from `ThreePointSpace` to its countable product separates `Shv(X)` from `Shv(X)^∧`: the
Brown–Joyal–Jardine local model structure `M` exists and models `Shv(X)^∧`, is **not**
categorically equivalent to `Shv(X)`, and `Shv(X)` retains filtered-colimit preservation for global
sections while `Shv(X)^∧` loses it (and has only initial compact objects). -/
example :
    ∃ M : ModelCategory ((Opens ThreePointSpace.Sequences.{u})ᵒᵖ ⥤ SSet.{u}),
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion
              (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} :
                SSet.{u + 1}) : SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      (¬ ∃ F : bifibrantNerve M ⟶
          (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} : SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      IsSmallKappaContinuous.{u + 1, u, u}
        (sheafGlobalSections (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u})
        Cardinal.aleph0 ∧
      (¬ IsSmallKappaContinuous.{u + 1, u, u}
        (hypercompletionInclusion
            (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u}).toSSet ≫
          sheafGlobalSections _ spaces.{u})
        Cardinal.aleph0) ∧
      (∀ K : (hypercompletion
            (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u}).toSSet).toSSet
          _⦋0⦌,
        IsCompactObject.{u + 1, u} K ↔ IsInitial _ K) := by
  obtain ⟨M, hMcof, hMw, -, -, -, -, -, -⟩ :=
    exists_topologicalLocalModelStructure_hypercompletion_ulift ThreePointSpace.Sequences.{u}
  exact ⟨M, topologicalLocalModel_vs_sheaves_coherent_sequences M hMcof hMw⟩

/-- **Negative witness 2 (`HilbertCubeU = ULift [0, 1]^ℕ`).**
Passing from `[0, 1]` to the Hilbert cube `Q = [0, 1]^ℕ` separates `Shv(Q)` from `Shv(Q)^∧`: the
Brown–Joyal–Jardine local model structure `M` exists and models `Shv(Q)^∧`, is **not**
categorically equivalent to `Shv(Q)`, and proper base change holds on `Shv(-)` while failing on
`Shv(-)^∧`. -/
example :
    ∃ M : ModelCategory ((Opens HilbertCubeU.{u})ᵒᵖ ⥤ SSet.{u}),
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion
              (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      (¬ ∃ F : bifibrantNerve M ⟶
          (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
        (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
        (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
        (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
        (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
        spaces.{u} (fun _ ↦ rfl))) ∧
      ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) := by
  obtain ⟨M, hMcof, hMw, -, -, -, -, -, -⟩ :=
    exists_topologicalLocalModelStructure_hypercompletion_ulift HilbertCubeU.{u}
  exact ⟨M, topologicalLocalModel_vs_sheaves_hilbertCube_properBaseChange M hMcof hMw⟩

/-- **Downstream visibility check** for `hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift` and
its inclusion-compatibility equations at symbolic universe `u`. -/
example :
    (hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift IntervalU.{u}).hom ≫
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1})).ι =
      (hypercompletion
          (SiteSheaves.sheavesOnSite (openGrothendieckTopology IntervalU.{u}) : SSet.{u + 1})).ι ≫
        (sheavesOnSiteIsoSheavesOfSpaceULift IntervalU.{u}).hom :=
  hypercompletionSheavesOnSiteIsoSheavesOfSpace_hom_ι (Homeomorph.ulift.{u + 1, u})

end HigherToposTheory.Examples.TopologicalLocalModelHypercompletion
