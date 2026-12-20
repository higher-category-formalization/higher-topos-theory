import HigherToposTheory

open CategoryTheory HigherToposTheory Limits Opposite SSet
open scoped Simplicial

private abbrev V : SSet.{0} := Λ[2, 1]
private abbrev κ : Cardinal.{0} := Cardinal.aleph0

private instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph0⟩

private theorem filteredHorn : IsKappaFilteredSimplicialSet V κ :=
  ⟨Δ[2], Λ[2, 1].ι, SimplicialMap.isCategoricalEquivalence_horn_two_one,
    isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplex_two_two⟩

-- The edge of the inner horn from 0 to 1 factors through an actual final stage inclusion.
example :
    ∃ (C : SSet.{0}) (A : C.Subcomplex) (f : V ⟶ C) (a : Δ[1] ⟶ (A : SSet.{0})),
      SimplicialMap.IsCategoricalEquivalence f ∧
      (∃ y : (A : SSet.{0}) _⦋0⦌, SimplicialMap.IsHFinal y) ∧
      a ≫ A.ι = horn.ι (n := 1) 1 2 (by decide) ≫ f := by
  obtain ⟨C, I, _, A, hI, hA, hUnion, hStages, f, hf⟩ :=
    ((isKappaFilteredSimplicialSet_tfae V κ).out 1 3).1 filteredHorn
  obtain ⟨⟨hc⟩, _, _, _⟩ := filteredStageUnion_presentation hA hUnion hI hStages f hf
  let edge : (Δ[1] : SSet.{0}) ⟶ C := horn.ι 1 2 (by decide) ≫ f
  let E := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌)
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E hc) (yonedaEquiv edge)
  change (A j : SSet.{0}) _⦋1⦌ at x
  change (A j).ι.app (op ⦋1⦌) x = yonedaEquiv edge at hx
  refine ⟨C, A j, f, yonedaEquiv.symm x, hf, (hStages j).2, yonedaEquiv.injective ?_⟩
  rwa [yonedaEquiv_comp, Equiv.apply_symm_apply]

-- The second criterion accepts a colimit whose point is the inner horn itself.
example :
    let v : (Δ[0] : SSet.{0}) ⟶ V := SSet.const (innerHornTwoOneVertex 0)
    let F := ComposableArrows.mk₁ v
    let c := coconeOfDiagramTerminal (Fin.isTerminalLast 1) F
    c.ι.app 0 = v ∧ ¬ c.pt.Quasicategory ∧ IsKappaFilteredSimplicialSet c.pt κ := by
  dsimp only
  let v : (Δ[0] : SSet.{0}) ⟶ V := SSet.const (innerHornTwoOneVertex 0)
  let F := ComposableArrows.mk₁ v
  let c := coconeOfDiagramTerminal (Fin.isTerminalLast 1) F
  let : IsCardinalFiltered (Fin 2) κ :=
    ⟨fun G _ ↦ ⟨{ pt := 1, ι.app j := (Fin.isTerminalLast 1).from (G.obj j) }⟩⟩
  have hF : ∀ j, IsKappaFilteredSimplicialSet (F.obj j) κ := by
    intro j
    fin_cases j
    · refine ⟨Δ[0], 𝟙 _, SimplicialMap.IsCategoricalEquivalence.id _,
        inferInstance, Cardinal.isRegular_aleph0, ?_⟩
      intro K _ f
      exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · exact filteredHorn
  refine ⟨rfl, not_quasicategory_horn_two_one, ?_⟩
  refine ((isKappaFilteredSimplicialSet_tfae V κ).out 2 1 rfl rfl).1 ?_
  exact ⟨Fin 2, inferInstance, inferInstance, F, c, colimitOfDiagramTerminal (Fin.isTerminalLast 1) F,
      𝟙 V, hF, SimplicialMap.IsCategoricalEquivalence.id V⟩
