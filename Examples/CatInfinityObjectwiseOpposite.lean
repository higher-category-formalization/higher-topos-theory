import HigherToposTheory.Chapter3.CatInfinityObjectwiseOpposite

/-! An original classifier edge from the point to the interval, including its transport
inside a coherent triangle and the two vertices of its opposite in the ambient classifier. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CatInfinityObjectwiseOpposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace CatInfinityObjectwiseOppositeExamples

noncomputable section

private abbrev point : SmallQuasicategory.{u} := ⟨Δ[0], inferInstance⟩
private abbrev interval : SmallQuasicategory.{u} := ⟨Δ[1], inferInstance⟩

/-- The original functor selecting the vertex one of the interval. -/
private def movingEdge : CoherentNerveEdge (C := catInfinitySimplicial.{u}) point interval :=
  (catInfinity.edgeEquiv _ _).symm (stdSimplex.δ 0)

/-- In the usual ordinal coordinates the opposite functor selects vertex zero. -/
example :
    SSet.yonedaEquiv ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫
      catInfinity.edgeEquiv (smallOpposite point) (smallOpposite interval) (oppositeEdge movingEdge) ≫
      (stdSimplex.opIso.{u} ⦋1⦌).hom) = stdSimplex.obj₀Equiv.symm 0 := by
  rw [oppositeEdge_edgeEquiv]
  change SSet.yonedaEquiv ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map
    (catInfinity.edgeEquiv point interval (movingEdge.{u})) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) = _
  rw [movingEdge, Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro k
  fin_cases k
  rfl

/-- The opposite interval still has two vertices. The source still has one. -/
example : smallOpposite point.{u} ≠ smallOpposite interval.{u} := by
  intro h
  have hv := congrArg (fun C : SmallQuasicategory.{u} ↦ C.1 _⦋0⦌) h
  let e : Fin 1 ≃ Fin 2 := stdSimplex.obj₀Equiv.symm.trans
    (opObjEquiv.symm.trans ((Equiv.cast hv).trans (opObjEquiv.trans stdSimplex.obj₀Equiv)))
  have hc := Fintype.card_congr e
  simp at hc

/-- Passage to the ambient classifier reverses the interval endpoints. -/
example :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (stdSimplex.δ 1 ≫
          ((opEdgeMap movingEdge.val ≫ catInfinity.oppositeIso.hom) ≫ ambientObjectwiseOpposite))) =
      op (smallOpposite interval) := by
  rw [← ambientOppositeEdge_val]
  exact (ambientOppositeEdge movingEdge).property.1

/-- Lift the triangle which repeats the target of the moving edge, with its
first edge fixed to a previously chosen lift of the original classifier edge. -/
example :
    ∃ (l : (Δ[2] : SSet.{u + 1}) ⟶ singularCatInfinity.{u})
      (h : (Δ[1] : SSet.{u + 1}) ⟶ singularCatInfinity.{u}),
      stdSimplex.δ 2 ≫ l = h ∧ h ≫ restrictNerve = movingEdge.val ∧
        l ≫ restrictNerve = stdSimplex.σ 1 ≫ movingEdge.val := by
  obtain ⟨h, _, hh⟩ := exists_lift (initial.to (Δ[1] : SSet.{u + 1})) (initial.to _)
    movingEdge.val (initial.hom_ext _ _)
  have hδ : stdSimplex.δ.{u + 1} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_succ' (by decide)]
    exact stdSimplex.map_id _
  obtain ⟨l, h₁, h₂⟩ := exists_lift (stdSimplex.δ 2) h (stdSimplex.σ 1 ≫ movingEdge.val) (by
    rw [hh, ← Category.assoc, hδ, Category.id_comp])
  exact ⟨l, h, h₁, hh, h₂⟩

end

end CatInfinityObjectwiseOppositeExamples
