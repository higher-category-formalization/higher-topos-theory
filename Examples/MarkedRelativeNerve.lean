module

import HigherToposTheory.Chapter3.MarkedRelativeNerve

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev T : SSet.{0} := Δ[2]

private abbrev edge01 : I ⟶ T := SSet.stdSimplex.δ (2 : Fin 3)
private abbrev edge02 : I ⟶ T := SSet.stdSimplex.δ (1 : Fin 3)

private abbrev target : MarkedSSet.{0} := MarkedSSet.ofEdges T {edge01}

private def diagramMap : MarkedSSet.flat.obj P ⟶ target where
  hom := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  map_mem := by
    rintro _ ⟨x, rfl⟩
    exact target.const_comp_mem x _

private abbrev F : Fin 2 ⥤ MarkedSSet.{0} := ComposableArrows.mk₁ diagramMap

private abbrev base : ComposableArrows (Fin 2) 1 :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

private def relativeEdge (v : I ⟶ T)
    (hv : SSet.stdSimplex.map (RelativeNerve.prefixInclusion (by decide : 0 ≤ 1)) ≫ v = diagramMap.hom) :
    RelativeNerve.Simplex (F ⋙ MarkedSSet.forget) 1 where
  base := base
  value := by
    refine Fin.cases (𝟙 P) ?_
    exact Fin.cases v (fun j ↦ Fin.elim0 j)
  compatible {i j} h := by
    have hid (n : ℕ) : RelativeNerve.prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
      ext k : 3
      rfl
    fin_cases i <;> fin_cases j
    · change SSet.stdSimplex.map (RelativeNerve.prefixInclusion (le_refl 0)) ≫ 𝟙 P =
        𝟙 P ≫ (F ⋙ MarkedSSet.forget).map (𝟙 (0 : Fin 2))
      rw [hid]
      erw [SSet.stdSimplex.map_id, (F ⋙ MarkedSSet.forget).map_id]
      rfl
    · change _ ≫ v = 𝟙 P ≫ diagramMap.hom
      rw [Category.id_comp, hv]
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h).elim
    · change SSet.stdSimplex.map (RelativeNerve.prefixInclusion (le_refl 1)) ≫ v =
        v ≫ (F ⋙ MarkedSSet.forget).map (𝟙 (1 : Fin 2))
      rw [hid]
      erw [SSet.stdSimplex.map_id, (F ⋙ MarkedSSet.forget).map_id]
      exact (Category.id_comp v).trans (Category.comp_id v).symm

private theorem targetValue_not_degenerate {e : I ⟶ T}
    (h : (SSet.yonedaEquiv e) 0 ≠ (SSet.yonedaEquiv e) 1) :
    e ∉ Set.range (SSet.const (X := I) (Y := T)) := by
  rintro ⟨x, rfl⟩
  exact h rfl

private theorem sourceFace (j : Fin 3) (hj : j ≠ 0) :
    SSet.stdSimplex.map (RelativeNerve.prefixInclusion (by decide : 0 ≤ 1)) ≫ SSet.stdSimplex.δ j =
      diagramMap.hom := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  ext k : 3
  change Fin 1 at k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  fin_cases j
  · exact (hj rfl).elim
  · rfl
  · rfl

-- The same nonidentity base arrow and initial vertex allow two nondegenerate
-- target values. The marking singles out 0 → 1 in Δ[2] and excludes 0 → 2.
example : ∃ e₁ e₂ : I ⟶ (markedRelativeNerve F).obj,
    SSet.yonedaEquiv (e₁ ≫ (markedRelativeNerveProjection F).hom) = base ∧
    SSet.yonedaEquiv (e₂ ≫ (markedRelativeNerveProjection F).hom) = base ∧
    RelativeNerve.edgeTargetValue e₁ ∉ Set.range (SSet.const (X := I)) ∧
    RelativeNerve.edgeTargetValue e₂ ∉ Set.range (SSet.const (X := I)) ∧
    e₁ ∈ (markedRelativeNerve F).marked ∧ e₂ ∉ (markedRelativeNerve F).marked := by
  let s₁ : (relativeNerve (F ⋙ MarkedSSet.forget)) _⦋1⦌ := relativeEdge edge01 (sourceFace 2 (by decide))
  let s₂ : (relativeNerve (F ⋙ MarkedSSet.forget)) _⦋1⦌ := relativeEdge edge02 (sourceFace 1 (by decide))
  let E := SSet.yonedaEquiv (X := relativeNerve (F ⋙ MarkedSSet.forget)) (n := ⦋1⦌)
  let e₁ := E.symm s₁
  let e₂ := E.symm s₂
  have hs₁ : SSet.yonedaEquiv e₁ = s₁ := E.apply_symm_apply s₁
  have hs₂ : SSet.yonedaEquiv e₂ = s₂ := E.apply_symm_apply s₂
  refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (markedRelativeNerveProjection_edge F e₁).trans (congrArg RelativeNerve.Simplex.base hs₁)
  · exact (markedRelativeNerveProjection_edge F e₂).trans (congrArg RelativeNerve.Simplex.base hs₂)
  · unfold RelativeNerve.edgeTargetValue
    rw [hs₁]
    exact targetValue_not_degenerate (e := edge01) (by decide)
  · unfold RelativeNerve.edgeTargetValue
    rw [hs₂]
    exact targetValue_not_degenerate (e := edge02) (by decide)
  · apply (mem_markedRelativeNerve_iff F e₁).2
    unfold RelativeNerve.edgeTargetValue
    rw [hs₁]
    exact Or.inl rfl
  · intro he₂
    have h₂ := (mem_markedRelativeNerve_iff F e₂).1 he₂
    unfold RelativeNerve.edgeTargetValue at h₂
    rw [hs₂] at h₂
    change edge02 ∈ target.marked at h₂
    rcases h₂ with h | h
    · have h' := congrArg (fun e : I ⟶ T ↦ (SSet.yonedaEquiv e) 1) (show edge02 = edge01 from h)
      exact (by decide : (2 : Fin 3) ≠ 1) h'
    · exact targetValue_not_degenerate (e := edge02) (by decide) h

-- The original base arrow has distinct endpoints, so neither relative edge is degenerate.
example : ∀ x : (nerve (Fin 2)) _⦋0⦌, SSet.const x ≠ SSet.yonedaEquiv.symm base := by
  intro x h
  have h' : SSet.yonedaEquiv (SSet.const x : I ⟶ nerve (Fin 2)) = base :=
    (congrArg SSet.yonedaEquiv h).trans
      ((SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋1⦌)).apply_symm_apply base)
  have h₀ := congrArg (fun s : ComposableArrows (Fin 2) 1 ↦ s.obj 0) h'
  have h₁ := congrArg (fun s : ComposableArrows (Fin 2) 1 ↦ s.obj 1) h'
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)
