module

public import HigherToposTheory.Chapter5.SimplicialCoverRecognition

import HigherToposTheory.Chapter1.SurjectiveKanFibrationDescent

/-!
# Weak-equivalence descent for the simplicial group cover

The operator pullbacks give horn lifts for the actual covering projection.
This projection is degreewise surjective, so pullback along it preserves
and detects geometric weak equivalences. The result applies to the cover
comparison in the Wall argument of HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.simplicialCover

variable {G : Type u} [Group G] {A : SSet.{u}}

private lemma liftOverOperator (α : A ⟶ BG G) {m n : SimplexCategory} (θ : m ⟶ n)
    (b : stdSimplex.obj n ⟶ A) (a : stdSimplex.obj m ⟶ simplicialCover α)
    (ha : a ≫ projection α = stdSimplex.map θ ≫ b) :
    ∃! l : stdSimplex.obj n ⟶ simplicialCover α,
      l ≫ projection α = b ∧ stdSimplex.map θ ≫ l = a := by
  have h := projection_app_isPullback α θ.op
  rw [Types.isPullback_iff] at h
  have project (l : stdSimplex.obj n ⟶ simplicialCover α) :
      l ≫ projection α = b ↔ (projection α).app (op n) (yonedaEquiv l) = yonedaEquiv b := by
    rw [← yonedaEquiv.apply_eq_iff_eq, yonedaEquiv_comp]
  have restrict (l : stdSimplex.obj n ⟶ simplicialCover α) :
      stdSimplex.map θ ≫ l = a ↔ (simplicialCover α).map θ.op (yonedaEquiv l) = yonedaEquiv a := by
    rw [← yonedaEquiv.apply_eq_iff_eq, ← yonedaEquiv_naturality]
  obtain ⟨z, hProj, hRestrict⟩ := h.2.2 (yonedaEquiv b) (yonedaEquiv a) (by
    rw [yonedaEquiv_naturality, ← yonedaEquiv_comp, ha])
  refine ⟨yonedaEquiv.symm z, ⟨(project _).2 ?_, (restrict _).2 ?_⟩, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hProj
  · simpa only [Equiv.apply_symm_apply] using hRestrict
  · intro l hl
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact h.2.1 _ _ ⟨((project _).1 hl.1).trans hProj.symm,
      ((restrict _).1 hl.2).trans hRestrict.symm⟩

/-- The actual projection of the cover classified by `α` is a Kan fibration.
A horn lift is determined by its value at the vertex common to all its faces. -/
theorem fibration_projection (α : A ⟶ BG G) : Fibration (projection α) := by
  apply (KanModelStructure.fibration_iff_horn _).2
  intro n i
  constructor
  intro x y sq
  let v := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i
  have factor (j : Fin (n + 2)) (hj : j ≠ i) :
      ∃ k : ⦋0⦌ ⟶ ⦋n⦌, k ≫ SimplexCategory.δ j = v := by
    have hm : i ∈ Set.range j.succAbove := by
      simpa only [Fin.range_succAbove, Set.mem_compl_iff, Set.mem_singleton_iff] using hj.symm
    obtain ⟨k, hk⟩ := hm
    exact ⟨SimplexCategory.const ⦋0⦌ ⦋n⦌ k, by
      rw [SimplexCategory.const_comp]
      change SimplexCategory.const _ _ (j.succAbove k) = SimplexCategory.const _ _ i
      rw [hk]⟩
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  obtain ⟨k₀, hk₀⟩ := factor j₀ hj₀
  let vH := stdSimplex.map k₀ ≫ horn.ι i j₀ hj₀
  have map_factor {j : Fin (n + 2)} {k : ⦋0⦌ ⟶ ⦋n⦌}
      (hk : k ≫ SimplexCategory.δ j = v) :
      stdSimplex.map k ≫ stdSimplex.δ j = stdSimplex.map v := by
    change stdSimplex.map k ≫ stdSimplex.map (SimplexCategory.δ j) = _
    rw [← stdSimplex.map_comp, hk]
  have hvH : vH ≫ (horn (n + 1) i).ι = stdSimplex.map v := by
    dsimp only [vH]
    rw [Category.assoc, horn.ι_ι, map_factor hk₀]
  obtain ⟨l, hl, _⟩ := liftOverOperator α v y (vH ≫ x) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hvH])
  refine CommSq.HasLift.mk' ⟨l, horn.hom_ext' (fun j hj ↦ ?_), hl.1⟩
  obtain ⟨k, hk⟩ := factor j hj
  have hface := map_factor hk
  have hvj : stdSimplex.map k ≫ horn.ι i j hj = vH := by
    rw [← cancel_mono (horn (n + 1) i).ι, hvH, Category.assoc, horn.ι_ι, hface]
  obtain ⟨z, _, hz⟩ := liftOverOperator α k (stdSimplex.δ j ≫ y) (vH ≫ x) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hvH, ← Category.assoc, hface])
  have h₁ := hz (stdSimplex.δ j ≫ l) ⟨by rw [Category.assoc, hl.1],
    by rw [← Category.assoc, hface, hl.2]⟩
  have h₂ := hz (horn.ι i j hj ≫ x) ⟨by rw [Category.assoc, sq.w, horn.ι_ι_assoc],
    by rw [← Category.assoc, hvj]⟩
  exact (Category.assoc _ _ _).symm.trans (h₁.trans h₂.symm)

variable {B : SSet.{u}}

/-- For a map over the group nerve, the actual lifted map is a geometric weak
equivalence exactly when the original map is a geometric weak equivalence. -/
theorem geometricWeakEquivalence_mapOver_iff (f : A ⟶ B)
    {α : A ⟶ BG G} {β : B ⟶ BG G} (h : f ≫ β = α) :
    simplicialGeometricWeakEquivalences (mapOver f h) ↔ simplicialGeometricWeakEquivalences f := by
  let : Fibration (projection β) := fibration_projection β
  exact KanModelStructure.geometricWeakEquivalence_iff_of_surjective_fibration_pullback
    (projection_isPullback f h) (fun _ b ↦ ⟨(b, 1), projection_app β _ _⟩)

/-- Descent for the lift to the cover classified by precomposition. -/
theorem geometricWeakEquivalence_map_iff (f : A ⟶ B) (β : B ⟶ BG G) :
    simplicialGeometricWeakEquivalences (map f β) ↔ simplicialGeometricWeakEquivalences f := by
  have h : mapOver f (β := β) rfl = map f β := by
    ext n p
    exact mapOver_app f rfl n p
  rw [← h]
  exact geometricWeakEquivalence_mapOver_iff f rfl

end HigherToposTheory.simplicialCover
