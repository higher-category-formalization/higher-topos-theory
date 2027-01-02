module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Lattice

/-!
# Singular simplicial sets are Kan complexes

HTT Example 1.1.2.5. A topological horn is the union of the faces other
than the omitted face. Retraction onto that union subtracts the least
weight of the retained vertices and transfers the removed mass to the
vertex opposite the omitted face.
-/

public section

open CategoryTheory Convexity Opposite
open scoped BigOperators Simplicial

universe u v

namespace HigherToposTheory

private abbrev Barycentric (m : ℕ) := StdSimplex ℝ (Fin m)

private noncomputable def barycentricPoint {m : ℕ} (w : Fin m → ℝ)
    (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1) : Barycentric m where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := by
    intro j
    simpa using nonneg j
  total := by simpa [Finsupp.sum_fintype] using total

@[simp]
private theorem barycentricPoint_weight {m : ℕ} (w : Fin m → ℝ) (nonneg) (total) (j) :
    (barycentricPoint w nonneg total).weights j = w j := by
  simp [barycentricPoint]

private theorem continuous_barycentric {m : ℕ} {T : Type*} [TopologicalSpace T]
    {f : T → Barycentric m} (h : ∀ j, Continuous (fun t ↦ (f t).weights j)) :
    Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff.2
    (continuous_pi h)

private abbrev retained {n : ℕ} (i : Fin (n + 2)) := Finset.univ.erase i

private theorem retained_nonempty {n : ℕ} (i : Fin (n + 2)) : (retained i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, by simp [hj]⟩

private noncomputable def leastWeight {n : ℕ} (i : Fin (n + 2)) (t : Barycentric (n + 2)) :
    ℝ :=
  (retained i).inf' (retained_nonempty i) t.weights

private theorem leastWeight_le {n : ℕ} {i j : Fin (n + 2)} (h : j ≠ i)
    (t : Barycentric (n + 2)) : leastWeight i t ≤ t.weights j :=
  Finset.inf'_le _ (by simp [h])

private theorem leastWeight_nonneg {n : ℕ} (i : Fin (n + 2)) (t : Barycentric (n + 2)) :
    0 ≤ leastWeight i t :=
  Finset.le_inf' _ _ (fun j _ ↦ t.weights_nonneg j)

private theorem continuous_leastWeight {n : ℕ} (i : Fin (n + 2)) :
    Continuous (leastWeight i) :=
  Continuous.finset_inf'_apply (retained_nonempty i) (fun j _ ↦
    StdSimplex.continuous_weights_apply ℝ j)

private noncomputable def hornWeight {n : ℕ} (i : Fin (n + 2))
    (t : Barycentric (n + 2)) (j : Fin (n + 2)) : ℝ :=
  if j = i then t.weights i + ∑ _k ∈ retained i, leastWeight i t
  else t.weights j - leastWeight i t

private noncomputable def retractToHorn {n : ℕ} (i : Fin (n + 2))
    (t : Barycentric (n + 2)) : Barycentric (n + 2) :=
  barycentricPoint (hornWeight i t)
    (by
      intro j
      by_cases h : j = i
      · rw [hornWeight, ite_eq_left h]
        exact add_nonneg (t.weights_nonneg i) (Finset.sum_nonneg fun _ _ ↦
          leastWeight_nonneg i t)
      · simpa [hornWeight, h] using leastWeight_le h t)
    (by
      have hsum := Finset.sum_erase_add Finset.univ (f := hornWeight i t)
        (Finset.mem_univ i)
      have ht := Finset.sum_erase_add Finset.univ (f := (t.weights : Fin (n + 2) → ℝ))
        (Finset.mem_univ i)
      rw [← hsum, ← t.total_of_fintype, ← ht]
      have heq : ∑ j ∈ retained i, hornWeight i t j =
          ∑ j ∈ retained i, (t.weights j - leastWeight i t) :=
        Finset.sum_congr rfl (fun j hj ↦ ite_eq_right ((Finset.mem_erase.mp hj).1))
      rw [heq, Finset.sum_sub_distrib, hornWeight, ite_eq_left rfl]
      ring)

private theorem continuous_retractToHorn {n : ℕ} (i : Fin (n + 2)) :
    Continuous (retractToHorn i) := by
  apply continuous_barycentric
  intro j
  simp only [retractToHorn, barycentricPoint_weight, hornWeight]
  split
  · exact (StdSimplex.continuous_weights_apply ℝ i).add
      (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hmin := continuous_leastWeight i
        fun_prop)
  · exact (StdSimplex.continuous_weights_apply ℝ j).sub (continuous_leastWeight i)

private theorem retractToHorn_zero {n : ℕ} (i : Fin (n + 2)) (t : Barycentric (n + 2)) :
    ∃ j, j ≠ i ∧ (retractToHorn i t).weights j = 0 := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (retained_nonempty i) t.weights
  have hji := (Finset.mem_erase.mp hj).1
  exact ⟨j, hji, by simp [retractToHorn, hornWeight, hji, leastWeight, hmin]⟩

private theorem retractToHorn_fixed {n : ℕ} {i j : Fin (n + 2)} {t : Barycentric (n + 2)}
    (hji : j ≠ i) (hj : t.weights j = 0) : retractToHorn i t = t := by
  have hmin : leastWeight i t = 0 :=
    le_antisymm (hj ▸ leastWeight_le hji t) (leastWeight_nonneg i t)
  ext k
  by_cases hk : k = i <;> simp [retractToHorn, hornWeight, hmin, hk]

private noncomputable def insertFace {n : ℕ} (j : Fin (n + 2))
    (t : Barycentric (n + 1)) : Barycentric (n + 2) :=
  t.map j.succAbove

@[simp]
private theorem insertFace_weight {n : ℕ} (j : Fin (n + 2)) (t : Barycentric (n + 1))
    (k : Fin (n + 1)) : (insertFace j t).weights (j.succAbove k) = t.weights k :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

@[simp]
private theorem insertFace_zero {n : ℕ} (j : Fin (n + 2)) (t : Barycentric (n + 1)) :
    (insertFace j t).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private noncomputable def deleteFace {n : ℕ} (j : Fin (n + 2)) (t : Barycentric (n + 2))
    (h : t.weights j = 0) : Barycentric (n + 1) :=
  barycentricPoint (fun k ↦ t.weights (j.succAbove k))
    (fun k ↦ t.weights_nonneg (j.succAbove k))
    (by
      have ht := t.total_of_fintype
      rw [Fin.sum_univ_succAbove _ j, h, zero_add] at ht
      exact ht)

@[simp]
private theorem deleteFace_weight {n : ℕ} (j : Fin (n + 2)) (t : Barycentric (n + 2))
    (h : t.weights j = 0) (k : Fin (n + 1)) :
    (deleteFace j t h).weights k = t.weights (j.succAbove k) :=
  barycentricPoint_weight _ _ _ _

private theorem insertFace_deleteFace {n : ℕ} (j : Fin (n + 2)) (t : Barycentric (n + 2))
    (h : t.weights j = 0) : insertFace j (deleteFace j t h) = t := by
  ext k
  by_cases hkj : k = j
  · subst k
    simpa only [insertFace_zero] using h.symm
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
    simp

private theorem continuous_deleteFace {n : ℕ} (j : Fin (n + 2)) :
    Continuous (fun t : {t : Barycentric (n + 2) // t.weights j = 0} ↦
      deleteFace j t.1 t.2) := by
  apply continuous_barycentric
  intro k
  simp only [deleteFace_weight]
  exact (StdSimplex.continuous_weights_apply ℝ (j.succAbove k)).comp continuous_subtype_val

/-- Maps out of a standard simplex into a singular simplicial set are continuous maps
from its topological simplex. -/
@[expose]
noncomputable def singularSimplexEquiv (X : TopCat.{u}) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X) ≃ C(StdSimplex ℝ (Fin (n + 1)), X) :=
  SSet.yonedaEquiv.trans (X.toSSetObjEquiv (op ⦋n⦌))

private theorem singularSimplexEquiv_comp_δ (X : TopCat.{u}) {n : ℕ} (j : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj X) (t : StdSimplex ℝ (Fin (n + 1))) :
    singularSimplexEquiv X n (SSet.stdSimplex.δ j ≫ f) t =
      singularSimplexEquiv X (n + 1) f (t.map j.succAbove) := by
  change X.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ f)) t = _
  rw [← SSet.yonedaEquiv_naturality]
  rfl

private theorem insertFace_insertFace {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k)
    (t : Barycentric (n + 1)) :
    insertFace k (insertFace (j.castPred (Fin.ne_last_of_lt hjk)) t) =
      insertFace j (insertFace (k.pred (Fin.ne_zero_of_lt hjk)) t) := by
  simp only [insertFace, StdSimplex.map_map]
  apply congrArg (t.map (R := ℝ))
  have h := SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
    (j := k) (by simpa using hjk)
  have h' := congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ fun a ↦ f a) h
  simpa only [ConcreteCategory.comp_apply, SimplexCategory.δ_apply,
    Fin.castSucc_castPred] using h'

private theorem singularFaceEquiv_agrees_of_lt (X : TopCat.{u}) {n : ℕ}
    {i : Fin (n + 3)}
    {f : ∀ (j : Fin (n + 3)) (_ : j ≠ i), Δ[n + 1] ⟶ TopCat.toSSet.obj X}
    (hf : SSet.horn.IsCompatible f) {j k : Fin (n + 3)} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j < k) {t : Barycentric (n + 3)} (hj : t.weights j = 0)
    (hk : t.weights k = 0) :
    singularSimplexEquiv X (n + 1) (f j hji) (deleteFace j t hj) =
      singularSimplexEquiv X (n + 1) (f k hki) (deleteFace k t hk) := by
  let p := j.castPred (Fin.ne_last_of_lt hjk)
  let q := k.pred (Fin.ne_zero_of_lt hjk)
  have hz : (deleteFace j t hj).weights q = 0 := by
    simpa only [deleteFace_weight, q, Fin.succAbove_pred_of_lt _ _ hjk] using hk
  let s := deleteFace q (deleteFace j t hj) hz
  have hleft : insertFace q s = deleteFace j t hj := insertFace_deleteFace _ _ _
  have hright : insertFace p s = deleteFace k t hk := by
    have h := insertFace_insertFace hjk s
    change insertFace k (insertFace p s) = insertFace j (insertFace q s) at h
    rw [hleft, insertFace_deleteFace] at h
    ext l
    rw [deleteFace_weight, ← h, insertFace_weight]
  rw [← hleft, ← hright]
  unfold insertFace
  rw [← singularSimplexEquiv_comp_δ, ← singularSimplexEquiv_comp_δ]
  exact congrArg (fun g ↦ singularSimplexEquiv X n g s) (hf.δ_pred_comp j k hji hki hjk)

private theorem singularFaceEquiv_agrees (X : TopCat.{u}) {n : ℕ}
    {i : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ TopCat.toSSet.obj X}
    (hf : SSet.horn.IsCompatible f) {j k : Fin (n + 2)} (hji : j ≠ i) (hki : k ≠ i)
    {t : Barycentric (n + 2)} (hj : t.weights j = 0) (hk : t.weights k = 0) :
    singularSimplexEquiv X n (f j hji) (deleteFace j t hj) =
      singularSimplexEquiv X n (f k hki) (deleteFace k t hk) := by
  obtain _ | n := n
  · have hjk : j = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    subst k
    rfl
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact singularFaceEquiv_agrees_of_lt X hf hji hki hjk hj hk
    · rfl
    · exact (singularFaceEquiv_agrees_of_lt X hf hki hji hkj hk hj).symm

/-- A continuously parametrized family of compatible singular horn faces admits a
jointly continuous filler. At each parameter, all filler values come from one of the
given faces at that parameter. -/
theorem exists_parametrized_singular_hornFiller {A : Type v} [TopologicalSpace A]
    (X : TopCat.{u}) {n : ℕ} {i : Fin (n + 2)}
    (f : A → ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ TopCat.toSSet.obj X)
    (hf : ∀ a, SSet.horn.IsCompatible (f a))
    (hcontinuous : ∀ j hj, Continuous (fun z : A × StdSimplex ℝ (Fin (n + 1)) ↦
      singularSimplexEquiv X n (f z.1 j hj) z.2)) :
    ∃ g : C(A × StdSimplex ℝ (Fin (n + 2)), X),
      (∀ a j hj t, g (a, t.map j.succAbove) =
        singularSimplexEquiv X n (f a j hj) t) ∧
      (∀ a t, ∃ j hj s, g (a, t) = singularSimplexEquiv X n (f a j hj) s) := by
  classical
  let cover (j : {j : Fin (n + 2) // j ≠ i}) : Set (A × Barycentric (n + 2)) :=
    {z | (retractToHorn i z.2).weights j = 0}
  have cover_all (z : A × Barycentric (n + 2)) : ∃ j, z ∈ cover j := by
    obtain ⟨j, hji, hj⟩ := retractToHorn_zero i z.2
    exact ⟨⟨j, hji⟩, hj⟩
  let localMap (j : {j : Fin (n + 2) // j ≠ i}) (z : cover j) : X :=
    singularSimplexEquiv X n (f z.1.1 j j.2) (deleteFace j (retractToHorn i z.1.2) z.2)
  have hcover : ⋃ j, cover j = Set.univ :=
    Set.eq_univ_of_forall (fun z ↦ Set.mem_iUnion.2 (cover_all z))
  let glued : A × Barycentric (n + 2) → X :=
    Set.liftCover cover localMap
      (fun j k z hj hk ↦ singularFaceEquiv_agrees X (hf z.1) j.2 k.2 hj hk) hcover
  have hglued : Continuous glued := by
    apply (locallyFinite_of_finite cover).continuous
    · exact hcover
    · intro j
      have h : Continuous (fun z : A × Barycentric (n + 2) ↦
          (retractToHorn i z.2).weights j) :=
        (StdSimplex.continuous_weights_apply ℝ j.1).comp
          ((continuous_retractToHorn i).comp continuous_snd)
      exact isClosed_eq h continuous_const
    · intro j
      apply continuousOn_iff_continuous_domRestrict.2
      have hrestr : Continuous (fun z : cover j ↦
          (⟨retractToHorn i z.1.2, z.2⟩ : {s : Barycentric (n + 2) // s.weights j = 0})) :=
        ((continuous_retractToHorn i).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          (fun z : cover j ↦ z.2)
      let domainMap (z : cover j) : A × Barycentric (n + 1) :=
        (z.1.1, deleteFace j.1 (retractToHorn i z.1.2) z.2)
      have hdom : Continuous domainMap :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_deleteFace j.1).comp hrestr)
      refine ((hcontinuous j.1 j.2).comp hdom).congr ?_
      intro z
      change localMap j z = glued z.1
      exact (Set.liftCover_of_mem z.2).symm
  refine ⟨⟨glued, hglued⟩, ?_, ?_⟩
  · intro a j hji t
    have hfixed : retractToHorn i (insertFace j t) = insertFace j t :=
      retractToHorn_fixed hji (insertFace_zero j t)
    have hmem : (a, insertFace j t) ∈ cover ⟨j, hji⟩ := by
      change (retractToHorn i (insertFace j t)).weights j = 0
      rw [hfixed, insertFace_zero]
    change glued (a, insertFace j t) = _
    rw [show glued (a, insertFace j t) = localMap ⟨j, hji⟩ ⟨_, hmem⟩ from
      Set.liftCover_of_mem hmem]
    change singularSimplexEquiv X n (f a j hji)
      (deleteFace j (retractToHorn i (insertFace j t)) hmem) = _
    congr 1
    ext k
    rw [deleteFace_weight, hfixed, insertFace_weight]
  · intro a t
    obtain ⟨j, hj⟩ := cover_all (a, t)
    refine ⟨j.1, j.2, deleteFace j (retractToHorn i t) hj, ?_⟩
    change glued (a, t) = localMap j ⟨_, hj⟩
    exact Set.liftCover_of_mem hj

/-- The singular simplicial set of any topological space is a Kan complex
(HTT Example 1.1.2.5). -/
theorem singularSet_kanComplex (X : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj X) := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  obtain ⟨g, hg, -⟩ := exists_parametrized_singular_hornFiller (A := PUnit.{1})
    X (fun _ ↦ f) (fun _ ↦ hf) (fun j hj ↦
      (singularSimplexEquiv X n (f j hj)).continuous.comp continuous_snd)
  let filler := (singularSimplexEquiv X (n + 1)).symm
    (g.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _)))
  refine ⟨filler, fun j hj ↦ (singularSimplexEquiv X n).injective ?_⟩
  ext t
  rw [singularSimplexEquiv_comp_δ]
  change singularSimplexEquiv X (n + 1) ((singularSimplexEquiv X (n + 1)).symm _) _ = _
  rw [Equiv.apply_symm_apply]
  exact hg PUnit.unit j hj t

/-- The singular simplicial set of a topological space is an infinity-category. -/
theorem singularSet_quasicategory (X : TopCat.{u}) :
    SSet.Quasicategory (TopCat.toSSet.obj X) := by
  let _ := singularSet_kanComplex X
  infer_instance

end HigherToposTheory
