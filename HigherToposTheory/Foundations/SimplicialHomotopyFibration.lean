module

public import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Homotopy groups and Kan fibrations

Let `p : E ⟶ B` be a Kan fibration of simplicial sets, `b` a vertex of `B` and `e` a vertex of
`E` over `b`. The fiber `fiber p b = p⁻¹(b)` is a subcomplex of `E`; it is a Kan complex
(`SimplicialHomotopyGroup.instKanComplexFiber`). If `B` is a Kan complex, the sequence of
pointed sets / groups
`π_{n+1}(fiber p b, e) → π_{n+1}(E, e) → π_{n+1}(B, b)`
is exact at `π_{n+1}(E, e)` (`SimplicialHomotopyGroup.exists_map_fiber_iff`): a class of `E`
comes from the fiber exactly when its image in `B` is trivial. The proof of the nontrivial
inclusion lifts a null-homotopy in `B` against the fibration `p`
(`SSet.horn.IsCompatible.exists_lift`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {E B : SSet.{u}}

/-- The fiber `p⁻¹(b)` of a map of simplicial sets over a vertex `b`, as a subcomplex. -/
def fiber (p : E ⟶ B) (b : B _⦋0⦌) : E.Subcomplex := (Subcomplex.ofSimplex b).preimage p

variable {p : E ⟶ B} {b : B _⦋0⦌}

lemma range_le_fiber {Z : SSet.{u}} (f : Z ⟶ E) (hf : f ≫ p = const b) :
    Subcomplex.range f ≤ fiber p b := by
  rintro m _ ⟨z, rfl⟩
  simp only [fiber, Subcomplex.preimage_obj, Set.mem_preimage]
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨m.unop.const _ 0, ?_⟩
  exact (congrArg (fun φ : Z ⟶ B ↦ φ.app m z) hf).symm

lemma fiber_ι_comp : (fiber p b).ι ≫ p = const b := by
  ext m ⟨z, hz⟩
  simp only [fiber, Subcomplex.preimage_obj, Set.mem_preimage] at hz
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
  obtain rfl := Subsingleton.elim f (m.unop.const _ 0)
  exact hf.symm

lemma mem_fiber {e : E _⦋0⦌} (he : p.app _ e = b) : e ∈ (fiber p b).obj _ := by
  simp only [fiber, Subcomplex.preimage_obj, Set.mem_preimage, he]
  exact Subcomplex.mem_ofSimplex_obj b

/-- The fiber of a Kan fibration is a Kan complex. -/
instance instKanComplexFiber [Fibration p] : KanComplex (fiber p b : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f hf
  have hf' : horn.IsCompatible (fun j hj ↦ f j hj ≫ (fiber p b).ι) := by
    rcases n with _ | n
    · trivial
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ, hφp⟩ := hf'.exists_lift p (const b)
    (fun j hj ↦ by rw [Category.assoc, fiber_ι_comp, comp_const, comp_const])
  refine ⟨Subcomplex.lift φ (range_le_fiber φ hφp), fun j hj ↦ ?_⟩
  rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι, hφ]

/-- The vertex `e` of `E`, as a vertex of the fiber over `p e = b`. -/
def fiberPt {e : E _⦋0⦌} (he : p.app _ e = b) : (fiber p b : SSet.{u}) _⦋0⦌ :=
  ⟨e, mem_fiber he⟩

@[simp]
lemma fiber_ι_app_fiberPt {e : E _⦋0⦌} (he : p.app _ e = b) :
    (fiber p b).ι.app _ (fiberPt he) = e := rfl

/-- A map equal to a constant map induces the trivial map on homotopy groups. -/
lemma map_eq_one_of_eq_const {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {n : ℕ} (f : X ⟶ Y)
    (hf : f = const y) (h : f.app _ x = y) (a : SimplicialHomotopyGroup X n x) :
    map f y h a = 1 := by
  induction a using induction_on with | h q => ?_
  rw [map_mk, one_def]
  congr 1
  ext : 1
  simp [hf]

/-- **Exactness at `π_{n+1}(E, e)`.** For a Kan fibration `p : E ⟶ B` with `B` a Kan complex,
a class of `π_{n+1}(E, e)` comes from the fiber `p⁻¹(b)` iff its image in `π_{n+1}(B, b)` is
trivial. -/
theorem exists_map_fiber_iff [Fibration p] [KanComplex B] {e : E _⦋0⦌} (he : p.app _ e = b)
    {n : ℕ} (g : SimplicialHomotopyGroup E (n + 1) e) :
    (∃ s : SimplicialHomotopyGroup (fiber p b : SSet.{u}) (n + 1) (fiberPt he),
      map (fiber p b).ι e (fiber_ι_app_fiberPt he) s = g) ↔ map p b he g = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [← map_comp]
    exact map_eq_one_of_eq_const _ fiber_ι_comp _ _
  · induction g using induction_on with | h σ => ?_
    intro hσ
    rw [map_mk, one_def, mk_eq_mk_iff] at hσ
    obtain ⟨h₀⟩ := hσ
    have h := PtSimplex.relStructSuccEquivMulStruct.symm h₀
    rw [Fin.succ_last] at h
    let α (j : Fin (n + 3)) (_ : j ≠ (Fin.last (n + 1)).succ) : Δ[n + 1] ⟶ E :=
      if j = (Fin.last (n + 1)).castSucc then σ.map else const e
    have δ_α (j) (hj) (k : Fin (n + 2)) : stdSimplex.δ k ≫ α j hj = const e := by
      dsimp [α]; split_ifs <;> simp
    have hα : horn.IsCompatible α := fun _ _ _ _ _ ↦ by simp [δ_α]
    obtain ⟨φ, hφ, hφp⟩ := hα.exists_lift p h.map (fun j hj ↦ by
      by_cases hj' : j = (Fin.last (n + 1)).castSucc
      · subst hj'
        simp [α, h.δ_castSucc_map]
      · simp only [α, hj', ↓reduceIte, const_comp, he]
        rw [h.δ_map_of_lt j (by
          rw [Fin.lt_def]
          have := j.isLt
          simp [Fin.ext_iff] at hj hj' ⊢
          omega)])
    have hs : (stdSimplex.δ (Fin.last (n + 1)).succ ≫ φ) ≫ p = const b := by
      rw [Category.assoc, hφp, h.δ_succ_map]
      rfl
    let s' : (fiber p b : SSet.{u}).PtSimplex (n + 1) (fiberPt he) :=
      .mk (Subcomplex.lift _ (range_le_fiber _ hs)) (by
        rw [← cancel_mono (fiber p b).ι]
        ext j : 1
        simp only [Category.assoc, Subcomplex.lift_ι, boundary.ι_ι_assoc]
        rw [stdSimplex.δ_comp_δ_assoc (Fin.le_last j), hφ _ (by have := j.isLt; simp [Fin.ext_iff]; omega),
          δ_α _ (by have := j.isLt; simp [Fin.ext_iff]; omega)]
        simp [fiberPt])
    refine ⟨mk s', ?_⟩
    rw [map_mk]
    exact (mk_eq_mk_of_relStruct
      { map := φ
        δ_castSucc_map := by rw [hφ _ (by simp [Fin.ext_iff])]; simp [α]
        δ_succ_map := by simp [s']
        δ_map_of_lt j hj := by
          rw [Fin.lt_def] at hj
          simp only [Fin.val_castSucc, Fin.val_last] at hj
          rw [hφ _ (by simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_last]; omega)]
          simp only [α]
          rw [ite_eq_right (by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega)]
        δ_map_of_gt j hj := by
          rw [Fin.lt_def] at hj
          have := j.isLt
          simp at hj
          omega }).symm

end SimplicialHomotopyGroup

end HigherToposTheory
