module

public import HigherToposTheory.Chapter7.WielandCycleProductData
public import HigherToposTheory.Chapter7.WielandCycleLinear
import Mathlib.Data.Fintype.BigOperators

/-! # Evaluation on a product of finite cycles in pointed cohomology -/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open GridPath GridCycle SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {p q : ℕ}

/-- When the shuffle sum annihilates coboundaries, it defines a linear functional
on pointed classes. Indexing by triples retains the multiplicities of shuffles. -/
theorem exists_total_linear (s : Finset (X _⦋p + 1⦌)) (t : Finset (Y _⦋q + 1⦌))
    (w : (X ⊗ Y) _⦋0⦌)
    (h : ∀ c : X ⊗ Y ⟶ cochains (ZMod 2) (p + 1 + q),
      total (p := p + 1) (q := q + 1) s t (c ≫ coboundaryToCocycles _ _) = 0) :
    ∃ L : PointH w (p + 1 + (q + 1)) →ₗ[ZMod 2] ZMod 2,
      ∀ f hf, L (pointRep w f hf) = total (p := p + 1) (q := q + 1) s t f := by
  let σ := fun i : ↥s × ↥t × Grid (p + 1) (q + 1) =>
    shuffle (p := p + 1) (q := q + 1) i.1.val i.2.1.val i.2.2
  have eval (f : X ⊗ Y ⟶ EM (p + 1 + (q + 1))) :
      ∑ i, emEval f (σ i) = total (p := p + 1) (q := q + 1) s t f := by
    simp only [σ, Fintype.sum_prod_type, total, ← Finset.sum_coe_sort s, ← Finset.sum_coe_sort t]
  obtain ⟨L, hL⟩ := exists_cycle_linear (m := p + 1 + q) w σ
    (fun c => (eval _).trans (h c))
  exact ⟨L, fun f hf => (hL f hf).trans (eval f)⟩

end HigherToposTheory.WielandTower.CycleProduct
