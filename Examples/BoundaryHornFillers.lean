module

import HigherToposTheory.Chapter1.NerveHornFillers
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Inner horn fillers in the boundary of a simplex

In ∂Δ[d], every inner horn below dimension d has a unique filler, but
the canonical inner horns of dimension d have none. In particular, the
tetrahedron boundary has unique composition triangles and still fails the
quasicategory condition. This illustrates HTT 2.3.2.2–2.3.2.3.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace BoundaryHornFillers

/-- A map from a simplicial set of dimension less than d misses the top simplex. -/
private theorem range_le_boundary {K : SSet.{u}} {d : ℕ} [K.HasDimensionLT d] (g : K ⟶ Δ[d]) :
    Subcomplex.range g ≤ boundary d := by
  apply (Subcomplex.preimage_eq_top_iff _ _).mp
  apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).mpr
  intro k hk a _
  change g.app (op ⦋k⦌) a ∈ (boundary d).obj (op ⦋k⦌)
  rw [boundary_obj_eq_univ k d hk]
  exact Set.mem_univ _

/-- Every inner horn of dimension m < d has a *unique* filler in ∂Δ[d]. -/
theorem unique_inner_filler_below {d m : ℕ} (hm : m < d) {i : Fin (m + 1)}
    (h₀ : 0 < i) (hₘ : i < Fin.last m)
    (f : (Λ[m, i] : SSet.{u}) ⟶ (boundary d : SSet.{u})) :
    ∃! g : Δ[m] ⟶ (boundary d : SSet.{u}), (horn m i).ι ≫ g = f := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_innerHornFiller_of_iso_nerve.{u,u}
    (stdSimplex.isoNerve d) h₀ hₘ (f ≫ (boundary d).ι)
  have : HasDimensionLT (Δ[m] : SSet.{u}) d :=
    hasDimensionLT_of_le _ (m + 1) _ hm
  refine ⟨Subcomplex.lift g (range_le_boundary g), ?_, ?_⟩
  · dsimp only
    rw [← cancel_mono (boundary d).ι, Category.assoc, Subcomplex.lift_ι, hg]
  · intro g' hg'
    rw [← cancel_mono (boundary d).ι, Subcomplex.lift_ι]
    apply huniq
    rw [← Category.assoc, hg']

/-- In dimension d the canonical inclusion of each inner horn has no filler. -/
theorem no_top_inner_filler {d : ℕ} {i : Fin (d + 1)}
    (h₀ : 0 < i) (hₙ : i < Fin.last d) :
    ¬ ∃ g : Δ[d] ⟶ (boundary d : SSet.{u}),
      (horn d i).ι ≫ g = Subcomplex.lift (horn d i).ι (range_le_boundary _) := by
  rintro ⟨g, hg⟩
  have h : g ≫ (boundary d).ι = 𝟙 _ :=
    (existsUnique_innerHornFiller_of_iso_nerve.{u,u}
      (stdSimplex.isoNerve d) h₀ hₙ (horn d i).ι).unique
      (by rw [← Category.assoc, hg, Subcomplex.lift_ι]) (Category.comp_id _)
  have mem : yonedaEquiv (𝟙 (Δ[d] : SSet.{u})) ∈ (boundary d).obj (op ⦋d⦌) := by
    rw [← h, yonedaEquiv_comp]
    exact (yonedaEquiv g).property
  exact stdSimplex.notMem_boundary d mem

/-- Every finite cutoff on horn dimension misses a simplex boundary. -/
theorem unique_below_but_not_quasicategory (n : ℕ) :
    (∀ {m : ℕ}, m < n + 2 → ∀ {i : Fin (m + 1)}, 0 < i → i < Fin.last m →
      ∀ f : (Λ[m, i] : SSet.{u}) ⟶ (boundary (n + 2) : SSet.{u}),
        ∃! g : Δ[m] ⟶ (boundary (n + 2) : SSet.{u}), (horn m i).ι ≫ g = f) ∧
    ¬ Quasicategory (boundary (n + 2) : SSet.{u}) := by
  refine ⟨?_, ?_⟩
  · intro m hm i h₀ hₘ f
    exact unique_inner_filler_below hm h₀ hₘ f
  intro h
  let i : Fin (n + 3) := ⟨1, by omega⟩
  have h₀ : 0 < i := by
    change 0 < (1 : ℕ)
    decide
  have hₙ : i < Fin.last (n + 2) := by
    change 1 < n + 2
    omega
  apply no_top_inner_filler h₀ hₙ
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling h₀ hₙ
    (Subcomplex.lift (horn (n + 2) i).ι (range_le_boundary _))
  exact ⟨g, hg.symm⟩

end BoundaryHornFillers
