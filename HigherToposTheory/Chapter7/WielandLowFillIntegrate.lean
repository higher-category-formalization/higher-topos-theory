module

public import HigherToposTheory.Chapter7.WielandLowFillEdge
public import HigherToposTheory.Chapter7.WielandLowFillTriangle
public import HigherToposTheory.Chapter7.WielandLowFillCycle
public import HigherToposTheory.Chapter7.WielandVertexMixLaws

/-!
# Integrating low-degree cocycles

For HTT Warning 7.2.2.31, boundary fillers in dimensions one and two
give vertex potentials in degree one. Dimension one alone suffices for
vanishing of pointed degree-zero classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open VertexMix

variable {X : SSet.{0}}

/-- Integrate a degree-one cocycle along chosen edges from the base vertex.
Filling triangles shows that the resulting potential recovers every edge value. -/
theorem potential (x : X _⦋0⦌)
    (h₁ : ∀ a : (∂Δ[1] : SSet.{0}) ⟶ X, ∃ b : Δ[1] ⟶ X, (boundary 1).ι ≫ b = a)
    (h₂ : ∀ a : (∂Δ[2] : SSet.{0}) ⟶ X, ∃ b : Δ[2] ⟶ X, (boundary 2).ι ≫ b = a)
    (f : X ⟶ EM 1) :
    ∃ p : X _⦋0⦌ → ZMod 2, ∀ e : X _⦋1⦌, emEval f e = p (X.δ 0 e) - p (X.δ 1 e) := by
  choose path src tgt using edges X h₁ x
  refine ⟨fun y => emEval f (path y), fun e => ?_⟩
  obtain ⟨t, ha, hb, hc⟩ := triangle X h₂ (path (X.δ 1 e)) (path (X.δ 0 e)) e
    ((src _).trans (src _).symm) (tgt _) (tgt _)
  simpa only [ha, hb, hc] using cycle f t

/-- A degree-zero cocycle is constant along edges and vanishes at the base vertex
when pointed. -/
theorem zero_subsingleton (x : X _⦋0⦌)
    (h₁ : ∀ a : (∂Δ[1] : SSet.{0}) ⟶ X, ∃ b : Δ[1] ⟶ X, (boundary 1).ι ≫ b = a) :
    Subsingleton (PointH x 0) := by
  refine ⟨fun a b => ev_ext fun y => ?_⟩
  obtain ⟨e, hs, ht⟩ := edges X h₁ x y
  have vanishes (c : PointH x 0) : ev c y = 0 := by
    have h : ev c (X.δ 0 e) = ev c (X.δ 1 e) := constant_edge (Quot.out c).map e
    rw [ht, hs, ev_base] at h
    exact h
  exact (vanishes a).trans (vanishes b).symm

end HigherToposTheory.WielandTower.LowFill
