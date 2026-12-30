module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SphereComultiplication

/-!
# The multiplication on homotopy groups and the wedge of two spheres

For an object `x` of an ∞-topos and `n ≥ 1` we choose the wedge `Sⁿ ∨ Sⁿ` as a pushout, a
representative of the comultiplication `Sⁿ ⟶ Sⁿ ∨ Sⁿ`, a homotopy group `(t, b)` and the finite
products. All of them exist, and the comultiplication determines the multiplication of `t`. A Kan
complex, as an object of the ∞-topos of spaces, is an example.

As a second application, the comultiplication of `Sⁿ` is cocommutative up to homotopy for `n ≥ 2`,
tested on maps to Kan complexes.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet MonoidalCategory
open CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory.Examples.SphereComultiplication

/-- The base point of the sphere `Sⁿ⁺¹`. -/
abbrev basePoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1 + 1] : SSet.{u}) :=
  SSet.const (boundaryLastVertex (n + 1))

/-- The wedge of two spheres. -/
noncomputable abbrev sphereWedge (n : ℕ) : SSet.{u} := pushout (basePoint.{u} n) (basePoint n)

/-- The base point of the wedge. -/
noncomputable abbrev wedgePoint (n : ℕ) : (sphereWedge.{u} n) _⦋0⦌ :=
  (pushout.inl (basePoint.{u} n) (basePoint n)).app (op ⦋0⦌) (boundaryLastVertex (n + 1))

/-- The homotopy group `πₙ₊₁(x)` exists together with a map from the cotensor with the wedge of two
spheres which determines the multiplication: there is exactly one map `ν : t ⊗ t ⟶ t` compatible
with it, and `ν` is the multiplication. -/
theorem exists_mul_eq {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) (n : ℕ)
    (k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :
    letI D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
    haveI hD : IsInfinityTopos.{u, u + 1} D := isInfinityTopos_simplicialOvercategory hX x
    letI := hD.hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
    ∃ (t : D _⦋0⦌) (b : Edge (overcategoryVertex (Edge.id x)) t)
      (_ : GrpObj (HomotopyCategory.mk t))
      (p : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereWedge n) ⟶ X)
      (hp : simplicialJoinInr _ _ ≫ p = SSet.const x)
      (f : HomotopyCategory.mk (cotensorEvaluation p hp (wedgePoint n)) ⟶
        HomotopyCategory.mk t ⊗ HomotopyCategory.mk t)
      (m : HomotopyCategory.mk (cotensorEvaluation p hp (wedgePoint n)) ⟶ HomotopyCategory.mk t),
      IsSphereHomotopyGroup (n + 1) k b ∧ IsLimitDiagram p ∧
        homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
          ∀ ν : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶ HomotopyCategory.mk t,
            f ≫ ν = m ↔ ν = μ[HomotopyCategory.mk t] := by
  have := hX.quasicategory_ambient
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hD : IsInfinityTopos.{u, u + 1} D := isInfinityTopos_simplicialOvercategory hX x
  let := hD.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroup x (n + 1) k
  obtain ⟨q, κ, h, hlim, -⟩ := id hb
  obtain ⟨R, _, j, r, c, hc, -⟩ :=
    exists_isSphereComultiplication (IsPushout.of_hasPushout (basePoint.{u + 1} n) (basePoint n))
  obtain ⟨G, τ, p, hp, hplim, m, -, -, hη, -, -, H⟩ :=
    hb.exists_grpObj_comultiplication hX hc h.inr_comp_target hlim
  exact ⟨t, b, G, p, hp, _, m ≫ homMk τ, hb, hplim, hη, fun ν ↦
    (Eq.congr_left (Category.assoc _ _ _)).trans (H ν)⟩

/-- The case of a Kan complex `K`, as an object of the ∞-topos of spaces. -/
example (K : KanCat.{u}) (n : ℕ) (k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :=
  exists_mul_eq isInfinityTopos_spaces (spaces.ofKan K) n k

open SimplicialHomotopyGroup in
/-- For spheres of dimension at least `2`, let `G` and `G'` be maps to a Kan complex which are given
by the same two pointed spheres in opposite order. Then their composites with the comultiplication
have the same class. -/
example {n : ℕ} {W R K : SSet.{u}} [R.KanComplex] [K.KanComplex] {r : R _⦋0⦌} {y : K _⦋0⦌}
    {i₁ i₂ : (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ W} {j : W ⟶ R}
    {c : (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ R} (h : IsSphereComultiplication i₁ i₂ j r c)
    (G G' : R ⟶ K) (hG : G.app (op ⦋0⦌) r = y) (hG' : G'.app (op ⦋0⦌) r = y)
    (h₁ : i₁ ≫ j ≫ G = i₂ ≫ j ≫ G') (h₂ : i₂ ≫ j ≫ G = i₁ ≫ j ≫ G') :
    sphereClass (c ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.comul_app).trans hG) =
      sphereClass (c ≫ G') ((congrArg (G'.app (op ⦋0⦌)) h.comul_app).trans hG') := by
  rw [h.sphereClass_comp G hG, h.sphereClass_comp G' hG', mul_comm]
  simp only [h₁, h₂]

end HigherToposTheory.Examples.SphereComultiplication
