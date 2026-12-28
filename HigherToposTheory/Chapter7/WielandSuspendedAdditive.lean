module

public import HigherToposTheory.Chapter7.WielandUnarySuspension
public import HigherToposTheory.Chapter7.WielandCylinderAdd
import HigherToposTheory.Chapter7.WielandPointOperation
import HigherToposTheory.Chapter7.WielandSuspendDistribute

/-!
# Suspended unary operations are additive

For HTT Warning 7.2.2.31, distinguish linearity in the operation from
additivity in the input cocycle. We prove the latter for every suspended
class, then restrict it to the pair of universal inputs.
-/

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
variable {n k : ℕ}

/-- Addition in the input of an operation, tested on any pointed space. -/
def UnaryAdditive (u : PointH (z n) k) : Prop :=
  ∀ {X : SSet.{0}} (x : X _⦋0⦌) (a b : X ⟶ EM n)
    (ha : a.app _ x = z n) (hb : b.app _ x = z n),
    pointPullLinear (RelativeMorphism.ofSimplex₀ (emAdd a b) x _ (emAdd_point ha hb)) k u =
      pointPullLinear (RelativeMorphism.ofSimplex₀ a x _ ha) k u +
        pointPullLinear (RelativeMorphism.ofSimplex₀ b x _ hb) k u

/-- The operation represented by the lower endpoint preserves sums. -/
theorem UnarySuspends.additive {v : PointH (z (n+1)) (k+1)} {u : PointH (z n) k}
    (h : UnarySuspends v u) : UnaryAdditive u := by
  obtain ⟨f, g, hf, hg, _, rfl, H⟩ := h
  intro X x a b ha hb
  rw [pull_pointRep, pull_pointRep, pull_pointRep]
  have h₁ := (congrArg (g.app _) ha).trans hg
  have h₂ := (congrArg (g.app _) hb).trans hg
  exact (pointRep_of_rel x _ _ _ (emAdd_point h₁ h₂)
    (suspend_distribute x a b ha hb f g hf hg H)).trans
    (pointRep_add x (a ≫ g) h₁ (b ≫ g) h₂ _)

/-- The product test for primitivity, with its two universal cocycles. -/
def UnaryPrimitive (u : PointH (z n) k) : Prop :=
  let x : (EM n ⊗ EM n) _⦋0⦌ := (z n, z n)
  let a : EM n ⊗ EM n ⟶ EM n := fst _ _
  let b : EM n ⊗ EM n ⟶ EM n := snd _ _
  pointPullLinear (RelativeMorphism.ofSimplex₀ (emAdd a b) x (z n)
    (emAdd_point (f := a) (g := b) rfl rfl)) k u =
    pointPullLinear (RelativeMorphism.ofSimplex₀ a x (z n) rfl) k u +
      pointPullLinear (RelativeMorphism.ofSimplex₀ b x (z n) rfl) k u

/-- Only primitive classes can appear in the suspension image. -/
theorem unarySuspension_primitive (v : PointH (z (n+1)) (k+1)) :
    UnaryPrimitive (unarySuspension n k v) :=
  ((unarySuspension_eq_iff v _).mp rfl).additive
    (X := EM n ⊗ EM n) (z n, z n) (fst _ _) (snd _ _) rfl rfl

/-- The single-coordinate generation criterion now needs a classification
only for primitives, together with generation of the suspension kernel. -/
theorem unary_generation_of_primitives
    (hp : ∀ n, 0 < n → ∀ k, n < k → ∀ u : PointH (z n) k,
      UnaryPrimitive u → UnarySquareSpan n k u)
    (hk : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryGenerated (n+1) (k+1) a)
    (m : ℕ) (hm : 0 < m) : ∀ j, m < j → ∀ a, UnaryGenerated m j a :=
  unary_generation_of_suspension
    (fun n hn k hk v => hp n hn k hk _ (unarySuspension_primitive v)) hk m hm

end HigherToposTheory.WielandTower
