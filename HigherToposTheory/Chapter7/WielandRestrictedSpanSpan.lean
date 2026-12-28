module

public import HigherToposTheory.Chapter7.WielandJointGeneration
public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Generation modulo the kernel of fiber restriction

For HTT Warning 7.2.2.31, the next comparison only sees classes after
restriction to the new fiber. We therefore allow classes killed by this
restriction alongside pullbacks from the joint map.
-/

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.RestrictedSpan

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X V Y : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}

local notation "q(" f ", " hf ")" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) (fiberPoint f v y hf) v
  (fiberProj_fiberPoint f v y hf)

/-- Close joint pullbacks and the restriction kernel under sums, squares
and cup products of pointed representatives. -/
inductive Span (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y) : ∀ n, PointH v n → Prop
  | joint {n : ℕ} (a : PointH (X := X ⊗ Y) (⟨x, y⟩ : (X ⊗ Y) _⦋0⦌) n) :
      Span π f hf n (pointPullLinear (Y := X ⊗ Y) (jointMap π f hf) n a)
  | killed {n : ℕ} {a : PointH v n} (h : pointPullLinear q(f, hf) n a = 0) :
      Span π f hf n a
  | add {n : ℕ} {a b : PointH v n} :
      Span π f hf n a → Span π f hf n b → Span π f hf n (a + b)
  | square {n : ℕ} {a : PointH v n} (i : ℕ) :
      Span π f hf n a → Span π f hf (n + i) (pointSqLinear v i n a)
  | cup {p r : ℕ} (g : V ⟶ EM p) (k : V ⟶ EM r)
      (hg : g.app _ v = zeroVertex (ZMod 2) p) (hk : k.app _ v = zeroVertex (ZMod 2) r)
      (hc : (cupKCocycles g k).app _ v = zeroVertex (ZMod 2) (p + r)) :
      Span π f hf p (pointRep v g hg) →
      Span π f hf r (pointRep v k hk) →
      Span π f hf (p + r) (pointRep v (cupKCocycles g k) hc)

/-- Joint generation suffices for generation modulo the restriction kernel. -/
theorem span_of_joint {π : PMap v x} {f : V ⟶ Y} {hf : f.app _ v = y}
    (h : ∀ n, Function.Surjective (pointPullLinear (Y := X ⊗ Y) (jointMap π f hf) n)) :
    ∀ n a, Span π f hf n a := by
  intro n a
  obtain ⟨b, rfl⟩ := h n a
  exact Span.joint b

end HigherToposTheory.WielandTower.RestrictedSpan
