module

public import HigherToposTheory.Chapter7.WielandDoubleImage
public import HigherToposTheory.Chapter7.WielandDoubleInputFamily
public import HigherToposTheory.Chapter7.WielandDoubleRead

/-!
# Detecting the output of a free matrix on both loop parameters

The same input tuple supplies a family in the loop fiber before any
output coordinate is selected. Reading the free generators two degrees
lower then gives exactly the prescribed output.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j))

/-- A double-loop test on each projection of a specified product map. -/
def DoubleMatrix (g : gem (fun i => d i - t) ⟶ gem (fun j => e j - t)) : Prop :=
  ∀ j, DoubleTest d t (e j) (v j) (g ≫ gemProjection _ j)

/-- The tests give the actual witnesses for the double-loop image criterion.
An arbitrary index convention for the output is allowed, provided the
corresponding coefficients agree. -/
theorem DoubleMatrix.read {g : gem (fun i => d i - t) ⟶ gem (fun j => e j - t)}
    (hg : DoubleMatrix d e t v g) (a : DoubleTuple d t)
    (c : DoubleTuple e t) (he : (fun j => doubleValue d t (e j) (v j) a) = c)
    (E : κ → ℕ) (b : PositiveTuple (fun j => E j - 1))
    (hb : ∀ j, (c j).val = (b j).val) :
    DoubleReads (gemPoint _) _ g E b := by
  obtain ⟨u, hu, hinput⟩ := exists_doubleInput_family d t a
  refine ⟨u, c, hu, hb, fun j => ?_⟩
  rw [doubleInput_family_eval d t a hinput, ← he]
  exact hg j a

/-- Reading the shifted generators does not depend on the presentation of
the degrees of the source and target products. -/
def ReadsDoubleMatrix {D : ι → ℕ} {F : κ → ℕ} (g : gem D ⟶ gem F) : Prop :=
  ∀ (a : DoubleTuple d t) (b : (freeOn d).Hom (positivePolynomialTensor (single (t + 1 + 1))))
    (c : DoubleTuple e t), Reads d (t + 1 + 1) a b → ReadsOn d e (t + 1 + 1) v c b →
    ∀ (E : κ → ℕ) (u : PositiveTuple (fun j => E j - 1)),
      (∀ j, (c j).val = (u j).val) → DoubleReads (gemPoint D) F g E u

/-- Apply the free coefficient computation before changing the degree indices. -/
theorem DoubleMatrix.reads {g : gem (fun i => d i - t) ⟶ gem (fun j => e j - t)}
    (hg : DoubleMatrix d e t v g) : ReadsDoubleMatrix d e t v g := by
  intro a b c ha hc
  exact DoubleMatrix.read d e t v hg a c (doubleValue_eq_of_readsOn d e t v a b c ha hc)

end HigherToposTheory.WielandTower
