module

public import HigherToposTheory.Chapter7.WielandFirstAttachment
public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandPointRepresentative
public import HigherToposTheory.Chapter7.WielandShiftAction

/-!
# Simultaneous evaluation of free operations on a pointed test object

In addition to evaluating on cyclic classes and loops, keep the value on
one specified family of cocycles. This family can be the identity on the
initial product or the map realizing the preceding differential. Below
the shift we require the zero map even on disconnected test objects.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι : Type} (x : X _⦋0⦌) (d : ι → ℕ) (t : ℕ)

/-- A square-preserving evaluation of the free module at a pointed object. -/
abbrev PointEvaluation :=
  (freeOn d).toSquareAction.Hom (shiftedAction (pointedSquares x) t)

/-- The cohomology class of each coordinate agrees with its assigned generator.
Coordinates below the shift impose no condition on the input family. -/
def ReadsPoint (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t) : Prop :=
  ∀ (i : ι) (hi : t ≤ d i),
    pointRep x (p ≫ gemProjection (fun j => d j - t) i)
      (congrArg ((gemProjection (fun j => d j - t) i).app _) hp) =
      (A.map (d i) (freeGen d i)) hi

/-- Realization on all three tests by one coordinate map. -/
structure RealizesAt (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t) (k : ℕ) (v : (freeOn d).grade k)
    (q : gem (fun i => d i - t) ⟶ EM (k - t)) : Prop extends Realizes d t k v q where
  low : k < t → q = emZero (k - t)
  value : ∀ hk : t ≤ k,
    pointRep x (p ≫ q) ((congrArg (q.app _) hp).trans point) = (A.map k v) hk

end HigherToposTheory.WielandTower
