module

import HigherToposTheory

open CategoryTheory Limits MonoidalCategory
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

noncomputable section

variable {S T : SSet.{u}} {A B : MarkedSSetOver S} {A' B' : MarkedSSetOver T}

example : List Lean.Name := [``cartesian_pushoutProduct]

-- The span starts at the common corner and its two coprojections land in the same slice object.
example (f : A ⟶ B) (g : A' ⟶ B') :
    IsPushout ((exteriorProduct A').map f) (exteriorProductSecond A g)
      (exteriorPushoutProduct f g).inl (exteriorPushoutProduct f g).inr :=
  (exteriorPushoutProduct f g).isPushout

-- These equations name the actual products of the input maps into the corrected target.
example (f : A ⟶ B) (g : A' ⟶ B') :
    (exteriorPushoutProduct f g).inl ≫ (exteriorPushoutProduct f g).ι = exteriorProductSecond B g ∧
      (exteriorPushoutProduct f g).inr ≫ (exteriorPushoutProduct f g).ι =
        (exteriorProduct B').map f :=
  ⟨(exteriorPushoutProduct f g).inl_ι, (exteriorPushoutProduct f g).inr_ι⟩

-- The comparison retains the literal underlying marked coprojections and arrow.
example (f : A ⟶ B) (g : A' ⟶ B') :
    (exteriorPushoutProductForget f g).inl = (exteriorPushoutProduct f g).inl.left ∧
      (exteriorPushoutProductForget f g).inr = (exteriorPushoutProduct f g).inr.left ∧
      (exteriorPushoutProductForget f g).ι = (exteriorPushoutProduct f g).ι.left :=
  ⟨rfl, rfl, rfl⟩

-- A root caller can restrict a naturally marked Cartesian fibration over the product of
-- two positive-dimensional simplices along the pushout-product itself.
example {X Y : MarkedSSetOver (Δ[2] : SSet.{u})}
    {X' Y' : MarkedSSetOver (Δ[1] : SSet.{u})}
    (f : X ⟶ Y) (g : X' ⟶ Y') (hf : cofibrations f.left) (hg : cofibrations g.left)
    (he : IsCartesianEquivalence g) {Z : SSet.{u}} (p : Z ⟶ (Δ[2] ⊗ Δ[1] : SSet.{u}))
    (hp : IsCartesianFibration p) :
    HasSimplicialHomotopyInverse
      (sharpMapOverPrecomp (exteriorPushoutProduct f g).ι
        (MarkedSSetOver.mk (natural p hp) p)) :=
  (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1
    ((cartesian_pushoutProduct f g hf hg).2 (Or.inr he)) p hp
