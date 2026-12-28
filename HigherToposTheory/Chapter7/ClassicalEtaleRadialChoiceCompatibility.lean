module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedPostnikovNaturality

/-! The exact effect of the prior pointwise choice on the coefficient square. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem stipulatedRadial_naturality_iff_transport
    {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (hn : ∀ a : (OriginalIndex X)ᵒᵖ,
      liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
          chartedPostnikovRadial X Z hz a =
        chartedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz) :
    let i := originalPostnikovToSource X Y hy ≪≫ (chartedPostnikovToSource X Y hy).symm
    let j := originalPostnikovToSource X Z hz ≪≫ (chartedPostnikovToSource X Z hz).symm
    (∀ a : (OriginalIndex X)ᵒᵖ,
      liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
          connectedPostnikovRadial X Z hz a =
        connectedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz) ↔
      postnikovWeakTestMap X f hy hz ≫ j.hom = i.hom ≫ postnikovWeakTestMap X f hy hz := by
  let i := originalPostnikovToSource X Y hy ≪≫ (chartedPostnikovToSource X Y hy).symm
  let j := originalPostnikovToSource X Z hz ≪≫ (chartedPostnikovToSource X Z hz).symm
  let p := postnikovWeakTestMap X f hy hz
  let r (a : (OriginalIndex X)ᵒᵖ) := connectedPostnikovRadial X Y hy a
  let s (a : (OriginalIndex X)ᵒᵖ) := connectedPostnikovRadial X Z hz a
  let t (a : (OriginalIndex X)ᵒᵖ) :=
    liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a)
  have h (a : (OriginalIndex X)ᵒᵖ) : t a ≫ s a ≫ j.hom = r a ≫ i.hom ≫ p := by
    rw [chartedPostnikovRadial_transport, ← Category.assoc (r a), chartedPostnikovRadial_transport]
    exact hn a
  constructor
  · intro h'
    apply (cancel_epi (connectedEtaleColimitIsoPostnikov X Y hy).hom).1
    apply (isColimitOfPreserves liftTestTypes
      (colimit.isColimit (connectedEtaleRepresentedTests X Y))).hom_ext
    intro a
    change liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _ =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _
    rw [← Category.assoc, ← Category.assoc]
    change r a ≫ p ≫ j.hom = r a ≫ i.hom ≫ p
    rw [← Category.assoc, ← h' a, Category.assoc]
    exact h a
  · intro h' a
    apply (cancel_mono j.hom).1
    change (t a ≫ s a) ≫ j.hom = (r a ≫ p) ≫ j.hom
    change p ≫ j.hom = i.hom ≫ p at h'
    calc
      _ = t a ≫ s a ≫ j.hom := Category.assoc _ _ _
      _ = r a ≫ i.hom ≫ p := h a
      _ = r a ≫ p ≫ j.hom := congrArg (r a ≫ ·) h'.symm
      _ = _ := (Category.assoc _ _ _).symm

private theorem stipulatedPostnikov_naturality_iff_transport
    {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    let i := originalPostnikovToSource X Y hy ≪≫ (chartedPostnikovToSource X Y hy).symm
    let j := originalPostnikovToSource X Z hz ≪≫ (chartedPostnikovToSource X Z hz).symm
    (liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
        (actualClassicalColimitIsoPostnikov X Z hz).hom =
      (actualClassicalColimitIsoPostnikov X Y hy).hom ≫ postnikovWeakTestMap X f hy hz) ↔
      postnikovWeakTestMap X f hy hz ≫ j.hom = i.hom ≫ postnikovWeakTestMap X f hy hz :=
  (actualPostnikov_naturality_iff_radial X f hy hz).trans
    (stipulatedRadial_naturality_iff_transport X f hy hz (chartedPostnikovRadial_natural X f hy hz))

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
