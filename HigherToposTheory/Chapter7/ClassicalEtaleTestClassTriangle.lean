module

import all HigherToposTheory.Chapter7.ClassicalEtaleTestClassActions

/-! The original triangle on all morphisms of the truncated Kan homotopy category. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private def classicalOrdinaryClasses :
    classicalOnClasses X ≅ ordinaryOnClasses X :=
  NatIso.ofComponents (fun Y ↦ (classicalProOrdinaryIso X).app (underlyingTest Y)) (by
    intro Y Z a
    obtain ⟨f, rfl⟩ := testClass_representative a
    rw [(shapeClass_strict X f).1]
    exact (classicalProOrdinaryIso X).hom.naturality f)

private def classicalColimitClasses :
    classicalOnClasses X ≅ colimitOnClasses X :=
  NatIso.ofComponents (fun Y ↦ (classicalProColimitIso X).app (underlyingTest Y)) (by
    intro Y Z a
    obtain ⟨f, rfl⟩ := testClass_representative a
    rw [(shapeClass_strict X f).2.2]
    exact (classicalProColimitIso X).hom.naturality f)

private def ordinaryPostnikovClasses :
    ordinaryOnClasses X ≅ postnikovOnClasses X :=
  NatIso.ofComponents (fun Y ↦ (ordinaryPostnikovComponents X).app (underlyingTest Y)) (by
    intro Y Z a
    obtain ⟨f, rfl⟩ := testClass_representative a
    rw [(shapeClass_strict X f).1, (shapeClass_strict X f).2.1]
    exact (ordinaryPostnikovComponents X).hom.naturality f)

private def postnikovColimitClasses :
    postnikovOnClasses X ≅ colimitOnClasses X :=
  NatIso.ofComponents (fun Y ↦ (postnikovColimitIso X).app (underlyingTest Y)) (by
    intro Y Z a
    obtain ⟨f, rfl⟩ := testClass_representative a
    rw [(shapeClass_strict X f).2.1, (shapeClass_strict X f).2.2]
    exact (postnikovColimitIso X).hom.naturality f)

private def ordinaryColimitClasses :
    ordinaryOnClasses X ≅ colimitOnClasses X :=
  NatIso.ofComponents (fun Y ↦ (ordinaryColimitIso X).app (underlyingTest Y)) (by
    intro Y Z a
    obtain ⟨f, rfl⟩ := testClass_representative a
    rw [(shapeClass_strict X f).1, (shapeClass_strict X f).2.2]
    exact (ordinaryColimitIso X).hom.naturality f)

private theorem ordinaryClass_triangle :
    ordinaryPostnikovClasses X ≪≫ postnikovColimitClasses X = ordinaryColimitClasses X := by
  apply Iso.ext
  ext Y : 2
  exact NatTrans.congr_app (congrArg Iso.hom (ordinaryComponents_triangle X)) (underlyingTest Y)

private theorem classicalProClass_triangle :
    classicalOrdinaryClasses X ≪≫ ordinaryColimitClasses X = classicalColimitClasses X := by
  apply Iso.ext
  ext Y : 2
  exact NatTrans.congr_app (congrArg Iso.hom (classicalProOrdinary_triangle X)) (underlyingTest Y)

private theorem classicalProClass_postnikov :
    classicalOrdinaryClasses X ≪≫ ordinaryPostnikovClasses X ≪≫ postnikovColimitClasses X =
      classicalColimitClasses X := by
  rw [ordinaryClass_triangle, classicalProClass_triangle]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
