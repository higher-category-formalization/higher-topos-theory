module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentRightBridge
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightHigherBoundary

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open SSet

namespace HigherToposTheory.AdjointFunctorCategories

universe u

theorem rightFamilyBoundary_all {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (n : ℕ) : RightFamilyBoundary (C := C) (D := D) n :=
  rightFamilyBoundary_of_shell n (leftAnodyneExtensions_rightTwistedBoundaryToShell (n+1))


end HigherToposTheory.AdjointFunctorCategories
