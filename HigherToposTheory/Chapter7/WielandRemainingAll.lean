module

public import HigherToposTheory.Chapter7.WielandExtractApplication
public import HigherToposTheory.Chapter7.WielandRemainingOrdinary
public import HigherToposTheory.Chapter7.WielandRemainingSymmetry
import HigherToposTheory.Chapter7.WielandFirstUniversal

/-!
# Adem relations on simplicial cocycle classes

The universal cochain primitive gives reflected row identities. Extracting
the entry of inner index b proves the relation on the universal class.
Pullback detects the ordinary relation and forgetting the point reflects
the pointed relation.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod WielandUnstableSquares

/-- Every higher test follows from the reflected rows of its universal class. -/
theorem universalAdem_higher (a b n : ℕ) (ha : 2 ≤ a) (hab : a < 2*b) (hn : b ≤ n) :
    UniversalAdem a b n :=
  Extract.adem_of_symmetry (ordinarySquares (EM n)) a b n (emGenerator n) hn hab
    (universal_symmetry a b n ha hab hn)

/-- The universal tests needed for all pointed square actions. -/
theorem remainingAdem : RemainingAdem :=
  remainingAdem_iff_two_le.mpr fun a b n ha hab _ hn => universalAdem_higher a b n ha hab hn

/-- Ordinary simplicial cocycle classes satisfy all mod-two Adem relations. -/
theorem ordinarySquares_adem (X : SSet.{0}) : (ordinarySquares X).Adem :=
  ordinary_of_remaining remainingAdem X

/-- The same relations hold on pointed classes, including degree zero. -/
theorem pointedSquares_adem {X : SSet.{0}} (x : X _⦋0⦌) : (pointedSquares x).Adem :=
  remainingAdem_iff_pointed.mp remainingAdem X x

end HigherToposTheory.WielandTower
