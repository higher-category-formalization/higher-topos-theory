module

public import HigherToposTheory.Chapter7.WielandTetraBits
public import HigherToposTheory.Chapter7.WielandFundamentalSquare
public import HigherToposTheory.Chapter7.WielandPrimitiveLift

/-!
# Suspension of the degree-three square

For HTT Warning 7.2.2.31, stability sends the first square of the degree-two
fundamental class to the top square of the degree-one fundamental class.
This lets the degree-one calculation detect the degree-three class.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "sq" => pointSqLinear (z 2) 1 2 (pointRep (z 2) (𝟙 (EM 2)) rfl)

/-- The first square suspends to the cup square in degree two. -/
theorem three_square_suspends : unarySuspension 1 2 sq = fundamentalSquare 1 := by
  have h := unarySuspension_square (n := 1) (k := 1)
    (pointRep (z 2) (𝟙 (EM 2)) rfl) 1
  rw [unarySuspension_fundamental] at h
  exact h

/-- The degree-three class is a single square word. -/
theorem three_square_span : UnarySquareSpan 2 3 sq :=
  .square 1 .fundamental

/-- The degree-three square belongs to the generated unary classes. -/
theorem three_square_generated : UnaryGenerated 2 3 sq :=
  three_square_span.generated

/-- The degree-three square is primitive under addition on the source. -/
theorem three_square_primitive : UnaryPrimitive sq :=
  three_square_span.primitive

end HigherToposTheory.WielandTower
