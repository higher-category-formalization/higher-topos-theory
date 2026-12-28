module

public import HigherToposTheory.Chapter7.WielandExchangeBase
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Normalizing the exchange homotopy

The section and projection defining the normalized chain map also transport
the ordinary chain homotopy. Naturality of the section lets left translations
pass through the first step of this construction.
-/

@[expose] public section
open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange
noncomputable section

/-- Restrict the ordinary chain homotopy along the normalization section
and project its values onto normalized chains. -/
def norm {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    _root_.Homotopy (normalizedChainComplexMap f R) (normalizedChainComplexMap g R) :=
  ((H.chainComplexMap R).compRight (Y.toNormalizedChainComplex R)).compLeft
    (X.fromNormalizedChainComplex R)

/-- The normalization section commutes with every simplicial endomorphism
of the homogeneous nerve, in particular with left translation. -/
theorem section_nat (f : E S ⟶ E S) :
    N f ≫ (E S).fromNormalizedChainComplex R =
      (E S).fromNormalizedChainComplex R ≫ chainComplexMap f R := by
  rw [← cancel_epi ((E S).toNormalizedChainComplex R), N,
    toNormalizedChainComplex_normalizedChainComplexMap_assoc,
    toNormalizedChainComplex_fromNormalizedChainComplex, ← Category.assoc,
    toNormalizedChainComplex_fromNormalizedChainComplex, chainComplexMap_PInfty]

end
end HigherToposTheory.WielandTower.Exchange
