module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
public import HigherToposTheory.Chapter3.MarkedPresheafBarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
import all HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F G : MarkedSimplicialPresheafDiagram D) (n : ℕ)

/-- Evaluation of original restriction at its marked value. -/
def markedBarRestrictionValueIso (b : B) :
    ((restrict i).obj G).value b ≅ G.value (i.obj b) :=
  (restrictionValueNatIso i b).app G

private abbrev restrictionEndProjection (b : Fin (n + 1) → B) :
    markedBarEndDegree F G n ⟶
      ((markedBarChain ((restrict i).obj F) n b).sharpMap (((restrict i).obj G).value (b 0)) :
        SSet.{u}) :=
  Pi.π (fun c ↦ ((markedBarChain F n c).sharpMap (G.value (c 0)) : SSet.{u})) (i.obj ∘ b) ≫
    precomp (markedBarChainRestriction i F n b) (G.value (i.obj (b 0))) ≫
      post (markedBarChain ((restrict i).obj F) n b) (markedBarRestrictionValueIso i G (b 0)).inv

/-- In each degree, the map on the actual sharp end for label restriction
uses the prescribed comparison of marked chains and the original value map. -/
def markedBarEndRestriction :
    markedBarEndDegree F G n ⟶ markedBarEndDegree ((restrict i).obj F) ((restrict i).obj G) n :=
  Pi.lift (fun b ↦ restrictionEndProjection i F G n b)

/-- The map on each end degree is the literal restriction and reindexing of
all its sharp families, including nonconstant simplicial parameters. -/
theorem markedBarEndRestriction_families {K : SSet.{u}} (a : K ⟶ markedBarEndDegree F G n)
    (b : Fin (n + 1) → B) :
    markedBarEndDegreeFamilies ((restrict i).obj F) ((restrict i).obj G) n K
        (a ≫ markedBarEndRestriction i F G n) b =
      MarkedSSet.sharp.obj K ◁ markedBarChainRestriction i F n b ≫
        markedBarEndDegreeFamilies F G n K a (i.obj ∘ b) ≫
          (markedBarRestrictionValueIso i G (b 0)).inv := by
  let X (c : Fin (n + 1) → B) : SSet.{u} :=
    (markedBarChain ((restrict i).obj F) n c).sharpMap (((restrict i).obj G).value (c 0))
  let π := Pi.π X b
  let π₀ := Pi.π (fun c ↦ ((markedBarChain F n c).sharpMap (G.value (c 0)) : SSet.{u})) (i.obj ∘ b)
  let p := markedBarChainRestriction i F n b
  let q := (markedBarRestrictionValueIso i G (b 0)).inv
  let A := markedBarChain ((restrict i).obj F) n b
  let A₀ := markedBarChain F n (i.obj ∘ b)
  let Z := ((restrict i).obj G).value (b 0)
  let Z₀ := G.value (i.obj (b 0))
  change sharpFamily K A Z ((a ≫ markedBarEndRestriction i F G n) ≫ π) =
    MarkedSSet.sharp.obj K ◁ p ≫ sharpFamily K A₀ Z₀ (a ≫ π₀) ≫ q
  have h : markedBarEndRestriction i F G n ≫ π =
      π₀ ≫ precomp p Z₀ ≫ post A q :=
    Pi.lift_comp_π (fun b ↦ restrictionEndProjection i F G n b) b
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, sharpFamily_post, sharpFamily_pre,
    Category.assoc]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
