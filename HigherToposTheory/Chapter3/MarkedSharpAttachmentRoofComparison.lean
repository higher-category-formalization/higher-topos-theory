module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentSquareInvariance
public import HigherToposTheory.Chapter3.MarkedPresheafSharpAttachmentComparison
import all HigherToposTheory.Chapter3.MarkedPresheafSharpAttachmentComparison

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The four actual spaces and restriction maps of a sharp mapping square. -/
structure SharpMappingSquare where
  apex : SSet.{u}
  left : SSet.{u}
  right : SSet.{u}
  overlap : SSet.{u}
  fst : apex ⟶ left
  snd : apex ⟶ right
  leftRestrict : left ⟶ overlap
  rightRestrict : right ⟶ overlap
  comm : CommSq fst snd leftRestrict rightRestrict

namespace SharpMappingSquare

/-- Kan fibrancy of the four original sharp mapping spaces. -/
class ObjectwiseKan (S : SharpMappingSquare.{u}) : Prop where
  apex_kan : S.apex.KanComplex
  left_kan : S.left.KanComplex
  right_kan : S.right.KanComplex
  overlap_kan : S.overlap.KanComplex

attribute [instance] ObjectwiseKan.apex_kan ObjectwiseKan.left_kan
  ObjectwiseKan.right_kan ObjectwiseKan.overlap_kan

/-- The actual square is a homotopy pullback. -/
abbrev HomotopyCartesian (S : SharpMappingSquare.{u}) : Prop :=
  IsHomotopyCartesian S.fst S.snd S.leftRestrict S.rightRestrict

/-- A point-set comparison commuting on each original restriction. -/
structure Comparison (S T : SharpMappingSquare.{u}) where
  apex : S.apex ⟶ T.apex
  left : S.left ⟶ T.left
  right : S.right ⟶ T.right
  overlap : S.overlap ⟶ T.overlap
  fst_naturality : S.fst ≫ left = apex ≫ T.fst
  snd_naturality : S.snd ≫ right = apex ≫ T.snd
  left_naturality : left ≫ T.leftRestrict = S.leftRestrict ≫ overlap
  right_naturality : right ≫ T.rightRestrict = S.rightRestrict ≫ overlap

variable {S T : SharpMappingSquare.{u}}

/-- The three local sharp comparison maps are geometric weak equivalences. -/
structure Comparison.LocalEquivalences (q : Comparison S T) : Prop where
  left : simplicialGeometricWeakEquivalences q.left
  right : simplicialGeometricWeakEquivalences q.right
  overlap : simplicialGeometricWeakEquivalences q.overlap

/-- Geometric weak equivalence at all four vertices of a comparison. -/
structure Comparison.Equivalences (q : Comparison S T) extends q.LocalEquivalences where
  apex : simplicialGeometricWeakEquivalences q.apex

variable [S.ObjectwiseKan] [T.ObjectwiseKan]

theorem Comparison.Equivalences.homotopyCartesian_iff {q : Comparison S T} (h : q.Equivalences) :
    S.HomotopyCartesian ↔ T.HomotopyCartesian :=
  isHomotopyCartesian_iff_of_geometricSquare S.comm T.comm q.apex q.left q.right q.overlap
    q.fst_naturality q.snd_naturality q.left_naturality q.right_naturality
    h.left h.right h.overlap h.apex

/-- In the refined sharp attachment comparison, both of the outside
squares can be used with their literal restrictions. The two roofs
transfer their homotopy-pullback properties to the refined squares,
so three local comparisons imply the result at the refined apex. -/
theorem geometricWeakEquivalence_of_homotopyCartesian_roofs
    {F Q U X : SharpMappingSquare.{u}} [F.ObjectwiseKan] [Q.ObjectwiseKan]
    [U.ObjectwiseKan] [X.ObjectwiseKan]
    (d : Comparison Q F) (v : Comparison X U) (c : Comparison Q U)
    (hd : d.Equivalences) (hv : v.Equivalences) (hc : c.LocalEquivalences)
    (hF : F.HomotopyCartesian) (hX : X.HomotopyCartesian) :
    simplicialGeometricWeakEquivalences c.apex :=
  (geometricWeakEquivalence_sharpAttachmentApex Q.comm U.comm c.apex c.left c.right c.overlap
    c.fst_naturality c.snd_naturality c.left_naturality c.right_naturality
    hc.left hc.right hc.overlap (hv.homotopyCartesian_iff.1 hX)).1
    (hd.homotopyCartesian_iff.2 hF)

end SharpMappingSquare
end
end HigherToposTheory
