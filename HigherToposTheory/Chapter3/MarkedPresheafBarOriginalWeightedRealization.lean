module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRealization
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRealization
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatComparison
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3072

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)

private abbrev G := (restrict i).obj F
private abbrev L := extend i

local instance (C' : SmallSimplicialCategory.{u}) :
    HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram C') :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

/-- The original left extended horizontal bar restricted to injective
simplex operators. -/
def sharpRelativeBarDegrees :=
  SemiSimplexCategory.toSimplexCategory.op ⋙ markedBarSimplicialDiagram (G i F) ⋙ extend i

private theorem extendedCellIso_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    (L i).map (((markedFatBarBifunctor (G i F)).map k.op).app r) ≫
      (markedExtendedFatDiagramCellIso i F r p).hom =
    (markedExtendedFatDiagramCellIso i F r q).hom ≫ sharpFatHorizontal (sharpRelativeBarDegrees i F) k r := by
  let K := L i
  let m := ((markedBarSimplicialDiagram (G i F)).map (SemiSimplexCategory.toSimplexCategory.map k).op)
  let τ := markedScalarExtend i (cellWeight r)
  let s := (markedFatBarBifunctor (G i F)).map k.op
  let a := fatBarScalarCellIso (G i F) r q
  let b := fatBarScalarCellIso (G i F) r p
  have h := fatBarScalarCellIso_hom_horizontal (G i F) k r
  have hτ : K.map (markedScalarMap (cellWeight r) m) ≫ τ.app _ =
      τ.app _ ≫ markedScalarMap (cellWeight r) (K.map m) := τ.naturality m
  rw [markedExtendedFatDiagramCellIso_hom, markedExtendedFatDiagramCellIso_hom]
  change K.map (s.app r) ≫ K.map b.hom ≫ τ.app _ = (K.map a.hom ≫ τ.app _) ≫
    markedScalarMap (cellWeight r) (K.map m)
  rw [← Category.assoc, ← K.map_comp, h, K.map_comp, Category.assoc, Category.assoc]
  exact congrArg (K.map a.hom ≫ ·) hτ

private theorem extendedCellIso_weight {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    (L i).map (((markedFatBarBifunctor (G i F)).obj (op r)).map k) ≫
      (markedExtendedFatDiagramCellIso i F q r).hom =
    (markedExtendedFatDiagramCellIso i F p r).hom ≫ sharpFatWeightMap (sharpRelativeBarDegrees i F) k r := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let m := cellWeightMap k
  let N := (L i).obj (fatBarDegree (G i F) r)
  let c := markedScalarFunctorMapParameter m N
  have h : E.map c = m ▷ E.obj N := markedScalarDiagramMapParameter_component N m x
  change E.map ((L i).map (((markedFatBarBifunctor (G i F)).obj (op r)).map k) ≫
    (markedExtendedFatDiagramCellIso i F q r).hom) =
    E.map ((markedExtendedFatDiagramCellIso i F p r).hom ≫ c)
  rw [E.map_comp, E.map_comp, markedExtendedFatDiagramCellIso_evaluate,
    markedExtendedFatDiagramCellIso_evaluate, h]
  exact markedExtendedFatCellIso_weight i F x k r

private def extendedScalarCellInclusion (q : SemiSimplexCategory) :
    sharpFatScalarCell (sharpRelativeBarDegrees i F) q q ⟶ relativeExtendedFatBar i F :=
  (markedExtendedFatDiagramCellIso i F q q).inv ≫ (L i).map (markedFatBarCellInclusion (G i F) q)

private theorem extendedScalarCellInclusion_comp (q : SemiSimplexCategory) :
    (markedExtendedFatDiagramCellIso i F q q).hom ≫ extendedScalarCellInclusion i F q =
      (L i).map (markedFatBarCellInclusion (G i F) q) :=
  (markedExtendedFatDiagramCellIso i F q q).hom_inv_id_assoc _

private theorem extendedScalarCellInclusion_wedge {p q : SemiSimplexCategory} (k : p ⟶ q) :
    sharpFatHorizontal (sharpRelativeBarDegrees i F) k p ≫ extendedScalarCellInclusion i F p =
      sharpFatWeightMap (sharpRelativeBarDegrees i F) k q ≫ extendedScalarCellInclusion i F q := by
  let a := (markedExtendedFatDiagramCellIso i F p q).hom
  apply (cancel_epi a).1
  rw [← Category.assoc, ← Category.assoc, ← extendedCellIso_horizontal, ← extendedCellIso_weight,
    Category.assoc, Category.assoc, extendedScalarCellInclusion_comp, extendedScalarCellInclusion_comp,
    ← (L i).map_comp, ← (L i).map_comp]
  exact congrArg (L i).map (coend.condition (markedFatBarBifunctor (G i F)) k)

private theorem extendedScalarCellInclusion_desc_wedge
    {Y : MarkedSimplicialPresheafDiagram D}
    (f : ∀ q, sharpFatScalarCell (sharpRelativeBarDegrees i F) q q ⟶ Y)
    (hf : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
      sharpFatHorizontal (sharpRelativeBarDegrees i F) k p ≫ f p =
        sharpFatWeightMap (sharpRelativeBarDegrees i F) k q ≫ f q)
    {p q : SemiSimplexCategory} (k : p ⟶ q) :
    (L i).map (((markedFatBarBifunctor (G i F)).map k.op).app p) ≫
        (markedExtendedFatDiagramCellIso i F p p).hom ≫ f p =
      (L i).map (((markedFatBarBifunctor (G i F)).obj (op q)).map k) ≫
        (markedExtendedFatDiagramCellIso i F q q).hom ≫ f q := by
  rw [← Category.assoc, ← Category.assoc, extendedCellIso_horizontal, extendedCellIso_weight,
    Category.assoc, Category.assoc, hf k]

/-- The fat coend used in the original relative construction has the
sharp-weighted universal property on the original extended coefficients. -/
def relativeOriginalWeightedRealization :
    SharpWeightedRealization (sharpRelativeBarDegrees i F) where
  pt := relativeExtendedFatBar i F
  ι := extendedScalarCellInclusion i F
  wedge := extendedScalarCellInclusion_wedge i F
  desc f hf := markedFatBarMappedDesc (G i F) (extendAdjunction i)
    (fun q ↦ (markedExtendedFatDiagramCellIso i F q q).hom ≫ f q)
    (fun {_ _} k ↦ extendedScalarCellInclusion_desc_wedge i F f hf k)
  fac f hf q := by
    let e := markedExtendedFatDiagramCellIso i F q q
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, extendedScalarCellInclusion_comp, markedFatBarMappedDesc_ι]
  hom_ext h := by
    apply markedFatBarMapped_hom_ext (G i F) (extendAdjunction i)
    intro q
    rw [← extendedScalarCellInclusion_comp i F q, Category.assoc, Category.assoc, h q]

variable {A : SmallSimplicialCategory.{u}} (j : A ⟶ B)

def sharpRelativeBarDegreesRelabel : sharpRelativeBarDegrees (j ≫ i) F ⟶ sharpRelativeBarDegrees i F :=
  Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (markedExtendedBarDegreeRelabel i j F)

/-- The original extended fat relabel in the sharp-weighted presentation. -/
def relativeOriginalWeightedRelabel :
    (relativeOriginalWeightedRealization (j ≫ i) F).pt ⟶ (relativeOriginalWeightedRealization i F).pt := by
  exact relativeExtendedFatBarRelabel i j F

/-- On the original sharp charts the actual full relabel is the
original horizontal adjunction mate tensored with the sharp simplex. -/
theorem relativeOriginalWeightedRealization_relabel (q : SemiSimplexCategory) :
    (relativeOriginalWeightedRealization (j ≫ i) F).ι q ≫ relativeOriginalWeightedRelabel i F j =
      sharpFatRelabel (sharpRelativeBarDegreesRelabel i F j) q q ≫
        (relativeOriginalWeightedRealization i F).ι q := by
  let a := markedExtendedFatDiagramCellIso (j ≫ i) F q q
  let b := markedExtendedFatDiagramCellIso i F q q
  let c := relativeExtendedFatCellRelabel i j F q q
  let r := sharpFatRelabel (sharpRelativeBarDegreesRelabel i F j) q q
  have h : c ≫ b.hom = a.hom ≫ r := relativeExtendedFatDiagramCellRelabel_scalar i j F q q
  change extendedScalarCellInclusion (j ≫ i) F q ≫ relativeExtendedFatBarRelabel i j F =
    r ≫ extendedScalarCellInclusion i F q
  apply (cancel_epi a.hom).1
  rw [← Category.assoc, ← Category.assoc, extendedScalarCellInclusion_comp, ← h, Category.assoc,
    extendedScalarCellInclusion_comp]
  exact relativeExtendedFatBarRelabel_cell i j F q

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
