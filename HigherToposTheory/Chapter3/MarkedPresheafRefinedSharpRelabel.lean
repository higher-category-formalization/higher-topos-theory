module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
public import HigherToposTheory.Chapter3.MarkedPresheafStrictSharpRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F G : MarkedSimplicialPresheafDiagram D)
  {P : MarkedSimplicialPresheafDiagram A} {Q : MarkedSimplicialPresheafDiagram B}

private theorem refinedBarRestriction_triangle
    (a : smallBar i j F ⟶ P) (b : largeBar i F ⟶ Q) (c : (extend j).obj P ⟶ Q)
    (h : extendedBarInclusion i j F ≫ b = (extend j).map a ≫ c) :
    relativeExtendedFatRestrictionComparison i j F ≫ (restrict j).map b =
      a ≫ (extendAdjunction j).homEquiv _ _ c := by
  let adj := extendAdjunction j
  let e := extendedBarInclusion i j F
  let t := relativeExtendedFatRestrictionComparison i j F
  have he : adj.homEquiv _ _ e = t := (adj.homEquiv _ _).apply_symm_apply _
  calc
    _ = adj.homEquiv _ _ (e ≫ b) :=
      ((adj.homEquiv_naturality_right e b).trans (congrArg (· ≫ (restrict j).map b) he)).symm
    _ = adj.homEquiv _ _ ((extend j).map a ≫ c) := congrArg (adj.homEquiv _ _) h
    _ = _ := adj.homEquiv_naturality_left a c

/-- The map of sharp ends given by a compatible morphism between two
fibrant-cofibrant replacements of the original marked resolutions. -/
private def refinedSharpRelabel (c : P ⟶ (restrict j).obj Q) :
    markedSharpDiagramEnd Q (largeLabel i G) ⟶ markedSharpDiagramEnd P (smallLabel i j G) :=
  markedSharpDiagramEndRestriction j Q (largeLabel i G) ≫
    markedSharpEndPrecomp c ((restrict j).obj (largeLabel i G)) ≫
    markedSharpEndPostcomp P ((markedRestrictionCompositionIso i j).inv.app G)

private theorem refinedSharpRelabel_family (c : P ⟶ (restrict j).obj Q)
    {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd Q (largeLabel i G)) :
    markedSharpEndFamilies P (smallLabel i j G) K (t ≫ refinedSharpRelabel i j G c) =
      markedScalarMap (sharp.obj K) c ≫
      (markedScalarRestrictIso j (sharp.obj K) Q).hom ≫
      (restrict j).map (markedSharpEndFamilies Q (largeLabel i G) K t) ≫
      (markedRestrictionCompositionIso i j).inv.app G := by
  let S := restrict j
  let β := markedSharpDiagramEndRestriction j Q (largeLabel i G)
  let γ := markedSharpEndPrecomp c (S.obj (largeLabel i G))
  let r := (markedRestrictionCompositionIso i j).inv.app G
  let δ := markedSharpEndPostcomp P r
  change markedSharpEndFamilies P (smallLabel i j G) K (t ≫ β ≫ γ ≫ δ) = _
  rw [← Category.assoc t β, ← Category.assoc (t ≫ β) γ, markedSharpEndFamilies_postcomp,
    markedSharpEndFamilies_precomp, markedStrictSharpRestriction_family]
  let e := (markedScalarRestrictIso j (sharp.obj K) Q).hom
  let v := S.map (markedSharpEndFamilies Q (largeLabel i G) K t)
  exact (Category.assoc (markedScalarMap (sharp.obj K) c) (e ≫ v) r).trans
    (congrArg (markedScalarMap (sharp.obj K) c ≫ ·) (Category.assoc e v r))

/-- The original fat-bar restriction square agrees with the refined square
on every sharply parametrized family. -/
private theorem refinedSharpRelabel_fatBar (a : smallBar i j F ⟶ P) (b : largeBar i F ⟶ Q)
    (c : P ⟶ (restrict j).obj Q)
    (h : relativeExtendedFatRestrictionComparison i j F ≫ (restrict j).map b = a ≫ c) :
    markedSharpEndPrecomp b (largeLabel i G) ≫ markedRestrictedFatSharpEndRelabel i j F G =
      refinedSharpRelabel i j G c ≫ markedSharpEndPrecomp a (smallLabel i j G) := by
  let Y := largeLabel i G
  let Z := smallLabel i j G
  let K := markedSharpDiagramEnd Q Y
  let W := sharp.obj K
  let S := restrict j
  let β := relativeExtendedFatRestrictionComparison i j F
  let s := (markedScalarRestrictIso j W (largeBar i F)).hom
  let t := (markedScalarRestrictIso j W Q).hom
  let d := (markedRestrictionCompositionIso i j).inv.app G
  let f := markedSharpEndFamilies Q Y K (𝟙 K)
  let l := markedSharpEndPrecomp b Y
  let r := markedRestrictedFatSharpEndRelabel i j F G
  let m := refinedSharpRelabel i j G c
  let n := markedSharpEndPrecomp a Z
  let E := markedSharpEndFamilies (smallBar i j F) Z K
  have hl : markedSharpEndFamilies (largeBar i F) Y K l = markedScalarMap W b ≫ f := by
    simpa only [Category.id_comp] using markedSharpEndFamilies_precomp b Y (𝟙 K)
  have hr : markedSharpEndFamilies P Z K m =
      markedScalarMap W c ≫ t ≫ S.map f ≫ d := by
    simpa only [Category.id_comp] using refinedSharpRelabel_family i j G c (𝟙 K)
  have hn : E (m ≫ n) = markedScalarMap W a ≫ markedSharpEndFamilies P Z K m :=
    markedSharpEndFamilies_precomp a Z m
  have hnat : s ≫ S.map (markedScalarMap W b) = markedScalarMap W (S.map b) ≫ t :=
    (markedScalarRestrictIso_hom_natural j W (largeBar i F) b).symm
  have hc : markedScalarMap W β ≫ markedScalarMap W (S.map b) =
      markedScalarMap W a ≫ markedScalarMap W c :=
    (markedScalarMap_comp W β (S.map b)).symm.trans
      ((congrArg (markedScalarMap W) h).trans (markedScalarMap_comp W a c))
  apply E.injective
  change E (l ≫ r) = E (m ≫ n)
  rw [markedRestrictedFatSharpEndRelabel_family, hl, hn, hr]
  let v := S.map f ≫ d
  let x := markedScalarMap W β
  let y := S.map (markedScalarMap W b)
  let w := markedScalarMap W (S.map b)
  have hh : S.map (markedScalarMap W b ≫ f) ≫ d = y ≫ v :=
    (congrArg (· ≫ d) (S.map_comp _ _)).trans (Category.assoc _ _ _)
  change x ≫ s ≫ S.map (markedScalarMap W b ≫ f) ≫ d =
    markedScalarMap W a ≫ markedScalarMap W c ≫ t ≫ v
  calc
    _ = x ≫ (s ≫ y) ≫ v :=
      congrArg (x ≫ ·) ((congrArg (s ≫ ·) hh).trans (Category.assoc s y v).symm)
    _ = x ≫ (w ≫ t) ≫ v := congrArg (fun m ↦ x ≫ m ≫ v) hnat
    _ = (x ≫ w) ≫ t ≫ v :=
      (congrArg (x ≫ ·) (Category.assoc w t v)).trans (Category.assoc x w (t ≫ v)).symm
    _ = _ := (congrArg (· ≫ t ≫ v) hc).trans (Category.assoc _ _ _)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
