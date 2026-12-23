module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRealization
public import HigherToposTheory.Chapter3.MarkedPresheafScalarRelativeCell
import all HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRealization
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRelativeCell
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarBoundary
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}}

variable {Z W : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D} (j : Z ⟶ W) {X Y : MarkedSimplicialPresheafDiagram D} (π : X ⟶ Y)
  (V : SharpWeightedRealization W)
  (a : ∀ q, sharpFatScalarCell Z q q ⟶ X) (b : V.pt ⟶ Y)


private structure SharpWeightedRelativePartialLift {D : SmallSimplicialCategory.{u}}
    {Z W : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D} (j : Z ⟶ W)
    {X Y : MarkedSimplicialPresheafDiagram D} (π : X ⟶ Y) (V : SharpWeightedRealization W)
    (a : ∀ q, sharpFatScalarCell Z q q ⟶ X) (b : V.pt ⟶ Y) (n : ℕ) where
  cell (q : SemiSimplexCategory) (hq : q.len < n) : sharpFatScalarCell W q q ⟶ X
  condition {p q : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < n) (hq : q.len < n) :
    sharpFatHorizontal W k p ≫ cell p hp = sharpFatWeightMap W k q ≫ cell q hq
  source (q : SemiSimplexCategory) (hq : q.len < n) :
    sharpFatRelabel j q q ≫ cell q hq = a q
  target (q : SemiSimplexCategory) (hq : q.len < n) :
    cell q hq ≫ π = V.ι q ≫ b

private def sharpWeightedBoundaryFamily {n : ℕ} (P : SharpWeightedRelativePartialLift j π V a b n)
    {q : SemiSimplexCategory} (hq : q.len = n) :
    ProperFaceFamily q (markedSharpDiagramEnd (W.obj (op q)) X) := by
  intro p hp k
  let E := markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter p)
  exact E.symm (sharpFatHorizontal W k p ≫ P.cell p (hp.trans_eq hq))

private theorem sharpWeightedBoundaryFamily_compatible {n : ℕ}
    (P : SharpWeightedRelativePartialLift j π V a b n) {q : SemiSimplexCategory} (hq : q.len = n) :
    ProperFaceCompatible (sharpWeightedBoundaryFamily j π V a b P hq) := by
  intro p r hp hr i k
  apply (markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter p)).injective
  rw [markedSharpEndFamilies_parameter]
  change sharpFatWeightMap W i q ≫
      (markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter r))
        ((markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter r)).symm
          (sharpFatHorizontal W k r ≫ P.cell r (hr.trans_eq hq))) =
    (markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter p))
      ((markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter p)).symm
        (sharpFatHorizontal W (i ≫ k) p ≫ P.cell p (hp.trans_eq hq)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← Category.assoc]
  have c := sharpFatWeightMap_comm W i k
  rw [← c, Category.assoc,
    ← P.condition i (hp.trans_eq hq) (hr.trans_eq hq), ← Category.assoc, ← sharpFatHorizontal_comp]

private abbrev boundaryScalar (Z : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D) (q : SemiSimplexCategory) :=
  markedScalarDiagram (sharp.obj (∂Δ[q.len] : SSet.{u})) (Z.obj (op q))

private def sharpWeightedBoundaryLift {n : ℕ} (P : SharpWeightedRelativePartialLift j π V a b n)
    {q : SemiSimplexCategory} (hq : q.len = n) : boundaryScalar W q ⟶ X :=
  markedSharpEndFamilies (W.obj (op q)) X (∂Δ[q.len] : SSet.{u})
    (fatBarBoundaryDesc (sharpWeightedBoundaryFamily j π V a b P hq)
      (sharpWeightedBoundaryFamily_compatible j π V a b P hq))

private abbrev boundaryFaceMap (Z : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D) {p q : SemiSimplexCategory}
    (k : p ⟶ q) (hp : p.len < q.len) : sharpFatScalarCell Z p q ⟶ boundaryScalar Z q :=
  markedScalarDiagramMapParameter (Z.obj (op q)) (sharp.map (fatBarBoundaryFace k hp))

variable {q : SemiSimplexCategory}

private theorem sharpWeightedBoundaryLift_face {n : ℕ}
    (P : SharpWeightedRelativePartialLift j π V a b n)
    (hq : q.len = n) {p : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < q.len) :
    boundaryFaceMap W k hp ≫ sharpWeightedBoundaryLift j π V a b P hq =
      sharpFatHorizontal W k p ≫ P.cell p (hp.trans_eq hq) := by
  change markedScalarDiagramMapParameter (W.obj (op q)) (sharp.map (fatBarBoundaryFace k hp)) ≫
    markedSharpEndFamilies (W.obj (op q)) X _ (fatBarBoundaryDesc _ _) = _
  rw [← markedSharpEndFamilies_parameter, fatBarBoundaryDesc_face]
  exact (markedSharpEndFamilies (W.obj (op q)) X (fatBarParameter p)).apply_symm_apply _

private def boundaryInclusion (Z : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D) (q : SemiSimplexCategory) :
    boundaryScalar Z q ⟶ sharpFatScalarCell Z q q :=
  markedScalarDiagramMapParameter (Z.obj (op q)) (sharp.map (∂Δ[q.len]).ι)

private theorem boundaryFaceMap_inclusion (Z : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D)
    {p : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < q.len) :
    boundaryFaceMap Z k hp ≫ boundaryInclusion Z q = sharpFatWeightMap Z k q := by
  let Q := Z.obj (op q)
  let a := fatBarBoundaryFace k hp
  let t := (∂Δ[q.len]).ι
  change markedScalarDiagramMapParameter Q (sharp.map a) ≫ markedScalarDiagramMapParameter Q (sharp.map t) =
    markedScalarDiagramMapParameter Q (sharp.map (fatBarFaceOperator k))
  rw [← markedScalarDiagramMapParameter_comp, ← sharp.map_comp]
  rfl

private theorem sharpWeightedBoundary_hom_ext {Z : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D} {T : MarkedSimplicialPresheafDiagram D}
    {g h : boundaryScalar Z q ⟶ T}
    (H : ∀ (p : SemiSimplexCategory) (hp : p.len < q.len) (k : p ⟶ q),
      boundaryFaceMap Z k hp ≫ g = boundaryFaceMap Z k hp ≫ h) : g = h := by
  let E := markedSharpEndFamilies (Z.obj (op q)) T (∂Δ[q.len] : SSet.{u})
  apply E.symm.injective
  apply fatBarBoundary_hom_ext
  intro p hp k
  let a := fatBarBoundaryFace k hp
  change a ≫ (markedSharpEndFamilies (Z.obj (op q)) T _).symm g =
    a ≫ (markedSharpEndFamilies (Z.obj (op q)) T _).symm h
  rw [markedSharpEndFamilies_symm_parameter, markedSharpEndFamilies_symm_parameter]
  exact congrArg ((markedSharpEndFamilies (Z.obj (op q)) T (fatBarParameter p)).symm) (H p hp k)

private theorem sharpWeightedBoundaryLift_target {n : ℕ}
    (P : SharpWeightedRelativePartialLift j π V a b n) (hq : q.len = n) :
    sharpWeightedBoundaryLift j π V a b P hq ≫ π = boundaryInclusion W q ≫ V.ι q ≫ b := by
  apply sharpWeightedBoundary_hom_ext
  intro p hp k
  rw [← Category.assoc (boundaryFaceMap W k hp), ← Category.assoc (boundaryFaceMap W k hp),
    sharpWeightedBoundaryLift_face, boundaryFaceMap_inclusion, Category.assoc, P.target,
    ← Category.assoc, V.wedge, Category.assoc]

private abbrev boundaryRelabel (q : SemiSimplexCategory) : boundaryScalar Z q ⟶ boundaryScalar W q :=
  markedScalarMap (sharp.obj (∂Δ[q.len] : SSet.{u})) (j.app (op q))

private theorem boundaryFaceMap_relabel {p : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < q.len) :
    boundaryFaceMap Z k hp ≫ boundaryRelabel j q = sharpFatRelabel j p q ≫ boundaryFaceMap W k hp :=
  (markedScalarMap_comm _ (sharp.map (fatBarBoundaryFace k hp)) (j.app (op q))).symm

private theorem sharpWeightedBoundaryLift_source {n : ℕ}
    (P : SharpWeightedRelativePartialLift j π V a b n) (hq : q.len = n)
    (ha : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
      sharpFatHorizontal Z k p ≫ a p = sharpFatWeightMap Z k q ≫ a q) :
    boundaryRelabel j q ≫ sharpWeightedBoundaryLift j π V a b P hq =
      boundaryInclusion Z q ≫ a q := by
  apply sharpWeightedBoundary_hom_ext
  intro p hp k
  rw [← Category.assoc (boundaryFaceMap Z k hp), boundaryFaceMap_relabel,
    Category.assoc, sharpWeightedBoundaryLift_face, ← Category.assoc, ← sharpFatHorizontal_relabel,
    Category.assoc, P.source, ha k, ← boundaryFaceMap_inclusion Z k hp, Category.assoc]

private def sharpWeightedRelativeNextCell {n : ℕ} (P : SharpWeightedRelativePartialLift j π V a b n)
    (hq : q.len = n)
    (hj : projectiveCofibrations D (j.app (op q))) (hπ : projectiveTrivialFibrations D π)
    (ha : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
      sharpFatHorizontal Z k p ≫ a p = sharpFatWeightMap Z k q ≫ a q)
    (h : a q ≫ π = sharpFatRelabel j q q ≫ V.ι q ≫ b) :
    {l : sharpFatScalarCell W q q ⟶ X //
      sharpFatRelabel j q q ≫ l = a q ∧
      boundaryInclusion W q ≫ l = sharpWeightedBoundaryLift j π V a b P hq ∧
      l ≫ π = V.ι q ≫ b} :=
  markedScalarRelativeCellLift (sharp.map (∂Δ[q.len]).ι) ((cofibrations_iff _).2 inferInstance)
    (j.app (op q)) hj π hπ (a q) (sharpWeightedBoundaryLift j π V a b P hq) (V.ι q ≫ b)
    (sharpWeightedBoundaryLift_source j π V a b P hq ha).symm h
    (sharpWeightedBoundaryLift_target j π V a b P hq)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
