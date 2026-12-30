module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarBoundary
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
public import HigherToposTheory.Chapter3.MarkedPresheafBarScalarCofibrations
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarBoundary
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

variable {X Y : MarkedSimplicialPresheafDiagram B} (π : X ⟶ Y) (f : markedFatBar F ⟶ Y)

/-- Coherent lifts on the actual sharp cells below a fixed horizontal
degree, including both restriction and the original target equation. -/
private structure FatBarPartialLift (n : ℕ) where
  cell (q : SemiSimplexCategory) (hq : q.len < n) : fatBarScalarCell F q q ⟶ X
  condition {p q : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < n) (hq : q.len < n) :
    fatBarHorizontal F k p ≫ cell p hp = fatBarWeightMap F k q ≫ cell q hq
  fac (q : SemiSimplexCategory) (hq : q.len < n) :
    cell q hq ≫ π = fatBarScalarCellInclusion F q ≫ f

private def fatBarBoundaryFamily {n : ℕ} (P : FatBarPartialLift F π f n)
    {q : SemiSimplexCategory} (hq : q.len = n) :
    ProperFaceFamily q (markedSharpDiagramEnd (fatBarDegree F q) X) := by
  intro p hp k
  let E := markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter p)
  have a : markedScalarDiagram (sharp.obj (fatBarParameter p)) (fatBarDegree F q) ⟶ X :=
    fatBarHorizontal F k p ≫ P.cell p (hp.trans_eq hq)
  exact E.symm a

private theorem fatBarBoundaryFamily_compatible {n : ℕ} (P : FatBarPartialLift F π f n)
    {q : SemiSimplexCategory} (hq : q.len = n) :
    ProperFaceCompatible (fatBarBoundaryFamily F π f P hq) := by
  intro p r hp hr i j
  apply (markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter p)).injective
  rw [markedSharpEndFamilies_parameter]
  change markedScalarDiagramMapParameter (fatBarDegree F q) (sharp.map (fatBarFaceOperator i)) ≫
      (markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter r))
        ((markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter r)).symm
          (fatBarHorizontal F j r ≫ P.cell r (hr.trans_eq hq))) =
    (markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter p))
      ((markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter p)).symm
        (fatBarHorizontal F (i ≫ j) p ≫ P.cell p (hp.trans_eq hq)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change fatBarWeightMap F i q ≫ fatBarHorizontal F j r ≫ P.cell r (hr.trans_eq hq) =
    fatBarHorizontal F (i ≫ j) p ≫ P.cell p (hp.trans_eq hq)
  rw [← Category.assoc, ← fatBarWeightMap_comm F i j, Category.assoc,
    ← P.condition i (hp.trans_eq hq) (hr.trans_eq hq), ← Category.assoc, ← fatBarHorizontal_comp]

private abbrev fatBarBoundaryScalar (q : SemiSimplexCategory) : MarkedSimplicialPresheafDiagram B :=
  markedScalarDiagram (sharp.obj (∂Δ[q.len] : SSet.{u})) (fatBarDegree F q)

private def fatBarBoundaryLift {n : ℕ} (P : FatBarPartialLift F π f n)
    {q : SemiSimplexCategory} (hq : q.len = n) : fatBarBoundaryScalar F q ⟶ X :=
  markedSharpEndFamilies (fatBarDegree F q) X (∂Δ[q.len] : SSet.{u})
    (fatBarBoundaryDesc (fatBarBoundaryFamily F π f P hq)
      (fatBarBoundaryFamily_compatible F π f P hq))

private abbrev fatBarBoundaryFaceMap {p q : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < q.len) :
    fatBarScalarCell F p q ⟶ fatBarBoundaryScalar F q :=
  markedScalarDiagramMapParameter (fatBarDegree F q) (sharp.map (fatBarBoundaryFace k hp))

variable {q : SemiSimplexCategory}

private theorem fatBarBoundaryLift_face {n : ℕ} (P : FatBarPartialLift F π f n)
    (hq : q.len = n) {p : SemiSimplexCategory} (k : p ⟶ q) (hp : p.len < q.len) :
    fatBarBoundaryFaceMap F k hp ≫ fatBarBoundaryLift F π f P hq =
      fatBarHorizontal F k p ≫ P.cell p (hp.trans_eq hq) := by
  change markedScalarDiagramMapParameter (fatBarDegree F q) (sharp.map (fatBarBoundaryFace k hp)) ≫
    markedSharpEndFamilies (fatBarDegree F q) X _ (fatBarBoundaryDesc _ _) = _
  rw [← markedSharpEndFamilies_parameter, fatBarBoundaryDesc_face]
  exact (markedSharpEndFamilies (fatBarDegree F q) X (fatBarParameter p)).apply_symm_apply _

private def fatBarBoundaryInclusion (q : SemiSimplexCategory) :
    fatBarBoundaryScalar F q ⟶ fatBarScalarCell F q q :=
  markedScalarDiagramMapParameter (fatBarDegree F q) (sharp.map (∂Δ[q.len]).ι)

private theorem fatBarBoundaryFaceMap_inclusion {p : SemiSimplexCategory} (k : p ⟶ q)
    (hp : p.len < q.len) :
    fatBarBoundaryFaceMap F k hp ≫ fatBarBoundaryInclusion F q = fatBarWeightMap F k q := by
  let G := fatBarDegree F q
  let a := fatBarBoundaryFace k hp
  let j := (∂Δ[q.len]).ι
  change markedScalarDiagramMapParameter G (sharp.map a) ≫ markedScalarDiagramMapParameter G (sharp.map j) =
    markedScalarDiagramMapParameter G (sharp.map (fatBarFaceOperator k))
  rw [← markedScalarDiagramMapParameter_comp, ← sharp.map_comp]
  rfl

private theorem fatBarBoundaryScalar_hom_ext {W : MarkedSimplicialPresheafDiagram B} {g h : fatBarBoundaryScalar F q ⟶ W}
    (H : ∀ (p : SemiSimplexCategory) (hp : p.len < q.len) (k : p ⟶ q),
      fatBarBoundaryFaceMap F k hp ≫ g = fatBarBoundaryFaceMap F k hp ≫ h) :
    g = h := by
  let E := markedSharpEndFamilies (fatBarDegree F q) W (∂Δ[q.len] : SSet.{u})
  apply E.symm.injective
  apply fatBarBoundary_hom_ext
  intro p hp k
  let a := fatBarBoundaryFace k hp
  change a ≫ (markedSharpEndFamilies (fatBarDegree F q) W _).symm g =
    a ≫ (markedSharpEndFamilies (fatBarDegree F q) W _).symm h
  rw [markedSharpEndFamilies_symm_parameter, markedSharpEndFamilies_symm_parameter]
  exact congrArg ((markedSharpEndFamilies (fatBarDegree F q) W (fatBarParameter p)).symm) (H p hp k)

private theorem fatBarBoundaryLift_over {n : ℕ} (P : FatBarPartialLift F π f n)
    (hq : q.len = n) :
    fatBarBoundaryLift F π f P hq ≫ π =
      fatBarBoundaryInclusion F q ≫ fatBarScalarCellInclusion F q ≫ f := by
  apply fatBarBoundaryScalar_hom_ext F
  intro p hp k
  rw [← Category.assoc (fatBarBoundaryFaceMap F k hp), ← Category.assoc (fatBarBoundaryFaceMap F k hp),
    fatBarBoundaryLift_face, fatBarBoundaryFaceMap_inclusion, Category.assoc, P.fac,
    ← Category.assoc, fatBarScalarCellInclusion_dinatural, Category.assoc]

private def fatBarNextCell {n : ℕ} (P : FatBarPartialLift F π f n)
    (hq : q.len = n) (hπ : projectiveTrivialFibrations B π) :
    {a : fatBarScalarCell F q q ⟶ X // fatBarBoundaryInclusion F q ≫ a = fatBarBoundaryLift F π f P hq ∧
        a ≫ π = fatBarScalarCellInclusion F q ≫ f} := by
  let s : CommSq (fatBarBoundaryLift F π f P hq) (fatBarBoundaryInclusion F q) π
      (fatBarScalarCellInclusion F q ≫ f) :=
    ⟨(fatBarBoundaryLift_over F π f P hq).trans ((Category.assoc _ _ _).symm)⟩
  let hcof : projectiveCofibrations B (fatBarBoundaryInclusion F q) :=
    projectiveCofibrations_markedScalarHorizontalMap F q.len (∂Δ[q.len]).ι
  let l := ((hcof π hπ).sq_hasLift s).exists_lift.some
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
