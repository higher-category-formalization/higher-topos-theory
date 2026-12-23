module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalSquare
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
public import HigherToposTheory.Chapter3.MarkedSharpSliceChosenSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

private abbrev Rdg (S : SSet.{u}) := MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

variable {A B T S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
  (s : IsPushout i j l r) (F G : Rdg S)

private abbrev leftRealizedBoundary :=
  realizedEdge_w i l (i ≫ l) rfl

private abbrev rightRealizedBoundary :=
  realizedEdge_w j r (i ≫ l) s.w.symm

private def originalSliceChosenPullback (a : A ⟶ S) (F : Rdg S) :
    ChosenSlicePullback (unstraightenedGlobal F) a :=
  ⟨unstraightenedLocal a F, (originalUnstraighteningProjection a F).left,
    isPullback_originalUnstraighteningProjection a F⟩

private def originalSliceChosenEdge {A₀ T₀ S₀ : SSet.{u}} (k : A₀ ⟶ T₀) (g : T₀ ⟶ S₀)
    (u : A₀ ⟶ S₀) (h : k ≫ g = u) (F : Rdg S₀) :
    ChosenSlicePullback.Edge k (originalSliceChosenPullback u F) (originalSliceChosenPullback g F) :=
  ⟨(originalLocalEdgeProjection k g u F h).left, isPullback_originalLocalEdgeProjection k g u F h,
    originalLocalEdgeProjection_comp k g u F h⟩

private abbrev originalSliceApexMap {T₀ S₀ : SSet.{u}} (g : T₀ ⟶ S₀)
    (F G : Rdg S₀) :
    (sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G) : SSet.{u}) ⟶
      (sharpMapOver (unstraightenedLocal g F) (unstraightenedLocal g G) : SSet.{u}) :=
  sharpMapOverRestriction (g := g) (isPullback_originalUnstraighteningProjection g F)
    (isPullback_originalUnstraighteningProjection g G)

private theorem originalSliceAttachment_cartesian (F G : Rdg S) [Mono i]
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) :
    IsHomotopyCartesian (originalSliceApexMap l F G) (originalSliceApexMap r F G)
      (originalLocalSliceEdge i l (i ≫ l) rfl F G) (originalLocalSliceEdge j r (i ≫ l) s.w.symm F G) :=
  isHomotopyCartesian_sharpMapOverChosenRestriction s
    (unstraightenedGlobal F) (unstraightenedGlobal G) hG
    (originalSliceChosenPullback (i ≫ l) F) (originalSliceChosenPullback (i ≫ l) G)
    (originalSliceChosenPullback l F) (originalSliceChosenPullback l G)
    (originalSliceChosenPullback r F) (originalSliceChosenPullback r G)
    (originalSliceChosenEdge i l (i ≫ l) rfl F) (originalSliceChosenEdge i l (i ≫ l) rfl G)
    (originalSliceChosenEdge j r (i ≫ l) s.w.symm F) (originalSliceChosenEdge j r (i ≫ l) s.w.symm G)

private def originalSliceAttachmentSquare (F G : Rdg S) [Mono i]
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) : SharpMappingSquare.{u} where
  apex := sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G)
  left := sharpMapOver (unstraightenedLocal l F) (unstraightenedLocal l G)
  right := sharpMapOver (unstraightenedLocal r F) (unstraightenedLocal r G)
  overlap := sharpMapOver (unstraightenedLocal (i ≫ l) F) (unstraightenedLocal (i ≫ l) G)
  fst := originalSliceApexMap l F G
  snd := originalSliceApexMap r F G
  leftRestrict := originalLocalSliceEdge i l (i ≫ l) rfl F G
  rightRestrict := originalLocalSliceEdge j r (i ≫ l) s.w.symm F G
  comm := (originalSliceAttachment_cartesian s F G hG).toCommSq

variable [ModelCategory (Rdg A)] [ModelCategory (Rdg T)]
  [ModelCategory (Rdg B)]

private abbrev RealizedSharpAttachmentRefinements (F G : Rdg S) :=
  SharpAttachmentRefinements (coherentRealization.map (i ≫ l))
    (leftRealizedBoundary (i := i) (l := l)) (rightRealizedBoundary s) F G

private abbrev leftRealizedSharpRefinedSlice (d : RealizedSharpAttachmentRefinements s F G) :=
  refinedSharpSliceRestriction i d.left.obj (realizedLocalDiagram l G)
    d.overlap.obj (realizedLocalDiagram (i ≫ l) G) d.leftEdge.connector
    ((sharpLabelTargetIso (coherentRealization.map l) (coherentRealization.map i)
      (coherentRealization.map (i ≫ l)) (leftRealizedBoundary (i := i) (l := l)) G).hom)

private abbrev rightRealizedSharpRefinedSlice (d : RealizedSharpAttachmentRefinements s F G) :=
  refinedSharpSliceRestriction j d.right.obj (realizedLocalDiagram r G)
    d.overlap.obj (realizedLocalDiagram (i ≫ l) G) d.rightEdge.connector
    ((sharpLabelTargetIso (coherentRealization.map r) (coherentRealization.map j)
      (coherentRealization.map (i ≫ l)) (rightRealizedBoundary s) G).hom)

private abbrev realizedSharpSliceRoofVertex {U : SSet.{u}} (a : U ⟶ S) (F G : Rdg S)
    [ModelCategory (Rdg U)] (d : MarkedFatFibrantResolution (realizedLocalDiagram a F)) :=
  sharpMapOverPrecomp ((markedUn (S := U)).map d.projection) (unstraightenedLocal a G)

private theorem leftRealizedSharpRefinedSlice_natural (d : RealizedSharpAttachmentRefinements s F G) :
    originalLocalSliceEdge i l (i ≫ l) rfl F G ≫ realizedSharpSliceRoofVertex (i ≫ l) F G d.overlap =
      realizedSharpSliceRoofVertex l F G d.left ≫ leftRealizedSharpRefinedSlice s F G d :=
  originalLocalSliceEdge_refinementRoof i l (i ≫ l) rfl F G d.overlap.projection d.left.projection
    d.leftEdge.connector d.leftEdge.projection_natural

private theorem rightRealizedSharpRefinedSlice_natural (d : RealizedSharpAttachmentRefinements s F G) :
    originalLocalSliceEdge j r (i ≫ l) s.w.symm F G ≫ realizedSharpSliceRoofVertex (i ≫ l) F G d.overlap =
      realizedSharpSliceRoofVertex r F G d.right ≫ rightRealizedSharpRefinedSlice s F G d :=
  originalLocalSliceEdge_refinementRoof j r (i ≫ l) s.w.symm F G d.overlap.projection d.right.projection
    d.rightEdge.connector d.rightEdge.projection_natural

/-- The refined sharp slice square has the original ambient apex.
Its local vertices are the unstraightenings of the actual chosen
projective marked refinements. -/
private def realizedSharpRefinedSliceSquare (F G : Rdg S) [Mono i] (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom)
    (d : RealizedSharpAttachmentRefinements s F G) : SharpMappingSquare.{u} where
  apex := sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G)
  left := sharpMapOver (unstraightenedGlobal d.left.obj) (unstraightenedLocal l G)
  right := sharpMapOver (unstraightenedGlobal d.right.obj) (unstraightenedLocal r G)
  overlap := sharpMapOver (unstraightenedGlobal d.overlap.obj) (unstraightenedLocal (i ≫ l) G)
  fst := originalSliceApexMap l F G ≫ realizedSharpSliceRoofVertex l F G d.left
  snd := originalSliceApexMap r F G ≫ realizedSharpSliceRoofVertex r F G d.right
  leftRestrict := leftRealizedSharpRefinedSlice s F G d
  rightRestrict := rightRealizedSharpRefinedSlice s F G d
  comm := ⟨by
    rw [Category.assoc, Category.assoc, ← leftRealizedSharpRefinedSlice_natural s F G d,
      ← rightRealizedSharpRefinedSlice_natural s F G d, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ realizedSharpSliceRoofVertex (i ≫ l) F G d.overlap)
      (originalSliceAttachment_cartesian s F G hG).w⟩

/-- The right-hand roof uses the exact original pullback restrictions
and the local maps coming from each original marked refinement. -/
private def realizedSharpAttachmentSliceRoof (F G : Rdg S) [Mono i] (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom)
    (d : RealizedSharpAttachmentRefinements s F G) :
    SharpMappingSquare.Comparison (originalSliceAttachmentSquare s F G hG)
      (realizedSharpRefinedSliceSquare s F G hG d) where
  apex := 𝟙 _
  left := realizedSharpSliceRoofVertex l F G d.left
  right := realizedSharpSliceRoofVertex r F G d.right
  overlap := realizedSharpSliceRoofVertex (i ≫ l) F G d.overlap
  fst_naturality := (Category.id_comp _).symm
  snd_naturality := (Category.id_comp _).symm
  left_naturality := (leftRealizedSharpRefinedSlice_natural s F G d).symm
  right_naturality := (rightRealizedSharpRefinedSlice_natural s F G d).symm

private theorem markedSharpEndPostcomp_identity
    {B : SmallSimplicialCategory.{u}}
    (F G : MarkedSimplicialPresheafDiagram B) :
    markedSharpEndPostcomp F (𝟙 G) = 𝟙 (markedSharpDiagramEnd F G) := by
  let K := markedSharpDiagramEnd F G
  apply (markedSharpEndFamilies F G K).injective
  change markedSharpEndFamilies F G K (𝟙 K ≫ markedSharpEndPostcomp F (𝟙 G)) =
    markedSharpEndFamilies F G K (𝟙 K)
  rw [markedSharpEndFamilies_postcomp, Category.comp_id]

private theorem sharpMapOverPostcomp_identity
    {B : SSet.{u}} (F G : MarkedSSetOver B) :
    sharpMapOverPostcomp F (𝟙 G) = 𝟙 (sharpMapOver F G : SSet.{u}) := by
  let K := (sharpMapOver F G : SSet.{u})
  let e := sharpMapOverEquiv K F G
  apply e.injective
  apply Subtype.ext
  have h := sharpMapOverEquiv_postcomp F (𝟙 G) (𝟙 K)
  change (e (𝟙 K ≫ sharpMapOverPostcomp F (𝟙 G))).val = (e (𝟙 K)).val ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h

private theorem originalSharpApexMap_natural {U S₀ : SSet.{u}}
    (a : U ⟶ S₀) (F G : Rdg S₀) (X : Rdg U)
    (b : X ⟶ realizedLocalDiagram a F) :
    sharpEndDirectRefinement (coherentRealization.map a) G b ≫
      coherentMarkedUnstraighteningOriginalSharpEnd X (realizedLocalDiagram a G) =
        coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
          originalSliceApexMap a F G ≫
            sharpMapOverPrecomp ((markedUn (S := U)).map b) (unstraightenedLocal a G) := by
  have h := originalSharpEnd_refinedRestriction a F G X (realizedLocalDiagram a G) b (𝟙 _)
  unfold refinedSharpEndRestriction refinedSharpSliceRestriction at h
  rw [markedSharpEndPostcomp_identity, Category.comp_id, (markedUn (S := U)).map_id,
    sharpMapOverPostcomp_identity, Category.comp_id] at h
  exact (Category.assoc _ _ _).trans h

/-- The original unstraightening comparisons form a strict map of
the exact refined sharp attachment squares. -/
private def realizedSharpAttachmentComparison (F G : Rdg S) [Mono i] (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom)
    (d : RealizedSharpAttachmentRefinements s F G) :
    SharpMappingSquare.Comparison
      (refinedSharpAttachmentOriginalSquare (coherentRealization.map (i ≫ l))
        (leftRealizedBoundary (i := i) (l := l)) (rightRealizedBoundary s) F G d)
      (realizedSharpRefinedSliceSquare s F G hG d) where
  apex := coherentMarkedUnstraighteningOriginalSharpEnd F G
  left := coherentMarkedUnstraighteningOriginalSharpEnd d.left.obj (realizedLocalDiagram l G)
  right := coherentMarkedUnstraighteningOriginalSharpEnd d.right.obj (realizedLocalDiagram r G)
  overlap := coherentMarkedUnstraighteningOriginalSharpEnd d.overlap.obj (realizedLocalDiagram (i ≫ l) G)
  fst_naturality := originalSharpApexMap_natural l F G d.left.obj d.left.projection
  snd_naturality := originalSharpApexMap_natural r F G d.right.obj d.right.projection
  left_naturality := (originalSharpEnd_realizedLabelEdge i l (i ≫ l) rfl G d.leftEdge.connector).symm
  right_naturality := (originalSharpEnd_realizedLabelEdge j r (i ≫ l) s.w.symm G d.rightEdge.connector).symm

end
end HigherToposTheory
