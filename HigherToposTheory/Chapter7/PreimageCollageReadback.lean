module

public import HigherToposTheory.Chapter7.PresheafInverseImageUnit
public import HigherToposTheory.Chapter7.SpaceRationalChartReadback
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter7.PointChartPullbackReadback
import all HigherToposTheory.Chapter7.SpaceRationalChartReadback

/-!
# The preimage collage cone of the rank-one image

The original image neighborhoods are the source vertices above the test open
in the preimage collage. Collapsing that cone to the opens of the source
recovers the actual direct-image readback cone, with every restriction leg.
-/

public section

open CategoryTheory Opposite SSet TopCat TopologicalSpace
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open MonotoneCollage

noncomputable section

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (K : Opens X)

private abbrev pl := SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{u, u + 1} p.hom)

private abbrev liftOpen (X : TopCat.{u}) (U : Opens X) :=
  Homeomorph.ulift.{u + 1, u}.opensCongr.symm U

/-- Inverse image on the literal lifted sites used by the chosen inverse image. -/
abbrev liftedPreimageOpens :=
  preimageOpens (SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{u, u + 1} p.hom)).hom

private abbrev f := liftedPreimageOpens p

private abbrev apex := target (f := f p) (liftOpen X K)

private theorem above_test_iff (V : Opens Y) :
    apex p K ≤ source (f := f p) (liftOpen Y V) ↔ p '' (K : Set X) ⊆ (V : Set Y) := by
  rw [target_le_source, Set.image_subset_iff]
  constructor
  · exact fun h x hx ↦ h (x := ULift.up x) hx
  · exact fun h x hx ↦ h hx

/-- The original image-neighborhood index maps isomorphically onto the
source vertices of the collage above the original test open. -/
def rankOneImageCollageEquiv :
    RankOneImageNeighborhoods p K ≃o
      posetSubAbove (IsSource (liftedPreimageOpens p))
        (target (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K)) := by
  let ι (V : RankOneImageNeighborhoods p K) :
      posetSubAbove (IsSource (f p)) (apex p K) :=
    ⟨source (liftOpen Y V.val), (above_test_iff p K V.val).2 V.property, _, rfl⟩
  have hle (V W : RankOneImageNeighborhoods p K) : ι V ≤ ι W ↔ V ≤ W :=
    Homeomorph.ulift.{u + 1, u}.opensCongr.symm.le_iff_le
  refine OrderIso.ofSurjective (show RankOneImageNeighborhoods p K ↪o _ from ⟨
    ⟨ι, fun V W h ↦ le_antisymm ((hle V W).1 h.le) ((hle W V).1 h.ge)⟩, fun {V W} ↦ hle V W⟩) ?_
  intro W
  obtain ⟨U, hU⟩ : ∃ U, source (f := f p) U = W.val := W.2.2
  let V := Homeomorph.ulift.{u + 1, u}.opensCongr U
  have hV : liftOpen Y V = U := OrderIso.symm_apply_apply _ _
  have hm : apex p K ≤ source (f := f p) (liftOpen Y V) :=
    (congrArg source hV).trans hU ▸ W.2.1
  exact ⟨⟨V, (above_test_iff p K V).1 hm⟩, Subtype.ext ((congrArg source hV).trans hU)⟩

private abbrev collageNbhds :
    AsSmall.{u + 1} (RankOneImageNeighborhoods p K)ᵒᵖ ≌
      (posetSubAbove (IsSource (f p)) (apex p K))ᵒᵖ :=
  (AsSmall.equiv (C := (RankOneImageNeighborhoods p K)ᵒᵖ)).symm.trans
    (rankOneImageCollageEquiv p K).equivalence.op

/-- The actual neighborhood cone with its compact-open apex and its mixed
restrictions, represented in the presheaf preimage collage. -/
def preimageCollageReadbackCone :
    simplicialRightCone (nerve (AsSmall.{u + 1} (RankOneImageNeighborhoods p K)ᵒᵖ)) ⟶
      nerve (MonotoneCollage (liftedPreimageOpens p))ᵒᵖ :=
  simplicialRightConeFunctor.map (nerveMap (collageNbhds p K).functor) ≫
    posetCocone (IsSource (f p)) (apex p K)

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise left Kan extension produces a colimit on the exact
image-neighborhood cone. -/
theorem isColimitDiagram_preimageCollageReadbackCone
    (B : ((ihom (nerve (Opens (ULift.{u + 1} Y))ᵒᵖ)).obj spaces.{u}) _⦋0⦌) :
    IsColimitDiagram (preimageCollageReadbackCone p K ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm
        ((preimageCollageExtension
          (SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{u, u + 1} p.hom))).app
            (op ⦋0⦌) B)) := by
  have h : IsCofinal (nerveMap (collageNbhds p K).functor) :=
    isCofinal_of_isCategoricalEquivalence (isCategoricalEquivalence_nerveMap_of_isEquivalence _)
  have hc := isColimitDiagram_preimageCollageExtension (pl p) B (apex p K)
  let G := (functionSpaceVertexEquiv _ spaces.{u}).symm
    ((preimageCollageExtension (pl p)).app (op ⦋0⦌) B)
  change IsColimitDiagram
    ((simplicialJoinBifunctor.map (nerveMap (collageNbhds p K).functor ×ₘ
      𝟙 (Δ[0] : SSet.{u + 1})) ≫ posetCocone (IsSource (f p)) (apex p K)) ≫ G)
  rw [Category.assoc]
  exact (isColimitDiagram_restrict_iff h _).1 hc

set_option backward.isDefEq.respectTransparency false in
/-- The base vertices of the comparison cone are the original target neighborhoods. -/
theorem preimageCollageReadbackCone_stage (V : RankOneImageNeighborhoods p K) :
    (simplicialRightConeDiagram.app _ ≫ preimageCollageReadbackCone p K).app
      (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op V))) =
        posetOpVertex (source (Homeomorph.ulift.{u + 1, u}.opensCongr.symm V.val)) := by
  change (simplicialJoinInl _ Δ[0] ≫
    simplicialJoinBifunctor.map (nerveMap (collageNbhds p K).functor ×ₘ 𝟙 _) ≫
    posetCocone (IsSource (f p)) (apex p K)).app (op ⦋0⦌) _ = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, posetCocone_inl]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The apex of the comparison cone is the target vertex of the original test open. -/
theorem preimageCollageReadbackCone_apex :
    colimitConeApex (preimageCollageReadbackCone p K) =
      posetOpVertex (target (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K)) := by
  change SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫
    simplicialJoinBifunctor.map (nerveMap (collageNbhds p K).functor ×ₘ 𝟙 _) ≫
    posetCocone (IsSource (f p)) (apex p K)) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    posetCocone_inr, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
/-- Collapsing the mixed cone gives exactly the presheaf restriction maps used
by the actual direct-image germ cone. -/
theorem preimageCollageReadbackCone_collapse {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    preimageCollageReadbackCone p K ≫ collapseNerve (liftedPreimageOpens p) ≫ sheafDiagram F =
      spaceDirectImageReadback p K F := by
  let J := nerve (AsSmall.{u + 1} (RankOneImageNeighborhoods p K)ᵒᵖ)
  let g := nerveMap (collageNbhds p K).functor
  let w := nerveMap (wideReadbackLiftIndex (wideNeighborhoodPreimage p K))
  let d := posetCocone (IsSource (f p)) (apex p K)
  let c := nerveCoconeDiagram (I := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ)
    (spaceWideNeighborhoodIndexCone p K)
  let R := collapseNerve (f p)
  have h : (simplicialRightConeFunctor.map g ≫ d) ≫ R =
      simplicialRightConeFunctor.map w ≫ c := by
    apply nerve_join_hom_ext_of_thin
    · change simplicialJoinInl J Δ[0] ≫
          (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ d) ≫ R =
        simplicialJoinInl J Δ[0] ≫ simplicialJoinBifunctor.map (w ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c
      simp only [← Category.assoc]
      rw [simplicialJoinInl_naturality, simplicialJoinInl_naturality]
      simp only [Category.assoc]
      dsimp only [d, c]
      rw [posetCocone_inl_assoc, nerveCoconeDiagram_inl]
      change nerveMap ((collageNbhds p K).functor ⋙ posetSubAboveIncl _ _ ⋙
        (collapseOrderHom (f p)).monotone.functor.op) =
        nerveMap (wideReadbackLiftIndex (wideNeighborhoodPreimage p K) ⋙
          AsSmall.down ⋙ _ ⋙ AsSmall.up ⋙ wideReadbackLiftOpens X)
      rfl
    · change simplicialJoinInr J Δ[0] ≫
          (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ d) ≫ R =
        simplicialJoinInr J Δ[0] ≫ simplicialJoinBifunctor.map (w ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c
      simp only [← Category.assoc]
      rw [simplicialJoinInr_naturality, simplicialJoinInr_naturality, Category.id_comp, Category.id_comp]
      dsimp only [d, c]
      rw [Category.assoc, posetCocone_inr_assoc, nerveCoconeDiagram_inr, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      rfl
  change (simplicialRightConeFunctor.map g ≫ d) ≫ R ≫ sheafDiagram F =
    simplicialRightConeFunctor.map w ≫ c ≫ sheafDiagram F
  rw [← Category.assoc, h, Category.assoc]

end

end HigherToposTheory.SpectralQuotientSheafDescent
