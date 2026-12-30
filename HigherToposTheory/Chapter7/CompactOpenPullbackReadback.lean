module

public import HigherToposTheory.Chapter7.PreimageCollageReadback
public import HigherToposTheory.Chapter7.SheafInverseImageCompositeUnit
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.MonotoneCollageCollapseUnit
import all HigherToposTheory.Chapter7.OpenRestriction

/-!
# The compact-open readback of the chosen inverse image

The rank-one image neighborhood cone for the presheaf Kan extension maps to
the readback cone of the sheafified inverse image. The compact-open descent
comparison controls its apex. The chosen adjunction unit controls its stages.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopCat TopologicalSpace
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u v

namespace HigherToposTheory.SpectralQuotientSheafDescent

open MonotoneCollage SliceClassification

noncomputable section

private theorem isIso_homMk_comp_of_edge_eq {C : SSet.{v}} {a b d a' b' d' : C _⦋0⦌}
    (e : Edge a b) (f : Edge b d) (e' : Edge a' b') (f' : Edge b' d')
    (he : e.edge = e'.edge) (hf : f.edge = f'.edge) (h : IsIso (homMk e' ≫ homMk f')) :
    IsIso (homMk e ≫ homMk f) := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e'.tgt_eq)
  obtain rfl : d = d' := f.tgt_eq.symm.trans ((congrArg (C.δ 0) hf).trans f'.tgt_eq)
  rwa [Edge.ext he, Edge.ext hf]

variable {X Y : TopCat.{u + 1}} [Small.{u} X] [Small.{u} Y] (q : X ⟶ Y)

private abbrev F (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  (compositeSheafInverseImage q).app (op ⦋0⦌) B

private abbrev E (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  (presheafInverseImage q).app (op ⦋0⦌) B.val

private abbrev G (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  (functionSpaceVertexEquiv _ spaces.{u}).symm ((preimageCollageExtension q).app (op ⦋0⦌) B.val)

private abbrev shUnit (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  (preimageSheafificationAdjunction (X := X)).unit.app (HomotopyCategory.mk (E q B))

set_option backward.isDefEq.respectTransparency false in
private theorem preimagePresheaf_eq_target
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    preimagePresheaf q B = targetNerve (preimageOpens q.hom) ≫ G q B := by
  apply (functionSpaceVertexEquiv _ _).injective
  unfold preimagePresheaf
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre]
  exact congrArg (((MonoidalClosed.pre (targetNerve (preimageOpens q.hom))).app spaces.{u}).app (op ⦋0⦌))
    (Equiv.apply_symm_apply _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def collapseHomotopy (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    SSet.Homotopy (G q B) (collapseNerve (preimageOpens q.hom) ≫ preimagePresheaf q B) := by
  let j := preimageOpens q.hom
  refine simplicialHomotopyOfCylinder (collapseCylinder j ≫ G q B) ?_ ?_
  · rw [← Category.assoc, show SSet.ι₀ ≫ collapseCylinder j = 𝟙 _ from
      ι₀_nerveNatTransCylinder _, Category.id_comp]
  · rw [← Category.assoc, show SSet.ι₁ ≫ collapseCylinder j =
      collapseNerve j ≫ targetNerve j from ι₁_nerveNatTransCylinder _,
      Category.assoc, preimagePresheaf_eq_target]

set_option backward.isDefEq.respectTransparency false in
private theorem collapseHomotopy_source (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (V : Opens Y) :
    (homEdge (collapseHomotopy q B) (posetOpVertex (source V))).edge =
      (((prescribedPresheafInverseImageUnit q).component B.val).map
        (evalAtVertex (posetOpVertex V) spaces.{u})).edge := by
  rw [prescribedPresheafInverseImageUnit_eval]
  have hc : (homEdge (collapseHomotopy q B) (posetOpVertex (source V))).edge =
      cylinderEdge (collapseCylinder (preimageOpens q.hom) ≫ G q B)
        (posetOpVertex (source V)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, cylinderEdge, Equiv.symm_apply_apply]
    rfl
  have h : cylinderEdge (collapseCylinder (preimageOpens q.hom)) (posetOpVertex (source V)) =
      (nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (preimageOpens q.hom V)))).op)).edge :=
    WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _
  rw [hc, cylinderEdge_comp, h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem collapseHomotopy_target (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (W : Opens X) :
    IsIso (homMk (homEdge (collapseHomotopy q B) (posetOpVertex (target W)))) := by
  let H := collapseHomotopy q B
  let z := posetOpVertex (target (f := preimageOpens q.hom) W)
  have h : (homEdge H z).edge = (Edge.id ((G q B).app (op ⦋0⦌) z)).edge := by
    have hc : (homEdge H z).edge = cylinderEdge (collapseCylinder (preimageOpens q.hom) ≫ G q B) z := by
      apply SSet.yonedaEquiv.symm.injective
      rw [homEdge_yoneda, cylinderEdge, Equiv.symm_apply_apply]
      rfl
    have hz : cylinderEdge (collapseCylinder (preimageOpens q.hom)) z =
        (nerve.edgeMk (𝟙 (op (target (f := preimageOpens q.hom) W)))).edge := by
      exact WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _
    rw [hc, cylinderEdge_comp, hz, nerve.edgeMk_id]
    exact ConcreteCategory.congr_hom ((G q B).naturality (SimplexCategory.σ 0).op) z
  exact isIso_homMk_of_edge_eq _ _ h.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sheafificationHomotopy
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : Edge (E q B) (F q B).val,
      homMk e = shUnit q B ∧
      ∃ H : SSet.Homotopy (preimagePresheaf q B) (sheafDiagram (F q B)),
        ∀ x, (homEdge H x).edge = (e.map (evalAtVertex x spaces.{u})).edge := by
  have := functorSimplicialSet_quasicategory (nerve (Opens X)ᵒᵖ) spaces.{u}
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (shUnit q B)
  let D := preimagePresheaf q B
  let R := sheafDiagram (F q B)
  have hD : (functorSimplicialSetVertexEquiv _ _).symm D = E q B := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact Equiv.apply_symm_apply _ _
  have hR : (functorSimplicialSetVertexEquiv _ _).symm R = (F q B).val := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact Equiv.apply_symm_apply _ _
  let e' : Edge ((functorSimplicialSetVertexEquiv _ _).symm D)
      ((functorSimplicialSetVertexEquiv _ _).symm R) :=
    Edge.mk e.edge (e.src_eq.trans hD.symm) (e.tgt_eq.trans hR.symm)
  let H := functorSimplicialSetEdgeEquiv D R e'
  refine ⟨e, he, H, fun x ↦ ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  change lift (SSet.const x) (𝟙 _) ≫ H.h =
    SSet.yonedaEquiv.symm (e.map (evalAtVertex x spaces.{u})).edge
  exact ((SSet.yonedaEquiv_symm_comp (X := (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u})
    e.edge (evalAtVertex x spaces.{u})).symm.trans (comp_evalAtVertex x _)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_readback_stage
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback q.hom))
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (e : Edge (E q B) (F q B).val) (he : homMk e = shUnit q B)
    (H : SSet.Homotopy (preimagePresheaf q B) (sheafDiagram (F q B)))
    (hH : ∀ x, (homEdge H x).edge = (e.map (evalAtVertex x spaces.{u})).edge)
    (V : Opens Y) :
    IsIso (homMk (homEdge (collapseHomotopy q B) (posetOpVertex (source V))) ≫
      homMk (homEdge H (posetOpVertex (preimageOpens q.hom V)))) := by
  let x := posetOpVertex V
  let y := posetOpVertex (preimageOpens q.hom V)
  let η := (prescribedPresheafInverseImageUnit q).component B.val
  let ξ := (prescribedPresheafInverseImageAdjunction q).unit.app
    ((hoSheafInclusion Y).obj (HomotopyCategory.mk B))
  have hi : IsIso (ξ ≫ (hoPreimage q).map (shUnit q B)) :=
    isIso_compositePresheafInverseImage_unit q hp (HomotopyCategory.mk B)
  have hm := (mapHomotopyCategory (evalAtVertex x spaces.{u})).map_isIso
    (ξ ≫ (hoPreimage q).map (shUnit q B))
  dsimp only [ξ] at hm
  rw [Functor.map_comp] at hm
  have hη :
      (mapHomotopyCategory (evalAtVertex x spaces.{u})).map
        ((prescribedPresheafInverseImageAdjunction q).unit.app
          ((hoSheafInclusion Y).obj (HomotopyCategory.mk B))) =
      homMk (η.map (evalAtVertex x spaces.{u})) := by
    change (mapHomotopyCategory _).map
      ((prescribedPresheafInverseImageAdjunction q).unit.app (HomotopyCategory.mk B.val)) = _
    rw [prescribedPresheafInverseImageAdjunction_unit, SSet.mapHomotopyCategory_map_homMk]
  have hEval : prePreimage q ≫ evalAtVertex x spaces.{u} = evalAtVertex y spaces.{u} := by
    unfold prePreimage
    rw [evalAtVertex_pre]
    rfl
  rw [hη] at hm
  dsimp only [hoPreimage] at hm
  rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hm
  have hEdge : (homEdge H y).edge = ((e.map (prePreimage q)).map (evalAtVertex x spaces.{u})).edge :=
    (hH y).trans (congrArg (fun k ↦ k.app (op ⦋1⦌) e.edge) hEval).symm
  exact isIso_homMk_comp_of_edge_eq _ _ _ _ (collapseHomotopy_source q B V) hEdge hm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_readback_apex [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y]
    [LocallyCompactSpace Y] (η : Y → X) (hg : ∀ x, η (q x) ⤳ x) (hs : ∀ y, q (η y) = y)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (e : Edge (E q B) (F q B).val) (he : homMk e = shUnit q B)
    (H : SSet.Homotopy (preimagePresheaf q B) (sheafDiagram (F q B)))
    (hH : ∀ x, (homEdge H x).edge = (e.map (evalAtVertex x spaces.{u})).edge)
    (W : CompactOpen X) :
    IsIso (homMk (homEdge (collapseHomotopy q B) (posetOpVertex (target W.val))) ≫
      homMk (homEdge H (posetOpVertex W.val))) := by
  have := collapseHomotopy_target q B W.val
  have hi := isIso_preimageSheafification_unit q η hg hs B
  let x := posetOpVertex W
  have hm := (mapHomotopyCategory (evalAtVertex x spaces.{u})).map_isIso
    ((mapHomotopyCategory ((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u})).map (shUnit q B))
  rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hm
  have hEval : (MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u} ≫
      evalAtVertex x spaces.{u} = evalAtVertex (posetOpVertex W.val) spaces.{u} :=
    evalAtVertex_pre (compactOpensInclusion X) x
  have hEdge : (homEdge H (posetOpVertex W.val)).edge =
      ((e.map ((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u})).map
        (evalAtVertex x spaces.{u})).edge :=
    (hH (posetOpVertex W.val)).trans (congrArg (fun k ↦ k.app (op ⦋1⦌) e.edge) hEval).symm
  have : IsIso (homMk (homEdge H (posetOpVertex W.val))) :=
    isIso_homMk_of_edge_eq _ _ hEdge.symm hm
  infer_instance

section OriginalChart

variable {S T : TopCat.{u}} (p : S ⟶ T) (K : Opens S)

private abbrev liftMap :=
  SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{u, u + 1} p.hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The canonical cone of the actual inverse-image sheaf on a compact open.
The apex is controlled by compact-open descent, and its neighborhood stages
are controlled by the unit of the fully faithful inverse image. -/
theorem isColimitDiagram_spaceDirectImageReadback_pullback [QuasiSeparatedSpace S]
    [PrespectralSpace S] [T2Space T] [LocallyCompactSpace T]
    (η : T → S) (hg : ∀ x, η (p x) ⤳ x) (hs : ∀ y, p (η y) = y)
    (hp : SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage p))
    (hK : IsCompact (K : Set S))
    (B : (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceDirectImageReadback p K ((spaceReadbackInverseImage p).app (op ⦋0⦌) B)) := by
  have : QuasiSeparatedSpace (ULift.{u + 1} S) := Homeomorph.ulift.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace (ULift.{u + 1} S) := Homeomorph.ulift.isOpenEmbedding.prespectralSpace
  have : T2Space (ULift.{u + 1} T) := Homeomorph.ulift.symm.t2Space
  have : LocallyCompactSpace (ULift.{u + 1} T) := Homeomorph.ulift.isOpenEmbedding.locallyCompactSpace
  let q := liftMap p
  let c := preimageCollageReadbackCone p K
  let R := collapseNerve (liftedPreimageOpens p)
  let W : CompactOpen (ULift.{u + 1} S) :=
    ⟨Homeomorph.ulift.{u + 1, u}.opensCongr.symm K, Homeomorph.ulift.isCompact_preimage.2 hK⟩
  obtain ⟨e, he, H, hH⟩ := exists_sheafificationHomotopy q B
  let H₁ := homotopyPrecomp c (collapseHomotopy q B)
  let H₂ := homotopyPrecomp c (homotopyPrecomp R H)
  obtain ⟨H₃, h₃⟩ := exists_homotopy_comp H₁ H₂
  have hCone : AreHomotopic (c ≫ G q B) (c ≫ R ≫ sheafDiagram (F q B)) := by
    refine areHomotopic_of_homotopy H₃ fun z ↦ ?_
    rw [← h₃, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp]
    let pointwise (a : (nerve (MonotoneCollage (liftedPreimageOpens p))ᵒᵖ) _⦋0⦌) :=
      IsIso (homMk (homEdge (collapseHomotopy q B) a) ≫ homMk (homEdge H (R.app (op ⦋0⦌) a)))
    change pointwise (c.app (op ⦋0⦌) z)
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · let V := (AsSmall.down.obj (nerveEquiv x)).unop
      have hx : x = nerveVertex (AsSmall.up.obj (op V)) := (nerveEquiv.symm_apply_apply _).symm
      have hc : c.app (op ⦋0⦌) ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌) x) =
          posetOpVertex (source (f := liftedPreimageOpens p)
            (Homeomorph.ulift.{u + 1, u}.opensCongr.symm V.val)) := by
        exact (congrArg (fun x ↦ c.app (op ⦋0⦌)
          ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌) x)) hx).trans
            (preimageCollageReadbackCone_stage p K V)
      exact (congrArg pointwise hc).mpr (isIso_readback_stage q hp B e he H hH _)
    · have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        SSet.stdSimplex.obj₀Equiv.injective (by omega)
      have hc : c.app (op ⦋0⦌) ((simplicialJoinInr _ Δ[0]).app (op ⦋0⦌) x) =
          posetOpVertex (target (f := liftedPreimageOpens p) W.val) := by
        exact (congrArg (fun x ↦ c.app (op ⦋0⦌)
          ((simplicialJoinInr _ Δ[0]).app (op ⦋0⦌) x)) hx).trans
            ((SSet.yonedaEquiv_comp _ _).symm.trans (preimageCollageReadbackCone_apex p K))
      exact (congrArg pointwise hc).mpr (isIso_readback_apex q (ULift.map η)
        (fun x ↦ (hg x.down).map Homeomorph.ulift.symm.continuous)
        (fun y ↦ ULift.ext (hs y.down)) B e he H hH W)
  have hcol := (isColimitDiagram_iff_of_areHomotopic hCone).1
    (isColimitDiagram_preimageCollageReadbackCone p K B.val)
  rw [preimageCollageReadbackCone_collapse] at hcol
  let a := (sheafPullback_isLeftAdjoint q.hom).nonempty_adjunction.some
  let i := ((compositeSheafInverseImageAdjunction q).leftAdjointUniq a).app (HomotopyCategory.mk B)
  exact (spaceDirectImageReadback_iff_of_iso p K i).1 hcol

end OriginalChart

end

end HigherToposTheory.SpectralQuotientSheafDescent
