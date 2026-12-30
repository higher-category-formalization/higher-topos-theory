module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter4.CoherentNerveEdgeInvertibility
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import all LeanFormalizations.Quasicategories.MappingSpacesKan

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (kanComplex_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableAdjointFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem isomorphic_spaces_of_geometric {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj)
    (hf : simplicialGeometricWeakEquivalences f) :
    Nonempty (SSet.HomotopyCategory.mk (spaces.ofKan X) ≅
      SSet.HomotopyCategory.mk (spaces.ofKan Y)) := by
  let f' : X ⟶ Y := ObjectProperty.homMk f
  let σ := ordinaryChainSimplex (ComposableArrows.mk₁ f'.op)
  have hs₀ : σ.obj coherentIntervalSource.{u} = op Y := rfl
  have hs₁ : σ.obj coherentIntervalTarget.{u} = op X := rfl
  have hF := invStruct_oppositeKanNerveEdge_of_geometricWeakEquivalence σ hs₀ hs₁ f hf (by
    rw [ordinaryChainSimplex_map _ _ _ (by decide)]
    rfl)
  let i := simplicialNerveOppositeIso KanCat.{u}
  let s := i.inv.app (op ⦋1⦌) σ
  let E := SSet.Edge.mk' (SSet.opObjEquiv s)
  have hs : Nonempty (SSet.Edge.mk' s).InvStruct := by
    obtain ⟨h⟩ := hF
    exact ⟨(h.map i.inv).ofEq rfl⟩
  have hE := (HigherToposTheory.MarkedSSet.invStruct_unop_iff s).2 hs
  have src : spaces.{u}.δ 1 (SSet.opObjEquiv s) = spaces.ofKan X := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    have h := oppositeSpacesIso_vertex (SSet.opObjEquiv (spaces.{u}.op.δ 0 s))
    have h' : i.hom.app (op ⦋0⦌) (spaces.{u}.op.δ 0 s) =
        (SimplicialNerve (KanCat.{u}ᵒᵖ)).δ 0 σ := by
      exact (ConcreteCategory.congr_hom (i.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op) s).trans
        (congrArg ((SimplicialNerve (KanCat.{u}ᵒᵖ)).δ 0) (i.inv_hom_id_app_apply _ _))
    rw [Equiv.symm_apply_apply, h'] at h
    have hrev : SSet.opObjEquiv (spaces.{u}.op.δ 0 s) =
        spaces.{u}.δ 1 (SSet.opObjEquiv s) := by
      rw [SSet.op_δ, Equiv.apply_symm_apply]
      rfl
    simpa only [hrev] using h.symm.trans (congrArg Opposite.unop hs₁)
  have tgt : spaces.{u}.δ 0 (SSet.opObjEquiv s) = spaces.ofKan Y := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    have h := oppositeSpacesIso_vertex (SSet.opObjEquiv (spaces.{u}.op.δ 1 s))
    have h' : i.hom.app (op ⦋0⦌) (spaces.{u}.op.δ 1 s) =
        (SimplicialNerve (KanCat.{u}ᵒᵖ)).δ 1 σ := by
      exact (ConcreteCategory.congr_hom (i.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op) s).trans
        (congrArg ((SimplicialNerve (KanCat.{u}ᵒᵖ)).δ 1) (i.inv_hom_id_app_apply _ _))
    rw [Equiv.symm_apply_apply, h'] at h
    have hrev : SSet.opObjEquiv (spaces.{u}.op.δ 1 s) =
        spaces.{u}.δ 0 (SSet.opObjEquiv s) := by
      rw [SSet.op_δ, Equiv.apply_symm_apply]
      rfl
    simpa only [hrev] using h.symm.trans (congrArg Opposite.unop hs₀)
  let _ : IsIso (SSet.HomotopyCategory.homMk E) :=
    (isIso_homMk_iff_nonempty_invStruct E).2 hE
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk src.symm) ≪≫
    asIso (SSet.HomotopyCategory.homMk E) ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk tgt)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem valueLift_vertex (K : KanCat.{u}) :
    spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan K)) =
      spaces.ofKan (kanValueUniverseLift.{u}.obj K) := by
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := e.inv.app (op ⦋0⦌) (spaces.ofKan K)
  have hx : coherentNerveVertexEquiv (simplicialEnrichmentULift.{u,u+1} KanCat.{u}) x = K := by
    rw [← simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} x]
    change spaces.vertexEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]
  change kanValueUniverseLift.obj (x.obj ⟨⟨0⟩⟩) = _
  rw [← coherentNerveVertexEquiv_eval x, hx]

set_option backward.isDefEq.respectTransparency false in
/-- A native Kan value with a degreewise-small model lies in the essential
image of the original small-space classifier. -/
theorem essentialImage_smallKanValue (x : spaces.{u+1} _⦋0⦌)
    (hx : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv x).obj) :
    essentialImageProperty spacesValueUniverseLift.{u} (SSet.HomotopyCategory.mk x) := by
  obtain ⟨K, hs, hK, f, hf⟩ := hx
  let : FunctorToTypes.Small.{u} K := hs
  let j := simplicialShrinkLiftIso K
  let : K.KanComplex := hK
  let K' : KanCat.{u} := ⟨FunctorToTypes.shrink.{u} K,
    (kanComplex_ulift_iff _).1 (LeanFormalizations.Quasicategories.kanComplex_of_simplicialIso j)⟩
  let k := (liftKanObjIso K').symm
  let t : (kanValueUniverseLift.obj K').obj ⟶ (spaces.vertexEquiv x).obj :=
    k.hom.hom ≫ j.hom ≫ f
  have ht : simplicialGeometricWeakEquivalences t := by
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hf)
  obtain ⟨i⟩ := isomorphic_spaces_of_geometric t ht
  refine ⟨SSet.HomotopyCategory.mk (ULift.up (spaces.ofKan K')), ⟨?_⟩⟩
  change SSet.HomotopyCategory.mk
    (spacesValueUniverseLift.app (op ⦋0⦌) (ULift.up (spaces.ofKan K'))) ≅ _
  rw [valueLift_vertex, ← spaces.ofKan_vertexEquiv x]
  exact i

end HigherToposTheory.PresentableAdjointFunctor
