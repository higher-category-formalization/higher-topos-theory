module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexFiberArrow
public import HigherToposTheory.Chapter3.MarkedStraighteningSharpLastFace
import all HigherToposTheory.Chapter3.MarkedMappingSimplexPrefix
import all HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpLastFace
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1))

private abbrev lastFaceIndex (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.δ (Fin.last (n + 1))

private abbrev lastFaceSimplex (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1] :=
  stdSimplex.map (lastFaceIndex n)

private theorem vertexMap_comp_lastFace (d : SimplexCategory) :
    SimplexCategory.const d ⦋n⦌ i ≫ lastFaceIndex n =
      SimplexCategory.const d ⦋n + 1⦌ ((lastFaceIndex n).toOrderHom i) := by
  rfl

private theorem vertexMap_comp_lastFaceSimplex :
    cartesianMappingSimplexVertexMap.{u} i ≫ lastFaceSimplex n =
      cartesianMappingSimplexVertexMap.{u} ((lastFaceIndex n).toOrderHom i) := by
  change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
    stdSimplex.map (lastFaceIndex n) = _
  rw [← Functor.map_comp, vertexMap_comp_lastFace]

private abbrev oldD := (lastFaceIndex n).toOrderHom.toFunctor.op ⋙ D
private abbrev oldFiberSource :=
  (Over.map (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).obj
    (pointProbe.obj (flat.obj ((oldD D).obj (op i))))

private abbrev fullFiberSource :=
  (Over.map (sharp.map (cartesianMappingSimplexVertexMap.{u} ((lastFaceIndex n).toOrderHom i)))).obj
    (pointProbe.obj (flat.obj (D.obj (op ((lastFaceIndex n).toOrderHom i)))))

private def fiberSourceIso : fullFiberSource D i ≅
    (Over.map (sharp.map (lastFaceSimplex n))).obj (oldFiberSource D i) :=
  Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫
      ((straighteningToPoint (D.obj (op ((lastFaceIndex n).toOrderHom i))) ≫
        cartesianMappingSimplexVertexMap i) ≫ lastFaceSimplex n) =
        straighteningToPoint (D.obj (op ((lastFaceIndex n).toOrderHom i))) ≫
          cartesianMappingSimplexVertexMap ((lastFaceIndex n).toOrderHom i)
    rw [Category.id_comp, Category.assoc, vertexMap_comp_lastFaceSimplex])

private theorem fiberArrow_factors :
    mappingSimplexStraighteningFiberArrow D ((lastFaceIndex n).toOrderHom i) =
      (fiberSourceIso D i).hom ≫
      (Over.map (sharp.map (lastFaceSimplex n))).map
        (mappingSimplexStraighteningFiberArrow (oldD D) i) ≫
      (markedCartesianMappingSimplexPrefixOverIso D (lastFaceIndex n)).hom ≫
      markedMappingSimplexOldPartInclusion D (lastFaceSimplex n) := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let A := flat.obj (D.obj (op ((lastFaceIndex n).toOrderHom i)))
  let x' : (D.obj (op ((lastFaceIndex n).toOrderHom i))).obj d :=
    cast (congrArg (fun Y : MarkedSSet.{u} ↦ Y.obj.obj d) (pointProbe_left_obj A)) x
  have h := mappingSimplexStraighteningFiberArrow_left_hom_app D ((lastFaceIndex n).toOrderHom i) d x'
  have h' := mappingSimplexStraighteningFiberArrow_left_hom_app (oldD D) i d x'
  have hEq : cast (congrArg (fun Y : MarkedSSet.{u} ↦ Y.obj.obj d)
      (pointProbe_left_obj A).symm) x' = x := cast_cast _ _ _
  rw [hEq] at h h'
  change (mappingSimplexStraighteningFiberArrow D ((lastFaceIndex n).toOrderHom i)).left.hom.app d x =
    (((mappingSimplexStraighteningFiberArrow (oldD D) i).left.hom ≫
      (prefixUnderlyingIso D (lastFaceIndex n)).hom) ≫ pullback.fst _ _).app d x
  rw [Category.assoc, prefixUnderlyingIso_fst, NatTrans.comp_app, types_comp_apply]
  exact h.trans (congrArg ((cartesianMappingSimplexMap D (lastFaceIndex n)).app d) h').symm

private theorem abs_of_iso {X Y : MarkedSSet.{u}} (f : X ⟶ Y) [IsIso f] :
    absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

/-- In the original attachment, the fiber comparison at an earlier vertex
inherits the equivalence for the literal restricted diagram. -/
theorem absoluteCartesianEquivalences_markedMappingSimplexEarlierVertex
    (h : absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison
      ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.toFunctor.op ⋙ D) i)) :
    absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison D i.castSucc) := by
  let j := lastFaceSimplex n
  let k := (lastFaceIndex n).toOrderHom i
  have hk : k = i.castSucc := congrFun Fin.succAbove_last i
  let b := (coherentRealization.map (cartesianMappingSimplexVertexMap.{u} i)).obj
    straighteningPointObject
  let b' := (coherentRealization.map (cartesianMappingSimplexVertexMap.{u} k)).obj
    straighteningPointObject
  have hLabel : (coherentRealization.map j).obj b = b' := by
    change (coherentRealization.map (cartesianMappingSimplexVertexMap.{u} i) ≫
      coherentRealization.map j).obj straighteningPointObject = b'
    rw [← coherentRealization.map_comp, vertexMap_comp_lastFaceSimplex]
  have hLabel' : b' = coherentLabel.{u} i.castSucc := by
    change (coherentRealization.map (cartesianMappingSimplexVertexMap.{u} k)).obj
      straighteningPointObject = _
    rw [← hk]
    change (coherentRealization.map (cartesianMappingSimplexVertexMap.{u} k)).obj
      straighteningPointObject = coherentLabel.{u} k
    simp only [pointObject_map, cartesianMappingSimplexVertexMap]
    rfl
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u})))
  let M := Over.map (sharp.map j)
  let E := evaluate b'
  let W := absoluteCartesianEquivalences.{u}
  let f := mappingSimplexStraighteningFiberArrow (oldD D) i
  have hw := (absoluteCartesianEquivalences_markedMappingSimplexFiberArrow_iff (oldD D) i).1 h
  have hM : W (E.map (F.map (M.map f))) := by
    let e := markedStraighteningLastFaceEvaluationIso n b
    have hNat := e.hom.naturality f
    have ht : W ((evaluate ((coherentRealization.map j).obj b)).map (F.map (M.map f))) :=
      W.of_precomp _ _ (abs_of_iso (e.hom.app _))
        (hNat ▸ W.comp_mem _ _ hw (abs_of_iso (e.hom.app _)))
    change W ((evaluate b').map (F.map (M.map f)))
    rw [← hLabel]
    exact ht
  have hOld : W (E.map (F.map (markedMappingSimplexOldPartInclusion D j))) := by
    change W ((evaluate b').map (F.map (markedMappingSimplexOldPartInclusion D j)))
    rw [hLabel']
    exact absoluteCartesianEquivalences_straightening_oldPartInclusion_lastFace D i
  rw [← hk, absoluteCartesianEquivalences_markedMappingSimplexFiberArrow_iff, fiberArrow_factors]
  change W (E.map (F.map _))
  simp only [Functor.map_comp]
  exact W.comp_mem _ _ (abs_of_iso _) (W.comp_mem _ _ hM
    (W.comp_mem _ _ (abs_of_iso _) hOld))

end

end HigherToposTheory
