module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexPrefixStraightening
public import HigherToposTheory.Chapter3.MarkedStraighteningMappingSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter3.MarkedStraighteningMappingSimplex

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1))

/-- The actual marked fiber inclusion viewed in the original marked slice. -/
def mappingSimplexStraighteningFiberArrow :
    (Over.map (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).obj
      (pointProbe.obj (flat.obj (D.obj (op i)))) ⟶ markedCartesianMappingSimplexOver D :=
  (Over.map (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).map
    (markedCartesianMappingSimplexVertexFiberIso D i).hom ≫
    (Over.mapPullbackAdj _).counit.app _

theorem pointProbe_left_obj (A : MarkedSSet.{u}) :
    (pointProbe.obj A).left = A := by
  with_unfolding_all rfl

/-- The fiber arrow keeps the given fiber coordinate and takes the constant base
simplex at the indicated vertex in every degree. -/
theorem mappingSimplexStraighteningFiberArrow_left_hom_app (d : SimplexCategoryᵒᵖ)
    (x : (D.obj (op i)).obj d) :
    (mappingSimplexStraighteningFiberArrow D i).left.hom.app d
        (cast (congrArg (fun A : MarkedSSet.{u} ↦ A.obj.obj d)
          (pointProbe_left_obj (flat.obj (D.obj (op i)))).symm) x) =
      (⟨SimplexCategory.const d.unop ⦋n⦌ i, x⟩ : (cartesianMappingSimplex D).obj d) := by
  let X := markedCartesianMappingSimplexOver D
  let s := cartesianMappingSimplexVertexMap.{u} i
  let E := markedCartesianMappingSimplexVertexFiberIso D i
  have h : E.hom.left ≫ ((Over.mapPullbackAdj (sharp.map s)).counit.app X).left =
      markedFiberInclusion D i := (markedFiberInclusion_isPullback D i).isoPullback_hom_fst
  let z : (pointProbe.obj (flat.obj (D.obj (op i)))).left.obj.obj d :=
    cast (congrArg (fun A : MarkedSSet.{u} ↦ A.obj.obj d)
      (pointProbe_left_obj (flat.obj (D.obj (op i)))).symm) x
  have h' := congrArg (fun f : (pointProbe.obj (flat.obj (D.obj (op i)))).left ⟶ X.left ↦
    f.hom.app d z) h
  refine h'.trans ?_
  change (fiberInclusion D i).app d z = _
  have hz : z = x := by with_unfolding_all rfl
  exact (congrArg ((fiberInclusion D i).app d) hz).trans
    (cartesianMappingSimplexVertexFiberIso_inv_fst_app D i d x)


private theorem abs_of_iso {X Y : MarkedSSet.{u}} (f : X ⟶ Y) [IsIso f] :
    absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

/-- Under the actual vertex adjunction, the printed fiber comparison is a
Cartesian equivalence exactly when straightening the marked fiber inclusion
gives an equivalence at its label. -/
theorem absoluteCartesianEquivalences_markedMappingSimplexFiberArrow_iff :
    absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison D i) ↔
      absoluteCartesianEquivalences (component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map
          (mappingSimplexStraighteningFiberArrow D i))
        ((coherentRealization.map (cartesianMappingSimplexVertexMap.{u} i)).obj
          straighteningPointObject)) := by
  let s := cartesianMappingSimplexVertexMap.{u} i
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let j := coherentRealization.map s ≫ φ
  let X := markedCartesianMappingSimplexOver D
  let A := pointProbe.obj (flat.obj (D.obj (op i)))
  let P := Over.pullback (sharp.map s)
  let M := Over.map (sharp.map s)
  let e := (markedCartesianMappingSimplexVertexFiberIso D i).hom
  let F := coherentMarkedStraighteningFunctor φ
  let U := coherentMarkedStraighteningFunctor straighteningPointIdentity.{u}
  let ε := (Over.mapPullbackAdj (sharp.map s)).counit.app X
  let R := coherentMarkedStraighteningRestriction s φ
  let a : (extend j).obj (U.obj (P.obj X)) ⟶ F.obj X := R.inv.app (P.obj X) ≫ F.map ε
  have : ∀ x y, IsIso (j.map x y) := by
    dsimp only [j, φ]
    rw [Category.comp_id]
    exact isIso_coherentRealization_mappingSimplexVertex i
  let E := evaluate straighteningPointObject.{u}
  let V := evaluate (j.obj straighteningPointObject.{u})
  let c := extendUnitValueNatIso j straighteningPointObject.{u}
  let r := restrictionValueNatIso j straighteningPointObject.{u}
  let W := absoluteCartesianEquivalences.{u}
  let q := (extendAdjunction j).homEquiv (U.obj (P.obj X)) (F.obj X) a
  let f := mappingSimplexStraighteningFiberArrow D i
  have h1 : E.map q ≫ r.hom.app (F.obj X) = c.hom.app (U.obj (P.obj X)) ≫ V.map a :=
    extendAdjunction_homEquiv_evaluate j _ _ a _
  have h2 : (extend j).map (U.map e) ≫ a = R.inv.app A ≫ F.map f := by
    have h := R.inv.naturality e
    change (extend j).map (U.map e) ≫ R.inv.app (P.obj X) =
      R.inv.app A ≫ F.map (M.map e) at h
    dsimp only [a]
    rw [← Category.assoc, h, Category.assoc, ← F.map_comp]
    rfl
  have h3 : E.map (U.map e ≫ q) ≫ r.hom.app (F.obj X) =
      (c.hom.app (U.obj A) ≫ V.map (R.inv.app A)) ≫ V.map (F.map f) := by
    rw [E.map_comp, Category.assoc, h1, ← Category.assoc]
    have h := c.hom.naturality (U.map e)
    change E.map (U.map e) ≫ c.hom.app (U.obj (P.obj X)) =
      c.hom.app (U.obj A) ≫ V.map ((extend j).map (U.map e)) at h
    rw [h, Category.assoc, ← V.map_comp, h2, V.map_comp, ← Category.assoc]
  rw [absoluteCartesianEquivalences_markedMappingSimplexComparison_iff]
  have hJ : j.obj straighteningPointObject.{u} =
      (coherentRealization.map s).obj straighteningPointObject.{u} := by
    dsimp only [j, φ]
    rw [Category.comp_id]
  have hV : W (V.map (F.map f)) ↔
      W (component (F.map f) ((coherentRealization.map s).obj straighteningPointObject)) := by
    change W (component (F.map f) (j.obj straighteningPointObject)) ↔ _
    rw [hJ]
  change W (E.map (U.map e ≫ q)) ↔
    W (component (F.map f) ((coherentRealization.map s).obj straighteningPointObject))
  rw [← hV]
  have hr : W (r.hom.app (F.obj X)) := abs_of_iso _
  have hl : W (c.hom.app (U.obj A) ≫ V.map (R.inv.app A)) := abs_of_iso _
  exact ⟨fun hw ↦ W.of_precomp _ _ hl (h3 ▸ W.comp_mem _ _ hw hr),
    fun hw ↦ W.of_postcomp _ _ hr (h3.symm ▸ W.comp_mem _ _ hl hw)⟩

end

end HigherToposTheory
