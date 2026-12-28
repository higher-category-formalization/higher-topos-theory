module

public import HigherToposTheory.Chapter7.WielandOuterNativeProbeComparison
import all HigherToposTheory.Chapter7.WielandNativeCoverComparison
import HigherToposTheory.Chapter6.SheafPlusUnitLocality
import all HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitDiagram
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-! # The original Wieland sheaf cone on a covering sieve

The Book's represented-cover formula gives the value cone on the full
simplicial sieve. The ordinary nerve of the original sieve indexes the
same cone by the slice nerve isomorphism over the covered orbit.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (uliftStdIso yonedaEquiv_map_op)
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.LocalEquivalences
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {x : WielandObj p} (S : Sieve x)

local notation "C" => nerve (WielandObj p)
local notation "c" => (nerveVertex x : C _⦋0⦌)
local notation "E" => nerveCounitEquivalence (WielandObj p)
set_option quotPrecheck false
local notation "L" => SSet.uliftFunctor.{1,0}
local notation "N[" f "]" => CategoryTheory.nerveMap f

private def orbitCoverHomotopySieve : Sieve (HomotopyCategory.mk c) :=
  Sieve.functorPullback (E).functor (S.pullback (eqToHom (SiteSheaves.counit_obj_mk₀ x)))

private def orbitCoverObjectSieve : ObjectSieve c :=
  sieveEquivObjectSieve c (orbitCoverHomotopySieve S)

set_option backward.isDefEq.respectTransparency false in
private theorem orbitCoverObjectSieve_mem (hS : S ∈ wielandTopology p x) :
    orbitCoverObjectSieve S ∈ (wielandInfinityTopology p).sieves c := by
  change orbitCoverHomotopySieve S ∈
    (infinityGrothendieckTopologyEquivHomotopy C) (wielandInfinityTopology p) (HomotopyCategory.mk c)
  unfold wielandInfinityTopology infinityGrothendieckTopologyNerveEquiv
  change _ ∈ ((infinityGrothendieckTopologyEquivHomotopy C)
    ((infinityGrothendieckTopologyEquivHomotopy C).symm
      ((grothendieckTopologyEquivOfEquivalence E).symm (wielandTopology p)))) _
  rw [Equiv.apply_symm_apply]
  let j : (E).functor.obj (HomotopyCategory.mk c) ⟶ x := eqToHom (SiteSheaves.counit_obj_mk₀ x)
  change transportedCoverSieve (orbitCoverHomotopySieve S) ∈ wielandTopology p _
  have h : transportedCoverSieve (orbitCoverHomotopySieve S) = S.pullback j := by
    ext y f
    change S (((E).functor.map ((E).inverse.map f ≫ (E).unitInv.app (HomotopyCategory.mk c))) ≫ j) ↔
      S (f ≫ j)
    rw [Functor.map_comp, show (E).functor.map ((E).unitInv.app (HomotopyCategory.mk c)) =
      (E).counit.app _ from ((E).counit_app_functor _).symm, (E).counit_naturality f, Category.assoc]
    change S ((E).counit.app y ≫ f ≫ j) ↔ S (f ≫ j)
    exact ⟨fun h ↦ by simpa only [← Category.assoc, (E).counitIso.inv_hom_id_app, Category.id_comp]
      using S.downward_closed h ((E).counitInv.app y), fun h ↦ S.downward_closed h _⟩
  rw [h]
  exact (wielandTopology p).pullback_stable j hS

private theorem orbitCoverArrow_eq (v : (simplicialOvercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    Arrow.mk ((E).functor.map (homMk (overVertexEdgeStruct c v))) =
      Arrow.mk (nerveEquiv ((nerveSliceIso c).hom.app (op ⦋0⦌) v)).hom := by
  let e := overVertexEdgeStruct c v
  have h := ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of (WielandObj p))) (op ⦋1⦌)) e.edge
  change N[(E).functor].app (op ⦋1⦌) ((nerveAdjunction.unit.app C).app (op ⦋1⦌) e.edge) = e.edge at h
  rw [unit_edge, CategoryTheory.nerveMap_app_mk₁] at h
  rw [nerveSliceIso_object_arrow]
  exact congrArg ComposableArrows.arrowEquiv h

private theorem orbitCoverShape_selected :
    nerveFullSelected (nerveSliceIso c).hom (fun a : Over x ↦ S a.hom) =
      (orbitCoverObjectSieve S).obj := by
  funext v
  apply propext
  induction v using HomotopyCategory.rec with
  | mk v =>
    change S (nerveEquiv ((nerveSliceIso c).hom.app (op ⦋0⦌) v)).hom ↔
      S ((E).functor.map (homMk (overVertexEdgeStruct c v)) ≫ eqToHom (SiteSheaves.counit_obj_mk₀ x))
    exact (sieve_mem_of_arrow_eq (orbitCoverArrow_eq v) (SiteSheaves.counit_obj_mk₀ x) S).symm

/-- Identify the ordinary sieve nerve with the full simplicial sieve in the
original slice over the covered orbit. -/
private def orbitCoverShapeIso :
    (orbitCoverObjectSieve S).subcomplex.toSSet ≅ nerve S.arrows.category := by
  let e := nerveSliceIso c
  let P : ObjectProperty (Over x) := fun a ↦ S a.hom
  let h := nerveFullPullback_isPullback e.hom P
  let l := @asIso _ _ _ _ (nerveFullPullbackLift e.hom P) (h.isIso_snd_of_isIso (inst := e.isIso_hom))
  exact (eqToIso (congrArg (fun Q ↦ (fullSubcategory _ Q : SSet)) (orbitCoverShape_selected S).symm)) ≪≫ l

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
private theorem orbitCoverShapeIso_hom_inclusion :
    (orbitCoverShapeIso S).hom ≫ N[ObjectProperty.ι (fun a : Over x ↦ S a.hom)] =
      (orbitCoverObjectSieve S).subcomplex.ι ≫ (nerveSliceIso c).hom := by
  let e := nerveSliceIso c
  let P : ObjectProperty (Over x) := fun a ↦ S a.hom
  let h := nerveFullPullback_isPullback e.hom P
  let i := (orbitCoverShape_selected S).symm
  change ((eqToIso (congrArg (fun Q ↦ (fullSubcategory _ Q : SSet)) i)).hom ≫
    nerveFullPullbackLift e.hom P) ≫ N[ObjectProperty.ι (fun a : Over x ↦ S a.hom)] = _
  rw [Category.assoc, ← h.w, ← Category.assoc]
  congr 1
  have aux {K : SSet.{0}} {P Q : ObjectProperty K.HomotopyCategory} (h : P = Q) :
      (eqToIso (congrArg (fun T ↦ (fullSubcategory K T : SSet)) h)).hom ≫ (fullSubcategory K Q).ι =
        (fullSubcategory K P).ι := by
    subst Q
    simp
  exact aux i

set_option backward.isDefEq.respectTransparency false in
private theorem orbitCoverShapeIso_inv_inclusion :
    (orbitCoverShapeIso S).inv ≫ (orbitCoverObjectSieve S).subcomplex.ι ≫ (nerveSliceIso c).hom =
      N[ObjectProperty.ι (fun a : Over x ↦ S a.hom)] := by
  apply (cancel_epi (orbitCoverShapeIso S).hom).1
  rw [Iso.hom_inv_id_assoc, orbitCoverShapeIso_hom_inclusion S]

set_option backward.isDefEq.respectTransparency false in
private theorem orbitCoverShapeIso_projection :
    (orbitCoverShapeIso S).inv ≫ (orbitCoverObjectSieve S).subcomplex.ι ≫
      simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c) = N[S.arrows.diagram] := by
  rw [← nerveSliceIso_overForget c]
  simp only [← Category.assoc]
  rw [Category.assoc (orbitCoverShapeIso S).inv, orbitCoverShapeIso_inv_inclusion S,
    ← nerveMap_composition]
  rfl

private abbrev orbitCoverOppositeIso :
    (L).obj (nerve (S.arrows.category)ᵒᵖ) ≅
      (L).obj ((orbitCoverObjectSieve S).subcomplex.toSSet).op :=
  (L).mapIso (nerveOpIso S.arrows.category ≪≫ opFunctor.mapIso (orbitCoverShapeIso S).symm)

/-- Evaluate the sheaf on the augmented opposite of the original covering sieve. -/
def orbitSheafCoverCone (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) :
    simplicialLeftCone ((L).obj (nerve (S.arrows.category)ᵒᵖ)) ⟶ spaces.{0} :=
  simplicialLeftConeFunctor.map (orbitCoverOppositeIso S).hom ≫
    sieveValueCone F.val c (orbitCoverObjectSieve S)

/-- Original sheaf locality makes the original cover cone limiting. -/
theorem orbitSheafCoverCone_isLimit (F : (wielandInfinitySheaves p : SSet) _⦋0⦌)
    (hS : S ∈ wielandTopology p x) : IsLimitDiagram (orbitSheafCoverCone S F) :=
  (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map (orbitCoverOppositeIso S).hom)) _).1
    (sieveValueCone_isLimit _ F.val
      (isSheaf_of_isSiteSheaf _ F.val ((isSiteSheaf_iff_isLocal_coveringSubobjectMaps _ _).2 ((SiteSheaves.mem_sheavesOnSite_iff _ _).1 F.property)))
      c (orbitCoverObjectSieve S) (orbitCoverObjectSieve_mem S hS))

set_option backward.isDefEq.respectTransparency false in
/-- The base is the sheaf diagram on the actual sources of the original arrows. -/
theorem orbitSheafCoverCone_base (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) :
    simplicialLeftConeDiagram.app _ ≫ orbitSheafCoverCone S F =
      (L).map ((nerveOpIso S.arrows.category).hom ≫ opFunctor.map N[S.arrows.diagram]) ≫
        nativeOrbitDiagram F.val := by
  let T := orbitCoverObjectSieve S
  let π := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c)
  unfold orbitSheafCoverCone
  rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Functor.id_map, Category.assoc]
  rw [← overSieveValueCone_restrict, overSieveValueCone_diagram,
    CoveringSievePlus.restrict_vertex, CoveringSievePlus.restrict_vertex]
  change (L).map ((nerveOpIso S.arrows.category).hom ≫ opFunctor.map (orbitCoverShapeIso S).inv) ≫
    (L).map (opFunctor.map T.subcomplex.ι) ≫ (L).map (opFunctor.map π) ≫ nativeOrbitDiagram F.val = _
  simp only [← Functor.map_comp_assoc, Category.assoc, ← Functor.map_comp]
  rw [orbitCoverShapeIso_projection S]

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation evaluates the original sheaf at the covered orbit. -/
theorem orbitSheafCoverCone_point (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) :
    simplicialLeftConePoint.app _ ≫ orbitSheafCoverCone S F =
      SSet.const ((nativeOrbitDiagram F.val).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm c))) := by
  unfold orbitSheafCoverCone
  rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
  rw [show 𝟙 (Δ[0] : SSet.{1}) ≫ simplicialLeftConePoint.app _ =
    simplicialLeftConePoint.app ((L).obj ((orbitCoverObjectSieve S).subcomplex.toSSet).op) from
      Category.id_comp _, ← overSieveValueCone_restrict, overSieveValueCone_point,
    presheaves.evaluation_vertex, CoveringSievePlus.restrict_vertex]
  change SSet.const ((nativeOrbitDiagram F.val).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm
    ((simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c)).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id c)))))) = _
  rw [projection_overcategoryVertex_id]

private theorem orbitCoverSieveCocone_leg
    (z : ((orbitCoverObjectSieve S).subcomplex.toSSet) _⦋0⦌) :
    mixedJoinLeg (SSet.const z) (𝟙 (Δ[0] : SSet.{0})) ≫ sieveCocone c (orbitCoverObjectSieve S) =
      overVertexEdge c ((orbitCoverObjectSieve S).subcomplex.ι.app (op ⦋0⦌) z) := by
  unfold mixedJoinLeg sieveCocone overVertexEdge
  rw [Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
    simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- At every object of the original sieve, the cone leg is restriction
along that very covering arrow, as an equality of simplicial edges. -/
theorem orbitSheafCoverCone_leg (F : (wielandInfinitySheaves p : SSet) _⦋0⦌)
    (a : S.arrows.category) :
    (limitConeLeg (orbitSheafCoverCone S F) (ULift.up (nerveVertex (op a)))).edge =
      ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk a.obj.hom))).map (nativeOrbitDiagram F.val)).edge := by
  let T := orbitCoverObjectSieve S
  let v : T.subcomplex.toSSet _⦋0⦌ := (orbitCoverShapeIso S).inv.app (op ⦋0⦌) (nerveVertex a)
  let w : (simplicialOvercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌ :=
    T.subcomplex.ι.app (op ⦋0⦌) v
  have hProjection := orbitCoverShapeIso_inv_inclusion S
  have hv := ConcreteCategory.congr_hom (congr_app hProjection (op ⦋0⦌)) (nerveVertex a)
  have hApp : (nerveSliceIso c).hom.app (op ⦋0⦌) w = nerveVertex a.obj := by
    refine hv.trans ?_
    exact ComposableArrows.ext₀ rfl
  have hArrow : SSet.yonedaEquiv (overVertexEdge c w) = (nerve.edgeMk a.obj.hom).edge := by
    apply ComposableArrows.arrowEquiv.injective
    rw [← nerveSliceIso_object_arrow, hApp]
    rfl
  have hVertex : (orbitCoverOppositeIso S).hom.app (op ⦋0⦌) (ULift.up (nerveVertex (op a))) =
      ULift.up (opObjEquiv.symm v) := by
    apply ULift.ext
    rfl
  have hReindex : mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const (ULift.up (nerveVertex (op a)))) ≫
      simplicialLeftConeFunctor.map (orbitCoverOppositeIso S).hom =
        mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const (ULift.up (opObjEquiv.symm v))) := by
    change _ ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ (orbitCoverOppositeIso S).hom) = _
    rw [mixedJoinLeg_naturality, Category.id_comp, SSet.const_comp]
    exact congrArg (fun z : ((L).obj T.subcomplex.toSSet.op) _⦋0⦌ ↦
      mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const z)) hVertex
  have hLift : mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const (ULift.up (opObjEquiv.symm v))) ≫
      (printedYonedaLiftedConeIso T.subcomplex.toSSet.op).inv =
      (uliftStdIso.{0,1} ⦋1⦌).inv ≫ (L).map
        (mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (opObjEquiv.symm v))) :=
    (Iso.comp_inv_eq _).2 (lifted_mixedLeftLeg (opObjEquiv.symm v)).symm
  have hOpp : mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (opObjEquiv.symm v)) ≫
      oppositeCoconeDiagram (sieveCocone c T) = edgeOp (overVertexEdge c w) := by
    rw [← opposite_mixedRightLeg, oppositeCoconeDiagram, Category.assoc, Iso.hom_inv_id_assoc]
    unfold edgeOp
    rw [Category.assoc, ← Functor.map_comp, orbitCoverSieveCocone_leg]
  rw [limitConeLeg_edge]
  change SSet.yonedaEquiv (mixedJoinLeg (𝟙 (Δ[0] : SSet.{1}))
    (SSet.const (ULift.up (nerveVertex (op a)))) ≫ orbitSheafCoverCone S F) = _
  unfold orbitSheafCoverCone sieveValueCone
  rw [← Category.assoc, hReindex, ← Category.assoc, hLift, Category.assoc, ← Category.assoc ((L).map _),
    ← Functor.map_comp, hOpp, ← Category.assoc, SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv ((uliftStdIso.{0,1} ⦋1⦌).inv ≫ (L).map (edgeOp (overVertexEdge c w))) =
      ULift.up (opObjEquiv.symm (SSet.yonedaEquiv (overVertexEdge c w))) := by
    change ULift.up (SSet.yonedaEquiv (edgeOp (overVertexEdge c w))) = _
    rw [edgeOp, yonedaEquiv_map_op]
  rw [h, hArrow]
  rfl

end

end HigherToposTheory.WielandProfiniteSite
