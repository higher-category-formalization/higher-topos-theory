module

public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.IrreducibleSpaceShape

import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.SheafLimitEquivalence
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape

/-!
# Comparison of the two sheaf models in the irreducible shape theorem

The original proof of [HTT Lemma 7.3.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
uses the opposite colimit condition on a lifted poset of opens. We transport its sheaves,
global sections and projection adjunction to the present `sheavesOfSpace` API. The
comparison uses the actual opens of the given space and the same covering sieves.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.IrreducibleSpaceShape

noncomputable section

private theorem coveringSieve_image {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : Opens X ≃o Opens Y)
    {U : Opens X} {S : Set (Opens X)} (h : IsCoveringSieve U S) :
    IsCoveringSieve (e U) (e '' S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro V W hWV ⟨V, hV, rfl⟩
    refine ⟨e.symm W, h.1 ?_ hV, e.apply_symm_apply W⟩
    rw [← e.symm_apply_apply V]
    exact e.symm.monotone hWV
  · rintro _ ⟨V, hV, rfl⟩
    exact e.monotone (h.2.1 _ hV)
  · have hSup : U ≤ sSup S := by
      intro x hx
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (h.2.2 hx)
      exact Opens.mem_sSup.2 ⟨V, hV, hxV⟩
    intro y hy
    have hImg : e U ≤ sSup (e '' S) := by
      rw [sSup_image, ← e.map_sSup]
      exact e.monotone hSup
    have hy' : y ∈ sSup (e '' S) := hImg hy
    obtain ⟨W, hW, hyW⟩ := Opens.mem_sSup.1 hy'
    exact Set.mem_iUnion₂.2 ⟨W, hW, hyW⟩

variable {X : Type u} {Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] (e : Y ≃ₜ X)

private abbrev opensOrderIso : Opens Y ≃o ULift.{u + 1} (Opens X) :=
  e.opensCongr.trans ULift.orderIso.symm

/-- The actual opens of `Y` reindexed in the lifted open-poset nerve of `X`
by the given homeomorphism. -/
def openSiteIso : nerve (Opens Y)ᵒᵖ ≅ (OpenIndex X).op :=
  nerveOpIso (Opens Y) ≪≫ SSet.opFunctor.mapIso (NecklaceCubes.nerveIsoOfOrderIso (opensOrderIso e))

private def coverOnY {U : Opens X} (S : CoveringOpenSieve X U) : Set (Opens Y) :=
  e.opensCongr.symm '' S.members

private theorem isCoveringSieve_coverOnY {U : Opens X} (S : CoveringOpenSieve X U) :
    IsCoveringSieve (e.opensCongr.symm U) (coverOnY e S) :=
  coveringSieve_image e.opensCongr.symm
    ⟨fun _ _ h ↦ S.downward h, fun _ hV ↦ S.le_open hV, fun x hx ↦ by
      obtain ⟨V, hV, hxV⟩ := S.covers x hx
      exact Set.mem_iUnion₂.2 ⟨V, hV, hxV⟩⟩

private def oldCover {U : Opens Y} {S : Set (Opens Y)} (h : IsCoveringSieve U S) :
    CoveringOpenSieve X (e.opensCongr U) where
  members := e.opensCongr '' S
  le_open hV := (coveringSieve_image e.opensCongr h).2.1 _ hV
  downward hWV hV := (coveringSieve_image e.opensCongr h).1 hWV hV
  covers x hx := by
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 ((coveringSieve_image e.opensCongr h).2.2 hx)
    exact ⟨V, hV, hxV⟩

private def coverIndexIso {U : Opens X} (S : CoveringOpenSieve X U) :
    posetSubBelow (· ∈ coverOnY e S) (e.opensCongr.symm U) ≃o ULift.{u + 1} S.members where
  toFun V := ⟨⟨e.opensCongr V.1, by
    obtain ⟨W, hW, hWV⟩ := V.2.2
    rw [← hWV, OrderIso.apply_symm_apply]
    exact hW⟩⟩
  invFun V := ⟨e.opensCongr.symm V.down.1, e.opensCongr.symm.monotone (S.le_open V.down.2),
    ⟨V.down.1, V.down.2, rfl⟩⟩
  left_inv V := Subtype.ext (e.opensCongr.symm_apply_apply V.1)
  right_inv V := ULift.ext (Subtype.ext (e.opensCongr.apply_symm_apply V.down.1))
  map_rel_iff' := e.opensCongr.le_iff_le

set_option backward.isDefEq.respectTransparency false in
private theorem covariantCone_eq {U : Opens X} (S : CoveringOpenSieve X U) :
    posetRightCone (· ∈ coverOnY e S) (e.opensCongr.symm U) ≫
        (NecklaceCubes.nerveIsoOfOrderIso (opensOrderIso e)).hom =
      simplicialJoinBifunctor.map ((NecklaceCubes.nerveIsoOfOrderIso (coverIndexIso e S)).hom ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫ S.openCone := by
  apply nerve_poset_join_hom_ext
  all_goals simp only [Functor.id_obj, Functor.const_obj_obj]
  · rw [← Category.assoc, posetRightCone_inl, ← Category.assoc,
      HigherToposTheory.simplicialJoinInl_naturality, Category.assoc, nerveCoconeDiagram_inl]
    apply nerve_poset_hom_ext
    intro z
    exact ComposableArrows.ext₀ rfl
  · rw [← Category.assoc, posetRightCone_inr, SSet.const_comp, ← Category.assoc,
      HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp, nerveCoconeDiagram_inr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ (congrArg ULift.up (e.opensCongr.apply_symm_apply U))

private theorem presheafOp_openSiteIso (F : (OpenIndex X).op ⟶ spaces.{u}) :
    presheafOp ((openSiteIso e).hom ≫ F) =
      (NecklaceCubes.nerveIsoOfOrderIso (opensOrderIso e)).hom ≫ oppositeDiagram X F := by
  let f := (NecklaceCubes.nerveIsoOfOrderIso (opensOrderIso e)).hom
  change (nerveOpOpIso (Opens Y)).inv ≫ SSet.opFunctor.map
      ((nerveOpIso (Opens Y)).hom ≫ SSet.opFunctor.map f ≫ F) =
    f ≫ (SSet.opFunctorCompOpFunctorIso.app (OpenIndex X)).inv ≫ SSet.opFunctor.map F
  have h : SSet.opFunctor.map (nerveOpIso (Opens Y)).inv ≫
        SSet.opFunctor.map (nerveOpIso (Opens Y)).hom =
        𝟙 ((nerve (Opens Y)).op).op := by
    rw [← SSet.opFunctor.map_comp, Iso.inv_hom_id, SSet.opFunctor.map_id]
  simp only [nerveOpOpIso, Iso.trans_inv, Functor.mapIso_inv, SSet.opFunctor.map_comp, Category.assoc,
    reassoc_of% h]
  exact (NatTrans.naturality_assoc SSet.opFunctorCompOpFunctorIso.inv f _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem cover_descent_iff (F : (OpenIndex X).op ⟶ spaces.{u})
    {U : Opens X} (S : CoveringOpenSieve X U) :
    IsColimitDiagram (posetRightCone (· ∈ coverOnY e S) (e.opensCongr.symm U) ≫
        presheafOp ((openSiteIso e).hom ≫ F)) ↔
      IsColimitDiagram (S.openCone ≫ oppositeDiagram X F) := by
  rw [presheafOp_openSiteIso]
  let c := posetRightCone (· ∈ coverOnY e S) (e.opensCongr.symm U)
  let f := (NecklaceCubes.nerveIsoOfOrderIso (opensOrderIso e)).hom
  change IsColimitDiagram (c ≫ f ≫ oppositeDiagram X F) ↔ _
  rw [← Category.assoc c f, covariantCone_eq, Category.assoc]
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  exact (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (NecklaceCubes.nerveIsoOfOrderIso (coverIndexIso e S)).hom) _).symm

/-- The two sheaf conditions agree under precomposition with the comparison of the
ordinary sites. -/
theorem isSheaf_openSiteIso_iff (F : (OpenIndex X).op ⟶ spaces.{u}) :
    IsSheaf ((openSiteIso e).hom ≫ F) ↔ IsOpenSheaf X F := by
  rw [isSheaf_iff_isColimitDiagram_op]
  constructor
  · intro h U S
    exact (cover_descent_iff e F S).1 (h _ _ (isCoveringSieve_coverOnY e S))
  · intro h U S hS
    have hp := (cover_descent_iff e F (oldCover e hS)).2 (h _ (oldCover e hS))
    have hS' : coverOnY e (oldCover e hS) = S := by
      change e.opensCongr.symm '' (e.opensCongr '' S) = S
      have h : (fun V ↦ e.opensCongr.symm (e.opensCongr V)) = id :=
        funext fun V ↦ e.opensCongr.symm_apply_apply V
      rw [Set.image_image, h, Set.image_id]
    have hU : e.opensCongr.symm (e.opensCongr U) = U := e.opensCongr.symm_apply_apply U
    change IsColimitDiagram (posetRightCone (· ∈ coverOnY e (oldCover e hS))
      (e.opensCongr.symm (e.opensCongr U)) ≫ _) at hp
    rwa [hS', hU] at hp

/-- The simplicial isomorphism on sheaves induced by the same ordinary open site.
Its underlying presheaf map is precomposition with `openSiteIso`. -/
def sheafSiteIso :
    (OpenSheaves X : SSet.{u + 1}) ≅ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) := by
  let a := FiniteLimitCompletion.preIso (openSiteIso e) spaces.{u}
  refine restrictFullSubcategoryIso a fun z ↦ ?_
  let F := (functionSpaceVertexEquiv (OpenIndex X).op spaces.{u}).symm z
  have hz : functionSpaceVertexEquiv _ _ F = z := Equiv.apply_symm_apply _ _
  change IsOpenSheaf X F ↔ IsSheaf ((functionSpaceVertexEquiv _ _).symm
    (((pre (openSiteIso e).hom).app spaces.{u}).app (op ⦋0⦌) z))
  rw [← hz, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact (isSheaf_openSiteIso_iff e F).symm

/-- Comparison on all simplices of the underlying presheaf functors. -/
theorem sheafSiteIso_hom_ι :
    (sheafSiteIso e).hom ≫ (sheavesOfSpace Y spaces.{u}).ι =
      (OpenSheaves X).ι ≫ (pre (openSiteIso e).hom).app spaces.{u} := by
  simp only [sheafSiteIso, restrictFullSubcategoryIso]
  rfl

private theorem evaluatePoint_eq_evalAtVertex :
    evaluatePoint.{u} = (OpenSheaves (Point.{u})).ι ≫ evalAtVertex (pointOpenVertex.{u} ⊤) spaces.{u} := by
  rw [evaluatePoint, arrowEndpoint_eq_evalAtVertex]
  change ((OpenSheaves (Point.{u})).ι ≫ (pre pointOpenIntervalIso.{u}.hom).app spaces.{u}) ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u} = _
  rw [Category.assoc, evalAtVertex_pre, pointOpenIntervalIso_start]

private theorem globalSectionsToSpaces_eq_evalAtVertex :
    globalSectionsToSpaces X = (OpenSheaves X).ι ≫ evalAtVertex
      (SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X)))) spaces.{u} := by
  rw [globalSectionsToSpaces, evaluatePoint_eq_evalAtVertex, ← Category.assoc, globalSections_ι,
    Category.assoc, presheafGlobalSections, evalAtVertex_pre]
  congr 2

private theorem openSiteIso_vertex (U : Opens Y) :
    (openSiteIso e).hom.app (op ⦋0⦌) (posetOpVertex U) =
      SSet.opObjEquiv.symm (nerveVertex (opensOrderIso e U)) := by
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  change (opensOrderIso e)
      ((SSet.opObjEquiv ((nerveOpIso (Opens Y)).hom.app (op ⦋0⦌) (posetOpVertex U))).obj 0) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (opensOrderIso e) (nerveOpIso_hom_app_obj (Opens Y) (posetOpVertex U) (0 : Fin 1))

/-- The comparison commutes strictly with evaluation at every original open. -/
theorem sheafSiteIso_hom_sheafEvaluation (U : Opens Y) :
    (sheafSiteIso e).hom ≫ sheafEvaluation spaces.{u} U =
      (OpenSheaves X).ι ≫ evalAtVertex
        (SSet.opObjEquiv.symm (nerveVertex (ULift.up (e.opensCongr U)))) spaces.{u} := by
  rw [sheafEvaluation, ← Category.assoc, sheafSiteIso_hom_ι, Category.assoc, evalAtVertex_pre,
    openSiteIso_vertex]
  rfl

/-- The comparison commutes with evaluation on the whole open as functors. -/
theorem sheafSiteIso_hom_globalSections :
    (sheafSiteIso e).hom ≫ sheafGlobalSections Y spaces.{u} = globalSectionsToSpaces X := by
  change (sheafSiteIso e).hom ≫ sheafEvaluation spaces.{u} ⊤ = _
  rw [sheafSiteIso_hom_sheafEvaluation, globalSectionsToSpaces_eq_evalAtVertex, e.opensCongr.map_top]

variable [IrreducibleSpace X]

/-- The original projection inverse image, transported to the current sheaf
category, is left adjoint to the current global sections functor. -/
theorem spacePullback_sheafSiteIso_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (spacePullback X ≫ (sheafSiteIso e).hom)
      (sheafGlobalSections Y spaces.{u}) := by
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (spacePullback_isLeftAdjoint X)
    (isQuasicategoryLeftAdjoint_of_iso (sheafSiteIso e))
  have hΓ : (sheafSiteIso e).inv ≫ globalSectionsToSpaces X = sheafGlobalSections Y spaces.{u} := by
    rw [← sheafSiteIso_hom_globalSections e, Iso.inv_hom_id_assoc]
  exact hΓ ▸ h

variable [Small.{u} Y]

/-- The transported original projection inverse image agrees up to homotopy with
the current constant sheaf functor, by uniqueness of the left adjoint of the same
global sections functor. -/
theorem areHomotopic_spacePullback_sheafSiteIso_constantSheafFunctor :
    AreHomotopic (spacePullback X ≫ (sheafSiteIso e).hom) (constantSheafFunctor Y) :=
  (spacePullback_sheafSiteIso_isLeftAdjoint e).areHomotopic_leftAdjoint_of_universe
    (constantSheafFunctor_isLeftAdjoint Y)

include e in
/-- Trivial shape in the current sheaf API for the given space `Y`, computed via
the mounted irreducible shape theorem on the same open site. -/
theorem hasTrivialSheafShape_of_homeomorph : HasTrivialSheafShape Y := by
  apply (hasTrivialSheafShape_iff_areHomotopic Y).2
  have h := (areHomotopic_spacePullback_sheafSiteIso_constantSheafFunctor e).symm.comp_right
    (sheafGlobalSections Y spaces.{u})
  rwa [Category.assoc, sheafSiteIso_hom_globalSections e,
    ← shapeFunctor, shapeFunctor_eq_id] at h

/-- An irreducible small space has trivial shape for its actual constant sheaf
and global sections adjunction. -/
theorem hasTrivialSheafShape_of_irreducible [IrreducibleSpace Y] : HasTrivialSheafShape Y := by
  let e := equivShrink.{u} Y
  let : TopologicalSpace (Shrink.{u} Y) := TopologicalSpace.induced e.symm ‹TopologicalSpace Y›
  let homeo : Y ≃ₜ Shrink.{u} Y :=
    { toEquiv := e
      continuous_toFun := by
        rw [continuous_induced_rng]
        convert continuous_id
        ext x
        exact e.symm_apply_apply x
      continuous_invFun := continuous_induced_dom }
  let : IrreducibleSpace (Shrink.{u} Y) := homeo.irreducibleSpace_iff.1 inferInstance
  exact hasTrivialSheafShape_of_homeomorph homeo

end
end HigherToposTheory.IrreducibleSpaceShape
