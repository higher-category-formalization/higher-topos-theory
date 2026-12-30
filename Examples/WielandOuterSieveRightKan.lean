module

import HigherToposTheory.Chapter7.WielandOuterNativeProbeComparison
import HigherToposTheory.Chapter7.WielandLoopSpaceSheaf
import all HigherToposTheory.Chapter7.WielandLoopMappingComparison
import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf
import HigherToposTheory.Chapter4.SpacesLimitExistence

/-! The loop-space diagram on a sieve containing the level-one projection
and the identity at level zero. -/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.PointwiseKanExtension (coLinkProjection)
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandOuterSieveRightKan

noncomputable section

private abbrev I := orbitInclusion 2
private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev V : WielandObj 2 := ⟨0⟩
private abbrev π₀ : U ⟶ V := proj (Nat.zero_le 1)
private abbrev R : Sieve (I.obj V) := ⊤
private abbrev s := R.arrows.categoryMk (𝟙 (I.obj V)) trivial
private abbrev t := R.arrows.categoryMk (I.map π₀) trivial

private def triangle : CostructuredArrow (outerProjection I R) s :=
  CostructuredArrow.mk (Y := (⟨t, CostructuredArrow.mk (𝟙 (I.obj U))⟩ : Total I R))
    (ObjectProperty.homMk (Over.homMk (I.map π₀) (Category.comp_id _)))

private abbrev loops :=
  orbitFactorizationDiagram R (circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2)))

example :
    ∃ H : LeftExtensionCylinder (opFunctor.map (orbitOuterIndexMap R)) ⟶ spaces.{0}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H = opFunctor.map loops := by
  obtain ⟨_, _, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨H, hSource, _, _⟩ := hE loops
  exact ⟨H, hSource⟩

example :
    let f := (CostructuredArrow.proj (outerProjection I R) s ⋙ outerProjection I R).map
      ((pushProbeAdj I R s).unit.app triangle)
    f.hom.left = I.map π₀ ∧ ¬ IsIso f := by
  dsimp only [Functor.comp_map]
  change ((pushProbeAdj I R s).unit.app triangle).left.base.hom.left = I.map π₀ ∧
    ¬ IsIso ((pushProbeAdj I R s).unit.app triangle).left.base
  rw [unit_outer]
  refine ⟨rfl, fun h ↦ ?_⟩
  let : IsIso triangle.hom := h
  have hπ : IsIso (I.map π₀) := R.arrows.diagram.map_isIso triangle.hom
  have : IsIso π₀ := isIso_of_reflects_iso π₀ I
  exact Nat.not_succ_le_zero 0 (le_of_hom (inv π₀))

-- The native comma retains the actual moving morphism of factorizations.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let f := (pushProbeAdj I R s).unit.app triangle
    let edge := ULift.up (opObjEquiv.symm (nerve.edgeMk f).edge)
    (coLinkProjection (orbitOuterIndexMap R)
      (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _)).app (Opposite.op ⦋1⦌)
        ((orbitOuterCommaIso R s).hom.app (Opposite.op ⦋1⦌) edge) =
      ULift.up (opObjEquiv.symm (nerve.edgeMk f.left).edge) := by
  dsimp only
  let f := (pushProbeAdj I R s).unit.app triangle
  have h := congrArg (fun k ↦ k.app (Opposite.op ⦋1⦌)
      (ULift.up (opObjEquiv.symm (nerve.edgeMk f).edge)))
    (orbitOuterCommaIso_projection R s)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  refine h.trans ?_
  apply ULift.ext
  apply opObjEquiv.injective
  change ((nerve.edgeMk f).map (nerveMap (CostructuredArrow.proj (outerProjection I R) s))).edge =
    (nerve.edgeMk f.left).edge
  congr 1
  apply nerve.homEquiv.injective
  exact (nerve.homEquiv_edgeMk_map_nerveMap f
    (CostructuredArrow.proj (outerProjection I R) s)).trans (nerve.homEquiv_edgeMk f.left).symm

example :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ c = loops ∧ IsLimitDiagram c := by
  let F := circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))
  let probe := ObjectProperty.ι (fun a : CostructuredArrow I (I.obj V) ↦ R a.hom) ⋙
    CostructuredArrow.proj I (I.obj V)
  let diagram := (SSet.uliftFunctor.{1,0}).map (opFunctor.map (nerveMap probe)) ≫ F
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj
    (nerve (ObjectProperty.FullSubcategory (fun a : CostructuredArrow I (I.obj V) ↦ R a.hom))).op) :=
      fun _ ↦ small_ulift _
  obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces diagram
  obtain ⟨_, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨_, _, _, hTotal, _⟩ := exists_orbitOuterIteratedLimit_of_eligibleCone R F hE c hc hLim
  refine ⟨liftedConeMap (totalCompose I R) ≫ c, ?_, hTotal⟩
  change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map
    ((SSet.uliftFunctor.{1,0}).map (opFunctor.map (nerveMap (totalCompose I R)))) ≫ c = _
  rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, Functor.id_map, hc]
  exact lifted_probeDiagram I R F

-- The leg from the level-zero identity is the opposite of the actual projection.
example :
    orbitOuterCommaTriangle R s triangle =
      (nerve.edgeMk (ObjectProperty.homMk
        (Over.homMk (I.map π₀) (Category.comp_id _)) : t ⟶ s).op).edge :=
  orbitOuterCommaTriangle_eq R s triangle

example :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj
        (nerve (CostructuredArrow (outerProjection I R) s)).op) ⟶ spaces.{0},
      IsLimitDiagram c ∧ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫ c) := by
  obtain ⟨_, _, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨c, _, _, hLim, hFiber, _⟩ := exists_orbitOuterPointwiseLimit R
    (circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))) hE s
  exact ⟨c, hLim, hFiber⟩

-- The canonical counit cone and the supplied period-four loop cone compare
-- in the strict slice over the total factorization diagram.
set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0})
      (hq : simplicialLeftConeDiagram.app _ ≫ q = loops),
      IsLimitDiagram q ∧
      ∃ (d : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0})
        (hd : simplicialLeftConeDiagram.app _ ≫ d = loops)
        (e : (simplicialOvercategory loops).Edge
          ((simplicialOvercategoryVertexEquiv loops).symm ⟨q, hq⟩)
          ((simplicialOvercategoryVertexEquiv loops).symm ⟨d, hd⟩)),
        IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection loops))) := by
  let F := circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))
  obtain ⟨_, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨_, _, c, hcLim, e, he⟩ := exists_orbitOuterCounitLimitComparison R F hE q hq hqLim d hd hdLim
  exact ⟨c.target, c.target_base, hcLim, d, hd, e, he⟩

private abbrev periodFourSheaf := circleLoopSpaceSheaf 2 (wielandCircleCG 2 2)

-- The underlying native sheaf diagram agrees on all simplices with the
-- period-four input used by the original outer Kan construction.
example :
    nativeOrbitDiagram periodFourSheaf.val =
      circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2)) := by
  rw [circleLoopSpaceSheaf_val]
  exact printedPresheafMap_circleLoopSpacePresheaf 2 _

-- The comparison follows the original moving total edge, whose outer
-- projection is noninvertible and whose probe is unchanged by the unit.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
example :
    let moving := SiteSheaves.uliftEdge (opEdge (nerve.edgeMk ((pushProbeAdj I R s).unit.app triangle).left))
    ∃ (E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0})
      (h : SSet.Homotopy
        (orbitOuterIndexMap R ≫ orbitOuterExtensionDiagram R (nativeOrbitDiagram periodFourSheaf.val) E)
        (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram periodFourSheaf.val))),
      homMk (moving.map _) ≫ homMk (homEdge h _) =
        homMk (homEdge h _) ≫ homMk (moving.map _) := by
  let F := nativeOrbitDiagram periodFourSheaf.val
  obtain ⟨E, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨θ, _, _, _, _, _⟩ := exists_orbitOuterCounitLimitComparison R F hE q hq hqLim d hd hdLim
  obtain ⟨h, _⟩ := exists_orbitOuterNativeProbeComparison R periodFourSheaf.val θ.opCounit
  exact ⟨E, h, SliceClassification.homEdge_naturality h _⟩

-- The transposed comparison follows the original level-zero to level-one
-- restriction in the opposite index. The forward site arrow is the projection.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
example :
    let e := SiteSheaves.uliftEdge (opEdge (nerve.edgeMk triangle.hom))
    let a := ULift.up (opObjEquiv.symm (nerveVertex triangle.left))
    ∃ (E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0})
      (ε : SSet.Homotopy (E ≫ (MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) (𝟙 _))
      (h : SSet.Homotopy (nativeOuterDomainDiagram R periodFourSheaf.val)
        (orbitOuterExtensionDiagram R (nativeOrbitDiagram periodFourSheaf.val) E)),
      homMk (e.map _) ≫ homMk (homEdge h _) = homMk (homEdge h _) ≫ homMk (e.map _) ∧
      homMk (homEdge (SliceClassification.homotopyPrecomp (orbitOuterIndexMap R) h) a) ≫
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram periodFourSheaf.val) ε) a) =
        homMk (homEdge (nativeFactorizationRestriction R periodFourSheaf.val) a) ≫
          homMk (homEdge (SliceClassification.homotopyPrecomp
            ((SSet.uliftFunctor.{1,0}).map (opFunctor.map (nerveMap (totalProj I R))))
            (nativeOrbitCounitHomotopy periodFourSheaf.val)) a) ∧
      ((e.map (nativeOuterDomainDiagram R periodFourSheaf.val))).edge =
        ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk (I.map π₀)))).map
          (presheaves.vertexEquiv (nerve (FiniteSite 2))
            ((SieveComponents.orbitRightExtension 2).app (op ⦋0⦌) periodFourSheaf.val))).edge := by
  let F := nativeOrbitDiagram periodFourSheaf.val
  obtain ⟨E, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨θ, hθ, _, _, _, _⟩ := exists_orbitOuterCounitLimitComparison R F hE q hq hqLim d hd hdLim
  obtain ⟨h, hh⟩ := exists_orbitOuterNativeDomainComparison R periodFourSheaf.val θ hθ
  exact ⟨E, θ.opCounit, h, SliceClassification.homEdge_naturality h _, hh _,
    nativeOuterDomainDiagram_edge R periodFourSheaf.val triangle.hom⟩

-- At the two ends of the same moving projection, the native extension
-- value and the pointwise outer extension value agree up to isomorphism.
example :
    ∃ E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0},
      let F := periodFourSheaf.val
      let G := nativeOuterDomainDiagram R F
      let H := orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E
      Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) (orbitOuterVertex R s)) ≅
        HomotopyCategory.mk (H.app (op ⦋0⦌) (orbitOuterVertex R s))) ∧
      Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) (orbitOuterVertex R t)) ≅
        HomotopyCategory.mk (H.app (op ⦋0⦌) (orbitOuterVertex R t))) := by
  obtain ⟨E, _, hE⟩ := exists_orbitOuterRightExtension R
  exact ⟨E, nonempty_iso_nativeOuterDomain_at_orbit R periodFourSheaf.val hE V (𝟙 (I.obj V)) trivial,
    nonempty_iso_nativeOuterDomain_at_orbit R periodFourSheaf.val hE U (I.map π₀) trivial⟩

-- The same mate from the original #2326 counit gives the value isomorphisms
-- at both ends of the noninvertible projection.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
example :
    let e := SiteSheaves.uliftEdge (opEdge (nerve.edgeMk triangle.hom))
    let F := periodFourSheaf.val
    let A := (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op
    let B := (SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op
    ∃ (E : (ihom A).obj spaces.{0} ⟶ (ihom B).obj spaces.{0})
      (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
      (θ : AdjunctionUnitTransformation (opFunctor.map E)
        (opFunctor.map ((MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0})))
      (hθ : letI : ((ihom A).obj spaces.{0}).op.Quasicategory :=
        LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
      (h : SSet.Homotopy (nativeOuterDomainDiagram R F)
        (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E)),
      homMk (e.map _) ≫ homMk (homEdge h _) = homMk (homEdge h _) ≫ homMk (e.map _) ∧
      homMk (homEdge h (orbitOuterVertex R s)) =
        (orbitOuterNativeIdentityValueIso R F hE θ hθ V (𝟙 (I.obj V)) trivial).hom ∧
      homMk (homEdge h (orbitOuterVertex R t)) =
        (orbitOuterNativeIdentityValueIso R F hE θ hθ U (I.map π₀) trivial).hom ∧
      (∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj
          (nerve (CostructuredArrow (outerProjection I R) t)).op) ⟶ spaces.{0},
        IsLimitDiagram q ∧ IsLimitDiagram (liftedConeMap (includeProbe I R t) ≫ q) ∧
        (limitConeLeg q (orbitOuterIdentityCommaVertex R U (I.map π₀) trivial)).edge =
          (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit)
            (ULift.up (opObjEquiv.symm (nerveVertex triangle.left)))).edge) := by
  let F := nativeOrbitDiagram periodFourSheaf.val
  obtain ⟨E, hAdj, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hAdj
  obtain ⟨θ, hθ, _, _, _, _⟩ := exists_orbitOuterCounitLimitComparison R F hAdj q hq hqLim d hd hdLim
  obtain ⟨h, hm⟩ := exists_orbitOuterNativeDomainComparison R periodFourSheaf.val θ hθ
  refine ⟨E, hE, θ, hθ, h, SliceClassification.homEdge_naturality h _,
    orbitOuterNativeDomainComparison_identity R periodFourSheaf.val hE θ hθ h V (𝟙 (I.obj V))
      trivial (hm _),
    orbitOuterNativeDomainComparison_identity R periodFourSheaf.val hE θ hθ h U (I.map π₀)
      trivial (hm _), ?_⟩
  obtain ⟨q₁, _, _, hq₁Lim, hq₁FiberLim, hLeg⟩ :=
    exists_orbitOuterPointwiseLimit_counit_identity R F hE θ hθ U (I.map π₀) trivial
  exact ⟨q₁, hq₁Lim, hq₁FiberLim, hLeg⟩

-- The original total counit cone transports along the selected native
-- counit to a limiting cone on the period-four native round-trip probes.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op
    ∃ H : simplicialLeftCone K ⊗ (Δ[1] : SSet.{1}) ⟶ spaces.{0},
      EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H ∧
        IsLimitDiagram (SSet.ι₀ ≫ H) ∧ IsLimitDiagram (SSet.ι₁ ≫ H) ∧
        simplicialLeftConeDiagram.app K ≫ SSet.ι₁ ≫ H =
          orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram periodFourSheaf.val) := by
  let F := nativeOrbitDiagram periodFourSheaf.val
  obtain ⟨_, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨_, _, c, hc, _, _⟩ := exists_orbitOuterCounitLimitComparison R F hE q hq hqLim d hd hdLim
  obtain ⟨_, _, H, h₀, _, hEq, hLim, hBase⟩ :=
    exists_orbitOuterCounitCone_nativeTransport R periodFourSheaf.val c hc
  exact ⟨H, hEq, h₀.symm ▸ hc, hLim, hBase⟩

end
end HigherToposTheoryExamples.WielandOuterSieveRightKan
