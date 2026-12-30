module

public import HigherToposTheory.Chapter7.WielandExactPoint
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter7.SpaceColimitComponents
public import HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
public import HigherToposTheory.Chapter5.SmallFilteredSubposetsOfSpaces
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter5.SmallFilteredSubposetsOfSpaces
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
import HigherToposTheory.Chapter6.LocalicSheafEquivalence
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.PresheafReflections
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The space-valued stalk of Wieland's orbit site

For [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755),
restrict an actual sheaf to the zero-translation projections and take its colimit in spaces.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

/-- The opposite of the original cofiltered projection tower, indexed by increasing levels. -/
def projectionTowerOp : ℕ ⥤ (WielandObj p)ᵒᵖ :=
  opOp ℕ ⋙ (wielandProjectionTower p).op

@[simp] theorem projectionTowerOp_map {n m : ℕ} (h : n ≤ m) :
    (projectionTowerOp p).map (homOfLE h) = (proj (p := p) h).op := rfl

/-- The lifted nerve of the increasing tower. -/
abbrev TowerIndex := SSet.uliftFunctor.{1,0}.obj (nerve ℕ)

instance : FunctorToTypes.Small.{0} TowerIndex := small_uliftFunctor_nerve ℕ

/-- The canonical index map into the argument of the printed presheaf category. -/
def spaceStalkTower : TowerIndex ⟶ SSet.uliftFunctor.{1,0}.obj (nerve (WielandObj p)).op :=
  SSet.uliftFunctor.map (nerveMap (projectionTowerOp p) ≫ (nerveOpIso _).hom)

/-- A tower arrow acts by the original equivariant projection, including on its
specified nerve one-simplex. -/
theorem spaceStalkTower_projection {n m : ℕ} (h : n ≤ m) :
    (spaceStalkTower p).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (homOfLE h))) =
      ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ (proj (p := p) h))) := by
  change ULift.up ((nerveOpIso _).hom.app (op ⦋1⦌) ((nerveMap (projectionTowerOp p)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (homOfLE h)))) = _
  rw [nerveMap_app_mk₁, projectionTowerOp_map]
  apply congrArg ULift.up
  apply opObjEquiv.injective
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem filtered_towerIndex : HigherToposTheory.IsFiltered TowerIndex := by
  have h : HigherToposTheory.IsFiltered (nerve ℕ) := isFiltered_nerve_iff_ordinary.2 inferInstance
  rw [IsFiltered, ← Cardinal.lift_aleph0.{1,0}]
  exact (isKappaFiltered_lift_iff.{1,0,1} _ _).2
    ((isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{0,1} _ _).2
        ((isKappaFiltered_iff_shared _ _).1 h)))

/-- The actual functor from orbit sheaves to spaces, taking the colimit over the tower. -/
def spaceStalk : (wielandInfinitySheaves p : SSet.{1}) ⟶ spaces.{0} :=
  (wielandInfinitySheaves p).ι ≫ (pre (spaceStalkTower p)).app spaces ≫ spaceColimitFunctor TowerIndex

/-- The image of an original sheaf arrow is the apex edge of a colimit
transformation extending its restriction to the projection tower. -/
theorem spaceStalk_colimitTransformation {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) :
    ∃ Q, IsColimitTransformation
      (uncurry (SSet.yonedaEquiv.symm
        ((f.map (wielandInfinitySheaves p).ι).map ((pre (spaceStalkTower p)).app spaces)).edge)) Q ∧
      transformationEdge Q (simplicialRightConeVertex TowerIndex) =
        SSet.yonedaEquiv.symm (f.map (spaceStalk p)).edge := by
  refine ⟨_, isColimitTransformation_spaceColimitTransformation _, ?_⟩
  rw [transformationEdge_spaceColimitTransformation, curry_uncurry]
  simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, spaceStalk, Category.assoc]

/-- The stalk preserves finite limits. -/
theorem isLeftExact_spaceStalk : IsLeftExact (spaceStalk p) := by
  let : ((ihom TowerIndex).obj spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves (nerve (WielandObj p))).Quasicategory := functorSimplicialSet_quasicategory _ _
  let hX := isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)
  let : (wielandInfinitySheaves p : SSet.{1}).Quasicategory := hX.connectivityAmbient.quasicategory
  obtain ⟨L, hL, _⟩ := isGeometricPushforward_sheavesOnSite_ι (wielandInfinityTopology p)
  have hcol : IsLeftExact (spaceColimitFunctor TowerIndex) := by
    rw [← FunctorFilteredColimits.colimitFunctorFromSection_spacesLeftExactColimit _ filtered_towerIndex]
    exact (FunctorFilteredColimits.spacesLeftExactColimit _ filtered_towerIndex).leftExact
  exact (hL.isLeftExact_right hX.admitsFiniteColimits_op).comp ((isLeftExact_pre_spaces _).comp hcol)

/-- The site vertex at a stage of the lifted index. -/
abbrev orbitStage (i : TowerIndex _⦋0⦌) : (nerve (WielandObj p)) _⦋0⦌ :=
  opObjEquiv ((spaceStalkTower p).app (op ⦋0⦌) i).down

/-- The actual orbit arrow whose opposite is the image of a tower edge. -/
def orbitRefinement {i k : TowerIndex _⦋0⦌} (e : Edge i k) : Edge (orbitStage p k) (orbitStage p i) :=
  let g := e.map (spaceStalkTower p)
  Edge.mk (opObjEquiv g.edge.down) (by
    have h := congrArg (fun z ↦ opObjEquiv z.down) g.tgt_eq
    rw [SSet.δ_opObjEquiv]
    exact h) (by
    have h := congrArg (fun z ↦ opObjEquiv z.down) g.src_eq
    rw [SSet.δ_opObjEquiv]
    exact h)

/-- The stage indexed by `n` is the original orbit of level `n`. -/
theorem orbitStage_nat (n : ℕ) :
    orbitStage p (ULift.up (nerveEquiv.symm n)) = nerveEquiv.symm (⟨n⟩ : WielandObj p) := by
  apply ComposableArrows.ext₀
  exact (nerveOpIso_hom_app_obj (WielandObj p) _ 0).trans rfl

/-- Each orbit is a stage of the projection tower. -/
theorem orbitStage_surjective : Function.Surjective (orbitStage p) := by
  intro c
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective c
  exact ⟨ULift.up (nerveEquiv.symm X.level), orbitStage_nat p X.level⟩

private instance : TowerIndex.Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance

private instance : CategoryTheory.IsFiltered TowerIndex.HomotopyCategory :=
  CategoryTheory.IsFiltered.of_equivalence (OrdinaryPresheafDensity.liftedNerveHomotopyFunctor (J := ℕ)).asEquivalence

private abbrev orbitDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :=
  spaceStalkTower p ≫ presheaves.vertexEquiv _ F

private theorem orbitDiagram_vertex (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    functionSpaceVertexEquiv _ _ (orbitDiagram p F) =
      ((pre (spaceStalkTower p)).app spaces).app (op ⦋0⦌) F := by
  rw [orbitDiagram, ← functionSpaceVertexEquiv_pre]
  congr 1
  change functionSpaceVertexEquiv _ _ (functorSimplicialSetVertexEquiv _ _ F) = F
  rw [diagramVertexEquiv_eq, Equiv.apply_symm_apply]

/-- If the map on stalks is invertible, any component over a given orbit lifts after
restriction along an actual projection of the given tower. -/
theorem exists_component_lift_spaceStalk {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) (ht : IsIso (homMk (f.map (spaceStalk p)))) (i : TowerIndex _⦋0⦌)
    (y : π₀ (presheaves.kanValue G.val (orbitStage p i)).obj) :
    ∃ (k : TowerIndex _⦋0⦌) (e : Edge i k)
      (x : π₀ (presheaves.kanValue F.val (orbitStage p k)).obj),
      mapπ₀ (presheaves.kanValueMap (f.map (wielandInfinitySheaves p).ι) (orbitStage p k)).hom x =
      mapπ₀ (presheaves.kanRestriction G.val (orbitRefinement p e)).hom y := by
  let g := f.map (wielandInfinitySheaves p).ι
  let φ : Edge (functionSpaceVertexEquiv _ _ (orbitDiagram p F.val))
      (functionSpaceVertexEquiv _ _ (orbitDiagram p G.val)) :=
    (g.map ((pre (spaceStalkTower p)).app spaces)).ofEq (orbitDiagram_vertex p _).symm (orbitDiagram_vertex p _).symm
  have hφ : IsIso (homMk (φ.map (spaceColimitFunctor TowerIndex))) :=
    isIso_homMk_of_edge_eq (f.map (spaceStalk p)) _ rfl ht
  obtain ⟨k, e, x, h⟩ := exists_component_lift_of_isIso_spaceColimitFunctor φ hφ i y
  refine ⟨k, e, x, ?_⟩
  have hv : functionSpaceEdgeValue φ k = presheaves.valueEdge g (orbitStage p k) := by
    apply Edge.ext
    rw [functionSpaceEdgeValue_edge]
    exact congrArg (fun h ↦ h.app (op ⦋1⦌) g.edge) (evalAtVertex_pre (spaceStalkTower p) k)
  have hr : e.map (orbitDiagram p G.val) = presheaves.restrictionEdge G.val (orbitRefinement p e) := by
    apply Edge.ext
    rfl
  rw [hv, hr, spacesπ₀_map_homMk, spacesπ₀_map_homMk] at h
  exact h

private theorem infinitySieve_cover_of_arrow {c d : (nerve (WielandObj p)) _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (g : Edge d c) (hg : S (homMk g)) :
    sieveEquivObjectSieve c S ∈ (wielandInfinityTopology p).sieves c := by
  change S ∈ (infinityGrothendieckTopologyEquivHomotopy _ (wielandInfinityTopology p)) (HomotopyCategory.mk c)
  unfold wielandInfinityTopology infinityGrothendieckTopologyNerveEquiv
  change S ∈ (infinityGrothendieckTopologyEquivHomotopy _
    ((infinityGrothendieckTopologyEquivHomotopy _).symm
      ((grothendieckTopologyEquivOfEquivalence (OrdinarySiteSheaves.nerveOrdinaryEquivalence (WielandObj p))).symm
        (wielandTopology p)))) (HomotopyCategory.mk c)
  rw [Equiv.apply_symm_apply]
  let E := OrdinarySiteSheaves.nerveOrdinaryEquivalence (WielandObj p)
  apply (mem_wielandTopology_iff p _).2
  refine ⟨_, E.functor.map (homMk g), ?_⟩
  change S ((E.functor ⋙ E.inverse).map (homMk g) ≫ E.unitInv.app _)
  rw [E.unitInv.naturality]
  exact S.downward_closed hg _

/-- An equivalence on space-valued stalks gives an effective epimorphism of the original
sheaves: each section component lifts along a singleton covering family. -/
theorem isEffectiveEpimorphism_of_isIso_spaceStalk {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) (ht : IsIso (homMk (f.map (spaceStalk p)))) : IsEffectiveEpimorphism f := by
  apply SiteSheaves.isEffectiveEpimorphism_of_forall_family f
  intro c y
  obtain ⟨i, rfl⟩ := orbitStage_surjective p c
  obtain ⟨k, e, x, hx⟩ := exists_component_lift_spaceStalk p f ht i y
  let g := orbitRefinement p e
  refine ⟨Unit, fun _ ↦ orbitStage p k, fun _ ↦ g, infinitySieve_cover_of_arrow p _ g ?_, fun _ ↦ ⟨x, hx⟩⟩
  exact Sieve.ofArrows_mk _ _ ()

instance : (wielandInfinitySheaves p : SSet.{1}).Quasicategory :=
  (isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)).connectivityAmbient.quasicategory

/-- The stalk reflects equivalences on monomorphisms. -/
theorem reflectsIsoOnMonomorphisms_spaceStalk : ReflectsIsoOnMonomorphisms (spaceStalk p) := by
  intro _ _ f hm ht
  exact (isEffectiveEpimorphism_of_isIso_spaceStalk p f ht).isIso_of_isMonomorphism
    (isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)).connectivityAmbient.exists_isInfinityColimit hm

/-- For an original orbit-sheaf edge, invertibility on the tower stalk implies infinite
connectivity (HTT 6.5.2.16 applied to the stalk in Warning 7.2.2.31). -/
theorem isInfinityConnective_of_isIso_spaceStalk {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) (ht : IsIso (homMk (f.map (spaceStalk p)))) : IsNConnective ⊤ f :=
  ((isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)).reflectsIsoOnMonomorphisms_iff
    (isLeftExact_spaceStalk p)).1 (reflectsIsoOnMonomorphisms_spaceStalk p) f ht

end
end HigherToposTheory.WielandProfiniteSite
