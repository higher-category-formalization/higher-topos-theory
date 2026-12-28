module
public import HigherToposTheory.Chapter7.DisjointEtaleChartVerticalTransport
import all HigherToposTheory.Chapter7.DisjointEtaleChartVerticalTransport
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints
import all HigherToposTheory.Chapter7.DisjointEtaleChartDirectJoin
import all HigherToposTheory.Chapter7.DisjointEtaleChartClassifierClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeJoin
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeUnitPrism
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartCounitClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClassifierEdge
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public noncomputable section
open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PresentableRepresentability
open scoped Simplicial
namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
universe u
set_option backward.isDefEq.respectTransparency false

local notation "W" => chartOppositeStrictTransport
local notation "Q" => toSimplicialGeometricHomotopyCategory


open HigherToposTheory.NativeCoherentOpposite (opHom)

private abbrev atTest (y : spaces.{u} _⦋0⦌) :=
  mapHomotopyCategory (PointwiseIsomorphisms.evaluation
    ((SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u}) spaces.{u+1} (ULift.up y))

private abbrev classifierMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOriginalOppositeKan I y ⟶ chartOppositeStrictSourceKan I y :=
  ObjectProperty.homMk (chartOppositeClassifierHomMap I y)

private theorem inverse_at {P : ChartSourcePrism.{u}} [IsIso (chartPrismClass P)]
    (y : spaces.{u} _⦋0⦌) {X Y : KanCat.{u+1}} (m : X ⟶ Y)
    [IsIso (homMk (spacesEdgeOfHom m))]
    {hs : (atTest y).obj (chartSectionDiagramObject (SSet.ι₀ ≫ P)) = HomotopyCategory.mk (spaces.ofKan X)}
    {ht : HomotopyCategory.mk (spaces.ofKan Y) = (atTest y).obj (chartSectionDiagramObject (SSet.ι₁ ≫ P))}
    (h : (atTest y).map (chartPrismClass P) =
      eqToHom hs ≫ homMk (spacesEdgeOfHom m) ≫ eqToHom ht) :
    (atTest y).map (asIso (chartPrismClass P)).inv =
      eqToHom ht.symm ≫ inv (homMk (spacesEdgeOfHom m)) ≫ eqToHom hs.symm := by
  apply (cancel_epi ((atTest y).map (chartPrismClass P))).1
  rw [← Functor.map_comp, asIso_inv, IsIso.hom_inv_id, (atTest y).map_id, h]
  simp

private theorem directIso (I : Type u) (y : spaces.{u} _⦋0⦌) : IsIso (homMk (spacesEdgeOfHom (chartDirectCounitKanMap I y))) := by
    refine isIso_homMk_of_edge_eq (kanOrdinaryEdge (chartDirectCounitKanMap I y)) _ rfl
      (kanOrdinaryEdge_isIso _ ?_)
    change simplicialGeometricWeakEquivalences (chartStrictSingularCounitMap I y)
    apply geometric_of_localized_iso
    rw [chartStrictSingularCounitMap_eq]
    have : IsIso ((Q).map ((cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).map
        (chartStrictObject (chartSmallYonedaSource I)) (chartStrictObject y))) :=
      Localization.inverts (Q) simplicialGeometricWeakEquivalences _
        (cgGeometricRealization_unit_weakEquivalence _)
    exact IsIso.comp_isIso

local notation "H" => SimplicialGeometricHomotopyCategory

private def readPoint (X : KanCat.{u+1}) :
    (𝟙_ H ⟶ (Q).obj X.obj) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u+1}) ⟶ HomotopyCategory.mk (spaces.ofKan X)) :=
  (geometricPointEquiv X.obj).symm.trans
    (spacesπ₀CorepresentableBy.homEquiv (Y := HomotopyCategory.mk (spaces.ofKan X))).symm

private theorem readPoint_map {X Y : KanCat.{u+1}} (m : X ⟶ Y) (a : 𝟙_ H ⟶ (Q).obj X.obj) :
    readPoint X a ≫ homMk (spacesEdgeOfHom m) = readPoint Y (a ≫ (Q).map m.hom) := by
  apply spacesπ₀CorepresentableBy.homEquiv.injective
  refine (spacesπ₀CorepresentableBy.homEquiv_comp _ _).trans ?_
  have hx : spacesπ₀CorepresentableBy.homEquiv (readPoint X a) =
      (geometricPointEquiv X.obj).symm a := Equiv.apply_symm_apply _ _
  have hy : spacesπ₀CorepresentableBy.homEquiv (readPoint Y (a ≫ (Q).map m.hom)) =
      (geometricPointEquiv Y.obj).symm (a ≫ (Q).map m.hom) := Equiv.apply_symm_apply _ _
  rw [hx, hy]
  exact (Equiv.eq_symm_apply _).mpr (geometricPointEquiv_map_class m a)

private theorem cancelVerticals {C : Type*} [Category* C]
    {A B C' D E' : C} {a b c d e f g h i j : C}
    {u : A ⟶ B} {v : B ⟶ D} {w : C' ⟶ D} {z : E' ⟶ D}
    [IsIso w] [IsIso z]
    {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {s : g ⟶ h} {t : i ⟶ j}
    {pa : a = A} {pb : B = b} {qc : c = B} {qd : D = d} {re : e = D} {rf : C' = f}
    {sg : g = C'} {sh : D = h} {ti : i = D} {tj : E' = j}
    (hp : p = eqToHom pa ≫ u ≫ eqToHom pb)
    (hq : q = eqToHom qc ≫ v ≫ eqToHom qd)
    (hr : r = eqToHom re ≫ inv w ≫ eqToHom rf)
    (hs : s = eqToHom sg ≫ w ≫ eqToHom sh)
    (ht : t = eqToHom ti ≫ inv z ≫ eqToHom tj)
    (aa : A = a) (bc : b = c) (de : d = e) (fg : f = g) (hi : h = i) (jj : j = E') :
    eqToHom aa ≫ p ≫ eqToHom bc ≫ q ≫ eqToHom de ≫ r ≫ eqToHom fg ≫ s ≫
      eqToHom hi ≫ t ≫ eqToHom jj ≫ z = u ≫ v := by
  subst p q r s t a b c d e f g h i j
  simp

private theorem cancelMapped {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B M N R : D} {a b c d e f g h i j X Y : C}
    {u : A ⟶ B} {v : B ⟶ N} {w : M ⟶ N} {z : R ⟶ N}
    [IsIso w] [IsIso z]
    {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {s : g ⟶ h} {t : i ⟶ j}
    {pa : F.obj a = A} {pb : B = F.obj b} {qc : F.obj c = B} {qd : N = F.obj d}
    {re : F.obj e = N} {rf : M = F.obj f} {sg : F.obj g = M} {sh : N = F.obj h}
    {ti : F.obj i = N} {tj : R = F.obj j}
    (hp : F.map p = eqToHom pa ≫ u ≫ eqToHom pb)
    (hq : F.map q = eqToHom qc ≫ v ≫ eqToHom qd)
    (hr : F.map r = eqToHom re ≫ inv w ≫ eqToHom rf)
    (hs : F.map s = eqToHom sg ≫ w ≫ eqToHom sh)
    (ht : F.map t = eqToHom ti ≫ inv z ≫ eqToHom tj)
    (xa : X = a) (bc : b = c) (de : d = e) (fg : f = g) (hi : h = i) (jy : j = Y)
    (ax : A = F.obj X) (yr : F.obj Y = R) :
    eqToHom ax ≫ F.map (((eqToHom xa ≫ p ≫ eqToHom bc ≫ q) ≫ eqToHom de ≫ r) ≫
      eqToHom fg ≫ s ≫ eqToHom hi ≫ t ≫ eqToHom jy) ≫ eqToHom yr ≫ z = u ≫ v := by
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  exact cancelVerticals hp hq hr hs ht _ _ _ _ _ _

set_option maxHeartbeats 400000 in
private theorem printed_at (I : Type u) (y : spaces.{u} _⦋0⦌)
    (hs : HomotopyCategory.mk (spaces.ofKan (chartOriginalOppositeKan I y)) =
      (atTest y).obj (chartSectionDiagramObject
        (printedCovariantYonedaRestriction (chartSmallYonedaSource I))))
    (ht : (atTest y).obj (chartSectionDiagramObject (mappingSpaceDiagram
        (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u}))) =
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan (chartSmallYonedaSource I) y))) :
    eqToHom hs ≫ (atTest y).map (chartPrintedToDirectIso I).hom ≫
      eqToHom ht ≫ homMk (spacesEdgeOfHom (chartDirectCounitKanMap I y)) =
    homMk (spacesEdgeOfHom (classifierMap I y)) ≫ homMk (spacesEdgeOfHom (chartOppositeRaisedMap I y)) := by
  have := chartPulledUnitPrism_isIso I
  have := chartDirectCounitPrism_isIso I
  have hu : IsIso (homMk (spacesEdgeOfHom (directUnitComponent I y))) :=
    isIso_homMk_of_edge_eq (kanOrdinaryEdge (directUnitComponent I y)) _ rfl
      (kanOrdinaryEdge_isIso _ (cgGeometricRealization_unit_weakEquivalence
        (strictAnchor I ⟶[SSet.{u+1}] chartStrictObject y)))
  have hd := directIso I y
  have t₁ := chartPrismClass_at _ y (classifierMap I y) (chartClassifierPrism_vertical I y)
  have h₁ := t₁.choose_spec.choose_spec
  have t₂ := chartPrismClass_at (chartPulledOppositePrism I) y (chartOppositeRaisedMap I y) (chartOppositeRaisedMap_vertical I y)
  have h₂ := t₂.choose_spec.choose_spec
  have t₃ := chartPrismClass_at (chartPulledUnitPrism I) y (directUnitComponent I y) ((chartUnitVerticals_eq I y).trans (directUnit_vertical I y))
  have h₃ := t₃.choose_spec.choose_spec
  have t₄ := chartPrismClass_at (chartDirectUnitPrism I) y (directUnitComponent I y) (directUnit_vertical I y)
  have h₄ := t₄.choose_spec.choose_spec
  have t₅ := chartPrismClass_at (chartDirectCounitPrism I) y (chartDirectCounitKanMap I y) (chartDirectCounitPrism_vertical I y)
  have h₅ := t₅.choose_spec.choose_spec
  have hi₃ := inverse_at (P := chartPulledUnitPrism I) y (directUnitComponent I y) (hs := congrArg HomotopyCategory.mk t₃.choose) (ht := congrArg HomotopyCategory.mk t₃.choose_spec.choose.symm) h₃
  have hi₅ := inverse_at (P := chartDirectCounitPrism I) y (chartDirectCounitKanMap I y) (hs := congrArg HomotopyCategory.mk t₅.choose) (ht := congrArg HomotopyCategory.mk t₅.choose_spec.choose.symm) h₅
  exact cancelMapped (atTest y) h₁ h₂ hi₃ h₄ hi₅
    (congrArg chartSectionDiagramObject (chartClassifierPrism_source I).symm)
    (congrArg chartSectionDiagramObject (chartClassifierPrism_target I))
    (congrArg chartSectionDiagramObject (chartOppositePrism_join I))
    (congrArg chartSectionDiagramObject (chartStrictPrism_join I))
    (congrArg chartSectionDiagramObject (chartDirectPrism_join I).symm)
    (congrArg chartSectionDiagramObject (chartDirectCounitPrism_source I)) hs ht

private theorem printed_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y)
    (hs : HomotopyCategory.mk (spaces.ofKan (chartOriginalOppositeKan I y)) =
      (atTest y).obj (chartSectionDiagramObject
        (printedCovariantYonedaRestriction (chartSmallYonedaSource I))))
    (ht : (atTest y).obj (chartSectionDiagramObject (mappingSpaceDiagram
        (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u}))) =
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan (chartSmallYonedaSource I) y))) :
    readPoint (chartOriginalOppositeKan I y) (singularMappingEdgeClass (opEdge e)) ≫
      eqToHom hs ≫ (atTest y).map (chartPrintedToDirectIso I).hom ≫ eqToHom ht =
    chartSingularKanPoint _ _ (singularMappingEdgeClass e) := by
  have hd : IsIso (homMk (spacesEdgeOfHom (chartDirectCounitKanMap I y))) :=
    directIso I y
  apply (cancel_mono (homMk (spacesEdgeOfHom (chartDirectCounitKanMap I y)))).1
  simp only [Category.assoc]
  rw [printed_at I y hs ht, ← Category.assoc, readPoint_map, readPoint_map]
  change _ = readPoint (chartSingularMappingKan (chartSmallYonedaSource I) y) (singularMappingEdgeClass e) ≫ _
  rw [readPoint_map]
  apply congrArg (readPoint (chartDirectRaisedKan I y))
  change (_ ≫ (Q).map (chartOppositeClassifierHomMap I y)) ≫
      (Q).map (chartOppositeCounitNormalizedMap I y ≫ chartOppositeCounitSingularHomTransport I y) = _
  rw [Functor.map_comp, Category.assoc, chartDirectOppositePrismVerticals_edge]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
