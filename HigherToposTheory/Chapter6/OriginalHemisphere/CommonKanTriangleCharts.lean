module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonKanTriangle
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonTriangleReindexing
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonTriangleTetrahedra
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange KanAmbientComparison BifibrantSliceNerve

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory liftedModelCategory

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "S" => spaces.{u}
local notation "D" => liftedModelEnrichment.{u,u+1,u} V
local notation "B" => DerivedQuillenAdjunction.bifibrant D
local notation "E[" f "]" => SSet.yonedaEquiv.symm (Edge.edge f)
local notation "Sl[" e "," i "]" => simplicialOvercategory (edgeEndpointPoint e i)

local instance (priority := 2000) : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance : ModelCategory V := kanQuillenModelCategory

private theorem typedSlicePullback_equivalence {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {f : Edge x y} {F : Sl[E[f], 1] ⟶ Sl[E[f], 0]}
    (hF : categoricalEquivalences F) : categoricalEquivalences (typedSlicePullback f F) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hF (categoricalEquivalences.of_isIso _))

private theorem exists_equivalenceBaseChange {x y : S _⦋0⦌}
    (f : Edge x y) (hf : IsIso (HomotopyCategory.homMk f)) :
    ∃ F, (slicePullbackCorrespondence E[f]).IsAssociatedRight F ∧
      categoricalEquivalences (typedSlicePullback f F) := by
  have he : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv E[f]))) :=
    isIso_homMk_of_edge_eq f _ (by rw [Edge.mk'_edge, Equiv.apply_symm_apply]) hf
  obtain ⟨F, hF, h⟩ := exists_sliceReindexing_of_equivalenceEdge
    E[f] he
  exact ⟨F, hF, typedSlicePullback_equivalence h⟩

private theorem ambientSliceChart_mate_target {a b : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) [Fibration (modelMap m)]
    {z : S _⦋0⦌} (hz : ambientVertex b = z)
    (G : Sl[E[(ambientEdge m).ofEq rfl hz], 1] ⟶ Sl[E[(ambientEdge m).ofEq rfl hz], 0])
    (hG : (slicePullbackCorrespondence E[(ambientEdge m).ofEq rfl hz]).IsAssociatedRight G) :
    AreHomotopic (nervePullback (modelMap m) ≫ ambientSliceChart a)
      (ambientSliceChart b ≫ eqToHom (congrArg (pointSlice S) hz) ≫
        typedSlicePullback ((ambientEdge m).ofEq rfl hz) G) := by
  subst z
  change AreHomotopic _ (ambientSliceChart b ≫ eqToHom rfl ≫ typedSlicePullback (ambientEdge m) G)
  rw [eqToHom_refl, Category.id_comp]
  exact ambientSliceChart_mate m G hG

set_option maxHeartbeats 900000 in
/-- The common strict fibrational triangle gives a comparison of the
actual first right mate with the provider's strict slice pullback.
The same middle chart compares the actual second right mate to the strict
pullback along the second fibration. The outer charts compare the
composite using a tetrahedron carrying the supplied 2-simplex. -/
theorem CommonKanTriangle.exists_compatibleCharts {x y z : S _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (R : CommonKanTriangle f g h)
    (σ : Edge.CompStruct f g h)
    (F : Sl[E[f], 1] ⟶ Sl[E[f], 0]) (hF : (slicePullbackCorrespondence E[f]).IsAssociatedRight F)
    (G : Sl[E[g], 1] ⟶ Sl[E[g], 0]) (hG : (slicePullbackCorrespondence E[g]).IsAssociatedRight G)
    (H : Sl[E[h], 1] ⟶ Sl[E[h], 0]) (hH : (slicePullbackCorrespondence E[h]).IsAssociatedRight H) :
    ∃ (CX : nerve (modelObject R.X) ⟶ pointSlice S x)
      (CY : nerve (modelObject R.Y) ⟶ pointSlice S y)
      (CZ : nerve (modelObject R.Z) ⟶ pointSlice S z),
      categoricalEquivalences CX ∧ categoricalEquivalences CY ∧ categoricalEquivalences CZ ∧
      AreHomotopic (nervePullback (modelMap R.p) ≫ CX) (CY ≫ typedSlicePullback f F) ∧
      AreHomotopic (nervePullback (modelMap R.q) ≫ CY) (CZ ≫ typedSlicePullback g G) ∧
      AreHomotopic (nervePullback (modelMap R.p ≫ modelMap R.q) ≫ CX)
        (CZ ≫ typedSlicePullback h H) := by
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let pp := ambientEdge R.p
  let qq := (ambientEdge R.q).ofEq rfl R.target
  let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
  have hModel : modelMap (R.p ≫ R.q) = modelMap R.p ≫ modelMap R.q := by
    simp only [modelMap, Functor.map_comp]
  have hPQ : Fibration (modelMap R.p ≫ modelMap R.q) :=
    (fibration_iff _).2 ((fibrations V).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
  let : Fibration (modelMap (R.p ≫ R.q)) := hModel.symm ▸ hPQ
  have hCart := spaces_arrowTarget_isCartesianFibration
  obtain ⟨I, hI, hIE⟩ := exists_equivalenceBaseChange R.jX R.jXEquivalence
  obtain ⟨J, hJ, hJE⟩ := exists_equivalenceBaseChange R.jY R.jYEquivalence
  obtain ⟨FP, hFP⟩ := exists_slicePullbackFunctor hCart E[pp]
  obtain ⟨GQ, hGQ⟩ := exists_slicePullbackFunctor hCart E[qq]
  obtain ⟨HPQ, hHPQ⟩ := exists_slicePullbackFunctor hCart E[pq]
  obtain ⟨K, hK⟩ := exists_slicePullbackFunctor hCart E[R.k]
  obtain ⟨_, _, c, _, _, _⟩ := R.exists_coherentComparison σ
  have hComposite := typedSlicePullback_comp c hCart I HPQ H hI hHPQ hH
  have hTop := typedSlicePullback_comp R.top hCart F J K hF hJ hK
  have hBot := typedSlicePullback_comp R.bottom hCart I FP K hI hFP hK
  have hRight := typedSlicePullback_comp R.right hCart J GQ G hJ hGQ hG
  let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX I
  let CY := ambientSliceChart R.Y ≫ typedSlicePullback R.jY J
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice S) R.target)
  refine ⟨CX, CY, CZ,
    categoricalEquivalences.comp_mem _ _ (ambientSliceChart_equivalence _) hIE,
    categoricalEquivalences.comp_mem _ _ (ambientSliceChart_equivalence _) hJE,
    categoricalEquivalences.comp_mem _ _ (ambientSliceChart_equivalence _) (categoricalEquivalences.of_isIso _),
    ?_, ?_, ?_⟩
  · have hs := (ambientSliceChart_mate R.p FP hFP).comp_right (typedSlicePullback R.jX I)
    have ht := (hBot.symm.trans hTop).comp_left (ambientSliceChart R.Y)
    exact (show AreHomotopic (nervePullback (modelMap R.p) ≫ CX)
        (ambientSliceChart R.Y ≫ typedSlicePullback pp FP ≫ typedSlicePullback R.jX I) by
        simpa only [CX, Category.assoc] using hs).trans
      (by simpa only [CY, Category.assoc] using ht)
  · have hs := (ambientSliceChart_mate_target R.q R.target GQ hGQ).comp_right (typedSlicePullback R.jY J)
    have ht := hRight.symm.comp_left CZ
    exact (show AreHomotopic (nervePullback (modelMap R.q) ≫ CY)
        (CZ ≫ typedSlicePullback qq GQ ≫ typedSlicePullback R.jY J) by
        simpa only [CY, CZ, Category.assoc] using hs).trans ht
  · rw [← hModel]
    have hs := (ambientSliceChart_mate_target (R.p ≫ R.q) R.target HPQ hHPQ).comp_right
      (typedSlicePullback R.jX I)
    have ht := hComposite.symm.comp_left CZ
    exact (show AreHomotopic (nervePullback (modelMap (R.p ≫ R.q)) ≫ CX)
        (CZ ≫ typedSlicePullback pq HPQ ≫ typedSlicePullback R.jX I) by
        simpa only [CX, CZ, Category.assoc] using hs).trans ht


/-- The chosen charts form the provider's comparison for the supplied
right functor. The only transports are the original endpoints of the edge. -/
def comparisonOfTypedCharts {X Y : V} (p : X ⟶ Y) (hp : Fibration p)
    {x y : S _⦋0⦌} (f : Edge x y) (F : Sl[E[f], 1] ⟶ Sl[E[f], 0])
    (CX : nerve X ⟶ pointSlice S x) (CY : nerve Y ⟶ pointSlice S y)
    (hX : categoricalEquivalences CX) (hY : categoricalEquivalences CY)
    (h : AreHomotopic (nervePullback p ≫ CX) (CY ≫ typedSlicePullback f F)) :
    OriginalReindexingContract.Comparison E[f] F := by
  let SX : pointSlice S x ⟶ Sl[E[f], 0] :=
    eqToHom (congrArg simplicialOvercategory (endpoint_zero f).symm)
  let SY : pointSlice S y ⟶ Sl[E[f], 1] :=
    eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  refine ⟨X, Y, p, hp, CX ≫ SX, CY ≫ SY,
    categoricalEquivalences.comp_mem _ _ hX (categoricalEquivalences.of_isIso _),
    categoricalEquivalences.comp_mem _ _ hY (categoricalEquivalences.of_isIso _), ?_⟩
  simpa only [Category.assoc, SX, SY, typedSlicePullback, eqToHom_trans, eqToHom_refl,
    Category.comp_id] using h.comp_right SX

end
end HigherToposTheory.RelativeHomotopyBoundary
