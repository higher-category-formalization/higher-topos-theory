module
import HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierGroupLift

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceStageGroups
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.VerdierMarkedTarget
import all HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawSourceGroups
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedPathChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeComparison

/-! The literal marked sphere legs give a map from the exact source
colimit once the marked apex paths satisfy their class equation. -/

open CategoryTheory Limits Opposite SSet MonoidalClosed HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup LocalModelStructure
open ArrowHomotopyComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

private abbrev F := (Functor.const Cᵒᵖ).obj K.obj
private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj

private abbrev raw (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) := simplicialPresheafMappingSpace j.obj.left.obj.left (F K)
private abbrev basepoint (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) : (raw K j) _⦋0⦌ :=
  simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ v)
private abbrev pullRaw {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k) : raw K k ⟶ raw K j :=
  simplicialPresheafMappingPrecomp (F K) f.hom.left.hom.left

private theorem pullRaw_point {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k) :
    (pullRaw K f).app (op ⦋0⦌) (basepoint K v k) = basepoint K v j := by
  have hf := congrArg (fun q : j.obj.left ⟶ a => q.hom.left) (Over.w f.hom)
  change f.hom.left.hom.left ≫ (mark k).hom.left = (mark j).hom.left at hf
  calc
    _ = simplicialPresheafMappingVertexEquiv _ _
        (f.hom.left.hom.left ≫ ((mark k).hom.left ≫ v)) := rfl
    _ = _ := by rw [← Category.assoc, hf]

private abbrev rawApexPoint (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) :=
  (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌) (ULift.up (basepoint K v j))

variable {z : (Y (J := J) (X := X) K) _⦋0⦌}

private theorem rawApexRefinement_point {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k) :
    (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌)
      ((L.map (pullRaw K f)).app (op ⦋0⦌) (ULift.up (basepoint K v k))) = rawApexPoint K v j :=
  congrArg (fun x => (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌) (ULift.up x))
    (pullRaw_point K v f)

/-- The source paths at the literal marked points, with the exact
compatibility needed for the strict DHI diagram. -/
structure MarkedRawSourcePaths where
  path (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) : Edge (rawApexPoint K v j) z
  refinement {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k) :
    homMk (originalRawSourceRefinementEdge K f.hom.left (ULift.up (basepoint K v k))) ≫
      homMk ((path j).ofEq (rawApexRefinement_point K v f).symm rfl) = homMk (path k)

/-- Feed the checked native path chart to the strict sphere colimit
with its literal moving raw points. -/
def MarkedRawSourcePaths.ofChart
    (paths : OriginalRawMarkedPathChart (rawApexPoint K v)
      (fun {j k} f => (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌)
        ((L.map (pullRaw K f)).app (op ⦋0⦌) (ULift.up (basepoint K v k))))
      (fun {_ k} f => originalRawSourceRefinementEdge K f.hom.left (ULift.up (basepoint K v k)))
      (fun f => (rawApexRefinement_point K v f).symm) z) :
    MarkedRawSourcePaths K v (z := z) where
  path := paths.path
  refinement := paths.refinement

private theorem transport_cast_source {D E : SSet.{u + 1}} [E.KanComplex]
    (n : ℕ) (g : D ⟶ E) (x : D _⦋0⦌) {b c : E _⦋0⦌}
    (h : g.app (op ⦋0⦌) x = b) (e : Edge b c)
    (d : SimplicialHomotopyGroup D (n + 1) x) :
    edgeGroupTransport n (e.ofEq h.symm rfl) (map g _ rfl d) =
      edgeGroupTransport n e (map g _ h d) := by
  subst b
  rfl

private theorem uliftMap_based_map {D E : SSet.{u}} (g : D ⟶ E) {x : D _⦋0⦌}
    {y : E _⦋0⦌} (h : g.app (op ⦋0⦌) x = y) (n : ℕ)
    (c : SimplicialHomotopyGroup D n x) :
    uliftMap E n y (map g _ h c) =
      map (L.map g) (ULift.up y) (congrArg ULift.up h) (uliftMap D n x c) := by
  subst y
  exact uliftMap_of_strict_map g x n c

private theorem rawMarkedSource_group_natural (paths : MarkedRawSourcePaths K v (z := z))
    (n : ℕ) {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k)
    (c : SimplicialHomotopyGroup (raw K k) (n + 1) (basepoint K v k)) :
    letI := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    edgeGroupTransport n (paths.path j) (map (originalRawSourceLeg K j.obj.left) _ rfl
      (uliftMap _ _ _ (map (pullRaw K f) _ (pullRaw_point K v f) c))) =
    edgeGroupTransport n (paths.path k) (map (originalRawSourceLeg K k.obj.left) _ rfl
      (uliftMap _ _ _ c)) := by
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  let c' := uliftMap (raw K k) (n + 1) (basepoint K v k) c
  let h := pullRaw_point K v f
  let e := originalRawSourceLeg K j.obj.left
  have hm := originalRawSourceRefinement_group_at_apex K f.hom.left _
    (paths.path k) ((paths.path j).ofEq (rawApexRefinement_point K v f).symm rfl)
    (paths.refinement f) n c'
  rw [uliftMap_based_map _ h]
  calc
    _ = edgeGroupTransport n (paths.path j) (map e _ (rawApexRefinement_point K v f)
        (map (L.map (pullRaw K f)) _ rfl c')) := by
      congr 1
      rw [← map_comp, ← map_comp]
    _ = _ := (transport_cast_source n e _ (rawApexRefinement_point K v f) _ _).symm.trans hm

private abbrev markKan (j : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    (simplicialPresheafMappingSpace j.obj.left (F K)).KanComplex :=
  letI := K.property
  HypercoverColimit.kanComplex_constColimitMappingSpace j.obj.left K.obj

private local instance rawKan (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) : (raw K j).KanComplex := markKan K j.obj.left

private abbrev constantPointPath (p : a.obj.left ⟶ F K) :=
  pointPathVertex (SSet.yonedaEquiv.symm
    (Edge.id (simplicialPresheafMappingVertexEquiv _ _ p)).edge)

private abbrev constantStart (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) :
    pathEnd (markedPointPath (A := HypercoverIndex.ObjectClass.split J X) j (constantPointPath K v)) 0 = basepoint K v j :=
  markedPointPath_initial (A := HypercoverIndex.ObjectClass.split J X) j v _ (edgePathVertex_start _)

private theorem castSourceMap {D E : SSet.{u}}
    (f : D ⟶ E) {x x' : D _⦋0⦌} {y y' : E _⦋0⦌}
    (hx : x = x') (hy : y = y') (h : f.app (op ⦋0⦌) x = y) (h' : f.app (op ⦋0⦌) x' = y')
    (n : ℕ) (c : SimplicialHomotopyGroup D n x) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup E n) hy) (map f _ h c) =
      map f _ h' (Equiv.cast (congrArg (SimplicialHomotopyGroup D n) hx) c) := by
  subst x' y'
  rfl

/-- Read naturality of the sealed sphere coordinates using the constant
path at the literal source point. -/
theorem rawSphereCoordinate_natural (n : ℕ) {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k)
    (c : (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).obj (op k)) :
    sphereClassesEquivHomotopyGroup (mark j).hom.left v
        ((markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).map f.op c) =
      map (pullRaw K f) _ (pullRaw_point K v f) (sphereClassesEquivHomotopyGroup (mark k).hom.left v c) := by
  let d := constantPointPath K v
  let e := markedSphereStartIso (A := HypercoverIndex.ObjectClass.split J X) a n v (markKan K) d (edgePathVertex_start _)
  let coord (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) := sphereClassesEquivHomotopyGroup (n := n + 1) (mark j).hom.left v
  let h₀ : (pullRaw K f).app (op ⦋0⦌) (pathEnd (markedPointPath (A := HypercoverIndex.ObjectClass.split J X) k d) 0) =
      pathEnd (markedPointPath (A := HypercoverIndex.ObjectClass.split J X) j d) 0 :=
    (congrArg ((pullRaw K f).app (op ⦋0⦌)) (constantStart K v k)).trans
      ((pullRaw_point K v f).trans (constantStart K v j).symm)
  have h : Equiv.cast (congrArg (SimplicialHomotopyGroup (raw K j) (n + 1))
        (constantStart K v j).symm) (coord j ((markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).map f.op c)) =
      map (pullRaw K f) _ h₀
        (Equiv.cast (congrArg (SimplicialHomotopyGroup (raw K k) (n + 1))
          (constantStart K v k).symm) (coord k c)) := by
    have hn := ConcreteCategory.congr_hom (e.hom.naturality f.op) c
    change (e.hom.app (op j)) ((markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).map f.op c) =
      (markedPathStart (A := HypercoverIndex.ObjectClass.split J X) a n d).map f.op (e.hom.app (op k) c) at hn
    exact hn
  exact (Equiv.cast (congrArg (SimplicialHomotopyGroup (raw K j) (n + 1))
      (constantStart K v j).symm)).injective
    (h.trans (castSourceMap (pullRaw K f) (constantStart K v k).symm (constantStart K v j).symm
      (pullRaw_point K v f) h₀ (n + 1) (coord k c)).symm)

/-- The literal strict marked sphere diagram maps to the one actual
based source group by the specified transported original stage legs. -/
abbrev originalMarkedRawSphereCocone (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z)) :
    Cocone (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v ⋙ CategoryTheory.uliftFunctor.{u + 1, u}) := by
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  refine ⟨SimplicialHomotopyGroup (Y (J := J) (X := X) K) (n + 1) z,
    ⟨fun j => ↾fun c => edgeGroupTransport n (paths.path j.unop)
      (map (originalRawSourceLeg K j.unop.obj.left) _ rfl
        (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark j.unop).hom.left v c.down))), ?_⟩⟩
  intro j k f
  apply ConcreteCategory.hom_ext
  intro c
  change edgeGroupTransport n (paths.path k.unop)
      (map (originalRawSourceLeg K k.unop.obj.left) _ rfl
        (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark k.unop).hom.left v
          ((markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).map f c.down)))) = _
  have h := rawSphereCoordinate_natural K v n f.unop c.down
  exact (congrArg (fun d => edgeGroupTransport n (paths.path k.unop)
    (map (originalRawSourceLeg K k.unop.obj.left) _ rfl (uliftMap _ _ _ d))) h).trans
    (rawMarkedSource_group_natural K v paths n f.unop _)

private theorem originalProbe_comp_path {S : SSet.{u+1}}
    {x x' y y' b z : S _⦋0⦌} (e : Edge x y) (e' : Edge x' y') (p : Edge b z) (q : Edge x z)
    (hx : x = x') (hy : b = y) (hy' : b = y') (he : e.edge = e'.edge)
    (h : homMk e ≫ homMk (p.ofEq hy rfl) = homMk q) :
    homMk e' ≫ homMk (p.ofEq hy' rfl) = homMk (q.ofEq hx rfl) := by
  subst x' y y'
  obtain rfl : e = e' := Edge.ext he
  exact h

/-- The path attached to the identity mark supplies the common anchor
path. Its compatibility uses the given path of each original mark. -/
theorem exists_originalMarkedProbeAnchorPath (paths : MarkedRawSourcePaths K v (z := z)) :
    ∃ t : Edge ((originalProbeRadial K a).hom.app (op ⦋0⦌) (originalProbeStagePoint K v)) z,
      ∀ j : Marked (A := HypercoverIndex.ObjectClass.split J X) a,
        homMk (originalProbeForward K (mark j) v) ≫
          homMk ((paths.path j).ofEq (originalProbeRadial_point K ((mark j).hom.left ≫ v)).symm rfl) =
        homMk t := by
  let i : Marked (A := HypercoverIndex.ObjectClass.split J X) a := ⟨Over.mk (𝟙 a), StrictLocalLifting.StrictLocalAcyclic.id (J := J)⟩
  have hi : (mark i).hom.left ≫ v = v := Category.id_comp v
  have hx : rawApexPoint K v i = (originalProbeRadial K a).hom.app (op ⦋0⦌) (originalProbeStagePoint K v) :=
    (congrArg (originalProbeAnchorPoint K (a := a)) hi).trans (originalProbeRadial_point K v).symm
  refine ⟨(paths.path i).ofEq hx rfl, fun j => ?_⟩
  let f : j ⟶ i := ObjectProperty.homMk (Over.homMk (mark j) (Category.comp_id (mark j)))
  let e := originalRawSourceRefinementEdge K f.hom.left (ULift.up (basepoint K v i))
  let e' := originalProbeForward K (mark j) v
  have he : e.edge = e'.edge :=
    (congrArg (fun (w : a.obj.left ⟶ F K) =>
      (originalRawSourceRefinementEdge K (mark j) (ULift.up (originalProbeRawPoint K w))).edge) hi).trans
      (originalProbeForward_edge K (mark j) v).symm
  exact originalProbe_comp_path e e' (paths.path j) (paths.path i) hx
    (rawApexRefinement_point K v f).symm
    (originalProbeRadial_point K ((mark j).hom.left ≫ v)).symm he (paths.refinement f)

private theorem originalProbe_map_congr {D E : SSet.{u+1}} {f g : D ⟶ E}
    {x : D _⦋0⦌} {y : E _⦋0⦌} (h : f = g)
    (hf : f.app (op ⦋0⦌) x = y) (hg : g.app (op ⦋0⦌) x = y)
    (n : ℕ) (c : SimplicialHomotopyGroup D n x) :
    map f y hf c = map g y hg c := by
  subst g
  rfl

theorem originalProbeStageChartGroup_refinement (n : ℕ) {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k)
    (c : SimplicialHomotopyGroup (raw K k) (n + 1) (basepoint K v k)) :
    let E := originalProbeStageChartGroup K (originalProbeMarkedMap K v k) n
    let E' := originalProbeStageChartGroup K (originalProbeMarkedMap K v j) n
    map (originalProbeRefinement K f.hom.left).hom (originalProbeMarkedPoint K v j)
        (originalProbeMarkedRefinement_point K v f) (E c) =
      E' (map (pullRaw K f) _ (pullRaw_point K v f) c) := by
  intro E E'
  let d := (originalProbeRefinement K f.hom.left).hom
  let b := originalProbeStageChart K k.obj.left
  let b' := originalProbeStageChart K j.obj.left
  let x := originalProbeMarkedPoint K v k
  let y := originalProbeMarkedPoint K v j
  let hb := originalProbeStageChart_point K (originalProbeMarkedMap K v k)
  let hb' := originalProbeStageChart_point K (originalProbeMarkedMap K v j)
  let hd := originalProbeMarkedRefinement_point K v f
  let hf := congrArg ULift.up (pullRaw_point K v f)
  let c' := uliftMap (raw K k) (n + 1) (basepoint K v k) c
  change map d y hd (originalProbeStageChartGroup K (originalProbeMarkedMap K v k) n c) =
    originalProbeStageChartGroup K (originalProbeMarkedMap K v j) n
      (map (pullRaw K f) _ (pullRaw_point K v f) c)
  rw [originalProbeStageChartGroup_apply, originalProbeStageChartGroup_apply, uliftMap_based_map]
  calc
    _ = map (b ≫ d) y _ c' := (map_comp b x hb d y hd c').symm
    _ = map (L.map (pullRaw K f) ≫ b') y _ c' :=
      originalProbe_map_congr (originalProbeRefinement_chart K f.hom.left) _ _ _ c'
    _ = _ := map_comp (L.map (pullRaw K f)) (ULift.up (basepoint K v j)) hf b' y hb' c'

theorem originalProbeComparison_refinement (n : ℕ) (P : OriginalMarkedProbeComparison K v n)
    {j k : Marked (A := HypercoverIndex.ObjectClass.split J X) a} (f : j ⟶ k) (c : P.diagram.obj (op k)) :
    P.stage j (P.diagram.map f.op c) =
      map (originalProbeRefinement K f.hom.left).hom (originalProbeMarkedPoint K v j)
        (originalProbeMarkedRefinement_point K v f) (P.stage k c) := by
  let B := originalProbeStageValue K j.obj.left
  let : B.obj.KanComplex := B.property
  obtain ⟨g, hg, H, ht, ha⟩ := P.refinement f
  exact (ha c).trans (originalProbe_homotopyGroup_refinement H _ hg
    (originalProbeMarkedRefinement_point K v f) ht n _)

theorem originalProbeComparison_leg (n : ℕ) (P : OriginalMarkedProbeComparison K v n)
    (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) (c : P.diagram.obj (op j)) :
    let : (Y (J := J) (X := X) K).KanComplex := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    edgeGroupTransport n (originalProbeForward K (mark j) v) (P.apex (P.cone.ι.app (op j) c)) =
      map (originalProbeRadial K j.obj.left).hom _ rfl (P.stage j c) := by
  let : (Y (J := J) (X := X) K).KanComplex := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  obtain ⟨g, hg, H, ht, ha⟩ := P.leg j
  exact (congrArg (edgeGroupTransport n (originalProbeForward K (mark j) v)) (ha c)).trans
    (originalProbe_homotopyGroup H _ hg rfl _ ht n _)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
