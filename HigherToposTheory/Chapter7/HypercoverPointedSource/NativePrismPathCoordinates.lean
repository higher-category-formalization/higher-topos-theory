module

public import HigherToposTheory.Chapter7.VerdierMarkedSource
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawMarkedPathChart
public import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawMarkedPathChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawMarkedPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedApexCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedRefinementPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.BoundedKanEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CodedRectifiedSourceTrace
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ReplacementComponents
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder

/-! The prism and the marked sphere cocone use the same literal source paths. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HypercoverIndex HoyoisLocalizedComparison
open HoyoisDegreeZero LocalModelStructure StrictLocalLifting

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {K : KanCat.{u}}

/-- The original strict acyclic marks appearing in the raw path chart. -/
public abbrev NativePrismMarked (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :=
  VerdierClasses.Marked (A := HypercoverIndex.ObjectClass.split J X) a

private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- The literal raw point at an original hypercover. -/
public abbrev nativePrismRawPoint {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}
    (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :=
  ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)

/-- The original raw leg evaluated at the literal point. -/
public abbrev nativePrismRawLegPoint {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}
    (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :=
  (originalRawSourceLeg K a).app (op ⦋0⦌) (nativePrismRawPoint v)

/-- The point and refinement path chart used by the original sphere
cocone, with the literal strict maps in its type. -/
@[expose] public def NativePrismRawPathChart (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)
    (z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) :=
  OriginalRawMarkedPathChart
    (fun j : NativePrismMarked a => nativePrismRawLegPoint (j.obj.hom.hom.left ≫ v))
    (fun {j k : NativePrismMarked a} (f : j ⟶ k) => ((SSet.uliftFunctor.{u + 1, u}).map
      (simplicialPresheafMappingPrecomp ((Functor.const Cᵒᵖ).obj K.obj) f.hom.left.hom.left) ≫
      originalRawSourceLeg K j.obj.left).app (op ⦋0⦌) (nativePrismRawPoint (k.obj.hom.hom.left ≫ v)))
    (fun {j k : NativePrismMarked a} (f : j ⟶ k) => SliceClassification.homEdge (originalRawSourceRefinementHomotopy K f.hom.left)
      (nativePrismRawPoint (k.obj.hom.hom.left ≫ v)))
    (fun f => by
      exact markedRawApexPoint_refine K v f) z

/-- Strict precomposition evaluates the raw refinement at the
same literal marked point. -/
public theorem nativePrismRawRefinementPoint_eq
    {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    ((SSet.uliftFunctor.{u + 1,u}).map
      (simplicialPresheafMappingPrecomp ((Functor.const Cᵒᵖ).obj K.obj) r.hom.left) ≫
      originalRawSourceLeg K a).app (op ⦋0⦌) (nativePrismRawPoint v) =
    nativePrismRawLegPoint (r.hom.left ≫ v) := by
  rfl

/-- One original coded anchor at a specified source vertex, with the
raw marked paths measured from that anchor. -/
public structure NativePrismPathCoordinates
    (z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) where
  cover : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)
  point : cover.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj
  anchor : Edge (nativePrismRawLegPoint point) z
  paths : NativePrismRawPathChart (K := K) cover point z
  path_comp (j : NativePrismMarked cover) :
    homMk ((SliceClassification.homEdge (originalRawSourceRefinementHomotopy K j.obj.hom)
      (nativePrismRawPoint point)).ofEq rfl (nativePrismRawRefinementPoint_eq j.obj.hom point)) ≫
      homMk (paths.path j) = homMk anchor

/-- Choose literal raw paths from the same coded rectification at the
specified source vertex. -/
public theorem exists_nativePrismPathCoordinates
    (z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) :
    Nonempty (NativePrismPathCoordinates (K := K) z) := by
  obtain ⟨P, hP, i, hFilt, hi, hR⟩ := exists_boundedKanEvaluation J X
  let : PartialOrder P := hP
  let := hFilt
  obtain ⟨R⟩ := hR K
  obtain ⟨b, v, s, _⟩ := exists_codedRectifiedRepresentation K R hi z
  obtain ⟨paths⟩ := exists_originalRectifiedRefinementPaths K R hi b v s
  refine ⟨⟨HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b, v, s, originalRawMarkedPathChart K paths, ?_⟩⟩
  intro j
  have hq : (SliceClassification.homEdge (originalRawSourceRefinementHomotopy K j.obj.hom)
      (nativePrismRawPoint v)).ofEq rfl (nativePrismRawRefinementPoint_eq j.obj.hom v) =
      originalSourceRefinementPath K j.obj.hom v :=
    Edge.ext (originalRawSourceRefinementHomotopy_edge K j.obj.hom v)
  rw [hq]
  exact paths.path_class j.obj.hom

end

end HigherToposTheory.HoyoisEquivalenceRecognition
