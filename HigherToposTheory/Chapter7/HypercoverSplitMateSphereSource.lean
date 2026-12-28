module

import all HigherToposTheory.Chapter7.HypercoverSplitVerdierCoefficients
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeNativeReceiver
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeComparisonProvider
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativePrismSourceAdapter
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereSourceCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierPathAction
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! Read the exact joined source cocone on the canonical pointed Book
DHI comparison, with the same strict replacement path and sphere legs. -/

open CategoryTheory Limits Opposite SSet MonoidalClosed HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup LocalModelStructure
open HoyoisDegreeZero HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : Index (ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

private abbrev F := (Functor.const Cᵒᵖ).obj K.obj
private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj

private local instance joinedRawStageKan
    (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) :
    (simplicialPresheafMappingSpace j.obj.left.obj.left (F K)).KanComplex := by
  let := K.property
  exact HypercoverColimit.kanComplex_constColimitMappingSpace j.obj.left.obj.left K.obj

variable {z : (Y (J := J) (X := X) K) _⦋0⦌}

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

variable (p : BaseMap X (localCoefficient M dM K.obj) _⦋0⦌)
  (t : Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ coefficientUnit M dM K.obj))
    (VerdierClasses.pointRestriction (A := HypercoverIndex.ObjectClass.split J X) a p))

private abbrev sourceColimit (n : ℕ) := splitVerdierPointedColimit M hMcof hMw dM K n v p t

/-- The resulting map has the actual strict DHI source colimit as its
domain and the prescribed positive source group as its codomain. -/
def originalMarkedRawSphereMap (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z)) :
    (sourceColimit K v M hMcof hMw dM p t n).cocone.pt →
      SimplicialHomotopyGroup (Y (J := J) (X := X) K) (n + 1) z :=
  let O := sourceColimit K v M hMcof hMw dM p t n
  let H := isColimitOfPreserves (CategoryTheory.uliftFunctor.{u + 1, u}) O.isColimit
  fun c => show (originalMarkedRawSphereCocone K v n paths).pt from
    H.desc (originalMarkedRawSphereCocone K v n paths) (ULift.up c)

private theorem liftedColimit_desc_leg {I : Type*} [Category I] {F : I ⥤ Type u}
    {S : Cocone F} (hS : IsColimit S) (T : Cocone (F ⋙ CategoryTheory.uliftFunctor.{u + 1, u}))
    (j : I) (c : F.obj j) :
    (isColimitOfPreserves (CategoryTheory.uliftFunctor.{u + 1, u}) hS).desc T
      (ULift.up (S.ι.app j c)) = T.ι.app j (ULift.up c) := by
  let U := CategoryTheory.uliftFunctor.{u + 1, u}
  let H := isColimitOfPreserves U hS
  let x : (F ⋙ U).obj j := ULift.up c
  change ((U.mapCocone S).ι.app j ≫ H.desc T) x = T.ι.app j x
  exact ConcreteCategory.congr_hom (H.fac T j) x

/-- The universal map reads back the literal marked sphere class, using its
original source leg and chosen apex path. -/
theorem originalMarkedRawSphereMap_leg (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z))
    (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) (c : (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).obj (op j)) :
    letI := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    originalMarkedRawSphereMap K v M hMcof hMw dM p t n paths
      ((sourceColimit K v M hMcof hMw dM p t n).cocone.ι.app (op j) c) =
        edgeGroupTransport n (paths.path j) (map (originalRawSourceLeg K j.obj.left) _ rfl
          (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark j).hom.left v c))) :=
  liftedColimit_desc_leg (sourceColimit K v M hMcof hMw dM p t n).isColimit
    (originalMarkedRawSphereCocone K v n paths) (op j) c

/-- Colimitingness of the original transported sphere cocone gives
bijectivity of its existing map from the exact strict source colimit. -/
theorem originalMarkedRawSphereMap_bijective_of_isColimit (n : ℕ)
    (paths : MarkedRawSourcePaths K v (z := z))
    (hc : IsColimit (originalMarkedRawSphereCocone K v n paths)) :
    Function.Bijective (originalMarkedRawSphereMap K v M hMcof hMw dM p t n paths) := by
  let O := sourceColimit K v M hMcof hMw dM p t n
  let H := isColimitOfPreserves (CategoryTheory.uliftFunctor.{u + 1, u}) O.isColimit
  let i := H.coconePointUniqueUpToIso hc
  change Function.Bijective (fun x => i.hom (ULift.up x))
  exact (ConcreteCategory.bijective_of_isIso i.hom).comp Equiv.ulift.symm.bijective

/-- The exact receiver equivalence induced by a colimiting original
sphere cocone. Its forward map is the already checked literal leg map. -/
def originalMarkedRawSphereEquiv (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z))
    (hc : IsColimit (originalMarkedRawSphereCocone K v n paths)) :
    (sourceColimit K v M hMcof hMw dM p t n).cocone.pt ≃
      SimplicialHomotopyGroup (Y (J := J) (X := X) K) (n + 1) z :=
  Equiv.ofBijective (originalMarkedRawSphereMap K v M hMcof hMw dM p t n paths)
    (originalMarkedRawSphereMap_bijective_of_isColimit K v M hMcof hMw dM p t n paths hc)

theorem originalMarkedRawSphereEquiv_leg (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z))
    (hc : IsColimit (originalMarkedRawSphereCocone K v n paths))
    (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) (c : (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).obj (op j)) :
    letI := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
    originalMarkedRawSphereEquiv K v M hMcof hMw dM p t n paths hc
      ((sourceColimit K v M hMcof hMw dM p t n).cocone.ι.app (op j) c) =
        edgeGroupTransport n (paths.path j) (map (originalRawSourceLeg K j.obj.left) _ rfl
          (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark j).hom.left v c))) :=
  originalMarkedRawSphereMap_leg K v M hMcof hMw dM p t n paths j c

/-- The sealed current-lock probe supplies the exact source colimit at
the rectified anchor chosen by the native prism. -/
theorem splitPrismSphereColimitProvider :
    NativePrismSphereColimitProvider (J := J) (X := X) K :=
  nativePrismSphereColimit_of_originalMarkedProbe K (fun {_} v n =>
    nonempty_originalMarkedProbeComparison K v n)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
