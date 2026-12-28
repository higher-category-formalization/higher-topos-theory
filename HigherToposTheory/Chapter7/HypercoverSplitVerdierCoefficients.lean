module

import HigherToposTheory.Chapter7.VerdierMarkedComparison
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierPathAction

/-! Specialize the canonical Book pointed DHI cocone to the actual
replacement, retaining the chosen strict path. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses LocalModelStructure SimplicialHomotopyGroup HoyoisLocalizedComparison
open HypercoverFiniteRefinement

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

/-- The original fixed coefficient and its named local replacement. -/
structure VerdierCoefficient where
  F : Cᵒᵖ ⥤ SSet.{u}
  G : Cᵒᵖ ⥤ SSet.{u}
  η : F ⟶ G
  hη : IsLocalEquivalence J η
  hF : ∀ T, (F.obj T).KanComplex
  hG : letI := M; IsFibrant G

/-- The exact coefficient that occurs in the actual colimit comparison. -/
def originalVerdierCoefficient : VerdierCoefficient (J := J) M where
  F := constantCoefficient K.obj
  G := localCoefficient M dM K.obj
  η := coefficientUnit M dM K.obj
  hη := coefficientUnit_isLocalEquivalence M hMw dM K.obj
  hF _ := K.property
  hG := letI := M; by exact HypercoverZeroTensor.originalReplacement_fibrant M dM K.obj


abbrev JoinedPrismMark (a : Index (ObjectClass.split J X)) := Marked a

abbrev joinedPrismRestriction (a : Index (ObjectClass.split J X)) {G : Cᵒᵖ ⥤ SSet.{u}}
    (p : BaseMap X G _⦋0⦌) :=
  VerdierClasses.pointRestriction (A := ObjectClass.split J X) a p

private abbrev fixedPath {a : Index (ObjectClass.split J X)}
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (p : BaseMap X (localCoefficient M dM K.obj) _⦋0⦌) :=
  Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ coefficientUnit M dM K.obj))
    (pointRestriction (A := HypercoverIndex.ObjectClass.split J X) a p)

/-- Specialization of the sealed DHI colimit to the actual fixed coefficient.
The chosen representing edge supplies the two endpoints of its marked path. -/
def splitVerdierPointedColimit {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (p : BaseMap X (localCoefficient M dM K.obj) _⦋0⦌)
    (h : fixedPath M dM K v p) :
    ColimitCocone (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v) := by
  let d := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
  exact pointedMarkedLocalComparison (A := HypercoverIndex.ObjectClass.split J X) (V := a) M hMcof hMw
    (coefficientUnit M dM K.obj) v (HypercoverZeroTensor.originalReplacement_fibrant M dM K.obj) n p d
    (edgePathVertex_start h) (edgePathVertex_end h) (coefficientUnit_isLocalEquivalence M hMw dM K.obj)
    (fun _ => K.property)

/-- The pointed cocone has the original replacement group as its apex. -/
theorem splitVerdierPointedColimit_point {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (p : BaseMap X (localCoefficient M dM K.obj) _⦋0⦌)
    (h : fixedPath M dM K v p) :
    (splitVerdierPointedColimit M hMcof hMw dM K n v p h).cocone.pt =
      SimplicialHomotopyGroup (BaseMap X (localCoefficient M dM K.obj)) (n + 1) p :=
  rfl

end

end HigherToposTheory.HoyoisEquivalenceRecognition
