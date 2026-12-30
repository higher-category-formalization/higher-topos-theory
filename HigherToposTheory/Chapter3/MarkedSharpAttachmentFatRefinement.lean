module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
public import HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- A bifibrant intermediate object for an augmentation, with the
original source and target comparison maps. -/
structure BifibrantAugmentationResolution {C : Type*} [Category C] [ModelCategory C]
    {P Y : C} (e : P ⟶ Y) where
  obj : C
  fromFat : P ⟶ obj
  projection : obj ⟶ Y
  triangle : fromFat ≫ projection = e
  isCofibrant : IsCofibrant obj
  isFibrant : IsFibrant obj
  fromFatTrivialCofibration : trivialCofibrations C fromFat
  projectionTrivialFibration : trivialFibrations C projection

private def resolveAugmentation {C : Type*} [Category C] [ModelCategory C] {P Y : C}
    (e : P ⟶ Y) (he : weakEquivalences C e) [IsCofibrant P] [IsFibrant Y] :
    BifibrantAugmentationResolution e := by
  let d := factorizationData (trivialCofibrations C) (fibrations C) e
  have hp : weakEquivalences C d.p :=
    (weakEquivalences C).of_precomp _ _ d.hi.2 (d.fac.symm ▸ he)
  let : Cofibration d.i := (cofibration_iff _).2 d.hi.1
  let : Fibration d.p := (fibration_iff _).2 d.hp
  exact ⟨d.Z, d.i, d.p, d.fac, isCofibrant_of_cofibration d.i, isFibrant_of_fibration d.p,
    d.hi, ⟨d.hp, hp⟩⟩

/-- A bifibrant refinement between an actual marked fat resolution and
its original marked diagram. -/
abbrev MarkedFatFibrantResolution {A : SmallSimplicialCategory.{u}} [ModelCategory (Dg A)] (F : Dg A) :=
  BifibrantAugmentationResolution (markedFatBarAugmentation F)

/-- Resolve the original fat bar over its given fibrant marked diagram. -/
def resolveMarkedFatBar {A : SmallSimplicialCategory.{u}} [ModelCategory (Dg A)]
    [ModelCategory MarkedSSet.{u}]
    (hC : cofibrations (Dg A) = projectiveCofibrations A)
    (hW : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (F : Dg A) [IsFibrant F] : MarkedFatFibrantResolution F := by
  let f := markedFatBarAugmentation F
  have hf : weakEquivalences (Dg A) f :=
    hW.symm ▸ projectiveWeakEquivalences_markedFatBarAugmentation F hMW
  let : IsCofibrant (markedFatBar F) := (cofibration_iff _).2
    (hC.symm ▸ projectiveCofibrations_markedFatBar F _ initialIsInitial)
  exact resolveAugmentation f hf

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) (F : Dg D)
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory MarkedSSet.{u}]

/-- A compatible refinement of one arrow of the actual attachment. The
left equation gives its sharp fat-bar roof and the right equation gives
its original unstraightening roof. -/
private structure MarkedFatFibrantResolutionEdge
    (a : MarkedFatFibrantResolution (smallLabel i j F))
    (b : MarkedFatFibrantResolution (largeLabel i F)) where
  map : a.obj ⟶ (restrict j).obj b.obj
  fat_triangle : relativeExtendedFatRestrictionComparison i j F ≫ (restrict j).map b.fromFat = a.fromFat ≫ map
  projection_triangle : map ≫ (restrict j).map b.projection =
    a.projection ≫ (markedRestrictionCompositionIso i j).hom.app F

/-- Extend the chosen small-label refinement to the actual larger label
and check both maps of the attachment roof. -/
private def resolveMarkedFatBarAlongEdge
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hCA : cofibrations (Dg A) = projectiveCofibrations A)
    (hCB : cofibrations (Dg B) = projectiveCofibrations B)
    (hFA : fibrations (Dg A) = projectiveFibrations A)
    (hFB : fibrations (Dg B) = projectiveFibrations B)
    (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
    (a : MarkedFatFibrantResolution (smallLabel i j F)) [IsFibrant (largeLabel i F)] :
    Σ b : MarkedFatFibrantResolution (largeLabel i F), MarkedFatFibrantResolutionEdge i j F a b := by
  let d := refineFatBarAtLargerLabel i j F hMW hCA hCB hFA hFB hWB a.fromFat a.projection
    a.fromFatTrivialCofibration a.triangle
  let b : MarkedFatFibrantResolution (largeLabel i F) :=
    ⟨d.obj, d.fromProbe, d.projection, d.probeTriangle, d.isCofibrant, d.isFibrant,
      d.probeTrivialCofibration, d.projectionTrivialFibration⟩
  let adj := extendAdjunction j
  let c := adj.homEquiv _ _ d.fromLatching
  have hb : relativeExtendedFatRestrictionComparison i j F ≫ (restrict j).map b.fromFat =
      a.fromFat ≫ c := refinedBarRestriction_triangle i j F a.fromFat b.fromFat d.fromLatching d.latchingSquare
  have hp : c ≫ (restrict j).map b.projection =
      a.projection ≫ (markedRestrictionCompositionIso i j).hom.app F := by
    calc
      _ = adj.homEquiv _ _ (d.fromLatching ≫ d.projection) :=
        (adj.homEquiv_naturality_right d.fromLatching d.projection).symm
      _ = adj.homEquiv _ _ (extendedLabelMap i j F a.projection) :=
        congrArg (adj.homEquiv _ _) d.latchingTriangle
      _ = _ := (adj.homEquiv _ _).apply_symm_apply _
  exact ⟨b, ⟨c, hb, hp⟩⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
