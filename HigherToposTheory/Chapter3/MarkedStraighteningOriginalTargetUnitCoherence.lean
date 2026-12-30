module

public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalSourceChangeComposition
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}

private theorem forget_extensionHomEquiv (i : B ⟶ D)
    {F : MarkedSimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram D} (f : (extend i).obj F ⟶ G) :
    (forget (B := B)).map ((extendAdjunction i).homEquiv F G f) =
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv F.diagram G.diagram ((forget (B := D)).map f) := by
  unfold extendAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private def originalMarkedTargetUnit (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D)
    (X : MarkedSSetOver S) :
    (coherentMarkedStraighteningFunctor φ).obj X ⟶
      (restrict i).obj ((coherentMarkedStraighteningFunctor (φ ≫ i)).obj X) :=
  (extendAdjunction i).homEquiv _ _ ((coherentMarkedStraighteningTargetChange φ i).inv.app X)

private theorem forget_originalMarkedTargetUnit (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D)
    (X : MarkedSSetOver S) :
    (forget (B := B)).map (originalMarkedTargetUnit φ i X) = targetUnit φ i (Over.mk X.hom.hom) := by
  unfold originalMarkedTargetUnit
  rw [forget_extensionHomEquiv]
  change (SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
    (targetComparison φ i (Over.mk X.hom.hom)) = _
  rw [targetComparison, Equiv.apply_symm_apply]

private theorem forget_restrict_map (i : B ⟶ D)
    {F G : MarkedSimplicialPresheafDiagram D} (f : F ⟶ G) :
    (forget (B := B)).map ((restrict i).map f) =
      (SimplicialPresheafDiagram.restrict i).map ((forget (B := D)).map f) := rfl

private theorem forget_originalMarkedSourceChange (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (X : MarkedSSetOver T) :
    (forget (B := B)).map ((coherentMarkedStraighteningSourceChange p φ).hom.app X) =
      (coherentStraighteningSourceChange p φ).hom.app (Over.mk X.hom.hom) := rfl

/-- The actual marked extension units commute with the original source
changes, retaining the prescribed restriction on the original labels. -/
private theorem originalMarkedTargetUnit_sourceChange (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (X : MarkedSSetOver T) :
    originalMarkedTargetUnit φ i ((Over.map (sharp.map p)).obj X) ≫
        (restrict i).map ((coherentMarkedStraighteningSourceChange p (φ ≫ i)).hom.app X) =
    (coherentMarkedStraighteningSourceChange p φ).hom.app X ≫
      originalMarkedTargetUnit (coherentRealization.map p ≫ φ) i X ≫
      (restrict i).map (eqToHom (congrArg (fun g ↦ (coherentMarkedStraighteningFunctor g).obj X)
        (Category.assoc (coherentRealization.map p) φ i))) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  let V := forget (B := B)
  let W := forget (B := D)
  let Y := (Over.map (sharp.map p)).obj X
  let t := eqToHom (congrArg (fun g ↦ (coherentMarkedStraighteningFunctor g).obj X)
    (Category.assoc (coherentRealization.map p) φ i))
  change V.map (originalMarkedTargetUnit φ i Y ≫
    (restrict i).map ((coherentMarkedStraighteningSourceChange p (φ ≫ i)).hom.app X)) =
    V.map ((coherentMarkedStraighteningSourceChange p φ).hom.app X ≫
      originalMarkedTargetUnit (coherentRealization.map p ≫ φ) i X ≫ (restrict i).map t)
  have ht : W.map t = eqToHom (congrArg (fun g ↦ (coherentStraighteningFunctor g).obj (Over.mk X.hom.hom))
      (Category.assoc (coherentRealization.map p) φ i)) := eqToHom_map W _
  rw [V.map_comp, V.map_comp, V.map_comp, forget_originalMarkedTargetUnit, forget_originalMarkedTargetUnit,
    forget_restrict_map, forget_restrict_map, forget_originalMarkedSourceChange, forget_originalMarkedSourceChange, ht]
  exact coherentStraighteningSourceTargetUnit X.hom.hom p φ i

end
end HigherToposTheory
