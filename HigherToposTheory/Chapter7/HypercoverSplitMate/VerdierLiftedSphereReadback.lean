module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierStageReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierLiftedPathAction
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierEdgePathNaturality

/-! The strict equation at a marked sphere passes through the very same
augmentation and completed local path used by the actual Kan comparison. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private theorem edgeTransport_end_cast {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    {x y y' : Y _⦋0⦌} (e : Edge x y) (h : y = y')
    (c : SimplicialHomotopyGroup Y (n + 1) x) :
    edgeGroupTransport n (e.ofEq rfl h) c =
      Equiv.cast (congrArg (SimplicialHomotopyGroup Y (n + 1)) h)
        (edgeGroupTransport n e c) := by
  cases h
  rfl

private theorem groupMap_end_cast {Y Z : SSet.{u}} (f : Y ⟶ Z)
    {x : Y _⦋0⦌} {y : Z _⦋0⦌} (h : f.app (op ⦋0⦌) x = y) (n : ℕ)
    (c : SimplicialHomotopyGroup Y (n + 1) x) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup Z (n + 1)) h)
      (map f _ rfl c) = map f y h c := by
  cases h
  rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
  {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)

private abbrev coefficient := simplicialPresheafMappingPostcomp a.obj.left η

/-- The original strict augmentation equation for a sphere implies the
corresponding equation in the actual completed replacement stage. The lift
takes the whole restricted strict edge through the local Kan chart. -/
theorem rawStage_strictSphereReadback
    [(simplicialPresheafMappingSpace a.obj.left G).KanComplex]
    (n : ℕ) (v : (simplicialPresheafMappingSpace a.obj.left F) _⦋0⦌)
    (p : (BaseMap X G) _⦋0⦌)
    (e : Edge ((coefficient (a := a) (η := η)).app (op ⦋0⦌) v) (joinedPrismRestriction a p))
    (c : SimplicialHomotopyGroup (simplicialPresheafMappingSpace a.obj.left F) (n + 1) v)
    (d : SimplicialHomotopyGroup (BaseMap X G) (n + 1) p)
    (hd : edgeGroupTransport n e (map (coefficient (a := a) (η := η)) _ rfl c) =
      map (simplicialPresheafMappingPrecomp G a.obj.hom) _ rfl d) :
    letI := R.localStage.property
    edgeGroupTransport n (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e))
      (map (L.map (coefficient (a := a) (η := η)) ≫ R.localChart) _ rfl (uliftMap _ _ v c)) =
      map R.augmentation _ rfl (map R.globalChart _ rfl (uliftMap _ _ p d)) := by
  let := R.localStage.property
  let := (kanComplex_ulift_iff (simplicialPresheafMappingSpace a.obj.left G)).2 inferInstance
  let s := edgeULiftUp.{u + 1} e
  let C₀ := coefficient (a := a) (η := η)
  let h := congrArg (fun k => k.app (op ⦋0⦌) (ULift.up p)) R.augmentation_eq.symm
  have hc := (map_comp (L.map C₀) _ rfl R.localChart _ rfl (uliftMap _ _ v c)).trans
    (congrArg (map R.localChart _ rfl) (uliftMap_of_strict_map C₀ v (n + 1) c).symm)
  change edgeGroupTransport n ((s.map R.localChart).ofEq rfl h)
    (map (L.map C₀ ≫ R.localChart) _ rfl (uliftMap _ _ v c)) = _
  let u := map C₀ _ rfl c
  let w := uliftMap _ _ _ u
  let k := R.localChart
  let b := k.app (op ⦋0⦌) (ULift.up (joinedPrismRestriction a p))
  let b' := R.augmentation.app (op ⦋0⦌) (R.globalChart.app (op ⦋0⦌) (ULift.up p))
  let E := Equiv.cast (congrArg (SimplicialHomotopyGroup R.localStage.obj (n + 1))
    (show b = b' from h))
  calc
    _ = edgeGroupTransport n ((s.map k).ofEq rfl h) (map k _ rfl w) :=
      congrArg (edgeGroupTransport n ((s.map k).ofEq rfl h)) hc
    _ = E (edgeGroupTransport n (s.map k) (map k _ rfl w)) :=
      edgeTransport_end_cast n (s.map k) h _
    _ = E (map k _ rfl (edgeGroupTransport n s w)) :=
      congrArg E (edgeGroupTransport_map n s k w)
    _ = E (map k _ rfl (uliftMap _ _ _ (edgeGroupTransport n e u))) :=
      congrArg (fun q => E (map k b rfl q)) (edgeGroupTransport_ulift n e u)
    _ = E (map k _ rfl (uliftMap _ _ _
        (map (simplicialPresheafMappingPrecomp G a.obj.hom) _ rfl d))) :=
      congrArg (fun q => E (map k b rfl (uliftMap _ _ _ q))) hd
    _ = _ := (groupMap_end_cast k h n _).trans (rawStage_augmentation_lifted R n p d).symm

end

end HigherToposTheory.HoyoisEquivalenceRecognition
