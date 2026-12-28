module

import all HigherToposTheory.Chapter7.HypercoverSplitVerdierCoefficients
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierPathAction
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierGroupLift
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences

/-! The actual stage cospan determines the two consecutive transports needed
at a marked sphere. Cancellation takes place through the original augmentation. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
  {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev strictCoefficient :=
  L.map (simplicialPresheafMappingPostcomp a.obj.left η)
private abbrev strictAugmentation :=
  L.map (simplicialPresheafMappingPrecomp G a.obj.hom)
private abbrev toGlobal := R.sourceLeg ≫ (spacesHom m).hom

variable (x : (L.obj (simplicialPresheafMappingSpace a.obj.left F)) _⦋0⦌)
  (p : (L.obj (BaseMap X G)) _⦋0⦌)
  (s : Edge ((strictCoefficient (a := a) (η := η)).app (op ⦋0⦌) x)
    ((strictAugmentation (a := a) (G := G)).app (op ⦋0⦌) p))

private abbrev y := (toGlobal R).app (op ⦋0⦌) x
private abbrev z := R.globalChart.app (op ⦋0⦌) p

private theorem pointedMap_eq_of_eq {A B : SSet.{u}} {f g : A ⟶ B} (e : f = g)
    {x : A _⦋0⦌} {y : B _⦋0⦌} (hf : f.app (op ⦋0⦌) x = y) (hg : g.app (op ⦋0⦌) x = y)
    {n : ℕ} (c : SimplicialHomotopyGroup A n x) :
    map f y hf c = map g y hg c := by
  cases e
  rfl

/-- Restrict the global class after passing to the lifted Kan models. The
result is the same strict restriction in the original Verdier group. -/
theorem rawStage_augmentation_lifted (n : ℕ) (p₀ : (BaseMap X G) _⦋0⦌)
    (d : SimplicialHomotopyGroup (BaseMap X G) (n + 1) p₀) :
    map R.augmentation _ rfl (map R.globalChart _ rfl (uliftMap _ _ p₀ d)) =
      map R.localChart (R.augmentation.app (op ⦋0⦌) (z R (ULift.up p₀)))
        (congrArg (fun f => f.app (op ⦋0⦌) (ULift.up p₀)) R.augmentation_eq.symm)
        (uliftMap _ _ (joinedPrismRestriction a p₀)
          (map (simplicialPresheafMappingPrecomp G a.obj.hom) _ rfl d)) := by
  rw [uliftMap_of_strict_map]
  let h := congrArg (fun k => k.app (op ⦋0⦌) (ULift.up p₀)) R.augmentation_eq.symm
  let w := uliftMap (BaseMap X G) (n + 1) p₀ d
  exact (map_comp R.globalChart _ rfl R.augmentation _ rfl w).symm.trans
    ((pointedMap_eq_of_eq R.augmentation_eq rfl h w).trans
      (map_comp (strictAugmentation (a := a) (G := G)) _ rfl R.localChart _ h w))

/-- The completion of the strict representing path ends at the actual
augmentation of the lifted global replacement point. -/
def rawStageStrictPath :
    Edge (((strictCoefficient (a := a) (η := η)) ≫ R.localChart).app (op ⦋0⦌) x)
      (R.augmentation.app (op ⦋0⦌) (z R p)) :=
  (s.map R.localChart).ofEq rfl
    (congrArg (fun f => f.app (op ⦋0⦌) p) R.augmentation_eq.symm)

/-- Transport first along the evaluated comparison homotopy and then along
the literal strict path through the same local Kan chart. -/
def rawStageGroupTransport (n : ℕ)
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (strictCoefficient (a := a) (η := η) ≫ R.localChart)) :
    SimplicialHomotopyGroup R.localStage.obj (n + 1) (R.augmentation.app (op ⦋0⦌) (y R x)) ≃
      SimplicialHomotopyGroup R.localStage.obj (n + 1) (R.augmentation.app (op ⦋0⦌) (z R p)) := by
  let := R.localStage.property
  exact (groupTransportAlong n (homotopyAtPoint H x)
    (homotopyAtPoint_start H x) (homotopyAtPoint_end H x)).trans
      (edgeGroupTransport n (rawStageStrictPath R x p s))

/-- The exact group equation at a stage can be tested after its original
augmentation. The path compatibility is uniform in target classes and the
strict readback is the equation for the specified sphere. -/
theorem rawStage_groupReadback_of_pathCompatibility (n : ℕ)
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (strictCoefficient (a := a) (η := η) ≫ R.localChart))
    (t : Edge (z R p) (y R x))
    (c : SimplicialHomotopyGroup (L.obj (simplicialPresheafMappingSpace a.obj.left F)) (n + 1) x)
    (d : SimplicialHomotopyGroup (L.obj (BaseMap X G)) (n + 1) p)
    (hPath : let := (spaces.vertexEquiv V).property
      ∀ w : SimplicialHomotopyGroup (spaces.vertexEquiv V).obj (n + 1) (z R p),
        rawStageGroupTransport R x p s n H
          (map R.augmentation _ rfl (edgeGroupTransport n t w)) = map R.augmentation _ rfl w)
    (hStrict : let := R.localStage.property
      edgeGroupTransport n (rawStageStrictPath R x p s)
        (map (strictCoefficient (a := a) (η := η) ≫ R.localChart) _ rfl c) =
        map R.augmentation _ rfl (map R.globalChart _ rfl d)) :
    let := (spaces.vertexEquiv V).property
    edgeGroupTransport n t (map R.globalChart _ rfl d) = map (toGlobal R) _ rfl c := by
  let := (spaces.vertexEquiv V).property
  let := R.localStage.property
  let T := rawStageGroupTransport R x p s n H
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse R.augmentation :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        R.augmentation_weakEquivalence)
  apply (map_bijective_of_hasSimplicialHomotopyInverse hInv _ rfl).injective
  apply T.injective
  rw [hPath, ← hStrict]
  change _ = edgeGroupTransport n (rawStageStrictPath R x p s)
    (groupTransportAlong n (homotopyAtPoint H x) (homotopyAtPoint_start H x)
      (homotopyAtPoint_end H x) (map R.augmentation _ rfl (map (toGlobal R) _ rfl c)))
  have hc := (map_comp (toGlobal R) _ rfl R.augmentation _ rfl c).symm.trans
    (pointedMap_eq_of_eq (Category.assoc R.sourceLeg (spacesHom m).hom R.augmentation) rfl rfl c)
  exact congrArg (edgeGroupTransport n (rawStageStrictPath R x p s))
    (((congrArg (groupTransportAlong n (homotopyAtPoint H x)
      (homotopyAtPoint_start H x) (homotopyAtPoint_end H x)) hc).trans
        (groupTransportAlong_homotopy H x n c)).symm)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
