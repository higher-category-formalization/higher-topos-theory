module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierAugmentationPath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierTriangleTransport
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierStageReadback
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter1.HigherHornTrivialKan

/-! The exact path equation at a marked stage can be tested in the homotopy
category of the completed replacement. -/

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup
open ArrowHomotopyComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem homotopyAtPoint_is_edge {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    homotopyAtPoint H x = pointPathVertex (SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge) := by
  let I := (Δ[1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let γ := curry ((β_ I A).hom ≫ H.h)
  change γ.app (op ⦋0⦌) x = _
  have hγ : γ.app (op ⦋0⦌) x = SSet.yonedaEquiv ((SSet.const x : P ⟶ A) ≫ γ) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have he : (I ◁ (SSet.const x : P ⟶ A)) ≫ (β_ I A).hom =
      fst I P ≫ lift (SSet.const x) (𝟙 I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hγ, SliceClassification.homEdge_yoneda, pointPathVertex]
  dsimp only [γ]
  rw [← curry_natural_left, ← Category.assoc, he, Category.assoc]

private theorem edgeGroupTransport_id {Y : SSet.{u}} [Y.KanComplex]
    (x : Y _⦋0⦌) (n : ℕ) (c : SimplicialHomotopyGroup Y (n + 1) x) :
    edgeGroupTransport n (Edge.id x) c = c :=
  (edgeGroupTransport n (Edge.id x)).injective
    (edgeGroupTransport_comp (Edge.CompStruct.idComp (Edge.id x)) n c)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
  {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev Q := L.map (simplicialPresheafMappingPostcomp a.obj.left η)
private abbrev A := L.map (simplicialPresheafMappingPrecomp G a.obj.hom)
private abbrev M := R.sourceLeg ≫ (spacesHom m).hom

variable (x : (L.obj (simplicialPresheafMappingSpace a.obj.left F)) _⦋0⦌)
  (p : (L.obj (BaseMap X G)) _⦋0⦌)
  (s : Edge ((Q (a := a) (η := η)).app (op ⦋0⦌) x) ((A (a := a) (G := G)).app (op ⦋0⦌) p))
  (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
    ((Q (a := a) (η := η)) ≫ R.localChart))

private abbrev y := (M R).app (op ⦋0⦌) x
private abbrev z := R.globalChart.app (op ⦋0⦌) p

/-- The marked transport is compatible with a target path when its image along
the actual augmentation, the evaluated comparison homotopy, and the lifted
strict path compose to the identity at the restricted global point. -/
def RawStagePathClass (t : Edge (z R p) (y R x)) : Prop :=
  (homMk (t.map R.augmentation) ≫ homMk (SliceClassification.homEdge H x)) ≫
    homMk (rawStageStrictPath R x p s) = 𝟙 _

/-- The exact path-class identity provides the required compatibility
simultaneously for every based class in every positive degree. -/
theorem rawStage_transport_of_pathClass (t : Edge (z R p) (y R x))
    (h : RawStagePathClass R x p s H t) (n : ℕ)
    (w : SimplicialHomotopyGroup (spaces.vertexEquiv V).obj (n + 1) (z R p)) :
    letI := (spaces.vertexEquiv V).property
    rawStageGroupTransport R x p s n H
      (map R.augmentation _ rfl (edgeGroupTransport n t w)) = map R.augmentation _ rfl w := by
  let := (spaces.vertexEquiv V).property
  let := R.localStage.property
  let e := t.map R.augmentation
  let f := SliceClassification.homEdge H x
  let g := rawStageStrictPath R x p s
  have hH :
      groupTransportAlong n (homotopyAtPoint H x) (homotopyAtPoint_start H x)
        (homotopyAtPoint_end H x) = edgeGroupTransport n f := by
    unfold edgeGroupTransport
    simp only [f, homotopyAtPoint_is_edge]
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk f)
  obtain ⟨t₁⟩ := compStruct_of_homMk_comp_eq hk.symm
  obtain ⟨t₂⟩ := compStruct_of_homMk_comp_eq (e := k) (f := g)
    (g := Edge.id (R.augmentation.app (op ⦋0⦌) (z R p))) (by
      calc
        _ = (homMk e ≫ homMk f) ≫ homMk g := congrArg (· ≫ homMk g) hk
        _ = 𝟙 _ := h
        _ = _ := (HomotopyCategory.homMk_id _).symm)
  let c := map R.augmentation _ rfl w
  change edgeGroupTransport n g (groupTransportAlong n (homotopyAtPoint H x)
    (homotopyAtPoint_start H x) (homotopyAtPoint_end H x)
    (map R.augmentation _ rfl (edgeGroupTransport n t w))) = c
  rw [hH]
  calc
    _ = edgeGroupTransport n g (edgeGroupTransport n f (edgeGroupTransport n e c)) :=
      congrArg (fun q => edgeGroupTransport n g (edgeGroupTransport n f q))
        (edgeGroupTransport_map n t R.augmentation w).symm
    _ = _ := (congrArg (edgeGroupTransport n g) (edgeGroupTransport_comp t₁ n c)).trans
      ((edgeGroupTransport_comp t₂ n c).trans (edgeGroupTransport_id _ n c))

/-- For an individual stage, the original augmentation determines a target
path with this exact class. This uses its weak equivalence on the two actual
Kan complexes. -/
theorem exists_rawStagePathClass : ∃ t : Edge (z R p) (y R x), RawStagePathClass R x p s H t := by
  let := (spaces.vertexEquiv V).property
  let := R.localStage.property
  let A := R.augmentation
  have hi := (isIso_toKanHomotopyCategory_map_iff_of_kan A).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences A R.augmentation_weakEquivalence)
  let : (mapHomotopyCategory A).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan A).2 hi)
  let := homotopyCategory_isGroupoid_of_kanComplex (X := R.localStage.obj)
  let D := homMk (SliceClassification.homEdge H x) ≫ homMk (rawStageStrictPath R x p s)
  let c := (mapHomotopyCategory A).preimage (X := HomotopyCategory.mk (z R p))
    (Y := HomotopyCategory.mk (y R x)) (inv D)
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom c
  refine ⟨t, ?_⟩
  have hm : homMk (t.map A) = inv D := by
    rw [← mapHomotopyCategory_map_homMk, ht]
    exact (mapHomotopyCategory A).map_preimage _
  unfold RawStagePathClass
  rw [Category.assoc, hm]
  exact IsIso.inv_hom_id D

end

end HigherToposTheory.HoyoisEquivalenceRecognition
