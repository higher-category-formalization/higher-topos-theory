module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceTetrahedron
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter1.CoherentBoundaryPaths
import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickeningUniverse

/-! The endpoint square of a source tetrahedron and the strictness of its
base in the lifted Kan enrichment. -/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.CoherentBoundary SimplicialThickening
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev KanHom (A B : KanCat.{u}) := (A ⟶[SSet.{u}] B)

private abbrev apexSquare (T : spaces.{u} _⦋3⦌) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ KanHom (T.obj (node 0)) (T.obj (node 3)) :=
  squareCubeIso.hom ≫ (endpointCubeIso 2).inv ≫ T.map (node 0) (node 3)

private theorem apexSquare_side (T : spaces.{u} _⦋3⦌) (i j : Fin 2) :
    squareSide i j ≫ apexSquare T =
      chartTetraSide i j ≫ T.map (node 0) (node 3) := by
  have h := congrArg (fun q => q ≫ (endpointCubeIso.{u} 2).inv) (actualTetraSide_chart i j)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  have h' : chartTetraSide.{u} i j = (squareSide i j ≫ squareCubeIso.hom) ≫ (endpointCubeIso 2).inv := by
    rw [← actualTetraSide_chartHom, Category.assoc]
    exact h
  rw [h', apexSquare, Category.assoc, Category.assoc]

private abbrev triangleInterval (T : spaces.{u} _⦋2⦌) :=
  trianglePath ≫ T.map (node 0) (node 2)

private theorem triangleInterval_yoneda (T : spaces.{u} _⦋2⦌) :
    SSet.yonedaEquiv (triangleInterval T) = coherentTriangleEdge T := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  unfold trianglePath
  rw [Equiv.apply_symm_apply]
  let P := HigherToposTheory.Path (node.{u} (0 : Fin 3)) (node 2)
  let : Quiver.IsThin P := fun a b =>
    ⟨fun ⟨f⟩ ⟨g⟩ => congrArg InducedCategory.homMk (Subsingleton.elim f g)⟩
  refine nerve.ext_of_isThin (C := P) (n := op ⦋1⦌) ?_
  funext t
  let α (i : Fin 3) := (SimplexCategory.δ i).toOrderHom.uliftMap
  fin_cases t
  · apply SimplicialThickening.Path.ext
    change {ULift.up 0, ULift.up 2} = α 1 '' ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 2)))
    rw [Set.image_insert_eq, Set.image_singleton]
    rfl
  · apply SimplicialThickening.Path.ext
    change ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 3))) ∪ {ULift.up 1, ULift.up 2} =
      (α 2 '' ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 2)))) ∪
        (α 0 '' ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 2))))
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl

private theorem apexSquare_side_direct (T : spaces.{u} _⦋3⦌) :
    squareSide 1 0 ≫ apexSquare T = triangleInterval (spaces.{u}.δ 2 T) ∧
    squareSide 0 0 ≫ apexSquare T = triangleInterval (spaces.{u}.δ 1 T) := by
  rw [apexSquare_side, apexSquare_side]
  exact ⟨Category.assoc _ _ _, Category.assoc _ _ _⟩

private abbrev shortInterval (T : spaces.{u} _⦋2⦌) (i j : Fin 3) (h : i ≤ j) :=
  edgePath i j h ≫ T.map (node i) (node j)

private theorem apexSquare_side_whiskered (T : spaces.{u} _⦋3⦌) :
    squareSide 0 1 ≫ apexSquare T =
      lift (shortInterval (spaces.{u}.δ 3 T) 0 1 (by decide))
        (triangleInterval (spaces.{u}.δ 0 T)) ≫
        eComp SSet.{u} (T.obj (node 0)) (T.obj (node 1)) (T.obj (node 3)) ∧
    squareSide 1 1 ≫ apexSquare T =
      lift (triangleInterval (spaces.{u}.δ 3 T))
        (shortInterval (spaces.{u}.δ 0 T) 1 2 (by decide)) ≫
        eComp SSet.{u} (T.obj (node 0)) (T.obj (node 2)) (T.obj (node 3)) := by
  rw [apexSquare_side, apexSquare_side]
  constructor
  · change (lift _ _ ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 1) (node 3)) ≫ _ = _
    rw [Category.assoc, T.map_comp, lift_map_assoc]
    rfl
  · change (lift _ _ ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 2) (node 3)) ≫ _ = _
    rw [Category.assoc, T.map_comp, lift_map_assoc]
    rfl

private theorem liftKanTriangle_map_const {F : spaces.{u} _⦋2⦌}
    (hF : ∃ g : (𝟙_ SSet.{u}) ⟶ KanHom (F.obj (node 0)) (F.obj (node 2)),
      F.map (node 0) (node 2) = toUnit _ ≫ g) :
    let G := spacesValueUniverseLift.{u}.app (op ⦋2⦌) (ULift.up F)
    ∃ g, G.map (node 0) (node 2) = SSet.const g := by
  obtain ⟨g, hg⟩ := hF
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let L := SSet.uliftFunctor.{u + 1, u}
  let H := E.inv.app (op ⦋2⦌) F
  let U := uliftOrdinalEnrichedFunctor.{u, u + 1} 2
  have ht : enrichedFunctorTransport L F = U.comp _ H := by
    have h := nerveSimplexEquiv_transport KanCat.{u} (op ⦋2⦌) H
    change enrichedFunctorTransport L (E.hom.app (op ⦋2⦌) H) = _ at h
    rw [show E.hom.app (op ⦋2⦌) H = F from E.inv_hom_id_app_apply _ _] at h
    exact h
  let e := SimplicialThickening.uliftOrdinalHomIso.{u, u + 1} 2 0 2
  have hk : ∃ k : L.obj (𝟙_ SSet.{u}) ⟶ _, (U.comp SSet.{u + 1} H).map (node 0) (node 2) =
      L.map (toUnit (node.{u} (0 : Fin 3) ⟶[SSet.{u}] node 2)) ≫ k := by
    rw [← ht]
    refine ⟨L.map g, ?_⟩
    change L.map (F.map (node 0) (node 2)) = _
    rw [hg, Functor.map_comp]
  obtain ⟨k, hk⟩ := hk
  change e.hom ≫ H.map (node 0) (node 2) = _ at hk
  change ∃ g, H.map (node 0) (node 2) ≫ kanValueUniverseLift.map _ _ = SSet.const g
  rw [← e.inv_hom_id_assoc (H.map (node 0) (node 2)), Category.assoc e.inv, hk]
  let f := e.inv ≫ L.map (toUnit (node.{u} (0 : Fin 3) ⟶[SSet.{u}] node 2))
  let p := k ≫ kanValueUniverseLift.map (H.obj (node 0)) (H.obj (node 2))
  have hf : f = SSet.const (ULift.up PUnit.unit) := by
    ext n x
    apply ULift.ext
    exact Subsingleton.elim (α := PUnit) _ _
  change ∃ g, f ≫ p = SSet.const g
  rw [hf, SSet.const_comp]
  exact ⟨_, rfl⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

private theorem liftedSimplex_yoneda {A B : SSet.{u + 1}}
    (t : (Δ[2] : SSet.{u + 1}) ⟶ A) (D : A ⟶ B) :
    SSet.yonedaEquiv (((uliftStdIso.{u + 1, u + 2} ⦋2⦌).inv ≫ LiftIndex.map t) ≫
      LiftIndex.map D) = ULift.up (SSet.yonedaEquiv (t ≫ D)) := by
  rw [Category.assoc, ← Functor.map_comp]
  rfl

private theorem originalSourceTetrahedron_base_map (K : KanCat.{u}) (r : a ⟶ b) (s : b ⟶ c) :
    let B := spaces.{u + 1}.δ (3 : Fin 4) (SSet.yonedaEquiv (originalSourceConeTetrahedron K r s))
    ∃ g, B.map (node 0) (node 2) = SSet.const g := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, originalSourceConeTetrahedron_base]
  let t := NerveSimplices.triangle (completedOpHom s) (completedOpHom r) ≫ ordinaryIndexMap
  let D := strictDiagram (J := J) (X := X) K
  let F := SSet.yonedaEquiv (t ≫ D)
  have hv :
      SSet.yonedaEquiv (originalSourceIndexTriangle r s ≫ largeStrictDiagram K) =
        spacesValueUniverseLift.{u}.app (op ⦋2⦌) (ULift.up F) := by
    have h := congrArg (spacesValueUniverseLift.{u}.app (op ⦋2⦌)) (liftedSimplex_yoneda t D)
    rw [← SSet.yonedaEquiv_comp, Category.assoc ((uliftStdIso.{u + 1, u + 2} ⦋2⦌).inv ≫ _)] at h
    exact h
  rw [hv]
  refine liftKanTriangle_map_const (F := F) ?_
  let M := mappingDiagram (A := HypercoverIndex.ObjectClass.split J X) (constantCoefficient K.obj)
  let A := ComposableArrows.mk₂ (completedOpHom s) (completedOpHom r)
  have hF : F = ordinaryChainSimplex (A ⋙ underlyingFunctor M) := by
    have h : t ≫ D = NerveSimplices.triangle (completedOpHom s) (completedOpHom r) ≫
        (ordinaryToSimplicialNerve _ ≫ SimplicialNerve.map M) := by
      dsimp only [t, D, ordinaryIndexMap, strictDiagram, mappingSpaces]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    rw [show F = SSet.yonedaEquiv (t ≫ D) from rfl, h, ordinaryToSimplicialNerve_comp_map]
    simp only [SSet.yonedaEquiv_comp, NerveSimplices.triangle, NerveSimplices.triangleEquiv]
    rfl
  rw [hF]
  exact ⟨_, ordinaryChainSimplex_map _ _ _ (by decide)⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
