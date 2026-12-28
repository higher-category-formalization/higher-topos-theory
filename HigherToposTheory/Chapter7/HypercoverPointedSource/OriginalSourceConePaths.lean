module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.PostnikovTowerLimits
import HigherToposTheory.Chapter6.AdjunctionCounits

/-! Evaluate the triangle of the actual source cone on the original raw point. -/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private def coneTriangle {D T : SSet.{u}} (q : simplicialRightCone T ⟶ D)
    {a b : T _⦋0⦌} (e : Edge b a) :
    Edge.CompStruct (e.map (colimitConeDiagram q)) (colimitConeLeg q a) (colimitConeLeg q b) := by
  let s := SSet.yonedaEquiv.symm e.edge
  let j := simplicialJoinBifunctor.{u}
  let t := (simplicialJoinStdIso 1 0).inv ≫ j.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q
  have hside (i : Fin 2) (x : T _⦋0⦌) (hx : stdSimplex.δ i ≫ s = SSet.const x) :
      stdSimplex.δ i.castSucc ≫ t = SSet.yonedaEquiv.symm (colimitConeLeg q x).edge := by
    have hd : stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫ j.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      fin_cases i
      · exact δ_zero_comp_simplicialJoinStdIso_one_zero_inv
      · exact δ_one_comp_simplicialJoinStdIso_one_zero_inv
    dsimp only [t]
    rw [← Category.assoc, hd, Category.assoc, ← j.map_comp_assoc, prod_comp, Category.id_comp,
      hx, colimitConeLeg_edge, Equiv.symm_apply_apply]
  have hbottom : stdSimplex.δ (2 : Fin 3) ≫ t =
      SSet.yonedaEquiv.symm (e.map (colimitConeDiagram q)).edge := by
    dsimp only [t]
    rw [← Category.assoc, δ_two_comp_simplicialJoinStdIso_one_zero_inv,
      ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change SSet.yonedaEquiv.symm e.edge ≫ colimitConeDiagram q =
      SSet.yonedaEquiv.symm ((colimitConeDiagram q).app (op ⦋1⦌) e.edge)
    exact SSet.yonedaEquiv_symm_comp _ _
  refine ⟨SSet.yonedaEquiv t, ?_, ?_, ?_⟩
  · change D.δ 2 (SSet.yonedaEquiv t) = (e.map (colimitConeDiagram q)).edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, hbottom, Equiv.apply_symm_apply]
  · change D.δ 0 (SSet.yonedaEquiv t) = (colimitConeLeg q a).edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h := hside 0 a (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)
  · change D.δ 1 (SSet.yonedaEquiv t) = (colimitConeLeg q b).edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h := hside 1 b (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)

private abbrev triangleFacePath (i : Fin 3) :=
  (SimplicialThickening.functorMap ((SimplexCategory.δ (n := 1) i).toOrderHom.uliftMap)
    (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩).obj thickenedIntervalPath

private def trianglePathInclusion :
    triangleFacePath.{u} 1 ⟶ triangleFacePath.{u} 2 ≫ triangleFacePath.{u} 0 := by
  refine ⟨⟨⟨?_⟩⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl
  · exact Or.inl ⟨ULift.up 0, Or.inl rfl, rfl⟩
  · exact Or.inr ⟨ULift.up 1, Or.inr rfl, rfl⟩

/-- The canonical edge of mapping spaces specified by a triangle, using its
long path and the inclusion into the two-edge path in the thickening. -/
private def coherentTriangleEdge (σ : spaces.{u} _⦋2⦌) :
    (σ.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σ.obj ⟨⟨2⟩⟩) _⦋1⦌ :=
  (σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌) (ComposableArrows.mk₁ trianglePathInclusion)

private theorem coherentTriangleEdge_faces (σ : spaces.{u} _⦋2⦌) :
    let E := (σ.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σ.obj ⟨⟨2⟩⟩)
    let f : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ := simplicialNerveEdgeHom (spaces.{u}.δ 1 σ)
    let g : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ :=
      (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨1⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 2 σ)) ≫
        (show σ.obj ⟨⟨1⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 0 σ))
    E.δ 1 (coherentTriangleEdge σ) = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit ∧
    E.δ 0 (coherentTriangleEdge σ) = (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit := by
  dsimp only
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) KanCat.{u} := σ
  let α (i : Fin 3) : ULift.{u} (Fin 2) →o ULift.{u} (Fin 3) :=
    (SimplexCategory.δ (n := 1) i).toOrderHom.uliftMap
  let P := triangleFacePath.{u} 2
  let Q := triangleFacePath.{u} 0
  let R := triangleFacePath.{u} 1
  have hP : simplicialNerveEdgeHom (spaces.{u}.δ 2 σ) = thickeningFunctorHom F P :=
    thickeningFunctorHom_functor_comp (α 2) F thickenedIntervalPath
  have hQ : simplicialNerveEdgeHom (spaces.{u}.δ 0 σ) = thickeningFunctorHom F Q :=
    thickeningFunctorHom_functor_comp (α 0) F thickenedIntervalPath
  have hR : simplicialNerveEdgeHom (spaces.{u}.δ 1 σ) = thickeningFunctorHom F R :=
    thickeningFunctorHom_functor_comp (α 1) F thickenedIntervalPath
  rw [hP, hQ, hR, ← thickeningFunctorHom_comp]
  have point (p : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩) :
      (F.map _ _).app (op ⦋0⦌) (nerveEquiv.symm p) =
        (eHomEquiv SSet.{u} (thickeningFunctorHom F p)).app (op ⦋0⦌) PUnit.unit := by
    rw [eHomEquiv_thickeningFunctorHom]
    rfl
  refine ⟨?_, ?_⟩
  · refine (SSet.δ_naturality_apply (F.map _ _) 1 _).symm.trans (Eq.trans ?_ (point R))
    exact congrArg ((F.map _ _).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (SSet.δ_naturality_apply (F.map _ _) 0 _).symm.trans (Eq.trans ?_ (point (P ≫ Q)))
    exact congrArg ((F.map _ _).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

private def triangleMappingEdge {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (σ : spaces.{u} _⦋2⦌)
    (d₂ : spaces.{u}.δ 2 σ = e.edge) (d₀ : spaces.{u}.δ 0 σ = f.edge)
    (d₁ : spaces.{u}.δ 1 σ = g.edge) :
    let E := (spaces.vertexEquiv x ⟶[SSet.{u}] spaces.vertexEquiv z)
    {w : E _⦋1⦌ //
      E.δ 1 w = SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (spacesHom g)) ∧
      E.δ 0 w = SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (spacesHom e ≫ spacesHom f)) ∧
      HEq w (coherentTriangleEdge σ)} := by
  have hx : spaces.{u}.δ 1 (spaces.{u}.δ 2 σ) = x := d₂ ▸ e.src_eq
  have hy : spaces.{u}.δ 0 (spaces.{u}.δ 2 σ) = y := d₂ ▸ e.tgt_eq
  have hz : spaces.{u}.δ 0 (spaces.{u}.δ 0 σ) = z := d₀ ▸ f.tgt_eq
  subst hx hy hz
  have he : e = Edge.mk' (spaces.{u}.δ 2 σ) := Edge.ext d₂.symm
  have hf : f = Edge.mk (spaces.{u}.δ 0 σ) (d₀ ▸ f.src_eq) rfl := Edge.ext d₀.symm
  have hg : g = Edge.mk (spaces.{u}.δ 1 σ) (d₁ ▸ g.src_eq) (d₁ ▸ g.tgt_eq) := Edge.ext d₁.symm
  refine ⟨coherentTriangleEdge σ, ?_, ?_, HEq.rfl⟩
  · have hg' : spacesHom g = simplicialNerveEdgeHom (spaces.{u}.δ 1 σ) :=
      (congrArg spacesHom hg).trans ((Category.id_comp _).trans (Category.comp_id _))
    exact (coherentTriangleEdge_faces σ).1.trans
      (congrArg (SSet.unitHomEquiv _ ∘ eHomEquiv SSet.{u}) hg').symm
  · have he' : spacesHom e = simplicialNerveEdgeHom (spaces.{u}.δ 2 σ) :=
      (congrArg spacesHom he).trans ((Category.id_comp _).trans (Category.comp_id _))
    have hf' : spacesHom f = simplicialNerveEdgeHom (spaces.{u}.δ 0 σ) :=
      (congrArg spacesHom hf).trans ((Category.id_comp _).trans (Category.comp_id _))
    exact (coherentTriangleEdge_faces σ).2.trans
      (congrArg (SSet.unitHomEquiv _ ∘ eHomEquiv SSet.{u}) (congrArg₂ (· ≫ ·) he' hf').symm)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

/-- The specific triangle cut out by joining the strict refinement with the
chosen source cone vertex. -/
def originalSourceConeTriangle (r : a ⟶ b) :
    Edge.CompStruct (sourceStageRefinement K r) (originalComponentLeg K a) (originalComponentLeg K b) := by
  let T := largeComparisonIndex J X
  have transport (q : simplicialRightCone T ⟶ spaces.{u + 1}) (D : T ⟶ spaces.{u + 1})
      (z : spaces.{u + 1} _⦋0⦌) (hb : colimitConeDiagram q = D)
      (hz : colimitConeApex q = z) (i j : T _⦋0⦌) (e : Edge i j) :
      Edge.CompStruct (e.map D)
        ((colimitConeLeg q j).ofEq (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) j) hb) hz)
        ((colimitConeLeg q i).ofEq (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) i) hb) hz) := by
    subst D z
    exact coneTriangle q e
  let h := spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)
  exact transport (HoyoisDegreeZero.sourceCone K) (largeStrictDiagram K)
    (originalComparisonSource K) h.1 h.2.2.symm _ _ (sourceRefinement r)

private abbrev sourceApexPoint (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj) :=
  (spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K a v)

private def sourceRefinementHomotopy (r : a ⟶ b) :
    SSet.Homotopy (spacesHom (originalComponentLeg K b)).hom
      ((spacesHom (sourceStageRefinement K r)).hom ≫ (spacesHom (originalComponentLeg K a)).hom) := by
  let f := spacesHom (originalComponentLeg K b)
  let g := spacesHom (sourceStageRefinement K r) ≫ spacesHom (originalComponentLeg K a)
  let h := originalSourceConeTriangle K r
  let witness := triangleMappingEdge (e := sourceStageRefinement K r)
    (f := originalComponentLeg K a) (g := originalComponentLeg K b) h.simplex h.d₂ h.d₀ h.d₁
  have h₀ := witness.property.1.trans (kanPoint_eq_functionSpaceVertex f)
  have h₁ := witness.property.2.1.trans (kanPoint_eq_functionSpaceVertex g)
  refine (functorSimplicialSetEdgeEquiv f.hom g.hom) ?_
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact Edge.mk witness.val h₀ h₁

/-- Evaluate the specified cone triangle on the literal raw map, transported
to the actual completed Kan value of the refined stage. -/
def originalSourceRefinementPath (r : a ⟶ b) (v : b.obj.left ⟶ constantCoefficient K.obj) :
    Edge (sourceApexPoint K b v) (sourceApexPoint K a (r.hom.left ≫ v)) :=
  (SliceClassification.homEdge (sourceRefinementHomotopy K r) (originalComparisonStagePoint K b v)).ofEq rfl
    (congrArg ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌))
      (originalStageRefinement_point K r v))

/-- For a strict mark, use the inverse of the path of its original cone
triangle, followed by the prescribed path from the starting cover. -/
theorem exists_originalMarkedSourcePath (r : a ⟶ b) (v : b.obj.left ⟶ constantCoefficient K.obj)
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (t : Edge (sourceApexPoint K b v) z) :
    ∃ e : Edge (sourceApexPoint K a (r.hom.left ≫ v)) z,
      homMk (originalSourceRefinementPath K r v) ≫ homMk e = homMk t := by
  let Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  let : Y.KanComplex := (spaces.vertexEquiv _).property
  have hY := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  let p := homMk (originalSourceRefinementPath K r v)
  let : IsIso p := hY.all_isIso p
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (inv p ≫ homMk t)
  exact ⟨e, by rw [he, IsIso.hom_inv_id_assoc]⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
