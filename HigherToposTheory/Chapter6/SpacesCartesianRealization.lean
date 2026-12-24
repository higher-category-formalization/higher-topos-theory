module

public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import HigherToposTheory.Chapter6.SpacesArrowPushouts
import HigherToposTheory.Chapter6.RelativeNerveCartesianRealization
import all HigherToposTheory.Chapter6.SpacesArrowPushouts
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter6.CechShiftedSquares

/-!
# Cartesian transformations of colimit cones in spaces

A comparison over the whole arrow diagram identifies each supplied square
with its strict Kan model. The two colimit conditions give the comparison
maps from the relative nerves to that same model apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (arrowEndpoint uliftJoinStdIso)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance spacesRealizationKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev I := (Δ[1] : SSet.{u + 1})
private abbrev indexInterval := (stdSimplex.isoNerve.{u + 1} 1).hom ≫ intervalLift.{u}

variable {C : Type u} [SmallCategory C]

private def arrowChart (C : Type u) [SmallCategory C] :
    L.obj (nerve C) ⊗ I.{u} ⟶ L.obj (nerve (C × ArrowInterval.{u})) :=
  (L.obj (nerve C) ◁ indexInterval) ≫ liftedNerveProd _ _

private instance (C : Type u) [SmallCategory C] : IsIso (arrowChart C) := by
  unfold arrowChart
  infer_instance

private def arrowIndexHom {a b : C} {i j : ArrowInterval.{u}} (f : a ⟶ b) (g : i ⟶ j) :
    (a, i) ⟶ (b, j) := (f, g)

private def modelArrow (F : C × ArrowInterval.{u} ⥤ SSet.{u}) (x : C) :
    Arrow SSet.{u} :=
  Arrow.mk (F.map (arrowIndexHom (𝟙 x) cubeIntervalArrow))

private def modelArrows (F : C × ArrowInterval.{u} ⥤ SSet.{u}) : C ⥤ Arrow SSet.{u} where
  obj := modelArrow F
  map f := Arrow.homMk (F.map (arrowIndexHom f (𝟙 (ULift.up 0))))
    (F.map (arrowIndexHom f (𝟙 (ULift.up 1)))) (by
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
        (Subsingleton.elim _ _)))
  map_id a := Arrow.hom_ext _ _ (F.map_id (a, ULift.up 0)) (F.map_id (a, ULift.up 1))
  map_comp f g := by
    apply Arrow.hom_ext
    · change F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp]
      exact congrArg F.map (Prod.ext rfl (Category.id_comp _).symm)
    · change F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp]
      exact congrArg F.map (Prod.ext rfl (Category.id_comp _).symm)

private abbrev indexEdge {a b : C} (f : a ⟶ b) : I.{u} ⟶ L.obj (nerve C) :=
  indexInterval ≫ L.map (nerveMap (CechShiftedSquares.edgeFunctor f))

private abbrev modelFamily (F : C × ArrowInterval.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) :=
  arrowChart C ≫ strictKanDiagramNerve F hF

private def endpointFunctor (C : Type u) [SmallCategory C] (i : Fin 2) :
    C ⥤ C × ArrowInterval.{u} :=
  (𝟭 C).prod' ((Functor.const C).obj (ULift.up i))

set_option backward.isDefEq.respectTransparency false in
private theorem modelFamily_endpoint (F : C × ArrowInterval.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) (i : Fin 2) :
    horizontalArrowDiagram (modelFamily F hF) ≫ arrowEndpoint spaces.{u} i =
      strictKanDiagramNerve (endpointFunctor C i ⋙ F) (fun x ↦ hF (x, ULift.up i)) := by
  rw [← originalArrowUncurry_endpoint]
  change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
    ((β_ _ I.{u}).hom ≫ uncurry (horizontalArrowDiagram (modelFamily F hF))) = _
  rw [uncurry_horizontalArrowDiagram]
  have hc : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ arrowChart C =
      L.map (nerveMap (endpointFunctor C i)) := by
    ext d x
    apply ULift.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl)
      (fun _ _ _ ↦ heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _)))
  rw [← Category.assoc, hc, strictKanDiagramNerve_restrict]

set_option backward.isDefEq.respectTransparency false in
private theorem indexEdge_modelFamily (F : C × ArrowInterval.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) {a b : C} (f : a ⟶ b) :
    let j := (modelArrows F).map f
    (indexEdge f ▷ I.{u}) ≫ modelFamily F hF =
      @strictKanSquareNerve (modelArrow F a).left (modelArrow F b).left
        (modelArrow F a).right (modelArrow F b).right
        j.left (modelArrow F a).hom (modelArrow F b).hom j.right (Arrow.w j)
        (hF (a, ULift.up 0)) (hF (b, ULift.up 0)) (hF (a, ULift.up 1)) (hF (b, ULift.up 1)) := by
  let G := squareAsIntervalProduct ⋙ (CechShiftedSquares.edgeFunctor f).prod (𝟭 ArrowInterval.{u})
  have hc : (indexEdge f ▷ I.{u}) ≫ arrowChart C = kanSquareIndexChart ≫ L.map (nerveMap G) := by
    ext d x
    apply ULift.ext
    rfl
  rw [modelFamily, ← Category.assoc, hc, Category.assoc, strictKanDiagramNerve_restrict]
  exact kanSquareDiagramNerve_eq_strictSquareNerve (G ⋙ F) (fun _ ↦ hF _)

set_option backward.isDefEq.respectTransparency false in
private theorem modelFamily_cartesian_iff (F : C × ArrowInterval.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) (s : L.obj (nerve C) ⟶ SpaceArrows.{u})
    (comp : PointedFamilyComparison (originalArrowUncurry s) (modelFamily F hF))
    {a b : C} (f : a ⟶ b) :
    IsCartesianEdge (arrowEndpoint spaces.{u} 1) (indexEdge f ≫ s) ↔
      IsKanHomotopyCartesian ((modelArrows F).map f) := by
  let H := modelArrows F
  let k := indexEdge f
  let j := H.map f
  let : (H.obj a).left.KanComplex := hF (a, ULift.up 0)
  let : (H.obj a).right.KanComplex := hF (a, ULift.up 1)
  let : (H.obj b).left.KanComplex := hF (b, ULift.up 0)
  let : (H.obj b).right.KanComplex := hF (b, ULift.up 1)
  have hc : PointedFamilyComparison (originalArrowUncurry (k ≫ s))
      ((k ▷ I.{u}) ≫ modelFamily F hF) :=
    PointedFamilyComparison.congr (pointedComparison_restrict comp (k ▷ I.{u}))
      (originalArrowUncurry_precomp k s).symm rfl
  have h₁ := isCartesianEdge_horizontalArrowDiagram_iff (originalArrowUncurry (k ≫ s))
  rw [horizontalArrowDiagram_originalArrowUncurry] at h₁
  calc
    _ ↔ IsPullbackSquare (originalArrowUncurry (k ≫ s)) := h₁
    _ ↔ IsPullbackSquare ((k ▷ I.{u}) ≫ modelFamily F hF) := hc.isPullbackSquare_iff
    _ ↔ _ := (Iff.of_eq (congrArg IsPullbackSquare (indexEdge_modelFamily F hF f))).trans
      (isPullbackSquare_strictKanSquareNerve_iff_isKanHomotopyCartesian j)

set_option backward.isDefEq.respectTransparency false in
private theorem modelFamily_comparison (s : L.obj (nerve C) ⟶ SpaceArrows.{u}) :
    ∃ (F : C × ArrowInterval.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex),
      PointedFamilyComparison (originalArrowUncurry s) (modelFamily F hF) := by
  let e := asIso (arrowChart C)
  obtain ⟨F, hF, h⟩ := exists_strictKanDiagramPointedComparison (e.inv ≫ originalArrowUncurry s)
  exact ⟨F, hF, PointedFamilyComparison.congr (pointedComparison_restrict h e.hom)
    (Iso.hom_inv_id_assoc e _) rfl⟩

set_option backward.isDefEq.respectTransparency false in
private def apexCocone {E : Type*} [Category E] (H : OrdinaryRightCone C ⥤ E) :
    Cocone (OrdinaryRightCone.incl C ⋙ H) where
  pt := H.obj (OrdinaryRightCone.apex C)
  ι :=
    { app := fun a ↦ H.map ((OrdinaryRightCone.apexIsTerminal C).from (Join.left a))
      naturality := fun a b f ↦ by
        let T := OrdinaryRightCone.apexIsTerminal C
        let j := OrdinaryRightCone.incl C
        have h : j.map f ≫ T.from (j.obj b) = T.from (j.obj a) := T.hom_ext _ _
        change H.map (j.map f) ≫ H.map (T.from (j.obj b)) =
          H.map (T.from (j.obj a)) ≫ 𝟙 _
        exact (H.map_comp _ _).symm.trans ((congrArg H.map h).trans (Category.comp_id _).symm) }

set_option backward.isDefEq.respectTransparency false in
private theorem apexCocone_extension (G : OrdinaryRightCone C ⥤ SSet.{u}) :
    coconeExtendToRightCone (apexCocone G) = G := by
  apply Functor.hext
  · rintro (a | ⟨a⟩)
    · rfl
    · obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
      rfl
  · rintro (a | ⟨a⟩) (b | ⟨b⟩) f
    · rfl
    · obtain rfl : b = ULift.up 0 := Subsingleton.elim _ _
      rfl
    · cases f
    · obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
      obtain rfl : b = ULift.up 0 := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := (OrdinaryRightCone.apexIsTerminal C).hom_ext _ _
      rw [G.map_id, (coconeExtendToRightCone (apexCocone G)).map_id]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_endpointModel
    {s : L.obj (nerve (OrdinaryRightCone C)) ⟶ SpaceArrows.{u}}
    (F : OrdinaryRightCone C × ArrowInterval.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex)
    (comp : PointedFamilyComparison (originalArrowUncurry s) (modelFamily F hF)) (i : Fin 2) :
    IsColimitDiagram ((liftedOrdinaryRightConeIso C).inv ≫ s ≫ arrowEndpoint spaces.{u} i) →
      let H := endpointFunctor (OrdinaryRightCone C) i ⋙ F
      IsColimitDiagram (strictKanCoconeNerve (apexCocone H)
        (fun a ↦ hF (Join.left a, ULift.up i)) (hF (OrdinaryRightCone.apex C, ULift.up i))) := by
  intro hs
  let K := L.obj (nerve C)
  let H := endpointFunctor (OrdinaryRightCone C) i ⋙ F
  let e := liftedOrdinaryRightConeIso C
  let c := lift (𝟙 (L.obj (nerve (OrdinaryRightCone C)))) (SSet.const (stdSimplex.obj₀Equiv.symm i))
  let f := e.inv ≫ c
  let b := e.inv ≫ s ≫ arrowEndpoint spaces.{u} i
  let d := e.inv ≫ strictKanDiagramNerve H (fun a ↦ hF (a, ULift.up i))
  have hb : f ≫ originalArrowUncurry s = b := by
    rw [Category.assoc, originalArrowUncurry_endpoint]
  have hd : f ≫ modelFamily F hF = d := by
    rw [Category.assoc, ← uncurry_horizontalArrowDiagram (modelFamily F hF)]
    change e.inv ≫ c ≫ originalArrowUncurry (horizontalArrowDiagram (modelFamily F hF)) = d
    rw [originalArrowUncurry_endpoint, modelFamily_endpoint]
  have hc : PointedFamilyComparison b d :=
    PointedFamilyComparison.congr (pointedComparison_restrict comp f) hb hd
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstanceAs
    (Small.{u} (ULift.{u+1} ((nerve C).obj _)))
  have hcolim :=
    ((isColimitDiagram_iff_geometric_pointedBaseInclusion b).trans
      ((hc.geometric_restriction_iff (simplicialRightConeDiagram.app K)).trans
        (isColimitDiagram_iff_geometric_pointedBaseInclusion d).symm)).1 hs
  have eq :
      strictKanCoconeNerve (apexCocone H) (fun a ↦ hF (Join.left a, ULift.up i))
        (hF (OrdinaryRightCone.apex C, ULift.up i)) = d :=
    congrArg (e.inv ≫ ·) (strictKanDiagramNerve_congr _ _ (apexCocone_extension H))
  change IsColimitDiagram (strictKanCoconeNerve (apexCocone H) _ _)
  rw [eq]
  exact hcolim

/-- The edge of an ordinary map in the lifted nerve. -/
def liftedNerveEdgeHom {a b : C} (f : a ⟶ b) :
    (Δ[1] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj (nerve C) :=
  SSet.yonedaEquiv.symm (liftedNerveEdge f)

private theorem liftedNerveEdgeHom_eq_indexEdge {a b : C} (f : a ⟶ b) :
    liftedNerveEdgeHom f = indexEdge f := by
  apply SSet.yonedaEquiv.injective
  rw [liftedNerveEdgeHom, Equiv.apply_symm_apply]
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

/-- The nerve of the ordinary cone, lifted to the universe of the space of
small Kan complexes. -/
@[expose] def liftedNerveRightConeIso (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u+1,u}).obj (nerve (OrdinaryRightCone C)) ≅
      simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve C)) :=
  (SSet.uliftFunctor.{u+1,u}).mapIso (OrdinaryRightCone.nerveIso C) ≪≫
    uliftJoinStdIso.{u,u+1} (nerve C) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerveEdge_natural {D : Type u} [SmallCategory D] (G : C ⥤ D)
    {a b : C} (f : a ⟶ b) :
    liftedNerveEdgeHom (G.map f) = liftedNerveEdgeHom f ≫ L.map (nerveMap G) := by
  have h : CechShiftedSquares.edgeFunctor (G.map f) = CechShiftedSquares.edgeFunctor f ⋙ G := by
    simp only [CechShiftedSquares.edgeFunctor, Functor.assoc]
    congr 1
    exact ComposableArrows.ext₁ rfl rfl (by simp)
  have hn : nerveMap (CechShiftedSquares.edgeFunctor f ⋙ G) =
      nerveMap (CechShiftedSquares.edgeFunctor f) ≫ nerveMap G :=
    nerveFunctor.map_comp (CechShiftedSquares.edgeFunctor f).toCatHom G.toCatHom
  simp only [liftedNerveEdgeHom_eq_indexEdge, indexEdge, h, hn, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian realization in spaces for the supplied cocone of arrows. If
both endpoints are colimit cones, every original leg into the apex is
Cartesian. -/
theorem isCartesianEdge_liftedNerveCocone_spaces
    (s : (SSet.uliftFunctor.{u+1,u}).obj (nerve (OrdinaryRightCone C)) ⟶ SpaceArrows.{u})
    (h₀ : IsColimitDiagram ((liftedNerveRightConeIso C).inv ≫ s ≫ arrowEndpoint spaces.{u} 0))
    (h₁ : IsColimitDiagram ((liftedNerveRightConeIso C).inv ≫ s ≫ arrowEndpoint spaces.{u} 1))
    (hCart : IsCartesianTransformation ((SSet.uliftFunctor.{u+1,u}).map (nerveMap (OrdinaryRightCone.incl C)) ≫ s)) (a : C) :
    IsCartesianEdge (arrowEndpoint spaces.{u} 1)
      (liftedNerveEdgeHom ((OrdinaryRightCone.apexIsTerminal C).from (Join.left a)) ≫ s) := by
  obtain ⟨F, hF, hc⟩ := modelFamily_comparison s
  let H := modelArrows F
  let M := H ⋙ SSet.opFunctor.mapArrow
  let c := apexCocone M
  let p := (OrdinaryRightCone.apexIsTerminal C).from (Join.left a)
  have he {x y : OrdinaryRightCone C} (f : x ⟶ y) :
      IsCartesianEdge (arrowEndpoint spaces.{u} 1) (liftedNerveEdgeHom f ≫ s) ↔
        IsKanHomotopyCartesian (M.map f) := by
    rw [liftedNerveEdgeHom_eq_indexEdge]
    exact (modelFamily_cartesian_iff F hF s hc f).trans
      (isKanHomotopyCartesian_iff_opMapArrow (H.map f))
  apply (he p).2
  have hp₀ := isColimitDiagram_endpointModel F hF hc 0 h₀
  have hp₁ := isColimitDiagram_endpointModel F hF hc 1 h₁
  have w₀ : WeakEquivalence (relativeNerveArrowCocone c).left := by
    apply (weakEquivalence_iff _).2
    exact (isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap _ _ _).1 hp₀
  have w₁ : WeakEquivalence (relativeNerveArrowCocone c).right := by
    apply (weakEquivalence_iff _).2
    exact (isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap _ _ _).1 hp₁
  have hm {a b : C} (f : a ⟶ b) :
      IsKanHomotopyCartesian ((OrdinaryRightCone.incl C ⋙ M).map f) := by
    apply (he ((OrdinaryRightCone.incl C).map f)).1
    rw [liftedNerveEdge_natural, Category.assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hCart (liftedNerveEdgeHom f)
  have hL (a : C) : ((OrdinaryRightCone.incl C ⋙ M).obj a).left.KanComplex := by
    let : (F.obj (Join.left a, ULift.up 0)).KanComplex := hF _
    exact inferInstanceAs (F.obj (Join.left a, ULift.up 0)).op.KanComplex
  have hR (a : C) : ((OrdinaryRightCone.incl C ⋙ M).obj a).right.KanComplex := by
    let : (F.obj (Join.left a, ULift.up 1)).KanComplex := hF _
    exact inferInstanceAs (F.obj (Join.left a, ULift.up 1)).op.KanComplex
  exact RelativeNerve.isKanHomotopyCartesian_relativeNerveCocone c hL hR hm w₀ w₁ a

end
end HigherToposTheory
