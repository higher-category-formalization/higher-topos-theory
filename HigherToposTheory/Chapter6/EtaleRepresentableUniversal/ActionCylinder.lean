module

import HigherToposTheory.Chapter6.SpacesPullbacks
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SquareComparisonInvariance
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.PrintedYoneda

section
/-! HTT Remark 6.3.5.26, p. 630. Restrict the representable action to a
moving second argument, retaining the two simplices of its naturality square. -/

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev U26 := SSet.uliftFunctor.{u + 3, u + 2}
private abbrev I26 := (Δ[1] : SSet.{u + 2})
private abbrev J26 := (Δ[1] : SSet.{u + 3})
local notation "O" => NativeCoherentOpposite.O
local notation "R" => realizationSingularCategory
local notation "K" => realizationSingularCategory_kanComplex

private def interval26 : J26 ⟶ U26.obj I26 :=
  (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv

private def product26 : J26 ⊗ J26 ⟶ U26.obj (I26 ⊗ I26) :=
  { app := fun d ↦ ↾fun p ↦ ULift.up ((interval26.app d p.1).down, (interval26.app d p.2).down)
    naturality := by intros; rfl }

variable {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
  (g : A ⟶ B) (W : A _⦋0⦌) {X t : A _⦋0⦌} (f : A.Edge X t)

private def actionSquare26 : J26 ⊗ J26 ⟶ spaces.{u + 2} :=
  (interval26 ≫ U26.map (lift (SSet.const (SSet.opObjEquiv.symm W))
    (SSet.yonedaEquiv.symm f.edge))) ▷ J26 ≫ (twoVarActionHomotopy g).h

local notation "Y₀" => printedYonedaObject
local notation "F₀" => realizationSingularFunctor

private def fixed26 {C : SmallSimplicialCategory.{u + 2}} (a : C) :
    I26 ⟶ simplicialNerveFunctor.obj (O C) :=
  SSet.const ((coherentNerveVertexEquiv (O C)).symm (op a))

private def postSquare26 : J26 ⊗ J26 ⟶ spaces.{u + 2} :=
  product26 ≫ nerveHomTransformation (F₀ g) (K A) (K B)
    (fixed26 (Y₀ W)) (realizationSingularNerveEdge f).val

private theorem restrict26 : actionSquare26 g W f = postSquare26 g W f := by
  let r : I26 ⟶ A.op ⊗ A :=
    lift (SSet.const (SSet.opObjEquiv.symm W)) (SSet.yonedaEquiv.symm f.edge)
  have h : actionSquare26 g W f = product26 ≫ U26.map (r ▷ I26) ≫
      nerveHomTransformation (F₀ g) (K A) (K B)
        (fst A.op A ≫ oppositeNerveUnit A) (snd A.op A ≫ realizationSingularNerveUnit A) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, i⟩
    exact twoVarActionHomotopy_app g (ULift.up (r.app d (interval26.app d x).down)) i
  rw [h, postSquare26, nerveHomTransformation, map_nerveHomDiagram, nerveHomTransformation]
  have hp : r ≫ fst A.op A ≫ oppositeNerveUnit A = fixed26 (Y₀ W) := by
    unfold r
    rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
      oppositeNerveUnit_vertex]
    rfl
  have hq : r ≫ snd A.op A ≫ realizationSingularNerveUnit A =
      (realizationSingularNerveEdge f).val := by
    unfold r
    rw [CartesianMonoidalCategory.lift_snd_assoc]
    rfl
  rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc,
    reassoc_of% hp, ← MonoidalCategory.comp_whiskerRight_assoc, hq]

/-- The horizontal coordinate selects the edge in the source category.
The other coordinate switches blocks in the enriched collage. -/
private def postTriangle26 (i j : Fin 2) :
    (Δ[2] : SSet.{u + 3}) ⟶ spaces.{u + 2} :=
  (uliftStdIso.{u + 2, u + 3} ⦋2⦌).inv ≫
    nerveHomDiagram (simplicialCollage_kanComplex (F₀ g) (K A) (K B))
      (SSet.const ((coherentNerveVertexEquiv (O (simplicialCollage (F₀ g)))).symm
        (op ((collageSourceBlock (F₀ g)).obj (Y₀ W)))))
      (lift (stdSimplex.σ i ≫ (realizationSingularNerveEdge f).val) (stdSimplex.σ j) ≫
        ordProdMap (R A) 1 ≫ simplicialNerveFunctor.map (doubleCollageMap (F₀ g)))

private theorem triangleRestriction26 (i j : Fin 2) :
    lift (stdSimplex.σ i) (stdSimplex.σ j) ≫ actionSquare26 g W f =
      postTriangle26 g W f i j := by
  have h : lift (stdSimplex.σ i) (stdSimplex.σ j) ≫ product26.{u} =
      (uliftStdIso.{u + 2, u + 3} ⦋2⦌).inv ≫
        U26.map (lift (stdSimplex.σ i) (stdSimplex.σ j)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [restrict26, postSquare26, ← Category.assoc, h, Category.assoc,
    nerveHomTransformation, map_nerveHomDiagram, fixed26,
    CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc (stdSimplex.σ i),
    SSet.comp_const, SSet.const_comp, nerveMap_vertex,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, coherentCollageCylinder_eq_ordProdMap]
  rfl

private theorem triangles26 :
    lowerSquareTriangle ≫ actionSquare26 g W f = postTriangle26 g W f 1 0 ∧
    upperSquareTriangle ≫ actionSquare26 g W f = postTriangle26 g W f 0 1 :=
  ⟨triangleRestriction26 g W f 1 0, triangleRestriction26 g W f 0 1⟩

private def hom26 (x : A _⦋0⦌) : KanCat.{u + 2} :=
  ⟨Y₀ W ⟶[SSet.{u + 2}] Y₀ x, K A _ _⟩

private def post26 : hom26 W X ⟶ hom26 W t :=
  ObjectProperty.homMk (enrichedHomPostcompose (Y₀ W) (singularEdgePoint f))

private def map26 (x : A _⦋0⦌) :
    hom26 W x ⟶ hom26 (g.app (op ⦋0⦌) W) (g.app (op ⦋0⦌) x) :=
  ObjectProperty.homMk (RightMappingComparison.homMap (F₀ g)
    (realizationSingularFunctor_obj g W) (realizationSingularFunctor_obj g x))

omit [A.Quasicategory] [B.Quasicategory] in
/-- These are strictly commuting simplicial maps, with the same transported
points as the path calculation. This equation complements the two triangles. -/
private theorem enrichedSquare26 :
    (post26 W f).hom ≫ (map26 g W t).hom =
      (map26 g W X).hom ≫ (post26 (g.app (op ⦋0⦌) W) (f.map g)).hom ∧
    ∀ (k : A.Edge W X), singularEdgePoint k ≫ (map26 g W X).hom =
      singularEdgePoint (k.map g) := by
  refine ⟨?_, fun k ↦ singularEdgePoint_map g k⟩
  have h := transportedEnrichedHomPostcompose (F₀ g) (Y₀ W) (Y₀ X) (Y₀ t)
    (realizationSingularFunctor_obj g W) (realizationSingularFunctor_obj g X)
    (realizationSingularFunctor_obj g t) (singularEdgePoint f)
  rw [singularEdgePoint_map] at h
  exact h

private theorem vertical26 (i : Fin 2) (x : A _⦋0⦌)
    (hx : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = x) :
    SSet.yonedaEquiv (leftCylinderEndpoint i J26 ≫ actionSquare26 g W f) =
      (spacesEdgeOfHom (map26 g W x)).edge := by
  rw [restrict26, postSquare26]
  have h := nerveHomTransformation_edge (F₀ g) (K A) (K B)
    (fixed26 (Y₀ W)) (realizationSingularNerveEdge f).val
    (stdSimplex.obj₀Equiv.symm i) (Y₀ W) (Y₀ x)
    (by
      have e := congrArg SSet.yonedaEquiv (SSet.comp_const
        ((SSet.yonedaEquiv (X := I26)).symm (stdSimplex.obj₀Equiv.symm i))
        ((coherentNerveVertexEquiv (O (R A))).symm (op (Y₀ W))))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at e
      exact e)
    ((congrArg ((realizationSingularNerveUnit A).app _) hx).trans
      (realizationSingularNerveUnit_vertex x))
  exact h.trans (spacesEdgeOfHom_homMap (F₀ g) (K A) (K B)
    (realizationSingularFunctor_obj g W) (realizationSingularFunctor_obj g x))

omit [A.Quasicategory] in
private theorem horizontal26 :
    SSet.yonedaEquiv (interval26 ≫ mappingSpaceDiagram
      (SSet.const (SSet.opObjEquiv.symm W)) (SSet.yonedaEquiv.symm f.edge)) =
        (spacesEdgeOfHom (post26 W f)).edge := by
  rw [mappingSpaceDiagram, SSet.const_comp, oppositeNerveUnit_vertex,
    post26, enrichedHomPostcompose_formula]
  exact nerveHomDiagram_edge_postcompose (K A) (a := Y₀ W)
    (realizationSingularNerveEdge f) (singularEdgePoint f)
    (coherentNerveEdgeEquiv_realizationSingularNerveEdge f)

private theorem boundary26 :
    SSet.yonedaEquiv (SSet.ι₀ ≫ actionSquare26 g W f) = (spacesEdgeOfHom (post26 W f)).edge ∧
    SSet.yonedaEquiv (SSet.ι₁ ≫ actionSquare26 g W f) =
      (spacesEdgeOfHom (post26 (g.app (op ⦋0⦌) W) (f.map g))).edge ∧
    SSet.yonedaEquiv (leftCylinderEndpoint 0 J26 ≫ actionSquare26 g W f) =
      (spacesEdgeOfHom (map26 g W X)).edge ∧
    SSet.yonedaEquiv (leftCylinderEndpoint 1 J26 ≫ actionSquare26 g W f) =
      (spacesEdgeOfHom (map26 g W t)).edge := by
  refine ⟨?_, ?_, vertical26 g W f 0 X (edgeMap_source f), vertical26 g W f 1 t (edgeMap_target f)⟩
  · have h : SSet.ι₀ ≫ actionSquare26 g W f =
        interval26 ≫ U26.map (lift (SSet.const (SSet.opObjEquiv.symm W))
          (SSet.yonedaEquiv.symm f.edge)) ≫ SSet.ι₀ ≫ (twoVarActionHomotopy g).h := by
      rfl
    rw [h, (twoVarActionHomotopy g).h₀, map_mappingSpaceDiagram,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
    exact horizontal26 W f
  · have h : SSet.ι₁ ≫ actionSquare26 g W f =
        interval26 ≫ U26.map (lift (SSet.const (SSet.opObjEquiv.symm W))
          (SSet.yonedaEquiv.symm f.edge)) ≫ SSet.ι₁ ≫ (twoVarActionHomotopy g).h := by
      rfl
    rw [h, (twoVarActionHomotopy g).h₁, map_mappingSpaceDiagram,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      SSet.const_comp]
    have he : SSet.yonedaEquiv.symm f.edge ≫ g = SSet.yonedaEquiv.symm (f.map g).edge := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [he]
    exact horizontal26 _ _

open HigherToposTheory.SliceClassification
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SiteSheaves (uliftEdge)

private abbrev arrows26 := (ihom J26.{u}).obj spaces.{u + 2}

/-- A strict comparison as in SquareComparisonInvariance. The two comparisons
may use different pullback objects and different factorization triangles. -/
private structure Comparison26 (s : J26 ⊗ J26 ⟶ spaces.{u + 2}) where
  v : arrows26 _⦋0⦌
  pb : arrows26.Edge v (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 J26 ≫ s))
  pull : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm pb.edge))
  φ : arrows26.Edge (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 J26 ≫ s)) v
  T : (Δ[2] : SSet.{u + 3}) ⟶ arrows26
  d₂ : stdSimplex.δ (2 : Fin 3) ≫ T = SSet.yonedaEquiv.symm φ.edge
  d₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.yonedaEquiv.symm pb.edge
  d₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm (squareHorizEdge s).edge
  base : T ≫ arrowEndpoint spaces.{u + 2} 1 =
    stdSimplex.σ (0 : Fin 2) ≫
      (SSet.yonedaEquiv.symm (squareHorizEdge s).edge ≫ arrowEndpoint spaces.{u + 2} 1)

private def Comparison26.bijective {s : J26 ⊗ J26 ⟶ spaces.{u + 2}} (c : Comparison26 s) :=
  Function.Bijective (spacesπ₀.map
    ((SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)).map
      (SSet.HomotopyCategory.homMk c.φ)))

/-- Use the actual bottom edge as base for the Cartesian lift. -/
private theorem comparisonExists26 (s : J26 ⊗ J26 ⟶ spaces.{u + 2}) :
    Nonempty (Comparison26 s) := by
  let p := arrowEndpoint spaces.{u + 2} 1
  let b := SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 J26 ≫ s)
  obtain ⟨F, hF₀, hFp, hF⟩ := spaces_arrowTarget_isCartesianFibration.2
    (SSet.yonedaEquiv.symm (squareHorizEdge s).edge ≫ p) (SSet.const b)
    (by rw [← Category.assoc, (squareHorizEdge s).δ_zero_yonedaEquiv_symm]; rfl)
  let v := arrows26.δ 1 (SSet.yonedaEquiv F)
  let pb : arrows26.Edge v b := SSet.Edge.mk (SSet.yonedaEquiv F) rfl
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hF₀, SSet.yonedaEquiv_const])
  have hp : SSet.yonedaEquiv.symm pb.edge = F := Equiv.symm_apply_apply _ _
  have pull : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm pb.edge)) := by
    rw [hp]
    exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1 hF
  obtain ⟨T, h₀, h₁, hbase⟩ := exists_strictPullbackComparison s pb pull (by rw [hp]; exact hFp)
  -- Face calculation as in Dharmavati213, SquareComparisonInvariance.
  let φ : arrows26.Edge (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 J26 ≫ s)) v :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          show stdSimplex.δ.{u + 3} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl,
          Category.assoc, h₁, (squareHorizEdge s).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          show stdSimplex.δ.{u + 3} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide),
          Category.assoc, h₀, pb.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  exact ⟨⟨v, pb, pull, φ, T, (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm,
    h₀, h₁, hbase⟩⟩

private theorem compare26 {s r : J26 ⊗ J26 ⟶ spaces.{u + 2}} (h : s = r)
    (c : Comparison26 s) (d : Comparison26 r) : c.bijective ↔ d.bijective := by
  subst r
  exact bijective_spacesπ₀_pullbackComparison_of_equiv_squares s s
    (Iso.refl _) (Iso.refl _) (by simp) c.pb d.pb c.pull d.pull c.φ d.φ c.T d.T
    c.d₂ c.d₀ c.d₁ c.base d.d₂ d.d₀ d.d₁ d.base

/-- At the actual slice functor and a moving edge to a final object, the
comparison can be computed on the enriched square. The same edge admits the
triangles required by the separate witness calculation for every W → X. -/
private theorem sliceAction26 {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) {x t : Z _⦋0⦌} (ht : IsFinal Z t)
    (w : Z _⦋0⦌) (e : Z.Edge x t) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
      (quasicategory_ulift_iff Z).2 inferInstance
    letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let ψ := etaleSliceOpFunctor hZ
    let a := actionSquare26 ψ (ULift.up w) (uliftEdge e)
    let b := postSquare26 ψ (ULift.up w) (uliftEdge e)
    (∃ m : Z.Edge w t, ∀ k : Z.Edge w x, Nonempty (k.CompStruct e m)) ∧
    a = b ∧
    lowerSquareTriangle ≫ a = postTriangle26 ψ (ULift.up w) (uliftEdge e) 1 0 ∧
    upperSquareTriangle ≫ a = postTriangle26 ψ (ULift.up w) (uliftEdge e) 0 1 ∧
    (post26 (ULift.up w) (uliftEdge e)).hom ≫ (map26 ψ (ULift.up w) (ULift.up t)).hom =
      (map26 ψ (ULift.up w) (ULift.up x)).hom ≫
        (post26 (ψ.app (op ⦋0⦌) (ULift.up w)) ((uliftEdge e).map ψ)).hom ∧
    (∀ k : Z.Edge w x, singularEdgePoint (uliftEdge k) ≫
        (map26 ψ (ULift.up w) (ULift.up x)).hom = singularEdgePoint ((uliftEdge k).map ψ)) ∧
    Nonempty (Comparison26 a) ∧ Nonempty (Comparison26 b) ∧
    ∀ (c : Comparison26 a) (d : Comparison26 b), c.bijective ↔ d.bijective := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  intro ψ a b
  obtain ⟨m⟩ := exists_edge_to_final ht w
  have h : a = b := restrict26 ψ (ULift.up w) (uliftEdge e)
  obtain ⟨lo, hi⟩ := triangles26 ψ (ULift.up w) (uliftEdge e)
  obtain ⟨comm, points⟩ := enrichedSquare26 ψ (ULift.up w) (uliftEdge e)
  exact ⟨⟨m, fun k ↦ compStruct_to_final ht k e m⟩, h, lo, hi, comm, fun k ↦ points (uliftEdge k),
    comparisonExists26 a, comparisonExists26 b, compare26 h⟩

end
end HigherToposTheory.EtaleRepresentableUniversal

end
