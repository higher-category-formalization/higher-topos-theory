module

public import HigherToposTheory.Chapter6.OrdinarySieveDensity
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.SliceAdjunction
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
public import HigherToposTheory.Chapter7.SheafStalks
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.ArrowSquares

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.TruncatedObjects
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Native precomposition from limits of represented cocones

Two actual cocones which become limits after contravariant representation
have equivalent represented apex values whenever the comparison is an
equivalence on the entire base. This gives the native locality criterion
used by [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The comparison uses the actual
arrow-valued diagram, pointwise limit assembly and the right orthogonality
criterion. The native precomposition test is invariant under an isomorphism
of the arrows in the homotopy category.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.LocalEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Contravariantly represent an actual cocone, using the original universe lift. -/
@[expose] def representedCocone {K C : SSet.{u}} (z : C _⦋0⦌)
    (q : simplicialRightCone K ⟶ C) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj K.op) ⟶ spaces.{u} :=
  (printedYonedaLiftedConeIso K.op).inv ≫
    SSet.uliftFunctor.{u + 1, u}.map (oppositeCoconeDiagram q) ≫ representedBy z

/-- Contravariant representation carries a colimit cone to a limit cone. -/
theorem isLimitDiagram_representedCocone {K C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q) :
    IsLimitDiagram (representedCocone z q) :=
  representedBy_limit z ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

private theorem representedTestCone_eval {K C : SSet.{u}} (z : C _⦋0⦌)
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    ((printedYonedaLiftedConeIso K.op).inv ≫
      Lift.map (oppositeCoconeDiagram q) ≫ testArrow z) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
    representedCocone z (q ≫ arrowEndpoint C i.rev) := by
  dsimp only [testArrow, representedCocone]
  simp only [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc
    (liftedStdExp.{u, u + 1} ⦋1⦌ C.op), liftedArrow_eval]
  have he : (arrowOpIso C).hom ≫ arrowEndpoint C.op i = opFunctor.map (arrowEndpoint C i.rev) := by
    simpa only [Fin.rev_rev] using (SliceAdjunction.arrowOp_end (M := C) i.rev)
  rw [← Category.assoc (Lift.map (arrowOpIso C).hom), ← Functor.map_comp, he]
  rw [← Category.assoc (Lift.map (oppositeCoconeDiagram q)), ← Functor.map_comp]
  rfl

/-- If both endpoint cocones of an arrow-valued cone become limits under
contravariant representation and every base arrow is represented by an
equivalence, then the apex arrow is represented by an equivalence. -/
theorem representedEquivalences_apex_of_endpointLimits
    {C K : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : ∀ i : Fin 2, IsLimitDiagram (representedCocone z (q ≫ arrowEndpoint C i)))
    (hBase : ∀ x : K _⦋0⦌, IsEquivalenceEdge
      (representedEdge z (edgeOfArrowVertex
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)))) :
    IsEquivalenceEdge (representedEdge z (edgeOfArrowVertex
      (q.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let qTest := (printedYonedaLiftedConeIso K.op).inv ≫
    Lift.map (oppositeCoconeDiagram q) ≫ testArrow z
  have hqTest : IsLimitDiagram qTest := by
    apply limitDiagram_of_pointwise
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact (representedTestCone_eval z q i).symm ▸ h i.rev
  have hlim := mem_rightOrthogonal_of_isLimitDiagram
    (exists_limit_liftedShape_spaces K.op) hqTest (S := Set.univ) (fun x ↦ by
      let t : K _⦋0⦌ := SSet.opObjEquiv x.down
      have hx : x = ULift.up (SSet.opObjEquiv.symm t) := ULift.ext (Equiv.symm_apply_apply _ _).symm
      change arrowAt (simplicialLeftConeDiagram.app (Lift.obj K.op) ≫ qTest) x ∈ rightOrthogonal Set.univ
      rw [rightOrthogonal_univ_iff, hx]
      dsimp only [qTest]
      have hRest : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram q =
          opFunctor.map (simplicialRightConeDiagram.app K ≫ q) := oppositeCoconeDiagram_restrict q
      rw [← Category.assoc, ← Category.assoc, printedYonedaLiftedConeIso_diagram,
        ← Functor.map_comp, hRest]
      change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) t)))))
      rw [testArrow_atPoint]
      exact hBase t)
  have hpt : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex (Lift.obj K.op) := by
    change (simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    unfold simplicialLeftConeVertex
    rw [← Category.id_comp (simplicialLeftConePoint.app (Lift.obj K.op)), SSet.yonedaEquiv_comp]
    apply congrArg ((simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌))
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  rw [hpt, rightOrthogonal_univ_iff] at hlim
  dsimp only [qTest, arrowAt] at hlim
  change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
    (ULift.up ((oppositeCoconeDiagram q).app (op ⦋0⦌)
      (((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
        (simplicialLeftConeVertex (Lift.obj K.op))).down))))) at hlim
  rw [liftedCone_apex, oppositeCocone_apex, testArrow_atPoint] at hlim
  exact hlim

/-- Transpose an actual edge between diagrams into their diagram of arrows. -/
@[expose] def comparisonArrowFamily {X C : SSet.{u}} {a b : X ⟶ C}
    (e : Edge (functionSpaceVertexEquiv X C a) (functionSpaceVertexEquiv X C b)) :
    X ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry ((β_ (Δ[1] : SSet.{u}) X).hom ≫ uncurry (SSet.yonedaEquiv.symm e.edge))

private theorem comparisonArrowFamily_endpoint_aux {X C : SSet.{u}} {a b : X ⟶ C}
    (e : Edge (functionSpaceVertexEquiv X C a) (functionSpaceVertexEquiv X C b)) (i : Fin 2) :
    comparisonArrowFamily e ≫ arrowEndpoint C i =
      (functionSpaceVertexEquiv X C).symm
        ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  rw [comparisonArrowFamily, curry_arrowEndpoint, ← Category.assoc,
    leftCylinderEndpoint, lift_braiding_hom, ← curry_vertex, curry_uncurry]

@[simp]
theorem comparisonArrowFamily_endpoint_zero {X C : SSet.{u}} {a b : X ⟶ C}
    (e : Edge (functionSpaceVertexEquiv X C a) (functionSpaceVertexEquiv X C b)) :
    comparisonArrowFamily e ≫ arrowEndpoint C 0 = a := by
  have h := e.δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have endpoint := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at endpoint
  rw [comparisonArrowFamily_endpoint_aux, endpoint, Equiv.symm_apply_apply]

@[simp]
theorem comparisonArrowFamily_endpoint_one {X C : SSet.{u}} {a b : X ⟶ C}
    (e : Edge (functionSpaceVertexEquiv X C a) (functionSpaceVertexEquiv X C b)) :
    comparisonArrowFamily e ≫ arrowEndpoint C 1 = b := by
  have h := e.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  have endpoint := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at endpoint
  rw [comparisonArrowFamily_endpoint_aux, endpoint, Equiv.symm_apply_apply]

/-- The edge at any vertex is literally the value of the given diagram edge. -/
theorem comparisonArrowFamily_at {X C : SSet.{u}} {a b : X ⟶ C}
    (e : Edge (functionSpaceVertexEquiv X C a) (functionSpaceVertexEquiv X C b)) (v : X _⦋0⦌) :
    edgeOfArrowVertex ((comparisonArrowFamily e).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm (functionSpaceEdgeValue e v).edge := by
  have hh : edgeOfArrowVertex ((comparisonArrowFamily e).app (op ⦋0⦌) v) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫ uncurry (comparisonArrowFamily e) := by
    rw [← curry_uncurry (comparisonArrowFamily e)]
    rw [uncurry_curry]
    change (functionSpaceVertexEquiv _ _).symm ((curry (uncurry (comparisonArrowFamily e))).app (op ⦋0⦌) v) = _
    exact curry_vertex _ v
  rw [hh, comparisonArrowFamily, uncurry_curry, ← Category.assoc, lift_braiding_hom,
    ← comp_evalAtVertex, functionSpaceEdgeValue_edge]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An equivalence is carried to an equivalence by every contravariant
represented diagram. -/
theorem representedEdge_of_equivalence {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (representedEdge z f) := by
  let e := Edge.mk' (SSet.yonedaEquiv (edgeOp f))
  have : IsIso (homMk e) := isEquivalenceEdge_op_iff.2 hf
  have hu := Functor.map_isIso (homotopyCategoryULiftUp.{u+1} C.op) (homMk e)
  rw [homotopyCategoryULiftUp_map] at hu
  let a := (edgeULiftUp.{u+1} e).map (representedBy z)
  have h : IsIso (homMk a) := by
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  apply isIso_homMk_of_edge_eq a _ _ h
  change (representedBy z).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (edgeOp f))) =
    SSet.yonedaEquiv (representedEdge z f)
  rw [representedEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hLift : SSet.yonedaEquiv ((uliftStdIso.{u, u+1} ⦋1⦌).inv ≫
      SSet.uliftFunctor.{u+1,u}.map (edgeOp f)) = ULift.up (SSet.yonedaEquiv (edgeOp f)) := by
    with_unfolding_all rfl
  rw [hLift]

/-- The represented edge of the apex of a natural transformation of
native cocones is an equivalence if the first is a colimit, the second
is represented by a limit, and the base values of the transformation
are equivalences. -/
theorem representedEdge_apex_of_natural
    {K C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    (q r : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hr : IsLimitDiagram (representedCocone z r))
    (htr : ∀ v, IsTruncatedObject 0 (r.app (op ⦋0⦌) v))
    (t : mapHomotopyCategory q ⟶ mapHomotopyCategory r)
    (ht : ∀ k : K _⦋0⦌, IsIso (t.app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)))) :
    ∃ e : Edge (q.app (op ⦋0⦌) (simplicialRightConeVertex K))
        (r.app (op ⦋0⦌) (simplicialRightConeVertex K)),
      homMk e = t.app (HomotopyCategory.mk (simplicialRightConeVertex K)) ∧
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
  obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural q r htr
    (fun v ↦ t.app (HomotopyCategory.mk v)) (by
      intro x y f
      have h := t.naturality (homMk f)
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
      exact h)
  refine ⟨functionSpaceEdgeValue e _, he _, ?_⟩
  have h := representedEquivalences_apex_of_endpointLimits z (comparisonArrowFamily e)
    (fun i ↦ ?_) (fun k ↦ ?_)
  · rw [comparisonArrowFamily_at] at h
    exact h
  · fin_cases i
    · change IsLimitDiagram (representedCocone z (comparisonArrowFamily e ≫ arrowEndpoint C 0))
      rw [comparisonArrowFamily_endpoint_zero]
      exact isLimitDiagram_representedCocone z hq
    · change IsLimitDiagram (representedCocone z (comparisonArrowFamily e ≫ arrowEndpoint C 1))
      rw [comparisonArrowFamily_endpoint_one]
      exact hr
  · change IsEquivalenceEdge (representedEdge z (edgeOfArrowVertex
      ((comparisonArrowFamily e).app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))))
    rw [comparisonArrowFamily_at]
    apply representedEdge_of_equivalence
    have hi := ht k
    unfold IsEquivalenceEdge
    rw [Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq (functionSpaceEdgeValue e _) _
      rfl (by rw [he]; exact hi)

private theorem arrowVertex_eq_functionSpaceVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertex f = functionSpaceVertexEquiv _ _ f := rfl

/-- The represented precomposition test is invariant under equivalence of the
actual arrow diagrams. -/
theorem representedEdge_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : AreHomotopic f g) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsEquivalenceEdge (representedEdge z g) := by
  let X := (ihom (Δ[1] : SSet.{u})).obj C
  let x := arrowVertex f
  let y := arrowVertex g
  have hi : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
    simpa only [x, y, arrowVertex_eq_functionSpaceVertex] using h
  obtain ⟨i⟩ := hi
  let a : HomotopyCategory.mk (X := X.op) (opObjEquiv.symm x) ≅
      HomotopyCategory.mk (X := X.op) (opObjEquiv.symm y) :=
    (Iso.unop (eqToIso (homotopyCategoryToOp_obj_mk X x).symm ≪≫
      (homotopyCategoryToOp X).mapIso i ≪≫ eqToIso (homotopyCategoryToOp_obj_mk X y))).symm
  let b := (mapHomotopyCategory (testArrow z)).mapIso
    ((homotopyCategoryULiftUp.{u+1} X.op).mapIso a)
  let xf := (testArrow z).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x))
  let yf := (testArrow z).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm y))
  have hEq : AreHomotopic (edgeOfArrowVertex xf) (edgeOfArrowVertex yf) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← arrowVertex_eq_functionSpaceVertex, ← arrowVertex_eq_functionSpaceVertex,
      arrowVertex_edgeOfArrowVertex, arrowVertex_edgeOfArrowVertex]
    exact ⟨b⟩
  have h₁ : edgeOfArrowVertex xf = representedEdge z f :=
    (testArrow_atPoint z x).trans (congrArg (representedEdge z) (edgeOfArrowVertex_arrowVertex f))
  have h₂ : edgeOfArrowVertex yf = representedEdge z g :=
    (testArrow_atPoint z y).trans (congrArg (representedEdge z) (edgeOfArrowVertex_arrowVertex g))
  rw [h₁, h₂] at hEq
  exact isEquivalenceEdge_iff_of_areHomotopic hEq

/-- In particular the actual native precomposition test depends only on the
homotopy-category class of the original edge. -/
theorem representedEdge_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {x y : C _⦋0⦌} {e e' : C.Edge x y} (h : homMk e = homMk e') :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e'.edge)) :=
  representedEdge_iff_of_areHomotopic z (areHomotopic_of_homMk_eq h)

private theorem arrowComparison_obj {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :
    (ArrowHomotopyComparison.comparison C).obj
      (HomotopyCategory.mk (arrowVertexOfEdge e)) = Arrow.mk (homMk e) := by
  rw [ArrowHomotopyComparison.comparison_obj_mk]
  apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
  rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry, arrowVertexOfEdge_eq,
    Equiv.symm_apply_apply, uncurry'_curry', Equiv.apply_symm_apply]

/-- Isomorphic squares of actual homotopy-category arrows preserve the
represented precomposition test, even when the endpoints differ. -/
theorem representedEdge_iff_of_arrowIso {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {a b a' b' : C _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (j : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (h : homMk e ≫ j.hom = i.hom ≫ homMk e') :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e'.edge)) := by
  let F := ArrowHomotopyComparison.comparison C
  let x := HomotopyCategory.mk (arrowVertexOfEdge e)
  let y := HomotopyCategory.mk (arrowVertexOfEdge e')
  let I : F.obj x ≅ F.obj y :=
    eqToIso (arrowComparison_obj e) ≪≫
      Arrow.isoMk (f := Arrow.mk (homMk e)) (g := Arrow.mk (homMk e')) i j h.symm ≪≫
      (eqToIso (arrowComparison_obj e')).symm
  let : F.Full := ArrowHomotopyComparison.comparison_full C
  let : F.ReflectsIsomorphisms := ArrowHomotopyComparison.comparison_reflectsIsomorphisms C
  let f : x ⟶ y := F.preimage I.hom
  have : IsIso (F.map f) := by
    rw [Functor.map_preimage]
    infer_instance
  let : IsIso f := isIso_of_reflects_iso f F
  apply representedEdge_iff_of_areHomotopic z
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hv {a b : C _⦋0⦌} (e : Edge a b) :
      arrowVertexOfEdge e = functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm e.edge) := by
    rw [arrowVertexOfEdge_eq]
    rfl
  rw [← hv, ← hv]
  exact ⟨asIso f⟩

/-- The original native locality test follows when the map of cocones
represents the given site arrow, with compatible isomorphisms at the apex. -/
theorem isIso_nativePrecomposition_of_coneComparison
    {K C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    (q r : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hr : IsLimitDiagram (representedCocone z r))
    (htr : ∀ v, IsTruncatedObject 0 (r.app (op ⦋0⦌) v))
    (t : mapHomotopyCategory q ⟶ mapHomotopyCategory r)
    (ht : ∀ k : K _⦋0⦌, IsIso (t.app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))))
    {x y : C _⦋0⦌} (m : Edge x y)
    (i : HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅ HomotopyCategory.mk x)
    (j : HomotopyCategory.mk (r.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅ HomotopyCategory.mk y)
    (h : t.app (HomotopyCategory.mk (simplicialRightConeVertex K)) ≫ j.hom = i.hom ≫ homMk m) :
    IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm m.edge)) := by
  obtain ⟨e, he, hEq⟩ := representedEdge_apex_of_natural z q r hq hr htr t ht
  apply (isIso_nativePrecomposition_iff_representedEdge _ _).2
  exact (representedEdge_iff_of_arrowIso z i j (by rw [he, h])).1 hEq

end

end HigherToposTheory.LocalEquivalences
