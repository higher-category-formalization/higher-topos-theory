module

public import HigherToposTheory.Chapter6.OrdinaryPresheafDensityCone
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse

import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter6.OrdinaryPresheafDensityCone
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter4.FilteredPointedRightCones

/-!
# Natural component comparison for strict diagrams of ordinary presheaves

The path-component presheaf of every strict discrete ordinary presheaf
diagram agrees naturally, including all maps, with the ordinary diagram.
This supplies the edge comparison for the native density cone used in
[HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The comparison applies to the entire
native density cone after identifying the lifted ordinary right cone, so
the canonical leg into the discrete presheaf is recovered as its ordinary
Yoneda element map.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u

namespace HigherToposTheory.OrdinaryPresheafDensity

open RelativeNerve

noncomputable section

variable {D J : Type u} [SmallCategory D] [SmallCategory J]

/-- The edge of the lifted ordinary nerve determined by an ordinary morphism. -/
@[expose] def liftedNerveEdge {a b : J} (f : a ⟶ b) :
    (L.obj (nerve J)).Edge (ULift.up (nerveVertex a)) (ULift.up (nerveVertex b)) :=
  (nerve.edgeMk ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map f)).map (nerveAsSmallIso J).inv

/-- The ordinary functor from a small category to the homotopy category of its
lifted nerve. -/
@[expose] def liftedNerveHomotopyFunctor : J ⥤ (L.obj (nerve J)).HomotopyCategory where
  obj a := HomotopyCategory.mk (ULift.up (nerveVertex a))
  map f := homMk (liftedNerveEdge f)
  map_id a := by
    exact (AsSmall.up ⋙ toNerveHomotopyCategory (AsSmall.{u + 1} J) ⋙
      mapHomotopyCategory (nerveAsSmallIso J).inv).map_id a
  map_comp f g := by
    exact (AsSmall.up ⋙ toNerveHomotopyCategory (AsSmall.{u + 1} J) ⋙
      mapHomotopyCategory (nerveAsSmallIso J).inv).map_comp f g

variable (H : J ⥤ Dᵒᵖ ⥤ Type u)

/-- The strict discrete presheaf diagram associated to a functor of ordinary presheaves. -/
@[expose] def strictFamily : L.obj (nerve J) ⟶ printedPresheaves (nerve D) :=
  curry (liftedPairing (D := D) J ≫ strictKanDiagramNerve
    (discreteDiagram (Functor.uncurry.obj H)) (fun a ↦ kanComplex_const ((Functor.uncurry.obj H).obj a)))

private theorem strictFamily_eval_diagram (d : D) :
    Prod.sectL J (op d) ⋙ Functor.uncurry.obj H = H ⋙ (evaluation Dᵒᵖ (Type u)).obj (op d) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  change (H.map f).app (op d) ≫ (H.obj b).map (𝟙 (op d)) = (H.map f).app (op d)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem strictFamily_eval (d : D) :
    strictFamily H ≫ evalAtVertex (siteVertex d) spaces.{u} =
      strictKanDiagramNerve (discreteDiagram (H ⋙ (evaluation Dᵒᵖ (Type u)).obj (op d)))
        (fun a ↦ kanComplex_const ((H.obj a).obj (op d))) := by
  rw [comp_evalAtVertex, strictFamily, uncurry_curry, ← Category.assoc, liftedPairing_eval,
    strictKanDiagramNerve_restrict]
  apply strictKanDiagramNerve_congr
  exact congrArg (· ⋙ SimplicialObject.const (Type u)) (strictFamily_eval_diagram H d)

private theorem strictFamily_vertex_diagram (a : J) :
    Prod.sectR a Dᵒᵖ ⋙ Functor.uncurry.obj H = H.obj a := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun d e f ↦ ?_)
  change ((H.map (𝟙 a)).app d ≫ (H.obj a).map f) = (H.obj a).map f
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
theorem strictFamily_vertex (a : J) :
    (strictFamily H).app (op ⦋0⦌) (ULift.up (nerveVertex a)) = discretePresheaf (H.obj a) := by
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [strictFamily, curry_vertex, ← Category.assoc, pairing_at_index_vertex,
    Category.assoc, strictKanDiagramNerve_restrict]
  have h : Prod.sectR a Dᵒᵖ ⋙ discreteDiagram (Functor.uncurry.obj H) =
      discreteDiagram (H.obj a) :=
    congrArg (· ⋙ SimplicialObject.const (Type u)) (strictFamily_vertex_diagram H a)
  rw [strictKanDiagramNerve_congr _ (fun d ↦ kanComplex_const ((H.obj a).obj d)) h,
    strictDiscreteDiagram]
  rfl

theorem liftedNerveHomotopyFunctor_obj (a : J) :
    (liftedNerveHomotopyFunctor (J := J)).obj a = HomotopyCategory.mk
      (ULift.up (nerveVertex a) : (L.obj (nerve J)) _⦋0⦌) := by
  rfl

/-- The homotopy-category functor of the actual native discrete presheaf diagram. -/
@[expose] def strictFamilyHomotopy : J ⥤ (printedPresheaves (nerve D)).HomotopyCategory where
  obj a := HomotopyCategory.mk ((strictFamily H).app (op ⦋0⦌) (ULift.up (nerveVertex a)))
  map f := homMk ((liftedNerveEdge f).map (strictFamily H))
  map_id a := (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (strictFamily H)).map_id a
  map_comp f g := (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (strictFamily H)).map_comp f g

theorem strictFamilyHomotopy_obj (a : J) :
    (strictFamilyHomotopy H).obj a = HomotopyCategory.mk (discretePresheaf (H.obj a)) := by
  exact congrArg HomotopyCategory.mk (strictFamily_vertex H a)

/-- Path components recover each object of the ordinary diagram. -/
def strictFamilyComponentsIso (a : J) :
    ((strictFamilyHomotopy H ⋙ presheafπ₀ D).obj a) ≅ H.obj a :=
  (presheafπ₀ D).mapIso (eqToIso (strictFamilyHomotopy_obj H a)) ≪≫
    presheafπ₀DiscretePresheafIso (H.obj a)

private theorem siteVertex_eq_printed (d : D) :
    siteVertex d = printedYonedaEvaluationVertex (A := nerve D) (nerveVertex d) := by
  apply ULift.ext
  rfl

private theorem strictFamily_eval_vertex (a : J) (d : D) :
    (evalAtVertex (siteVertex d) spaces.{u}).app (op ⦋0⦌)
      ((strictFamily H).app (op ⦋0⦌) (ULift.up (nerveVertex a))) =
      spaces.ofKan (discreteKan ((H.obj a).obj (op d))) := by
  change ((strictFamily H ≫ evalAtVertex (siteVertex d) spaces.{u}).app (op ⦋0⦌)
    (ULift.up (nerveVertex a))) = _
  rw [strictFamily_eval]
  exact strictKanDiagramNerve_vertex _ _ a

private theorem discretePresheaf_eval_vertex (Q : Dᵒᵖ ⥤ Type u) (d : D) :
    (evalAtVertex (siteVertex d) spaces.{u}).app (op ⦋0⦌) (discretePresheaf Q) =
      spaces.ofKan (discreteKan (Q.obj (op d))) := by
  let H : Dᵒᵖ ⥤ Dᵒᵖ ⥤ Type u := (Functor.const Dᵒᵖ).obj Q
  have h := strictFamily_eval_vertex H (op d) d
  rw [strictFamily_vertex] at h
  exact h

private theorem componentIso_eval_apply (Q : Dᵒᵖ ⥤ Type u) (d : D)
    (x : π₀ (spaces.vertexEquiv
      ((evalAtVertex (printedYonedaEvaluationVertex (A := nerve D) (nerveVertex d)) spaces.{u}).app
        (op ⦋0⦌) (discretePresheaf Q))).obj) :
    (presheafπ₀DiscretePresheafIso Q).hom.app (op d)
      ((evaluationIso d).hom.app (HomotopyCategory.mk (discretePresheaf Q)) x) =
    discretePointEquiv (by
      rw [← siteVertex_eq_printed]
      exact discretePresheaf_eval_vertex Q d) x := by
  unfold presheafπ₀DiscretePresheafIso evaluationIso discreteDiagramIso
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  dsimp only [NatIso.ofComponents, Functor.mapIso, Equiv.toIso, valueIso, discreteSpacesDiagramπ₀Equiv]
  simp only [Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_app]
  rfl

private abbrev evaluatedComponents (d : D) :=
  mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
    (nerveVertex d)) spaces.{u}) ⋙ spacesπ₀

private theorem evaluatedFamilyVertex (a : J) (d : D) :
    (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D) (nerveVertex d)) spaces.{u}).app
      (op ⦋0⦌) (HomotopyCategory.objEquiv ((strictFamilyHomotopy H).obj a)) =
        spaces.ofKan (discreteKan ((H.obj a).obj (op d))) := by
  rw [← siteVertex_eq_printed]
  exact strictFamily_eval_vertex H a d

private theorem evaluatedFamilyEdge {a b : J} (f : a ⟶ b) (d : D) :
    ((liftedNerveEdge f).map (strictFamily H ≫
      evalAtVertex (printedYonedaEvaluationVertex (A := nerve D) (nerveVertex d)) spaces.{u})).edge =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (discreteKanFunctor.map ((H.map f).app (op d)))) := by
  change (strictFamily H ≫ evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
    (nerveVertex d)) spaces.{u}).app (op ⦋1⦌) (liftedNerveEdge f).edge = _
  rw [← siteVertex_eq_printed, strictFamily_eval]
  have h : (liftedNerveEdge f).edge = ULift.up (ComposableArrows.mk₁ f) := by
    apply ULift.ext
    refine ComposableArrows.ext₁ rfl rfl ?_
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id f)).symm
  rw [h]
  apply congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem evaluatedComponents_map {a b : J} (f : a ⟶ b) (d : D)
    (x : (evaluatedComponents d).obj ((strictFamilyHomotopy H).obj a)) :
    discretePointEquiv (evaluatedFamilyVertex H b d)
      ((evaluatedComponents d).map ((strictFamilyHomotopy H).map f) x) =
      (H.map f).app (op d) (discretePointEquiv (evaluatedFamilyVertex H a d) x) := by
  let e := (liftedNerveEdge f).map (strictFamily H ≫
    evalAtVertex (printedYonedaEvaluationVertex (A := nerve D) (nerveVertex d)) spaces.{u})
  have hmap : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
      (nerveVertex d)) spaces.{u})).map ((strictFamilyHomotopy H).map f) = homMk e := by
    change (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
      (nerveVertex d)) spaces.{u})).map ((mapHomotopyCategory (strictFamily H)).map
      (homMk (liftedNerveEdge f))) = _
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    rfl
  change discretePointEquiv (evaluatedFamilyVertex H b d)
    (spacesπ₀.map ((mapHomotopyCategory _).map ((strictFamilyHomotopy H).map f)) x) = _
  rw [hmap]
  refine (congrArg (discretePointEquiv (evaluatedFamilyVertex H b d)) (spacesπ₀_map_homMk e x)).trans ?_
  exact discretePointEquiv_map (evaluatedFamilyVertex H a d) (evaluatedFamilyVertex H b d)
    ((H.map f).app (op d)) e (evaluatedFamilyEdge H f d) x

set_option maxHeartbeats 40000 in
private theorem evaluationIso_map {F G : (printedPresheaves (nerve D)) _⦋0⦌}
    (φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G) (d : D)
    (y : (evaluatedComponents d).obj (HomotopyCategory.mk F)) :
    (evaluationIso d).hom.app (HomotopyCategory.mk G) ((evaluatedComponents d).map φ y) =
      ((presheafπ₀ D).map φ).app (op d) ((evaluationIso d).hom.app (HomotopyCategory.mk F) y) := by
  exact ((presheafπ₀_map_app φ d _).trans
    (map_valueIso_hom φ (printedYonedaEvaluationVertex (nerveVertex d)) y)).symm

private theorem componentComparison_natural
    {F G : (printedPresheaves (nerve D)).HomotopyCategory}
    {Q R : Dᵒᵖ ⥤ Type u}
    (hF : F = HomotopyCategory.mk (discretePresheaf Q))
    (hG : G = HomotopyCategory.mk (discretePresheaf R))
    (φ : F ⟶ G) (τ : Q ⟶ R)
    (hEval : ∀ (d : D) (y : (evaluatedComponents d).obj F),
      discretePointEquiv (show (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
        (nerveVertex d)) spaces.{u}).app (op ⦋0⦌) (HomotopyCategory.objEquiv G) =
          spaces.ofKan (discreteKan (R.obj (op d))) from by
        subst G
        rw [← siteVertex_eq_printed]
        exact discretePresheaf_eval_vertex R d)
        ((evaluatedComponents d).map φ y) =
      τ.app (op d) (discretePointEquiv (show (evalAtVertex (printedYonedaEvaluationVertex (A := nerve D)
        (nerveVertex d)) spaces.{u}).app (op ⦋0⦌) (HomotopyCategory.objEquiv F) =
          spaces.ofKan (discreteKan (Q.obj (op d))) from by
        subst F
        rw [← siteVertex_eq_printed]
        exact discretePresheaf_eval_vertex Q d) y)) :
    (presheafπ₀ D).map φ ≫
      ((presheafπ₀ D).mapIso (eqToIso hG) ≪≫ presheafπ₀DiscretePresheafIso R).hom =
      ((presheafπ₀ D).mapIso (eqToIso hF) ≪≫ presheafπ₀DiscretePresheafIso Q).hom ≫ τ := by
  subst F
  subst G
  apply NatTrans.ext
  funext d
  obtain ⟨d⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  let i := (evaluationIso d).app (HomotopyCategory.mk (discretePresheaf Q))
  obtain ⟨y, hy⟩ := i.toEquiv.surjective x
  have hxy : (evaluationIso d).hom.app (HomotopyCategory.mk (discretePresheaf Q)) y = x := hy
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  change (presheafπ₀DiscretePresheafIso R).hom.app (op d)
      (((presheafπ₀ D).map φ).app (op d) x) =
    τ.app (op d) ((presheafπ₀DiscretePresheafIso Q).hom.app (op d) x)
  rw [← hxy, ← evaluationIso_map φ d y]
  refine (componentIso_eval_apply R d ((evaluatedComponents d).map φ y)).trans ?_
  exact (hEval d y).trans (congrArg (τ.app (op d)) (componentIso_eval_apply Q d y).symm)

private theorem strictFamilyComponentsIso_natural {a b : J} (f : a ⟶ b) :
    (strictFamilyHomotopy H ⋙ presheafπ₀ D).map f ≫ (strictFamilyComponentsIso H b).hom =
      (strictFamilyComponentsIso H a).hom ≫ H.map f := by
  exact componentComparison_natural (strictFamilyHomotopy_obj H a)
    (strictFamilyHomotopy_obj H b) ((strictFamilyHomotopy H).map f) (H.map f)
      (evaluatedComponents_map H f)

/-- The actual path-component functor of a native strict discrete presheaf diagram
is naturally isomorphic to the original ordinary diagram. -/
def strictFamilyComponentsNatIso :
    strictFamilyHomotopy H ⋙ presheafπ₀ D ≅ H :=
  NatIso.ofComponents (strictFamilyComponentsIso H) (fun f ↦ strictFamilyComponentsIso_natural H f)

/-- The homotopy-category functor is literally the one induced by the native diagram. -/
theorem strictFamilyHomotopy_eq :
    strictFamilyHomotopy H = liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (strictFamily H) :=
  rfl

variable (P : Dᵒᵖ ⥤ Type u)

/-- The entire strict family used in the native density cone agrees with the general construction. -/
theorem coneFamily_eq_strictFamily :
    coneFamily P = strictFamily (ordinaryCone P) := rfl

/-- The native right cone of the lifted category of elements is isomorphic to the
lift of its ordinary right cone. -/
def densityConeNerveIso : L.obj (nerve (OrdinaryRightCone P.Elementsᵒᵖ)) ≅
    simplicialRightCone (ElementsIndex P) :=
  L.mapIso (OrdinaryRightCone.nerveIso P.Elementsᵒᵖ) ≪≫
    LeanFormalizations.Quasicategories.uliftJoinStdIso.{u, u + 1} (nerve P.Elementsᵒᵖ) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
theorem densityConeNerveIso_hom_densityCone :
    (densityConeNerveIso P).hom ≫ densityCone P = strictFamily (ordinaryCone P) := by
  change (densityConeNerveIso P).hom ≫ (densityConeNerveIso P).inv ≫ coneFamily P = _
  rw [Iso.hom_inv_id_assoc, coneFamily_eq_strictFamily]

/-- Taking path components of the full native density cone, including every
ordinary representable map and every cone leg, recovers the ordinary Yoneda cocone. -/
def densityConeComponentsNatIso :
    (liftedNerveHomotopyFunctor ⋙
      mapHomotopyCategory ((densityConeNerveIso P).hom ≫ densityCone P)) ⋙ presheafπ₀ D ≅
      ordinaryCone P := by
  rw [densityConeNerveIso_hom_densityCone, ← strictFamilyHomotopy_eq]
  exact strictFamilyComponentsNatIso (ordinaryCone P)

/-- The component comparison intertwines the native cone leg with the
ordinary Yoneda evaluation map at the specified element. -/
theorem densityConeComponentsNatIso_leg (e : P.Elementsᵒᵖ) :
    ((liftedNerveHomotopyFunctor ⋙
      mapHomotopyCategory ((densityConeNerveIso P).hom ≫ densityCone P)) ⋙ presheafπ₀ D).map
      (Join.edge e (ULift.up 0)) ≫
        (densityConeComponentsNatIso P).hom.app (Join.right (ULift.up 0)) =
      (densityConeComponentsNatIso P).hom.app (Join.left e) ≫ (ordinaryCocone P).ι.app e := by
  have hn := (densityConeComponentsNatIso P).hom.naturality (Join.edge e (ULift.up 0))
  have hm : (ordinaryCone P).map (Join.edge e (ULift.up 0)) = (ordinaryCocone P).ι.app e := rfl
  rw [hm] at hn
  exact hn

end

end HigherToposTheory.OrdinaryPresheafDensity
