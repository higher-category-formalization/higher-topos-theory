module

public import HigherToposTheory.Chapter6.DiscreteRepresentableDensity
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSquare
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import Mathlib.CategoryTheory.Functor.Currying

import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.StrictArrowDiagrams

/-!
# The ordinary Yoneda cocone as a colimit in presheaves of spaces

An ordinary set-valued presheaf is the colimit in the native infinity-category
of presheaves of the discrete ordinary representables indexed by its category
of elements (with the opposite orientation for a contravariant functor).
This is the ordinary sieve density step used by the covering-subobject
definition in [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The cone is formed by currying the ordinary
product diagram of representables, evaluated in the actual infinity-category
of spaces. Its base and apex are identified with the existing discrete
presheaves, and evaluation at every site object gives the actual pointwise
colimit established in DiscreteRepresentableDensity.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (uliftJoinStdIso)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory.OrdinaryPresheafDensity

open RelativeNerve

noncomputable section

variable {D : Type u} [SmallCategory D] (P : Dᵒᵖ ⥤ Type u)

/-- The source of each element of an ordinary presheaf, viewed covariantly. -/
@[expose] def elementSource : P.Elementsᵒᵖ ⥤ D where
  obj e := e.unop.obj.unop
  map f := f.unop.hom.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The ordinary cocone of representables indexed by elements of the presheaf. -/
@[expose] def ordinaryCocone : Cocone (elementSource P ⋙ yoneda) where
  pt := P
  ι :=
    { app e := {
        app d := ↾fun g ↦ P.map g.op e.unop.val
        naturality {d d'} f := by
          ext g
          change d.unop ⟶ e.unop.obj.unop at g
          change P.map (f.unop ≫ g).op e.unop.val = P.map f (P.map g.op e.unop.val)
          rw [op_comp, P.map_comp]
          rfl }
      naturality {e e'} f := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro g
        exact ConcreteCategory.congr_hom
          ((elementsRepresentablesCocone P d.unop).ι.naturality f) g }

/-- The extension of the ordinary cocone over the right cone. -/
@[expose] def ordinaryCone :
    OrdinaryRightCone P.Elementsᵒᵖ ⥤ (Dᵒᵖ ⥤ Type u) :=
  Join.mkFunctor (elementSource P ⋙ yoneda) ((Functor.const _).obj P)
    { app := fun p ↦ by
        change (elementSource P ⋙ yoneda).obj p.1 ⟶ P
        exact (ordinaryCocone P).ι.app p.1
      naturality := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨f, g⟩
        exact (ordinaryCocone P).ι.naturality f }

/-- Uncurry the ordinary cone and regard each value as its constant simplicial set. -/
@[expose] def coneDiagram : OrdinaryRightCone P.Elementsᵒᵖ × Dᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj (ordinaryCone P) ⋙ SimplicialObject.const (Type u)

theorem coneDiagram_kan (a : OrdinaryRightCone P.Elementsᵒᵖ × Dᵒᵖ) :
    ((coneDiagram P).obj a).KanComplex :=
  kanComplex_const (((Functor.uncurry.obj (ordinaryCone P)).obj a))

abbrev L := SSet.uliftFunctor.{u + 1, u}

abbrev Index := L.obj (nerve D).op

abbrev ElementsIndex := L.obj (nerve P.Elementsᵒᵖ)

/-- The vertex of the lifted opposite site nerve corresponding to an ordinary object. -/
@[expose] def siteVertex (d : D) : Index (D := D) _⦋0⦌ :=
  ULift.up ((nerveOpIso D).hom.app (op ⦋0⦌) (nerveVertex (op d)))

/-- The product of the lifted opposite site nerve with a lifted indexing nerve. -/
@[expose] def liftedPairing (J : Type u) [SmallCategory J] :
    Index (D := D) ⊗ L.obj (nerve J) ⟶ L.obj (nerve (J × Dᵒᵖ)) where
  app d := ↾fun x ↦ ULift.up (Functor.prod' x.2.down
    ((nerveOpIso D).inv.app d x.1.down))
  naturality {d e} f := by
    ext x
    apply ULift.ext
    change Functor.prod' ((nerve J).map f x.2.down)
      ((nerveOpIso D).inv.app e ((nerve D).op.map f x.1.down)) =
      Functor.prod' ((nerve J).map f x.2.down)
        ((nerve Dᵒᵖ).map f ((nerveOpIso D).inv.app d x.1.down))
    rw [NatTrans.naturality_apply]

/-- The native strict diagram on the nerve of the ordinary right cone. -/
@[expose] def coneFamily :
    L.obj (nerve (OrdinaryRightCone P.Elementsᵒᵖ)) ⟶ printedPresheaves (nerve D) :=
  curry (liftedPairing (D := D) _ ≫ strictKanDiagramNerve (coneDiagram P) (coneDiagram_kan P))

/-- The actual presheaf colimit candidate on the simplicial right cone. -/
@[expose] def densityCone :
    simplicialRightCone (ElementsIndex P) ⟶ printedPresheaves (nerve D) :=
  (L.mapIso (OrdinaryRightCone.nerveIso P.Elementsᵒᵖ) ≪≫
    uliftJoinStdIso.{u, u + 1} (nerve P.Elementsᵒᵖ) ⦋0⦌).inv ≫ coneFamily P

private theorem liftedPairing_eval (J : Type u) [SmallCategory J] (d : D) :
    lift (SSet.const (siteVertex d)) (𝟙 (L.obj (nerve J))) ≫ liftedPairing (D := D) J =
      L.map (nerveMap (Prod.sectL J (op d))) := by
  ext n x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · rfl
  · change (x.down.map f, 𝟙 (op d)) =
      (eqToHom (rfl : ((x.down.obj i, op d) : J × Dᵒᵖ) = _) ≫
        (x.down.map f, 𝟙 (op d)) ≫ eqToHom (rfl : ((x.down.obj j, op d) : J × Dᵒᵖ) = _))
    let g : (x.down.obj i, op d) ⟶ (x.down.obj j, op d) := (x.down.map f, 𝟙 (op d))
    exact ((Category.id_comp (g ≫ 𝟙 _)).trans (Category.comp_id g)).symm

set_option backward.isDefEq.respectTransparency false in
theorem coneFamily_eval (d : D) :
    coneFamily P ≫ evalAtVertex (siteVertex d) spaces.{u} =
      strictKanDiagramNerve (Prod.sectL _ (op d) ⋙ coneDiagram P) (fun _ ↦ coneDiagram_kan P _) := by
  rw [comp_evalAtVertex, coneFamily, uncurry_curry, ← Category.assoc, liftedPairing_eval,
    strictKanDiagramNerve_restrict]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the ordinary cone diagram is the extension of the actual pointwise cocone. -/
theorem coneDiagram_eval (d : D) :
    Prod.sectL _ (op d) ⋙ coneDiagram P =
      coconeExtendToRightCone (discreteCocone (elementsRepresentablesCocone P d)) := by
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
  · cases a <;> rfl
  · rcases a with a | a <;> rcases b with b | b
    · change (SimplicialObject.const (Type u)).map
        (((elementSource P ⋙ yoneda).map f.down).app (op d) ≫
          ((elementSource P ⋙ yoneda).obj b).map (𝟙 (op d))) =
        (SimplicialObject.const (Type u)).map ((elementsRepresentablesAt P d).map f.down)
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    · change (SimplicialObject.const (Type u)).map
        (((ordinaryCocone P).ι.app a).app (op d) ≫ P.map (𝟙 (op d))) =
        (discreteCocone (elementsRepresentablesCocone P d)).ι.app a
      rw [CategoryTheory.Functor.map_id]
      let leg := (elementsRepresentablesCocone P d).ι.app a
      exact congrArg (SimplicialObject.const (Type u)).map (Category.comp_id leg)
    · exact (Join.false_of_right_to_left f).elim
    · change (SimplicialObject.const (Type u)).map
        (𝟙 (P.obj (op d)) ≫ P.map (𝟙 (op d))) =
        𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- The actual native cone evaluates to the strict Kan cocone of representables at each site object. -/
theorem densityCone_eval (d : D) :
    densityCone P ≫ evalAtVertex (siteVertex d) spaces.{u} =
      strictKanCoconeNerve (discreteCocone (elementsRepresentablesCocone P d))
        (fun e ↦ kanComplex_const ((elementsRepresentablesAt P d).obj e))
        (kanComplex_const (P.obj (op d))) := by
  rw [densityCone, Category.assoc, coneFamily_eval, strictKanCoconeNerve]
  congr 1
  exact strictKanDiagramNerve_congr _ _ (coneDiagram_eval P d)

/-- Every vertex of the lifted opposite site nerve is represented by an ordinary object. -/
theorem siteVertex_surjective : Function.Surjective (siteVertex (D := D)) := by
  intro v
  let w := (nerveOpIso D).inv.app (op ⦋0⦌) v.down
  obtain ⟨d, hd⟩ := nerveVertex_surjective w
  refine ⟨d.unop, ?_⟩
  apply ULift.ext
  change (nerveOpIso D).hom.app _ (nerveVertex d) = v.down
  rw [hd]
  exact ConcreteCategory.congr_hom (congr_app (nerveOpIso D).inv_hom_id (op ⦋0⦌)) v.down

set_option backward.isDefEq.respectTransparency false in
/-- The genuine canonical element-indexed cone is a colimit in the presheaf infinity-category. -/
theorem isColimitDiagram_densityCone : IsColimitDiagram (densityCone P) := by
  have hEval (v : Index (D := D) _⦋0⦌) :
      IsColimitDiagram (densityCone P ≫ evalAtVertex v spaces.{u}) := by
    obtain ⟨d, rfl⟩ := siteVertex_surjective v
    rw [densityCone_eval]
    exact isColimitDiagram_elementsRepresentablesCocone P d
  exact (isColimitDiagram_functorSimplicialSet_iff (densityCone P) (fun s ↦
    ⟨_, (Category.assoc _ _ _).symm, hEval s⟩)).2 hEval

private theorem pairing_at_index_vertex (J : Type u) [SmallCategory J] (a : J) :
    lift (𝟙 (Index (D := D))) (SSet.const (ULift.up (nerveVertex a))) ≫
      liftedPairing (D := D) J =
    L.map (nerveOpIso D).inv ≫ L.map (nerveMap (Prod.sectR a Dᵒᵖ)) := by
  ext n x
  apply ULift.ext
  let c := (nerveOpIso D).inv.app n x.down
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  let g : (a, c.obj i) ⟶ (a, c.obj j) := (𝟙 a, c.map f)
  exact ((Category.id_comp (g ≫ 𝟙 _)).trans (Category.comp_id g)).symm

private theorem coneDiagram_at_index (a : OrdinaryRightCone P.Elementsᵒᵖ) :
    Prod.sectR a Dᵒᵖ ⋙ coneDiagram P =
      discreteDiagram ((ordinaryCone P).obj a) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun d e f ↦ ?_)
  change (SimplicialObject.const (Type u)).map
      (((ordinaryCone P).map (𝟙 a)).app d ≫ ((ordinaryCone P).obj a).map f) =
    (SimplicialObject.const (Type u)).map (((ordinaryCone P).obj a).map f)
  rw [CategoryTheory.Functor.map_id]
  exact congrArg (SimplicialObject.const (Type u)).map (Category.id_comp _)

private theorem strictDiscreteDiagram (Q : Dᵒᵖ ⥤ Type u) :
    strictKanDiagramNerve (discreteDiagram Q) (fun d ↦ kanComplex_const (Q.obj d)) =
      (nerveAsSmallIso Dᵒᵖ).hom ≫ discreteSpacesDiagram (AsSmall.down ⋙ Q) := by
  ext n x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At each vertex of the ordinary cone, the family is the Book's existing discrete presheaf. -/
theorem coneFamily_vertex (a : OrdinaryRightCone P.Elementsᵒᵖ) :
    (coneFamily P).app (op ⦋0⦌) (ULift.up (nerveVertex a)) =
      discretePresheaf ((ordinaryCone P).obj a) := by
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [coneFamily, curry_vertex, ← Category.assoc, pairing_at_index_vertex,
    Category.assoc, strictKanDiagramNerve_restrict]
  rw [strictKanDiagramNerve_congr _ (fun x ↦ kanComplex_const (((ordinaryCone P).obj a).obj x))
    (coneDiagram_at_index P a), strictDiscreteDiagram]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The base is the actual restriction of the native family along the original index inclusion. -/
theorem densityCone_base :
    simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P =
      L.map (nerveMap (OrdinaryRightCone.incl P.Elementsᵒᵖ)) ≫ coneFamily P := by
  change simplicialRightConeDiagram.app (ElementsIndex P) ≫
      ((liftedOrdinaryRightConeIso P.Elementsᵒᵖ).inv ≫ coneFamily P) = _
  rw [← liftedOrdinaryRightConeIso_base P.Elementsᵒᵖ, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem liftedPairing_naturality {J J' : Type u} [SmallCategory J] [SmallCategory J']
    (G : J ⥤ J') :
    (Index (D := D) ◁ L.map (nerveMap G)) ≫ liftedPairing (D := D) J' =
      liftedPairing (D := D) J ≫ L.map (nerveMap (G.prod (𝟭 Dᵒᵖ))) := by
  ext n x
  rfl

/-- The ordinary diagram of discrete representables before adjoining the cone point. -/
@[expose] def baseDiagram : P.Elementsᵒᵖ × Dᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj (elementSource P ⋙ yoneda) ⋙ SimplicialObject.const (Type u)

theorem baseDiagram_kan (a : P.Elementsᵒᵖ × Dᵒᵖ) : ((baseDiagram P).obj a).KanComplex :=
  kanComplex_const ((Functor.uncurry.obj (elementSource P ⋙ yoneda)).obj a)

private theorem baseDiagram_eq :
    (OrdinaryRightCone.incl P.Elementsᵒᵖ).prod (𝟭 Dᵒᵖ) ⋙ coneDiagram P = baseDiagram P := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The entire base diagram is the curried strict Kan diagram of discrete ordinary representables. -/
theorem densityCone_base_diagram :
    simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P =
      curry (liftedPairing (D := D) P.Elementsᵒᵖ ≫
        strictKanDiagramNerve (baseDiagram P) (baseDiagram_kan P)) := by
  rw [densityCone_base, coneFamily, ← curry_natural_left, ← Category.assoc,
    liftedPairing_naturality, Category.assoc, strictKanDiagramNerve_restrict]
  exact congrArg (fun f ↦ curry (liftedPairing (D := D) P.Elementsᵒᵖ ≫ f))
    (strictKanDiagramNerve_congr _ _ (baseDiagram_eq P))

/-- Every representative vertex of the base is the discrete ordinary
representable indexed by its element. -/
theorem densityCone_base_vertex (e : P.Elementsᵒᵖ) :
    (simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P).app (op ⦋0⦌)
      (ULift.up (nerveVertex e)) = discretePresheaf (yoneda.obj ((elementSource P).obj e)) := by
  rw [densityCone_base]
  change (coneFamily P).app (op ⦋0⦌) (ULift.up
    (nerveMap (OrdinaryRightCone.incl P.Elementsᵒᵖ) |>.app (op ⦋0⦌) (nerveVertex e))) = _
  have h : (nerveMap (OrdinaryRightCone.incl P.Elementsᵒᵖ)).app (op ⦋0⦌) (nerveVertex e) =
      nerveVertex ((OrdinaryRightCone.incl P.Elementsᵒᵖ).obj e) := ComposableArrows.ext₀ rfl
  rw [h, coneFamily_vertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The apex is literally the existing discrete-space presheaf of the original set-valued presheaf. -/
theorem densityCone_apex : colimitConeApex (densityCone P) = discretePresheaf P := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ densityCone P) = _
  rw [SSet.yonedaEquiv_comp]
  change (coneFamily P).app (op ⦋0⦌)
    ((liftedOrdinaryRightConeIso P.Elementsᵒᵖ).inv.app (op ⦋0⦌)
      (simplicialRightConeVertex (ElementsIndex P))) = _
  rw [liftedOrdinaryRightConeIso_apex]
  exact coneFamily_vertex P (OrdinaryRightCone.apex _)

theorem densityCone_apex_isTruncated : IsTruncatedObject 0 (colimitConeApex (densityCone P)) := by
  rw [densityCone_apex]
  exact isTruncatedObject_discretePresheaf P

theorem densityCone_base_vertex_isTruncated (e : P.Elementsᵒᵖ) :
    IsTruncatedObject 0 ((simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P).app
      (op ⦋0⦌) (ULift.up (nerveVertex e))) := by
  rw [densityCone_base_vertex]
  exact isTruncatedObject_discretePresheaf _

end

end HigherToposTheory.OrdinaryPresheafDensity
