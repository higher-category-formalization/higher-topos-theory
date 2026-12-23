module

public import HigherToposTheory.Chapter3.SourceWeakSaturation
public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter6.CechShiftedSquares
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
# Ordinary arrows in a saturated class of the nerve

For [HTT Remark 5.5.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504),
the ordinary functor category on the two-element chain presents the simplicial
arrow category of the nerve. We identify the vertex of an ordinary morphism
and transport the retract clause of HTT Definition A.1.2.2 along this comparison.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

open CechShiftedSquares (edgeFunctor yonedaEquiv_symm_mk₁)

universe u w

noncomputable section

/-- The two endpoints of `Δ[1]` become the vertices `0` and `1` of the nerve of `[1]`.
The coface index is the omitted vertex. -/
theorem ordinaryIntervalIso_endpoint (i : Fin 2) :
    stdSimplex.δ i ≫ (stdSimplex.isoNerve.{u} 1).hom =
      SSet.const (nerveVertex (ULift.up i.rev : ULift.{u} (Fin 2))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  apply ComposableArrows.ext₀
  fin_cases i <;> rfl

variable {C : Type u} [SmallCategory C]

/-- The ordinary functor category on `[1]` presents `Fun(Δ[1], nerve C)`.
The second isomorphism precomposes with the walking-arrow identification. -/
def ordinaryArrowNerveIso (C : Type u) [SmallCategory C] :
    nerve (ULift.{u} (Fin 2) ⥤ C) ≅ (ihom (Δ[1] : SSet.{u})).obj (nerve C) :=
  nerveFunctorCategoryIso (ULift.{u} (Fin 2)) C ≪≫
    { hom := (pre (stdSimplex.isoNerve.{u} 1).hom).app (nerve C)
      inv := (pre (stdSimplex.isoNerve.{u} 1).inv).app (nerve C)
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app] }

private theorem functionSpaceVertexEquiv_eq_arrowVertex (f : (Δ[1] : SSet.{u}) ⟶ nerve C) :
    SSet.functionSpaceVertexEquiv Δ[1] (nerve C) f = arrowVertex f := by
  simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
    arrowVertex]
  congr 2

/-- On a vertex the comparison takes the nerve of the very same diagram on `[1]`. -/
theorem ordinaryArrowNerveIso_vertex (F : ULift.{u} (Fin 2) ⥤ C) :
    (ordinaryArrowNerveIso C).hom.app (op ⦋0⦌) (nerveVertex F) =
      arrowVertex ((stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap F) := by
  let e := SSet.functionSpaceVertexEquiv (nerve (ULift.{u} (Fin 2))) (nerve C)
  have h : (nerveFunctorCategoryComparison (ULift.{u} (Fin 2)) C).app (op ⦋0⦌) (nerveVertex F) =
      e (nerveMap F) := e.symm.injective (by
    exact (nerveFunctorCategoryComparison_vertex F).trans (e.symm_apply_apply _).symm)
  change ((nerveFunctorCategoryIso (ULift.{u} (Fin 2)) C).hom ≫
    (pre (stdSimplex.isoNerve.{u} 1).hom).app (nerve C)).app (op ⦋0⦌) (nerveVertex F) = _
  rw [nerveFunctorCategoryIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, h]
  exact (SSet.functionSpaceVertexEquiv_pre _ _).trans (functionSpaceVertexEquiv_eq_arrowVertex _)

/-- A commutative square of arrows is the natural transformation with the same
source and target components. -/
@[expose] def ordinaryArrowDiagram (C : Type u) [SmallCategory C] : Arrow C ⥤ (ULift.{u} (Fin 2) ⥤ C) where
  obj f := edgeFunctor f.hom
  map {f g} s := CategoryTheory.Functor.whiskerLeft _ (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ f.hom)
    (G := ComposableArrows.mk₁ g.hom) s.left s.right s.w.symm)
  map_id _ := by ext ⟨i⟩; fin_cases i <;> rfl
  map_comp _ _ := by ext ⟨i⟩; fin_cases i <;> rfl

@[simp]
theorem ordinaryArrowDiagram_map_zero {f g : Arrow C} (s : f ⟶ g) :
    ((ordinaryArrowDiagram C).map s).app (ULift.up 0) = s.left := rfl

@[simp]
theorem ordinaryArrowDiagram_map_one {f g : Arrow C} (s : f ⟶ g) :
    ((ordinaryArrowDiagram C).map s).app (ULift.up 1) = s.right := rfl

/-- The simplicial comparison from the nerve of ordinary arrows and squares. -/
def ordinaryArrowNerveComparison (C : Type u) [SmallCategory C] :
    nerve (Arrow C) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve C) :=
  nerveMap (ordinaryArrowDiagram C) ≫ (ordinaryArrowNerveIso C).hom

/-- The vertex attached to an ordinary morphism is the literal edge of its nerve. -/
theorem ordinaryArrowNerveComparison_vertex {X Y : C} (f : X ⟶ Y) :
    (ordinaryArrowNerveComparison C).app (op ⦋0⦌) (nerveVertex (Arrow.mk f)) =
      arrowVertex (nerveEdge f) := by
  change (ordinaryArrowNerveIso C).hom.app (op ⦋0⦌)
    (nerveMap (ordinaryArrowDiagram C) |>.app (op ⦋0⦌) (nerveVertex (Arrow.mk f))) = _
  have h : (nerveMap (ordinaryArrowDiagram C)).app (op ⦋0⦌) (nerveVertex (Arrow.mk f)) =
      nerveVertex (edgeFunctor f) := ComposableArrows.ext₀ rfl
  rw [h, ordinaryArrowNerveIso_vertex]
  exact congrArg arrowVertex (yonedaEquiv_symm_mk₁ f).symm

/-- The canonical functor to the homotopy category of the nerve, using the
original vertices and the one-simplices of the given morphisms. -/
private def ordinaryArrowToNerveHomotopyCategory (C : Type u) [SmallCategory C] :
    Arrow C ⥤ (nerve (Arrow C)).HomotopyCategory where
  obj f := SSet.HomotopyCategory.mk (nerveVertex f)
  map s := SSet.HomotopyCategory.homMk (nerve.edgeMk s)
  map_id f := by
    rw [nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id (nerveVertex f)
  map_comp s t := by
    exact (SSet.HomotopyCategory.homMk_comp_homMk
      (Classical.choice ((nerve.nonempty_compStruct_iff s t (s ≫ t)).2 rfl))).symm

/-- The inclusion and retraction squares give a retract of the original edges
in the homotopy category of the simplicial arrow category. -/
theorem isEdgeRetract_nerveEdge_of_retractArrow {X Y Z W : C}
    {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    IsEdgeRetract (nerveEdge f) (nerveEdge g) := by
  have hobj {A B : C} (k : A ⟶ B) :
      (SSet.mapHomotopyCategory (ordinaryArrowNerveComparison C)).obj
          ((ordinaryArrowToNerveHomotopyCategory C).obj (Arrow.mk k)) =
        SSet.HomotopyCategory.mk (arrowVertex (nerveEdge k)) :=
    congrArg SSet.HomotopyCategory.mk (ordinaryArrowNerveComparison_vertex k)
  -- Each map is represented by the image of the corresponding square edge
  -- under `ordinaryArrowNerveComparison` (`mapHomotopyCategory_map_homMk`).
  let r := (Retract.map h (ordinaryArrowToNerveHomotopyCategory C)).map
    (SSet.mapHomotopyCategory (ordinaryArrowNerveComparison C))
  exact ⟨hobj f ▸ hobj g ▸ r⟩

/-- The ordinary morphism property underlying a class of edges in the nerve. -/
@[expose] def ordinaryNerveMorphismProperty
    (S : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)) : MorphismProperty C :=
  fun _ _ f ↦ nerveEdge f ∈ S

/-- **HTT Remark 5.5.5.4 (retract clause).** The ordinary morphisms underlying
a saturated class of edges of the nerve are closed under ordinary retracts. -/
theorem IsSaturated.ordinaryNerveMorphismProperty_isStableUnderRetracts
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)} (hS : IsSaturated.{u, w} S) :
    (ordinaryNerveMorphismProperty S).IsStableUnderRetracts where
  of_retract h hg := hS.of_retract (isEdgeRetract_nerveEdge_of_retractArrow h) hg

end

end HigherToposTheory
