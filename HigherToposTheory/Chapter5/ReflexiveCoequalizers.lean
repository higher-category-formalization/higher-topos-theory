module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive

import Mathlib.CategoryTheory.Limits.Final

/-!
# Geometric realizations in an ordinary category are reflexive coequalizers

[HTT Remark 5.5.8.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524), April 2017, printed
p. 506, compares geometric realizations of simplicial objects with reflexive coequalizers. We prove
that for an ordinary category `C` they agree. Let `F` be a simplicial object of `C`.

* `isReflexivePair_faces`: the two faces `F₁ ⇉ F₀` form a reflexive pair.
* `isColimitDiagram_nerveCoconeDiagram_iff_faceCofork`: a cocone on `F` gives a colimit diagram in
  the ∞-category `N(C)` exactly when it is a coequalizer of this pair.
* `nonempty_isColimit_iff_faceCofork`: the corresponding statement about colimits in `C`.

The reason is that the inclusion of the two maps `[0] ⇉ [1]` in `Δ` is final after passing to
opposite categories: any two vertices of a simplex are joined by an edge.
-/

public section

open CategoryTheory Limits Opposite SimplexCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The two face maps `[0] ⟶ [1]` as a functor from the parallel pair to `Δᵒᵖ`. -/
private def facePair : WalkingParallelPair ⥤ SimplexCategoryᵒᵖ :=
  parallelPair (SimplexCategory.δ (n := 0) 1).op (SimplexCategory.δ (n := 0) 0).op

/-- The object of the comma category given by an edge of the simplex `X`. -/
private def edgeObj {X : SimplexCategoryᵒᵖ} (f : ⦋1⦌ ⟶ X.unop) : StructuredArrow X facePair :=
  StructuredArrow.mk (T := facePair) (Y := WalkingParallelPair.zero) (f.op : X ⟶ op ⦋1⦌)

/-- The object of the comma category given by a vertex of the simplex `X`. -/
private def vertexObj {X : SimplexCategoryᵒᵖ} (i : Fin (X.unop.len + 1)) :
    StructuredArrow X facePair :=
  StructuredArrow.mk (T := facePair) (Y := WalkingParallelPair.one)
    ((SimplexCategory.const ⦋0⦌ X.unop i).op : X ⟶ op ⦋0⦌)

/-- An edge is joined to its two ends. -/
private theorem zigzag_edge {X : SimplexCategoryᵒᵖ} (f : ⦋1⦌ ⟶ X.unop) :
    Zigzag (edgeObj f) (vertexObj (f 0)) ∧ Zigzag (edgeObj f) (vertexObj (f 1)) := by
  have h₀ : SimplexCategory.δ (n := 0) 1 ≫ f = SimplexCategory.const ⦋0⦌ X.unop (f 0) := by
    rw [eq_const_of_zero (SimplexCategory.δ (n := 0) 1 ≫ f), SimplexCategory.δ_one_eq_const]
    rfl
  have h₁ : SimplexCategory.δ (n := 0) 0 ≫ f = SimplexCategory.const ⦋0⦌ X.unop (f 1) := by
    rw [eq_const_of_zero (SimplexCategory.δ (n := 0) 0 ≫ f), SimplexCategory.δ_zero_eq_const]
    rfl
  exact ⟨.of_hom (StructuredArrow.homMk WalkingParallelPairHom.left (congrArg Quiver.Hom.op h₀)),
    .of_hom (StructuredArrow.homMk WalkingParallelPairHom.right (congrArg Quiver.Hom.op h₁))⟩

private instance : facePair.Final := by
  refine ⟨fun X ↦ ?_⟩
  have : Nonempty (StructuredArrow X facePair) := ⟨vertexObj 0⟩
  have key (i j : Fin (X.unop.len + 1)) (h : i ≤ j) : Zigzag (vertexObj i) (vertexObj j) :=
    (zigzag_edge (mkOfLe i j h)).1.symm.trans (zigzag_edge (mkOfLe i j h)).2
  have key' (i j : Fin (X.unop.len + 1)) : Zigzag (vertexObj i) (vertexObj j) :=
    (le_total i j).elim (key i j) fun h ↦ (key j i h).symm
  have all (Y : StructuredArrow X facePair) : ∃ i, Zigzag Y (vertexObj i) := by
    obtain ⟨⟨⟨⟩⟩, k, f⟩ := Y
    cases k with
    | zero =>
      let f' : X ⟶ op ⦋1⦌ := f
      exact ⟨_, (zigzag_edge f'.unop).1⟩
    | one =>
      let f' : X ⟶ op ⦋0⦌ := f
      obtain ⟨i, hi⟩ := SimplexCategory.exists_eq_const_of_zero f'.unop
      obtain rfl : f = (SimplexCategory.const ⦋0⦌ X.unop i).op := congrArg Quiver.Hom.op hi
      exact ⟨i, .refl _⟩
  exact zigzag_isConnected fun Y Z ↦ by
    obtain ⟨i, hi⟩ := all Y
    obtain ⟨j, hj⟩ := all Z
    exact hi.trans ((key' i j).trans hj.symm)

/-- The cofork on the two face maps `X₁ ⇉ X₀` under a cocone of a simplicial object `X`. -/
@[expose]
def faceCofork {C : Type u} [Category.{v} C] {X : SimplicialObject C} (c : Cocone X) :
    Cofork (X.δ (n := 0) 1) (X.δ (n := 0) 0) :=
  Cofork.ofπ (c.ι.app (op ⦋0⦌)) ((c.w (SimplexCategory.δ (n := 0) 1).op).trans
    (c.w (SimplexCategory.δ (n := 0) 0).op).symm)

/-- In an ordinary category the colimit of a simplicial object is the coequalizer of its two face
maps `X₁ ⇉ X₀`. -/
theorem nonempty_isColimit_iff_faceCofork {C : Type u} [Category.{v} C] {X : SimplicialObject C}
    (c : Cocone X) : Nonempty (IsColimit c) ↔ Nonempty (IsColimit (faceCofork c)) := by
  refine (Functor.Final.isColimitWhiskerEquiv facePair c).symm.nonempty_congr.trans ?_
  let e : facePair ⋙ X ≅ parallelPair (X.δ (n := 0) 1) (X.δ (n := 0) 0) := diagramIsoParallelPair _
  refine ((IsColimit.precomposeInvEquiv e _).symm.trans
    (IsColimit.equivIsoColimit ?_)).nonempty_congr
  exact Cofork.ext (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _))

/-- The two face maps `X₁ ⇉ X₀` of a simplicial object form a reflexive pair, with the degeneracy
`X₀ ⟶ X₁` as common section. -/
theorem isReflexivePair_faces {C : Type u} [Category.{v} C] (X : SimplicialObject C) :
    IsReflexivePair (X.δ (n := 0) 1) (X.δ (n := 0) 0) :=
  IsReflexivePair.mk' (X.σ 0) (X.δ_comp_σ_succ (i := 0)) (X.δ_comp_σ_self (i := 0))

/-- **HTT Remark 5.5.8.5, ordinary categories.** Let `C` be an ordinary category and let `F` be a
simplicial object of `C`. A cocone `c` on `F` gives a colimit diagram in the ∞-category `N(C)`
exactly when it exhibits its cone point as the coequalizer of the reflexive pair `F₁ ⇉ F₀`. -/
theorem isColimitDiagram_nerveCoconeDiagram_iff_faceCofork {C : Type u} [SmallCategory C]
    {F : (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ C} (c : Cocone F) :
    IsColimitDiagram (nerveCoconeDiagram c) ↔
      Nonempty (IsColimit (faceCofork (c.whisker AsSmall.equiv.functor.op))) :=
  (isColimitDiagram_nerveCoconeDiagram_iff c).trans
    ((Functor.Final.isColimitWhiskerEquiv AsSmall.equiv.functor.op c).symm.nonempty_congr.trans
      (nonempty_isColimit_iff_faceCofork _))

end HigherToposTheory
