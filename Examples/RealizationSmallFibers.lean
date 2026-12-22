module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SimplexCategoryCardinality
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.RealizationSmallFibers
import Mathlib.CategoryTheory.SingleObj
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Small fibers over a realization with many components

A simplicial set `S` is a simplicial object of `spaces` by discrete spaces. Its geometric
realization in `spaces` is the homotopy type of `S`. If the fibers of all structure maps `Sₙ → Sₘ`
have fewer than `κ` elements, then HTT Lemma 6.3.5.27 shows that the homotopy fibers of `S₀ → |S|`
are essentially `κ`-small.

We apply this to `S = P(ℕ) × N(ℤ)`, the bar construction of the group `ℤ` in the family indexed by
the subsets of `ℕ`. We prove that the homotopy fibers of `S₀ → |S|` are essentially `ℵ₁`-small,
while the space `S₀` is not. So the lemma does not follow from a cardinality bound for the spaces of
the diagram.

Informally, the realization is `P(ℕ) × Bℤ` and the homotopy fibers are copies of `ℤ`; this
description is not proved here.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Cardinal Simplicial

universe u v

namespace RealizationSmallFibersExamples

noncomputable section

/-- The functor `S` on chains. -/
private def chainMap (S : SSet.{u}) :
    nerve (AsSmall.{u + 1} SimplexCategory)ᵒᵖ ⟶ nerve (Type u) where
  app _ := ↾fun c ↦ c ⋙ AsSmall.down.op ⋙ S
  naturality _ _ _ := rfl

/-- A simplicial set as a simplicial object of discrete spaces. -/
private def discrete (S : SSet.{u}) : (simplexCategoryNerve.{u + 1}).op ⟶ spaces.{u} :=
  (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv ≫ chainMap S ≫ discreteSpaces.{u}

private theorem discrete_app (S : SSet.{u}) {n : ℕ}
    (x : (nerve (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) _⦋n⦌) :
    (discrete S).app (op ⦋n⦌) ((nerveOpIso _).hom.app (op ⦋n⦌) x) =
      discreteSpaces.app (op ⦋n⦌) ((chainMap S).app (op ⦋n⦌) x) :=
  congrArg (fun x ↦ discreteSpaces.app (op ⦋n⦌) ((chainMap S).app (op ⦋n⦌) x))
    (show (nerveOpIso _).inv.app (op ⦋n⦌) ((nerveOpIso _).hom.app (op ⦋n⦌) x) = x from
      ConcreteCategory.congr_hom (congr_app (nerveOpIso _).hom_inv_id (op ⦋n⦌)) x)

private theorem discrete_vertex (S : SSet.{u}) (n : ℕ) :
    spaces.vertexEquiv ((discrete S).app (op ⦋0⦌) (CechTruncation.degreeVertex n)) =
      discreteKan (S _⦋n⦌) := by
  have h : (chainMap S).app (op ⦋0⦌) (nerveVertex (op ⟨⦋n⦌⟩)) = nerveEquiv.symm (S _⦋n⦌) :=
    nerveEquiv.injective rfl
  refine (congrArg _ (discrete_app S _)).trans ?_
  rw [h, discreteSpaces_vertex, spaces.vertexEquiv_ofKan]

private theorem discrete_edge (S : SSet.{u}) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((CechTruncation.degreeEdge φ).map (discrete S)).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map (S.map φ.op))).edge := by
  refine (discrete_app S (ComposableArrows.mk₁ (AsSmall.up.map φ).op)).trans ?_
  let F : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ ⥤ KanCat.{u} :=
    (AsSmall.down.op ⋙ S) ⋙ discreteKanFunctor
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (AsSmall.up.map φ).op ⋙ F) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

private theorem small_fibers_of_edge_eq {κ : Cardinal.{v}} [Fact κ.IsRegular] (hκ : ℵ₀ < κ)
    {A B : Type u} (g : A ⟶ B) (hg : ∀ b, HasCardinalLT { a // g a = b } κ)
    {x y : spaces.{u} _⦋0⦌} {e : Edge x y}
    (he : e.edge = (spacesEdgeOfHom (discreteKanFunctor.map g)).edge) :
    HasEssentiallyCardinalSmallFibers κ e := by
  obtain rfl := e.src_eq.symm.trans ((congrArg _ he).trans (Edge.src_eq _))
  obtain rfl := e.tgt_eq.symm.trans ((congrArg _ he).trans (Edge.tgt_eq _))
  obtain rfl := Edge.ext he
  refine (hasEssentiallyCardinalSmallFibers_iff hκ
    (hasEssentiallyCardinalSmallComponents_of_vertexEquiv_eq_discreteKan hκ
      (spaces.vertexEquiv_ofKan _))
    (hasEssentiallyCardinalSmallComponents_of_vertexEquiv_eq_discreteKan hκ
      (spaces.vertexEquiv_ofKan _)) _).2 ?_
  intro d
  have h : (spacesHom (spacesEdgeOfHom (discreteKanFunctor.map g))).hom =
      (discreteKanFunctor.map g).hom := congrArg _ (spacesHom_spacesEdgeOfHom _)
  change HasCardinalLT { c : π₀ (discreteKan A).obj //
    mapπ₀ (spacesHom (spacesEdgeOfHom (discreteKanFunctor.map g))).hom c = d } κ
  rw [h]
  refine (hg (π₀DiscreteKanEquiv B d)).of_injective
    (fun c ↦ ⟨π₀DiscreteKanEquiv A c.1, ?_⟩) fun c c' h ↦
      Subtype.ext ((π₀DiscreteKanEquiv A).injective (congrArg Subtype.val h))
  obtain ⟨c, rfl⟩ := c
  induction c using π₀.rec with | mk a => rfl

/-- If the structure maps of a simplicial set `S` have small fibers, then so does the map from
`S₀` to the realization of `S` in `spaces`. -/
private theorem exists_realization {κ : Cardinal.{v}} [Fact κ.IsRegular] (hκ : ℵ₀ < κ)
    (S : SSet.{u}) (hS : ∀ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (y : S _⦋m⦌),
      HasCardinalLT { x // S.map φ.op x = y } κ) :
    ∃ q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = discrete S ∧ IsColimitDiagram q ∧
        HasEssentiallyCardinalSmallFibers κ (colimitConeLeg q (CechTruncation.degreeVertex 0)) := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
    intro d
    exact small_of_injective (β := ComposableArrows SimplexCategory
      (SimplexCategory.rev.obj d.unop).len)
      (f := fun F : ComposableArrows (AsSmall.{u + 1} SimplexCategory) _ ↦ F ⋙ AsSmall.down)
      fun F G h ↦ congrArg (· ⋙ AsSmall.up) h
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces (discrete S)
  refine ⟨q, hq, hc, ?_⟩
  change colimitConeDiagram q = discrete S at hq
  refine hasEssentiallyCardinalSmallFibers_geometricRealization hκ q hc
    (fun n ↦ ?_) (fun φ ↦ ?_) 0
  · rw [hq]
    exact hasEssentiallyCardinalSmallComponents_of_vertexEquiv_eq_discreteKan hκ
      (discrete_vertex S n)
  · exact small_fibers_of_edge_eq hκ _ (hS φ)
      ((congrArg (fun f ↦ f.app (op ⦋1⦌) (CechTruncation.degreeEdge φ).edge) hq).trans
        (discrete_edge S φ))

/-- The bar construction of `ℤ`, in the constant family indexed by the subsets of `ℕ`. -/
private def bar : SSet.{0} where
  obj n := Set ℕ × (nerve (SingleObj (Multiplicative ℤ))).obj n
  map f := ↾fun x ↦ (x.1, (nerve (SingleObj (Multiplicative ℤ))).map f x.2)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg (Prod.mk x.1) (Functor.map_id_apply (nerve (SingleObj (Multiplicative ℤ))) n x.2)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg (Prod.mk x.1)
      (Functor.map_comp_apply (nerve (SingleObj (Multiplicative ℤ))) f g x.2)

private theorem aleph0_lt : ℵ₀ < (ℵ₁ : Cardinal.{0}) := Cardinal.aleph0_lt_aleph_one

private instance : Fact (ℵ₁ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem hasCardinalLT_nerve (n : ℕ) :
    HasCardinalLT ((nerve (SingleObj (Multiplicative ℤ))) _⦋n⦌) (ℵ₁ : Cardinal.{0}) := by
  have (a b : SingleObj (Multiplicative ℤ)) : Countable (a ⟶ b) :=
    inferInstanceAs (Countable ℤ)
  refine (hasCardinalLT_simplices_nerve_of_countable_homs aleph0_lt (C := SingleObj _)
    (hasCardinalLT_of_finite _ _ aleph0_lt.le)).of_injective (fun x ↦ SSet.S.mk x) fun x y h ↦ ?_
  simpa using h

private theorem hasCardinalLT_fiber {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (y : bar _⦋m⦌) :
    HasCardinalLT { x // bar.map φ.op x = y } (ℵ₁ : Cardinal.{0}) :=
  (hasCardinalLT_nerve n).of_injective (fun x ↦ x.1.2) fun x x' h ↦
    Subtype.ext (Prod.ext ((congrArg Prod.fst x.2).trans (congrArg Prod.fst x'.2).symm) h)

/-- The map from the space of zero simplices of `P(ℕ) × N(ℤ)` to its realization `P(ℕ) × Bℤ` has
essentially `ℵ₁`-small homotopy fibers. -/
example : ∃ q : simplicialRightCone (simplexCategoryNerve.{1}).op ⟶ spaces.{0},
    simplicialRightConeDiagram.app _ ≫ q = discrete bar ∧ IsColimitDiagram q ∧
      HasEssentiallyCardinalSmallFibers (ℵ₁ : Cardinal.{0})
        (colimitConeLeg q (CechTruncation.degreeVertex 0)) :=
  exists_realization aleph0_lt bar hasCardinalLT_fiber

/-- The space of zero simplices has uncountably many components, so it is not essentially
`ℵ₁`-small. -/
example : ¬ IsEssentiallyCardinalSmallSpace (ℵ₁ : Cardinal.{0})
    ((discrete bar).app (op ⦋0⦌) (CechTruncation.degreeVertex 0)) := by
  intro h
  have h := h.hasCardinalLT_π₀ aleph0_lt
  rw [discrete_vertex] at h
  have h' : HasCardinalLT (Set ℕ) (ℵ₁ : Cardinal.{0}) :=
    (((hasCardinalLT_iff_of_equiv (π₀DiscreteKanEquiv _) _).1 h)).of_surjective
      (fun x : bar _⦋0⦌ ↦ x.1) fun A ↦ ⟨(A, nerveEquiv.symm (SingleObj.star _)), rfl⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt] at h'
  exact h'.not_ge (by simpa using Cardinal.aleph_one_le_continuum)

end

end RealizationSmallFibersExamples
