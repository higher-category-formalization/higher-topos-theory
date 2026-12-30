module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SimplexCategoryCardinality
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
import Mathlib.CategoryTheory.SingleObj

/-!
# Essentially small fibers over a realization with a large set of components

A simplicial set `S` of the universe `1` is a simplicial object of `Ŝ = spaces.{1}` by discrete
spaces. We take `S = Type × N(ℤ)`, the bar construction of the group `ℤ` in the constant family
indexed by the (large) type of all types of the universe `0`. Its structure maps have small fibers,
so the homotopy fibers of `S₀ → |S|` are essentially `0`-small, by HTT Lemma 6.3.5.27 for
essentially small spaces, as in the proof of HTT Lemma 6.3.5.15. The space `S₀` itself is not
essentially `0`-small, since it has a large set of components.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Cardinal Simplicial

universe u

namespace EssentiallySmallRealizationFibersExamples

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

private theorem small_fibers_of_edge_eq {A B : Type (u + 1)} (g : A ⟶ B)
    (hg : ∀ b, Small.{u} { a // g a = b })
    {x y : spaces.{u + 1} _⦋0⦌} {e : Edge x y}
    (he : e.edge = (spacesEdgeOfHom (discreteKanFunctor.map g)).edge)
    (R : KanFibrationReplacement (spacesHom e).hom) (b) :
    IsEssentiallySmallSpace.{u} (replacementFiber R b).obj := by
  have : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩
  have hκ : ℵ₀ < Cardinal.univ.{u, u + 1} := Cardinal.aleph0_lt_univ
  refine (hasEssentiallyCardinalSmallFibers_univ_iff e).1 ?_ R b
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
    mapπ₀ (spacesHom (spacesEdgeOfHom (discreteKanFunctor.map g))).hom c = d } _
  rw [h]
  refine ((hasCardinalLT_univ_iff_small _).2 (hg (π₀DiscreteKanEquiv B d))).of_injective
    (fun c ↦ ⟨π₀DiscreteKanEquiv A c.1, ?_⟩) fun c c' h ↦
      Subtype.ext ((π₀DiscreteKanEquiv A).injective (congrArg Subtype.val h))
  obtain ⟨c, rfl⟩ := c
  induction c using π₀.rec with | mk a => rfl

/-- If the structure maps of a simplicial set `S` of the universe `u + 1` have `u`-small fibers,
then the map from `S₀` to the realization of `S` in `spaces.{u + 1}` has essentially `u`-small
homotopy fibers. -/
private theorem exists_realization (S : SSet.{u + 1})
    (hS : ∀ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (y : S _⦋m⦌), Small.{u} { x // S.map φ.op x = y }) :
    ∃ q : simplicialRightCone (simplexCategoryNerve.{u + 2}).op ⟶ spaces.{u + 1},
      simplicialRightConeDiagram.app _ ≫ q = discrete S ∧ IsColimitDiagram q ∧
        ∀ (R : KanFibrationReplacement
          (spacesHom (colimitConeLeg q (CechTruncation.degreeVertex 0))).hom) b,
          IsEssentiallySmallSpace.{u} (replacementFiber R b).obj := by
  have : FunctorToTypes.Small.{u + 1} (simplexCategoryNerve.{u + 2}).op := by
    intro d
    exact small_of_injective (β := ComposableArrows SimplexCategory
      (SimplexCategory.rev.obj d.unop).len)
      (f := fun F : ComposableArrows (AsSmall.{u + 2} SimplexCategory) _ ↦ F ⋙ AsSmall.down)
      fun F G h ↦ congrArg (· ⋙ AsSmall.up) h
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces (discrete S)
  refine ⟨q, hq, hc, ?_⟩
  change colimitConeDiagram q = discrete S at hq
  refine hasEssentiallySmallFibers_geometricRealization q hc (fun n c ↦ ?_) (fun φ ↦ ?_) 0
  · have hκ : ℵ₀ < Cardinal.univ.{u, u + 1} := Cardinal.aleph0_lt_univ
    have : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩
    have h := (hasEssentiallyCardinalSmallComponents_univ_iff _).1
      (hasEssentiallyCardinalSmallComponents_of_vertexEquiv_eq_discreteKan hκ
        (discrete_vertex S n))
    rw [← hq] at h
    exact h c
  · exact small_fibers_of_edge_eq _ (hS φ)
      ((congrArg (fun f ↦ f.app (op ⦋1⦌) (CechTruncation.degreeEdge φ).edge) hq).trans
        (discrete_edge S φ))

/-- The bar construction of `ℤ`, in the constant family indexed by the type `Type` of all types
of the universe `0`. -/
private def bar : SSet.{1} where
  obj n := Type × (nerve (SingleObj (Multiplicative ℤ))).obj n
  map f := ↾fun x ↦ (x.1, (nerve (SingleObj (Multiplicative ℤ))).map f x.2)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg (Prod.mk x.1) (Functor.map_id_apply (nerve (SingleObj (Multiplicative ℤ))) n x.2)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg (Prod.mk x.1)
      (Functor.map_comp_apply (nerve (SingleObj (Multiplicative ℤ))) f g x.2)

private theorem small_fiber {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (y : bar _⦋m⦌) :
    Small.{0} { x // bar.map φ.op x = y } :=
  small_of_injective (f := fun x ↦ x.1.2) fun x x' h ↦
    Subtype.ext (Prod.ext ((congrArg Prod.fst x.2).trans (congrArg Prod.fst x'.2).symm) h)

/-- The map from the space of zero simplices of `Type × N(ℤ)` to its realization has essentially
small homotopy fibers. -/
example : ∃ q : simplicialRightCone (simplexCategoryNerve.{2}).op ⟶ spaces.{1},
    simplicialRightConeDiagram.app _ ≫ q = discrete bar ∧ IsColimitDiagram q ∧
      ∀ (R : KanFibrationReplacement
        (spacesHom (colimitConeLeg q (CechTruncation.degreeVertex 0))).hom) b,
        IsEssentiallySmallSpace.{0} (replacementFiber R b).obj :=
  exists_realization bar small_fiber

/-- The space of zero simplices has a large set of components, so it is not essentially
small. -/
example : ¬ IsEssentiallySmallSpace.{0}
    (spaces.vertexEquiv ((discrete bar).app (op ⦋0⦌) (CechTruncation.degreeVertex 0))).obj := by
  intro h
  have : Fact (Cardinal.univ.{0, 1}).IsRegular := ⟨isRegular_univ⟩
  have h := ((isEssentiallyCardinalSmallSpace_univ_iff _).2 h).hasCardinalLT_π₀
    Cardinal.aleph0_lt_univ
  rw [discrete_vertex] at h
  have h' : HasCardinalLT Type Cardinal.univ.{0, 1} :=
    (((hasCardinalLT_iff_of_equiv (π₀DiscreteKanEquiv _) _).1 h)).of_surjective
      (fun x : bar _⦋0⦌ ↦ x.1) fun A ↦ ⟨(A, nerveEquiv.symm (SingleObj.star _)), rfl⟩
  exact not_small_type.{0, 0} ((hasCardinalLT_univ_iff_small _).1 h')

end

end EssentiallySmallRealizationFibersExamples
