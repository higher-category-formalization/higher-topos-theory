module

public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories

/-!
# Finite products and evaluation in homotopy categories

- `HasFiniteProductDiagrams`: every finite family of objects of `C` has a product diagram. Then the
  homotopy category has finite products (`HasFiniteProductDiagrams.hasFiniteProducts`).
- `preservesFiniteProducts_mapHomotopyCategory`: a functor which preserves product diagrams
  preserves finite products on homotopy categories.
- `exists_natTrans_evalAtVertex`: an edge `z ⟶ w` of `Z` gives a natural transformation between the
  evaluation functors at `z` and `w` on the homotopy category of `Fun(Z, C)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Finite products -/

section Products

variable {C D : SSet.{u}} [C.Quasicategory]

/-- Every finite family of objects has a product diagram. -/
@[expose] def HasFiniteProductDiagrams (C : SSet.{u}) : Prop :=
  ∀ (A : Type u) [Finite A] (d : nerve (Discrete A) ⟶ C),
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q

omit [C.Quasicategory] in
private theorem exists_isProductDiagram_of (hC : HasFiniteProductDiagrams C) {A : Type u}
    [Finite A] (z : A → C _⦋0⦌) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C, IsProductDiagram q ∧
      (fun a ↦ (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) = z := by
  obtain ⟨q, hq, hlim⟩ := hC A (discreteDiagram z)
  exact ⟨q, hlim, funext fun a ↦ by rw [hq, discreteDiagram_app_zero]⟩

/-- The homotopy category of an ∞-category with finite products has finite products. -/
theorem HasFiniteProductDiagrams.hasFiniteProducts (hC : HasFiniteProductDiagrams C) :
    HasFiniteProducts C.HomotopyCategory := by
  have (A : Type u) [Finite A] : HasLimitsOfShape (Discrete A) C.HomotopyCategory := by
    refine ⟨fun F ↦ ?_⟩
    obtain ⟨q, hq, h⟩ := exists_isProductDiagram_of hC
      fun a ↦ HomotopyCategory.objEquiv (F.obj ⟨a⟩)
    obtain ⟨hl⟩ := hq.nonempty_isLimit_fan
    have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := by
      have h' : (F.obj ∘ Discrete.mk) = fun a ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) := by
        funext a
        exact (congrArg HomotopyCategory.mk (congrFun h a)).symm
      rw [h']
      exact ⟨⟨⟨_, hl⟩⟩⟩
    exact hasLimit_of_iso Discrete.natIsoFunctor.symm
  exact ⟨fun n ↦ hasLimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.ulift.{u} (α := Fin n)))⟩

/-- Suppose that every finite family of objects of `C` has a product diagram whose image under `F`
is a product diagram. Then `F` preserves finite products on homotopy categories. -/
theorem preservesFiniteProducts_mapHomotopyCategory [D.Quasicategory] (F : C ⟶ D)
    (hF : ∀ (A : Type u) [Finite A] (d : nerve (Discrete A) ⟶ C),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
        simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q ∧ IsLimitDiagram (q ≫ F)) :
    PreservesFiniteProducts (mapHomotopyCategory F) := by
  have (A : Type u) [Finite A] :
      PreservesLimitsOfShape (Discrete A) (mapHomotopyCategory F) := by
    refine ⟨fun {K} ↦ ?_⟩
    obtain ⟨q, hq₀, hq, hq'⟩ :=
      hF A (discreteDiagram fun a ↦ HomotopyCategory.objEquiv (K.obj ⟨a⟩))
    have h : (fun a ↦ (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) =
        fun a ↦ HomotopyCategory.objEquiv (K.obj ⟨a⟩) :=
      funext fun a ↦ by rw [hq₀, discreteDiagram_app_zero]
    obtain ⟨hl⟩ := IsProductDiagram.nonempty_isLimit_fan hq
    obtain ⟨hl'⟩ := IsProductDiagram.nonempty_isLimit_fan hq'
    have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (mapHomotopyCategory F) := by
      have h' : (K.obj ∘ Discrete.mk) = fun a ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) := by
        funext a
        exact (congrArg HomotopyCategory.mk (congrFun h a)).symm
      rw [h']
      exact preservesLimit_of_preserves_limit_cone hl
        ((isLimitMapConeFanMkEquiv _ _ _).symm hl')
    exact preservesLimit_of_iso_diagram _ Discrete.natIsoFunctor.symm
  exact ⟨fun n ↦ preservesLimitsOfShape_of_equiv
    (Discrete.equivalence (Equiv.ulift.{u} (α := Fin n))) _⟩

end Products

/-! ### Evaluation at the vertices of an edge -/

section Evaluation

variable {C Z : SSet.{u}} [C.Quasicategory] {z w : Z _⦋0⦌}

omit [C.Quasicategory] in
private theorem lift_const_evaluation (C : SSet.{u}) (z : Z _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ Z)
    (i : Fin 2) (h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = z)
    (ι : (ihom Z).obj C ⟶ (ihom Z).obj C ⊗ (Δ[1] : SSet.{u}))
    (hι : ι = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))) :
    ι ≫ (β_ _ _).hom ≫ (f ▷ _) ≫ (ihom.ev Z).app C = evalAtVertex z C := by
  subst h hι
  rw [evalAtVertex, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

private theorem edge_app (f : Edge z w) (i : Fin 2) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = ![z, w] i := by
  have key {y : Z _⦋0⦌} (h : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫
      SSet.yonedaEquiv.symm f.edge = SSet.yonedaEquiv.symm y) :
      (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = y := by
    rw [SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  match i with
  | 0 => exact key (stdSimplex.δ_one_eq_const ▸ f.δ_one_yonedaEquiv_symm)
  | 1 => exact key (stdSimplex.δ_zero_eq_const ▸ f.δ_zero_yonedaEquiv_symm)

private def evaluationHomotopy {z w : Z _⦋0⦌} (f : Edge z w) :
    SSet.Homotopy (evalAtVertex z C) (evalAtVertex w C) where
  h := (β_ _ _).hom ≫ (SSet.yonedaEquiv.symm f.edge ▷ _) ≫ (ihom.ev Z).app C
  h₀ := lift_const_evaluation C z _ 0 (edge_app f 0) _ (by
    apply CartesianMonoidalCategory.hom_ext <;> simp)
  h₁ := lift_const_evaluation C w _ 1 (edge_app f 1) _ (by
    apply CartesianMonoidalCategory.hom_ext <;> simp)
  rel := ((Subcomplex.isInitialBot (X := (ihom Z).obj C)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- **Evaluation at the vertices of an edge.** An edge `f : z ⟶ w` of `Z` induces a natural
transformation from evaluation at `z` to evaluation at `w`, as functors from the homotopy category
of `Fun(Z, C)` to the homotopy category of `C`. Its value at a functor `m : Z ⟶ C` is `m(f)`. -/
theorem exists_natTrans_evalAtVertex {z w : Z _⦋0⦌} (f : Edge z w) :
    ∃ η : mapHomotopyCategory (evalAtVertex z C) ⟶ mapHomotopyCategory (evalAtVertex w C),
      ∀ (m : Z ⟶ C) (v : ((ihom Z).obj C) _⦋0⦌) (hv : functionSpaceVertexEquiv Z C m = v),
        η.app (HomotopyCategory.mk v) =
          eqToHom (congrArg HomotopyCategory.mk
            (hv ▸ evalAtVertex_app_functionSpaceVertexEquiv m z)) ≫
            homMk (f.map m) ≫ eqToHom (congrArg HomotopyCategory.mk
              (hv ▸ evalAtVertex_app_functionSpaceVertexEquiv m w).symm) := by
  refine ⟨homotopyNatTransOfHomotopy (evaluationHomotopy f), ?_⟩
  rintro m _ rfl
  rw [homotopyNatTransOfHomotopy_app]
  have key {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (ha : a = a') (hb : b = b')
      (h : e.edge = e'.edge) : homMk e = eqToHom (congrArg HomotopyCategory.mk ha) ≫
        homMk e' ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    subst ha hb
    rw [Edge.ext h]
    simp
  refine key _ _ (evalAtVertex_app_functionSpaceVertexEquiv m z)
    (evalAtVertex_app_functionSpaceVertexEquiv m w) ?_
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have h := slice_uncurry (𝟙 ((ihom Z).obj C)) (functionSpaceVertexEquiv Z C m)
  rw [uncurry_id_eq_ev] at h
  replace h := h.trans (Equiv.symm_apply_apply (functionSpaceVertexEquiv Z C) m)
  refine Eq.trans ?_ (congrArg (SSet.yonedaEquiv.symm f.edge ≫ ·) h)
  change _ ≫ (β_ _ _).hom ≫ _ ≫ _ = _
  simp only [← Category.assoc]
  congr 1

end Evaluation

end

end HigherToposTheory
