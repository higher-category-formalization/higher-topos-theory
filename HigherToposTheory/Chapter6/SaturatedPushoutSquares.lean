module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.InfinityToposDescent
public import HigherToposTheory.Chapter7.PullbackSquareFibres

import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Pushout squares and strongly saturated classes

A square in a quasicategory `C` is a map `σ : Δ[1] ⊗ Δ[1] ⟶ C`, and `IsPushoutSquare σ` says that
it is a pushout. This file gives the statements about such squares which one needs to compute with
strongly saturated classes
([HTT Definition 5.5.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=494)).

* `isPushoutSquare_swap_iff`: the flip of a pushout square is a pushout square.
* `right_mem_of_isPushoutSquare`, `bottom_mem_of_isPushoutSquare`: if a class is stable under
  pushouts and contains one of the two arrows out of the corner of a pushout square, then it
  contains the opposite side.
* `exists_isPushoutSquare`: two arrows with the same source are the first two sides of a pushout
  square, if `C` has pushouts.
* `exists_comparison_of_isPushoutSquare`: the arrow from a pushout square to a second square on the
  same two arrows. If it is an equivalence, then the second square is a pushout square.
* `exists_isPushoutSquare_baseChange`: the pullback of a pushout square along an arrow to its last
  vertex is a pushout square, if pushouts in `C` are universal.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.SaturatedPushoutSquares

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LocalEquivalences HomotopyCategory

/-! ### Pushout squares and strongly saturated classes -/

private abbrev joinStd (p q : ℕ) :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} p q

/-- The swap of the two coordinates on the span `{(0, 0), (1, 0), (0, 1)}`. -/
private def spanSwap : SpanPoset.{u} ⥤ SpanPoset.{u} where
  obj p := ⟨⟨p.down.1.swap, fun h ↦ p.down.2 (Prod.swap_injective h)⟩⟩
  map {x y} h := homOfLE (by
    have hxy : x ≤ y := leOfHom h
    exact ⟨hxy.2, hxy.1⟩)

private theorem spanSwap_comp : spanSwap.{u} ⋙ spanSwap = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def nerveSpanSwap : nerve SpanPoset.{u} ≅ nerve SpanPoset.{u} where
  hom := nerveMap spanSwap
  inv := nerveMap spanSwap
  hom_inv_id := by rw [nerveMap_comp', spanSwap_comp, nerveMap_id']
  inv_hom_id := by rw [nerveMap_comp', spanSwap_comp, nerveMap_id']

private def hornSwap : (horn 2 (0 : Fin 3) : SSet.{u}) ≅ (horn 2 (0 : Fin 3) : SSet.{u}) :=
  horn20IsoNerveSpan ≪≫ nerveSpanSwap ≪≫ horn20IsoNerveSpan.symm

private theorem hornSwap_square :
    simplicialJoinBifunctor.map (hornSwap.{u}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      horn20RightConeIsoSquare.hom =
    horn20RightConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    have h := congrArg (fun f ↦ (f.app (op ⦋0⦌) (hornSwap.{u}.hom.app (op ⦋0⦌) x)).obj 0)
      horn20RightConeIsoSquare_hom_inl.{u}
    have h' := congrArg (fun f ↦ (f.app (op ⦋0⦌) x).obj 0) horn20RightConeIsoSquare_hom_inl.{u}
    have he : horn20IsoNerveSpan.hom.app (op ⦋0⦌) (hornSwap.{u}.hom.app (op ⦋0⦌) x) =
        (nerveMap spanSwap).app (op ⦋0⦌) (horn20IsoNerveSpan.hom.app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (horn20IsoNerveSpan.inv_hom_id_app (op ⦋0⦌)) _
    refine ComposableArrows.ext₀ ?_
    refine Eq.trans (b := (⟨((((horn20RightConeIsoSquare ≪≫ squareIsoNerve).hom.app (op ⦋0⦌)
      ((simplicialJoinInl _ _).app (op ⦋0⦌) x)).obj 0).down).swap⟩ : SquarePoset.{u})) ?_ rfl
    refine Eq.trans ?_
      (congrArg (fun p : SquarePoset.{u} ↦ (⟨p.down.swap⟩ : SquarePoset.{u})) h').symm
    refine Eq.trans ?_ (h.trans (congrArg (fun F ↦ ((nerveMap _).app (op ⦋0⦌) F).obj 0) he))
    have h₁ := congrArg (fun f ↦ (((f ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app
      (op ⦋0⦌) x).obj 0)) (simplicialJoinInl_naturality hornSwap.{u}.hom (𝟙 (Δ[0] : SSet.{u})))
    exact h₁
  · intro y
    have h' := congrArg (fun f ↦ (f.app (op ⦋0⦌) y).obj 0) horn20RightConeIsoSquare_hom_inr.{u}
    have h₁ := congrArg (fun f ↦ (((f ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app
      (op ⦋0⦌) y).obj 0)) (simplicialJoinInr_naturality hornSwap.{u}.hom (𝟙 (Δ[0] : SSet.{u})))
    refine ComposableArrows.ext₀ (h₁.trans (h'.trans ?_))
    exact (congrArg (fun p : SquarePoset.{u} ↦ (⟨p.down.swap⟩ : SquarePoset.{u})) h').symm

/-- A square is a pushout square if and only if its transpose is one. -/
theorem isPushoutSquare_swap_iff {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((β_ _ _).hom ≫ σ) ↔ IsPushoutSquare σ := by
  have h := hornSwap_square =≫ ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ)
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc] at h
  rw [IsPushoutSquare, IsPushoutSquare, isColimitDiagram_iff_of_iso hornSwap]
  exact iff_of_eq (congrArg IsColimitDiagram h)

private theorem spanCoconeTriangle_square (leg : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}))
    (i : Fin 2)
    (h : ∀ j : Fin 2, ((horn20IsoNerveSpan.hom.app (op ⦋0⦌)
      (leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).obj 0).down.1 =
        if j = 0 then (0, 0) else if i = 0 then (1, 0) else (0, 1)) :
    LeanFormalizations.Quasicategories.spanCoconeTriangle leg ≫ horn20RightConeIsoSquare.hom =
      squareTriangle.{u} i ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply (cancel_epi (joinStd.{u} 1 0).hom).1
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [LeanFormalizations.Quasicategories.spanCoconeTriangle]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc]
  apply nerve_poset_join_hom_ext
  · intro x
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have h₁ := congrArg (fun f ↦ (((f ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0))
      (simplicialJoinInl_naturality leg (𝟙 (Δ[0] : SSet.{u})))
    have h' := congrArg (fun f ↦ (f.app (op ⦋0⦌) (leg.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm j))).obj 0) horn20RightConeIsoSquare_hom_inl.{u}
    have h₂ := congrArg (fun f ↦ (((f ≫ squareTriangle.{u} i ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0))
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0)
    refine ComposableArrows.ext₀ (h₁.trans (h'.trans (Eq.trans ?_ h₂.symm)))
    refine Eq.trans (b := (⟨if j = 0 then (0, 0) else if i = 0 then (1, 0) else (0, 1)⟩ :
      SquarePoset.{u})) (congrArg ULift.up (h j)) ?_
    fin_cases i <;> fin_cases j <;> rfl
  · intro y
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have h₁ := congrArg (fun f ↦ (((f ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0))
      (simplicialJoinInr_naturality leg (𝟙 (Δ[0] : SSet.{u})))
    have h' := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0)
      horn20RightConeIsoSquare_hom_inr.{u}
    have h₂ := congrArg (fun f ↦ (((f ≫ squareTriangle.{u} i ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0))
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 1 0)
    refine ComposableArrows.ext₀ (h₁.trans (h'.trans (Eq.trans ?_ h₂.symm)))
    fin_cases i <;> fin_cases j <;> rfl

/-- The two models of the square as a cone on the span. -/
private theorem arrowCoherentPushoutSquare_eq {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentPushoutSquare F = horn20RightConeIsoSquare.hom ≫ uncurry F := by
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
    ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, horn22LeftConeIsoSquare_hom_eq]
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, cospanConeProductIso_triangleZero, ← Category.assoc,
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_first_triangle,
      spanCoconeTriangle_square _ 0 (fun j ↦ by fin_cases j <;> rfl)]
  · rw [← Category.assoc, cospanConeProductIso_triangleOne, ← Category.assoc,
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_second_triangle,
      spanCoconeTriangle_square _ 1 (fun j ↦ by fin_cases j <;> rfl)]

/-- In a pushout square whose left side belongs to a strongly saturated class, the right side
belongs to it. -/
theorem right_mem_of_isPushoutSquare {C : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsStronglySaturated.{u, w} S) {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) (h : arrowSquareHorizontal 0 ≫ s ∈ S) :
    arrowSquareHorizontal 1 ≫ s ∈ S := by
  have key (i : Fin 2) : edgeOfArrowVertex ((curry s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      arrowSquareHorizontal i ≫ s := by
    unfold edgeOfArrowVertex
    rw [show SSet.yonedaEquiv.symm ((curry s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ curry s by
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], uncurry_natural_left,
      uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]
    rfl
  rw [← key] at h ⊢
  refine hS.pushout ?_ h
  rwa [arrowCoherentPushoutSquare_eq, uncurry_curry]

/-- In a pushout square whose upper side belongs to a strongly saturated class, the lower side
belongs to it. -/
theorem bottom_mem_of_isPushoutSquare {C : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsStronglySaturated.{u, w} S) {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) (h : arrowSquareVertical 0 ≫ s ∈ S) :
    arrowSquareVertical 1 ≫ s ∈ S := by
  have key (i : Fin 2) : arrowSquareHorizontal i ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      arrowSquareVertical i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [arrowSquareHorizontal, arrowSquareVertical]
  rw [← key, Category.assoc] at h ⊢
  exact right_mem_of_isPushoutSquare hS ((isPushoutSquare_swap_iff s).2 hs) h

/-! ### Construction and comparison of pushout squares -/

private abbrev hornInSquare : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom

private theorem ι₀₁_hornInSquare : horn₂₀.ι₀₁ ≫ hornInSquare.{u} = arrowSquareHorizontal 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem ι₀₂_hornInSquare : horn₂₀.ι₀₂ ≫ hornInSquare.{u} = arrowSquareVertical 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem δ_arrowSquareHorizontal (i : Fin 2) :
    stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u} i =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm i) ∧
      stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u} i =
        SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm i) := by
  rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp]
  exact ⟨rfl, rfl⟩

private theorem δ_arrowSquareVertical (i : Fin 2) :
    stdSimplex.δ (1 : Fin 2) ≫ arrowSquareVertical.{u} i =
        SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 0) ∧
      stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u} i =
        SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 1) := by
  rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp]
  exact ⟨rfl, rfl⟩

/-- The cone point is the last vertex of the square. -/
theorem inr_horn20RightConeIsoSquare :
    simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom =
      SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, horn20RightConeIsoSquare_hom_inr, SSet.const_comp]
  apply congrArg SSet.const
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i
  rfl

/-- Two arrows with the same source are the first two sides of a pushout square as soon as
diagrams on the span have colimits. -/
theorem exists_isPushoutSquare {C : SSet.{u}}
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c : simplicialRightCone Λ[2, 0] ⟶ C,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (f g : (Δ[1] : SSet.{u}) ⟶ C)
    (h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare s ∧
      arrowSquareHorizontal 0 ≫ s = f ∧ arrowSquareVertical 0 ≫ s = g := by
  obtain ⟨c, hc, hc'⟩ := hPush (horn₂₀.isPushout.desc f g h)
  have hb : hornInSquare ≫ horn20RightConeIsoSquare.inv ≫ c = horn₂₀.isPushout.desc f g h := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hc
  refine ⟨horn20RightConeIsoSquare.inv ≫ c, ?_, ?_, ?_⟩
  · rwa [IsPushoutSquare, Iso.hom_inv_id_assoc]
  · rw [← ι₀₁_hornInSquare, Category.assoc, hb, IsPushout.inl_desc]
  · rw [← ι₀₂_hornInSquare, Category.assoc, hb, IsPushout.inr_desc]

private abbrev vertexJoin (v : (horn 2 (0 : Fin 3) : SSet.{u}) _⦋0⦌) (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (stdSimplex.obj ⦋n⦌ : SSet.{u}) ⟶
      simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (stdSimplex.obj ⦋n⦌ : SSet.{u}) :=
  simplicialJoinBifunctor.map ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ horn 2 (0 : Fin 3)) ×ₘ 𝟙 _)

/-- The map from the join of a vertex with a point to the square: a side of the square. -/
private theorem vertexJoin_square (v : (horn 2 (0 : Fin 3) : SSet.{u}) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (h₀ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e = SSet.const v ≫ hornInSquare)
    (h₁ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom) :
    vertexJoin v 0 ≫ horn20RightConeIsoSquare.hom = (joinStd 0 0).hom ≫ e := by
  have hl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (joinStd 0 0).hom = stdSimplex.δ 1 :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (joinStd 0 0).hom = stdSimplex.δ 0 :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    obtain rfl : x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    refine congrArg (fun f ↦ (f ≫ squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (?_ : simplicialJoinInl _ _ ≫ vertexJoin v 0 ≫ horn20RightConeIsoSquare.hom =
        simplicialJoinInl _ _ ≫ (joinStd 0 0).hom ≫ e)
    refine Eq.trans ?_ ((hl =≫ e).trans h₀ |>.symm.trans (Category.assoc _ _ _))
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  · intro x
    refine congrArg (fun f ↦ (f ≫ squareIsoNerve.hom).app (op ⦋0⦌) x)
      (?_ : simplicialJoinInr _ _ ≫ vertexJoin v 0 ≫ horn20RightConeIsoSquare.hom =
        simplicialJoinInr _ _ ≫ (joinStd 0 0).hom ≫ e)
    refine Eq.trans ?_ ((hr =≫ e).trans h₁ |>.symm.trans (Category.assoc _ _ _))
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- The triangle of a comparison of cones at a vertex of the diagram. -/
private theorem exists_triangle_of_joinInterval {C : SSet.{u}}
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {q : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ C}
    (h₀ : joinIntervalConeInclusion _ 0 ≫ q = horn20RightConeIsoSquare.hom ≫ s)
    (h₁ : joinIntervalConeInclusion _ 1 ≫ q = horn20RightConeIsoSquare.hom ≫ s')
    (v : (horn 2 (0 : Fin 3) : SSet.{u}) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (hv : vertexJoin v 0 ≫ horn20RightConeIsoSquare.hom = (joinStd 0 0).hom ≫ e) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ t = e ≫ s ∧ stdSimplex.δ 1 ≫ t = e ≫ s' ∧
      stdSimplex.δ 0 ≫ t = simplicialJoinInr _ Δ[1] ≫ q := by
  have key (i : Fin 2) : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i.rev) ≫
      vertexJoin v 1 = vertexJoin v 0 ≫ joinIntervalConeInclusion _ i := by
    change _ = simplicialJoinBifunctor.map _ ≫ simplicialJoinBifunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ (joinStd.{u} 0 1).inv = (joinStd 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (Fin.rev (0 : Fin 2))) :=
    δ2_comp_simplicialJoinStdIso_zero_one_inv
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ (joinStd.{u} 0 1).inv = (joinStd 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (Fin.rev (1 : Fin 2))) :=
    δ1_comp_simplicialJoinStdIso_zero_one_inv
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ (joinStd.{u} 0 1).inv = simplicialJoinInr _ _ :=
    δ0_comp_simplicialJoinStdIso_zero_one_inv
  have hside (i : Fin 2) {T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
      (hT : joinIntervalConeInclusion _ i ≫ q = horn20RightConeIsoSquare.hom ≫ T) :
      ((joinStd 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        stdSimplex.δ i.rev)) ≫ vertexJoin v 1 ≫ q = e ≫ T := by
    have h := (key i =≫ q).trans ((Category.assoc _ _ _).trans
      ((congrArg (vertexJoin v 0 ≫ ·) hT).trans ((Category.assoc _ _ _).symm.trans (hv =≫ T))))
    refine (Category.assoc _ _ _).trans ((congrArg ((joinStd 0 0).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans h)).trans ?_)
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨(joinStd.{u} 0 1).inv ≫ vertexJoin v 1 ≫ q, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((hδ₂ =≫ _).trans (hside 0 h₀))
  · exact (Category.assoc _ _ _).symm.trans ((hδ₁ =≫ _).trans (hside 1 h₁))
  · refine (Category.assoc _ _ _).symm.trans ((hδ₀ =≫ _).trans ?_)
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- **Comparison of a pushout square with a square on the same span.** The comparison arrow between
the last vertices is compatible with the last two sides, and if it is an equivalence, then the
second square is a pushout square too. -/
theorem exists_comparison_of_isPushoutSquare {C : SSet.{u}} [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPushoutSquare s)
    {x a b c c' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {ac' : Edge a c'} {bc' : Edge b c'} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa xb ac' bc') :
    ∃ k : Edge c c', homMk ac ≫ homMk k = homMk ac' ∧ homMk bc ≫ homMk k = homMk bc' ∧
      (IsIso (homMk k) → IsPushoutSquare s') := by
  have hb : hornInSquare ≫ s' = hornInSquare ≫ s := by
    apply horn₂₀.isPushout.hom_ext
    · have e (T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
          horn₂₀.ι₀₁ ≫ hornInSquare ≫ T = arrowSquareHorizontal 0 ≫ T :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) ι₀₁_hornInSquare)
      exact (e s').trans ((h'.left.symm.trans h.left).trans (e s).symm)
    · have e (T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
          horn₂₀.ι₀₂ ≫ hornInSquare ≫ T = arrowSquareVertical 0 ≫ T :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) ι₀₂_hornInSquare)
      exact (e s').trans ((h'.top.symm.trans h.top).trans (e s).symm)
  obtain ⟨q, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram
    (d := hornInSquare ≫ s) (horn20RightConeIsoSquare.hom ≫ s) (horn20RightConeIsoSquare.hom ≫ s')
    (Category.assoc _ _ _).symm ((Category.assoc _ _ _).symm.trans hb) hs
  have hconst (f : (Δ[0] : SSet.{u}) ⟶ (horn 2 (0 : Fin 3) : SSet.{u})) :
      (SSet.const (yonedaEquiv f) : (Δ[0] : SSet.{u}) ⟶ _) = f :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  obtain ⟨t, ht₂, ht₁, ht₀⟩ := exists_triangle_of_joinInterval h₀ h₁
    (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂)) (arrowSquareHorizontal 1)
    (vertexJoin_square _ _ (by
      rw [hconst, Category.assoc, ι₀₂_hornInSquare, (δ_arrowSquareHorizontal 1).1,
        (δ_arrowSquareVertical 0).2])
      ((δ_arrowSquareHorizontal 1).2.trans inr_horn20RightConeIsoSquare.symm))
  obtain ⟨t', ht₂', ht₁', ht₀'⟩ := exists_triangle_of_joinInterval h₀ h₁
    (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁)) (arrowSquareVertical 1)
    (vertexJoin_square _ _ (by
      rw [hconst, Category.assoc, ι₀₁_hornInSquare, (δ_arrowSquareVertical 1).1,
        (δ_arrowSquareHorizontal 0).2])
      ((δ_arrowSquareVertical 1).2.trans inr_horn20RightConeIsoSquare.symm))
  have hac := ht₂'.trans h.bottom.symm
  have hac' := ht₁'.trans h'.bottom.symm
  have hbc := ht₂.trans h.right.symm
  have hbc' := ht₁.trans h'.right.symm
  rw [← ht₀] at ht₀'
  have hface (t : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) :
      C.δ i (yonedaEquiv t) = yonedaEquiv (stdSimplex.δ i ≫ t) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  let k₀ := yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ t)
  have hk₁ : C.δ 1 k₀ = c := by
    have h1 := congrArg (C.δ (0 : Fin 2)) (congrArg yonedaEquiv hbc)
    rw [Equiv.apply_symm_apply, bc.tgt_eq] at h1
    rw [← h1]
    dsimp only [k₀]
    rw [← hface, ← hface]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) (yonedaEquiv t)).symm
  have hk₀ : C.δ 0 k₀ = c' := by
    have h1 := congrArg (C.δ (0 : Fin 2)) (congrArg yonedaEquiv hbc')
    rw [Equiv.apply_symm_apply, bc'.tgt_eq] at h1
    rw [← h1]
    dsimp only [k₀]
    rw [← hface, ← hface]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) (by decide) (yonedaEquiv t)).symm
  let k : Edge c c' := Edge.mk k₀ hk₁ hk₀
  refine ⟨k, ?_, ?_, fun hk ↦ ?_⟩
  · refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (yonedaEquiv t') ?_ ?_ ?_)
    · rw [hface, hac, Equiv.apply_symm_apply]
    · rw [hface, ht₀']
      rfl
    · rw [hface, hac', Equiv.apply_symm_apply]
  · refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (yonedaEquiv t) ?_ ?_ ?_)
    · rw [hface, hbc, Equiv.apply_symm_apply]
    · rw [hface]
      rfl
    · rw [hface, hbc', Equiv.apply_symm_apply]
  · rw [IsPushoutSquare, ← h₁, ← colimitCones_iff_of_apexEquivalence q, h₀]
    · exact hs
    · rw [← ht₀]
      obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hk
      exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq rfl⟩

/-- **Base change of a pushout square.** In a quasicategory in which colimits over the span are
universal, a pushout square `N` receives a Cartesian transformation from another pushout square,
with prescribed value at the last vertex. -/
theorem exists_isPushoutSquare_baseChange {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hColim : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    {N : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hN : IsPushoutSquare N)
    (f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hf : f ≫ arrowEndpoint C 1 =
      simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ N) :
    ∃ β : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint C 1 = N ∧
        simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ β = f ∧
          IsPushoutSquare (β ≫ arrowEndpoint C 0) := by
  obtain ⟨β, hβ, h₁, h₂, h₃⟩ :=
    exists_isCartesianTransformation_isColimitDiagram hU hColim hN f hf
  refine ⟨horn20RightConeIsoSquare.inv ≫ β, fun e ↦ ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hβ _
  · rw [Category.assoc, h₁, Iso.inv_hom_id_assoc]
  · rw [Iso.hom_inv_id_assoc, h₂]
  · rwa [IsPushoutSquare, Category.assoc, Iso.hom_inv_id_assoc]

end

end HigherToposTheory.SaturatedPushoutSquares
