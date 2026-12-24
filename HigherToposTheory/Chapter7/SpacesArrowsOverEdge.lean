module

public import HigherToposTheory.Chapter7.ArrowsOverEdge
public import HigherToposTheory.Chapter7.SpacesSliceFamilies
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.SphereFamilyEvaluation
import all HigherToposTheory.Chapter6.SliceTautologicalArrow
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.SpacesSliceFamilies

/-!
# Strict squares of spaces as arrows over an edge

Let `h : Z₀ ⟶ Z₁` be a map of Kan complexes. A strictly commutative square `p ≫ h = k ≫ g` with
`p : A ⟶ Z₀` and `g : B ⟶ Z₁` gives a morphism `spacesOverMapEdge k w` from `p` to `g` in the
quasicategory `ArrowsOver` of the arrows of `spaces` over the edge `h`.

- `homMk_spaceOverEdge_comp_spacesOverMapEdge` and `homMk_spacesOverMapEdge_comp_spaceOverEdge`: the
  composites with the morphisms `spaceOverEdge z` of the slices over `Z₀` and `Z₁` are given by the
  composites `z ≫ k` and `k ≫ z` of maps.
- `isCocartesianEdge_spacesOverMapEdge_id`: the morphism from `p` to `p ≫ h` is coCartesian over the
  interval.
- `spacesOverMapEdge_map_source`, `spaceOverEdge_map_projection`: the underlying maps of spaces.

The composites are computed with chains of arrows of Kan complexes: such a chain gives a simplex of
the arrow category of `spaces`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The functor from a chain of arrows and a map to the interval. -/
private def evalChain {n : ℕ} (a : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    (c : ComposableArrows (ComposableArrows KanCat.{u} 1) n) : ComposableArrows KanCat.{u} n where
  obj i := (c.obj i).obj (a i)
  map {i j} f := (c.map f).app (a i) ≫ (c.obj j).map
    (homOfLE ((stdSimplex.asOrderHom a).monotone (leOfHom f)))
  map_id i := by
    rw [c.map_id, NatTrans.id_app, Category.id_comp]
    exact (c.obj i).map_id _
  map_comp {i j k} f g := by
    rw [c.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, NatTrans.naturality_assoc,
      ← Functor.map_comp]
    rfl

/-- The map from the nerve of the category of Kan complexes to the ∞-category of spaces. -/
private abbrev strictNerve : nerve.{u, u + 1} KanCat.{u} ⟶ spaces.{u} :=
  ordinaryToSimplicialNerve KanCat.{u}

private def evalChainNerve :
    (Δ[1] : SSet.{u + 1}) ⊗ nerve.{u, u + 1} (ComposableArrows KanCat.{u} 1) ⟶
      nerve.{u, u + 1} KanCat.{u} where
  app n := ↾fun z ↦ evalChain (n := n.unop.len) z.1 z.2
  naturality _ _ _ := rfl

private def arrowNervePrism :
    (Δ[1] : SSet.{u + 1}) ⊗ nerve.{u, u + 1} (ComposableArrows KanCat.{u} 1) ⟶ spaces.{u} :=
  evalChainNerve ≫ strictNerve

/-- A chain of strict arrows of Kan complexes gives a simplex of arrows of `spaces`. -/
@[irreducible]
private def arrowNerve : nerve.{u, u + 1} (ComposableArrows KanCat.{u} 1) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  curry arrowNervePrism

private theorem arrowNerve_arrowEndpoint (i : Fin 2) :
    arrowNerve ≫ arrowEndpoint spaces.{u} i =
      (nerveMap ((evaluation _ _).obj i) :
        nerve.{u, u + 1} (ComposableArrows KanCat.{u} 1) ⟶ nerve.{u, u + 1} KanCat.{u}) ≫
          strictNerve := by
  rw [arrowNerve, LeanFormalizations.Quasicategories.curry_arrowEndpoint, arrowNervePrism,
    ← Category.assoc]
  congr 1
  ext n c
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun j k f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg ((c.map f).app i ≫ ·) ((c.obj k).map_id i)).trans (Category.comp_id _)

/-- The arrows underlying a simplex of the slice, as a map out of a prism. -/
private theorem comp_overcategoryArrow {C : SSet.{u}} {z : C _⦋0⦌} {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) :
    s ≫ overcategoryArrow (SSet.const z) =
      curry ((β_ _ _).hom ≫ coneCollapse n ≫ sliceTotalSimplex s) := by
  apply uncurry_injective
  have h := fatJoinCylinderComparison_coneCollapse.{u} n
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  rw [uncurry_curry, uncurry_overcategoryArrow, sliceTotalSimplex, h]
  simp only [← Category.assoc]
  congr 3

/-! ### Squares -/

/-- The square in the nerve of a category given by a functor. -/
private def squareNerve (G : Fin 2 × Fin 2 ⥤ KanCat.{u}) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve.{u, u + 1} KanCat.{u} where
  app _ := ↾fun z ↦ ((stdSimplex.asOrderHom z.1).monotone.functor.prod'
    (stdSimplex.asOrderHom z.2).monotone.functor) ⋙ G
  naturality _ _ _ := rfl

/-- The square of a morphism of arrows. -/
private def arrowSquare (c : ComposableArrows (ComposableArrows KanCat.{u} 1) 1) :
    Fin 2 × Fin 2 ⥤ KanCat.{u} where
  obj p := (c.obj p.2).obj p.1
  map {p q} f := (c.map f.2).app p.1 ≫ (c.obj q.2).map f.1
  map_id p := by
    rw [CategoryTheory.prod_id, c.map_id, NatTrans.id_app, Category.id_comp]
    exact (c.obj p.2).map_id _
  map_comp f g := by
    rw [CategoryTheory.prod_comp, c.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
      NatTrans.naturality_assoc, ← Functor.map_comp]

private theorem yonedaEquiv_symm_arrowNerve
    (c : (nerve.{u, u + 1} (ComposableArrows KanCat.{u} 1)) _⦋1⦌) :
    SSet.yonedaEquiv.symm (arrowNerve.app (op ⦋1⦌) c) =
      curry (squareNerve (arrowSquare c) ≫ strictNerve) := by
  rw [← SSet.yonedaEquiv_symm_comp, arrowNerve, ← curry_natural_left, arrowNervePrism,
    ← Category.assoc]
  congr 2

private theorem collapse_le {i j i' j' : Fin 2} (h : i ≤ i') (h' : j ≤ j') :
    (if i = 1 then 2 else j.castSucc : Fin 3) ≤ if i' = 1 then 2 else j'.castSucc := by
  revert i j i' j'
  decide

/-- The collapse of the square. -/
private def collapseFunctor : Fin 2 × Fin 2 ⥤ Fin 3 where
  obj p := if p.1 = 1 then 2 else p.2.castSucc
  map f := homOfLE (collapse_le (leOfHom f.1) (leOfHom f.2))

private theorem coneCollapse_nerve (c : (nerve.{u, u + 1} KanCat.{u}) _⦋2⦌) :
    (β_ _ _).hom ≫ coneCollapse 1 ≫ SSet.yonedaEquiv.symm c =
      squareNerve (collapseFunctor ⋙ c) := by
  apply SSet.hom_ext
  intro n
  rfl

private theorem eq_eqToHom_comp {D : Type*} [Category D] {a b : D} {f g : a ⟶ b} (h : f = g) :
    f = eqToHom rfl ≫ g ≫ eqToHom rfl :=
  h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem collapseFunctor_mk₂ {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X) :
    collapseFunctor ⋙ ComposableArrows.mk₂ z g = arrowSquare (ComposableArrows.mk₁
      (ComposableArrows.homMk₁ z (𝟙 X) (by simp) :
        ComposableArrows.mk₁ (z ≫ g) ⟶ ComposableArrows.mk₁ g)) := by
  refine CategoryTheory.Functor.ext (fun ⟨i, j⟩ ↦ by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl) ?_
  rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, f'⟩
  match i, i', j, j', f, f' with
  | 0, 0, 0, 0, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 0, 0, 0, 1, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 0, 0, 1, 1, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 0, 1, 0, 0, _, _ => exact eq_eqToHom_comp (Category.id_comp _).symm
  | 0, 1, 0, 1, _, _ => exact eq_eqToHom_comp rfl
  | 0, 1, 1, 1, _, _ => exact eq_eqToHom_comp (Category.id_comp _).symm
  | 1, 1, 0, 0, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 1, 1, 0, 1, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 1, 1, 1, 1, _, _ => exact eq_eqToHom_comp (Category.comp_id _).symm
  | 1, 0, 0, 0, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 0, 1, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 1, 1, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 1, 0, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 0, 0, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 0, 1, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 1, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)

/-- The strict square of Kan complexes, as the square of a morphism of arrows. -/
private theorem strictKanSquareNerve_eq_squareNerve {P A B S : KanCat.{u}} (p : P ⟶ A) (q : P ⟶ B)
    (f : A ⟶ S) (g : B ⟶ S) (w : p.hom ≫ f.hom = q.hom ≫ g.hom) :
    letI := P.property; letI := A.property; letI := B.property; letI := S.property
    strictKanSquareNerve p.hom q.hom f.hom g.hom w = squareNerve (arrowSquare (ComposableArrows.mk₁
      (ComposableArrows.homMk₁ q f (ObjectProperty.hom_ext _ w) :
        ComposableArrows.mk₁ p ⟶ ComposableArrows.mk₁ g))) ≫ strictNerve := by
  let := P.property; let := A.property; let := B.property; let := S.property
  let G : Fin 2 × Fin 2 ⥤ KanCat.{u} :=
    { obj p := ⟨(p.1, p.2)⟩
      map f := homOfLE (ULift.up_le.2 ⟨leOfHom f.1, leOfHom f.2⟩) :
        Fin 2 × Fin 2 ⥤ SquarePoset.{u} } ⋙
      strictKanDiagram _ (strictSquareDiagram_kanComplex p.hom q.hom f.hom g.hom w)
  have h : strictKanSquareNerve p.hom q.hom f.hom g.hom w = squareNerve G ≫ strictNerve := by
    rw [strictKanSquareNerve_eq]
    rfl
  rw [h]
  congr 2
  refine CategoryTheory.Functor.ext (fun ⟨i, j⟩ ↦ by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl) ?_
  rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨a, a'⟩
  match i, i', j, j', a, a' with
  | 0, 0, 0, 0, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _ rfl)
  | 0, 0, 0, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  | 0, 0, 1, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _ rfl)
  | 0, 1, 0, 0, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  | 0, 1, 0, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _ w)
  | 0, 1, 1, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  | 1, 1, 0, 0, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _ rfl)
  | 1, 1, 0, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  | 1, 1, 1, 1, _, _ => exact eq_eqToHom_comp (ObjectProperty.hom_ext _ rfl)
  | 1, 0, 0, 0, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 0, 1, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 1, 1, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 0, 1, 0, f, _ => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 0, 0, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 0, 1, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)
  | 1, 1, 1, 0, _, f => exact absurd (leOfHom f) (show ¬(1 : Fin 2) ≤ 0 by decide)

/-! ### Chains -/

/-- The simplex of `spaces` given by a chain of maps. -/
@[irreducible]
private def strictChain {n : ℕ} (c : ComposableArrows KanCat.{u} n) : spaces.{u} _⦋n⦌ :=
  strictNerve.app (op ⦋n⦌) c

/-- The simplex of arrows of `spaces` given by a chain of strict arrows. -/
@[irreducible]
private def arrowChain {n : ℕ} (c : ComposableArrows (ComposableArrows KanCat.{u} 1) n) :
    ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋n⦌ :=
  arrowNerve.app (op ⦋n⦌) c

private theorem arrowEndpoint_one_arrowChain {n : ℕ}
    (c : ComposableArrows (ComposableArrows KanCat.{u} 1) n) :
    (arrowEndpoint spaces.{u} 1).app (op ⦋n⦌) (arrowChain c) =
      strictChain (c ⋙ (evaluation (Fin (1 + 1)) KanCat.{u}).obj 1) := by
  unfold arrowChain strictChain
  have h := congrArg (fun f ↦ f.app (op ⦋n⦌)) (arrowNerve_arrowEndpoint.{u} 1)
  exact ConcreteCategory.congr_hom h c

private theorem yonedaEquiv_symm_arrowChain
    (c : ComposableArrows (ComposableArrows KanCat.{u} 1) 1) :
    SSet.yonedaEquiv.symm (arrowChain c) = curry (squareNerve (arrowSquare c) ≫ strictNerve) := by
  unfold arrowChain
  exact yonedaEquiv_symm_arrowNerve c

section

variable {a₀ a₁ a₂ : ComposableArrows KanCat.{u} 1} (φ : a₀ ⟶ a₁) (ψ : a₁ ⟶ a₂)

private theorem δ_two_arrowChain :
    ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).δ 2 (arrowChain (ComposableArrows.mk₂ φ ψ)) =
      arrowChain (ComposableArrows.mk₁ φ) := by
  unfold arrowChain
  exact (SSet.δ_naturality_apply arrowNerve 2 _).symm.trans
    (congrArg (arrowNerve.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq φ ψ))

private theorem δ_zero_arrowChain :
    ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).δ 0 (arrowChain (ComposableArrows.mk₂ φ ψ)) =
      arrowChain (ComposableArrows.mk₁ ψ) := by
  unfold arrowChain
  exact (SSet.δ_naturality_apply arrowNerve 0 _).symm.trans
    (congrArg (arrowNerve.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq φ ψ))

private theorem δ_one_arrowChain :
    ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).δ 1 (arrowChain (ComposableArrows.mk₂ φ ψ)) =
      arrowChain (ComposableArrows.mk₁ (φ ≫ ψ)) := by
  unfold arrowChain
  exact (SSet.δ_naturality_apply arrowNerve 1 _).symm.trans
    (congrArg (arrowNerve.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq φ ψ))

end

private theorem spacesEdgeOfHom_edge {A B : KanCat.{u}} (h : A ⟶ B) :
    (spacesEdgeOfHom h).edge = strictChain (ComposableArrows.mk₁ h) := by
  unfold strictChain
  rfl

private theorem spacesTriangleOfHom_simplex {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X) :
    (spacesTriangleOfHom f g).simplex = strictChain (ComposableArrows.mk₂ f g) := by
  unfold strictChain
  rfl

private theorem yonedaEquiv_symm_strictChain (c : ComposableArrows KanCat.{u} 2) :
    (β_ _ _).hom ≫ coneCollapse 1 ≫ SSet.yonedaEquiv.symm (strictChain c) =
      squareNerve (collapseFunctor ⋙ c) ≫ strictNerve := by
  unfold strictChain
  exact (congrArg (fun k ↦ (β_ _ _).hom ≫ coneCollapse 1 ≫ k)
    (SSet.yonedaEquiv_symm_comp _ _).symm).trans
      (congrArg (· ≫ strictNerve) (coneCollapse_nerve c))

private theorem σ_strictChain {A B : KanCat.{u}} (h : A ⟶ B) (i : Fin 2) :
    spaces.{u}.σ i (strictChain (ComposableArrows.mk₁ h)) =
      strictChain ((nerve.{u, u + 1} KanCat.{u}).σ i (ComposableArrows.mk₁ h)) := by
  unfold strictChain
  exact (SSet.σ_naturality_apply strictNerve i _).symm

/-! ### Strict morphisms over a map -/

section Over

variable {Z₀ Z₁ : KanCat.{u}} (h : Z₀ ⟶ Z₁)

private theorem ArrowsOver.simplex_ext {C : SSet.{u}} {z₀ z₁ : C _⦋0⦌} {e : Edge z₀ z₁} {n : ℕ}
    {v w : (ArrowsOver e) _⦋n⦌}
    (h : (ArrowsOver.toArrow e).app (op ⦋n⦌) v = (ArrowsOver.toArrow e).app (op ⦋n⦌) w)
    (h' : (ArrowsOver.toInterval e).app (op ⦋n⦌) v = (ArrowsOver.toInterval e).app (op ⦋n⦌) w) :
    v = w := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h']

/-- Composition of morphisms over an edge, by a triangle of the arrows and one of the interval. -/
private theorem ArrowsOver.homMk_comp_homMk {C : SSet.{u}} {z₀ z₁ : C _⦋0⦌} {e : Edge z₀ z₁}
    {a b c : (ArrowsOver e) _⦋0⦌} {E₁ : Edge a b} {E₂ : Edge b c} {E₃ : Edge a c}
    (t : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋2⦌) (s : (Δ[1] : SSet.{u}) _⦋2⦌)
    (hts : (arrowEndpoint C 1).app (op ⦋2⦌) t = (SSet.yonedaEquiv.symm e.edge).app (op ⦋2⦌) s)
    (h₁ : (ArrowsOver.toArrow e).app (op ⦋1⦌) E₁.edge = ((ihom (Δ[1] : SSet.{u})).obj C).δ 2 t)
    (h₂ : (ArrowsOver.toArrow e).app (op ⦋1⦌) E₂.edge = ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 t)
    (h₃ : (ArrowsOver.toArrow e).app (op ⦋1⦌) E₃.edge = ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 t)
    (h₁' : (ArrowsOver.toInterval e).app (op ⦋1⦌) E₁.edge = (Δ[1] : SSet.{u}).δ 2 s)
    (h₂' : (ArrowsOver.toInterval e).app (op ⦋1⦌) E₂.edge = (Δ[1] : SSet.{u}).δ 0 s)
    (h₃' : (ArrowsOver.toInterval e).app (op ⦋1⦌) E₃.edge = (Δ[1] : SSet.{u}).δ 1 s) :
    homMk E₁ ≫ homMk E₂ = homMk E₃ := by
  let σ : (Δ[2] : SSet.{u}) ⟶ ArrowsOver e :=
    pullback.lift (SSet.yonedaEquiv.symm t) (SSet.yonedaEquiv.symm s) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hts])
  have hσ : (ArrowsOver.toArrow e).app (op ⦋2⦌) (SSet.yonedaEquiv σ) = t := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hσ' : (ArrowsOver.toInterval e).app (op ⦋2⦌) (SSet.yonedaEquiv σ) = s := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)
  all_goals apply ArrowsOver.simplex_ext
  all_goals rw [SSet.δ_naturality_apply]
  · rw [hσ, h₁]
  · rw [hσ', h₁']
  · rw [hσ, h₂]
  · rw [hσ', h₂']
  · rw [hσ, h₃]
  · rw [hσ', h₃']

/-- The arrows underlying a strict morphism of the slice. -/
private theorem overcategoryArrow_spaceOverEdge {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X)
    {f : A ⟶ X} (w : z ≫ g = f) :
    (overcategoryArrow (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
        (op ⦋1⦌) (spaceOverEdge z g w).edge =
      arrowChain (ComposableArrows.mk₁
        (ComposableArrows.homMk₁ z (𝟙 X) ((congrArg (· ≫ 𝟙 X) w).symm.trans (by simp)) :
          ComposableArrows.mk₁ f ⟶ ComposableArrows.mk₁ g)) := by
  subst w
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.trans ?_ (yonedaEquiv_symm_arrowChain _).symm
  rw [← SSet.yonedaEquiv_symm_comp, comp_overcategoryArrow, sliceTotalSimplex_spaceOverEdge]
  refine congrArg curry ?_
  rw [← collapseFunctor_mk₂, spacesTriangleOfHom_simplex, yonedaEquiv_symm_strictChain]

variable {h} in
/-- The morphism over `h` from `p : A ⟶ Z₀` to `g : B ⟶ Z₁` given by a strictly commutative square
`p ≫ h = k ≫ g`. -/
def spacesOverMapEdge {A B : KanCat.{u}} {p : A ⟶ Z₀} {g : B ⟶ Z₁} (k : A ⟶ B)
    (w : p ≫ h = k ≫ g) :
    Edge ((ArrowsOver.ofSource (spacesEdgeOfHom h)).app (op ⦋0⦌) (spaceOver p))
      ((ArrowsOver.ofTarget (spacesEdgeOfHom h)).app (op ⦋0⦌) (spaceOver g)) :=
  (isSquareWithSides_strictKanSquareNerve p k h g (congrArg (·.hom) w)).overEdge

variable {h}

private theorem toArrow_spacesOverMapEdge {A B : KanCat.{u}} {p : A ⟶ Z₀} {g : B ⟶ Z₁} (k : A ⟶ B)
    (w : p ≫ h = k ≫ g) :
    (ArrowsOver.toArrow _).app (op ⦋1⦌) (spacesOverMapEdge k w).edge =
      arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ k h w :
        ComposableArrows.mk₁ p ⟶ ComposableArrows.mk₁ g)) := by
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.trans ?_ (yonedaEquiv_symm_arrowChain _).symm
  rw [← SSet.yonedaEquiv_symm_comp, spacesOverMapEdge, IsSquareWithSides.yonedaEquiv_symm_overEdge,
    pullback.lift_fst, strictKanSquareNerve_eq_squareNerve]

private theorem toInterval_spacesOverMapEdge {A B : KanCat.{u}} {p : A ⟶ Z₀} {g : B ⟶ Z₁}
    (k : A ⟶ B) (w : p ≫ h = k ≫ g) :
    (ArrowsOver.toInterval _).app (op ⦋1⦌) (spacesOverMapEdge k w).edge =
      SSet.yonedaEquiv (𝟙 _) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, spacesOverMapEdge, IsSquareWithSides.yonedaEquiv_symm_overEdge,
    pullback.lift_snd, Equiv.symm_apply_apply]

private theorem spacesEdgeOfHom_app_σ (h : Z₀ ⟶ Z₁) (i : Fin 2) :
    (SSet.yonedaEquiv.symm (spacesEdgeOfHom h).edge).app (op ⦋2⦌)
      ((Δ[1] : SSet.{u + 1}).σ i (SSet.yonedaEquiv (𝟙 _))) =
        strictChain ((nerve.{u, u + 1} KanCat.{u}).σ i (ComposableArrows.mk₁ h)) := by
  rw [← σ_strictChain, SSet.σ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply, spacesEdgeOfHom_edge]

private theorem toArrow_ofSource_spaceOverEdge {A B : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ Z₀)
    {f : A ⟶ Z₀} (w : z ≫ g = f) :
    (ArrowsOver.toArrow _).app (op ⦋1⦌)
        ((spaceOverEdge z g w).map (ArrowsOver.ofSource (spacesEdgeOfHom h))).edge =
      arrowChain (ComposableArrows.mk₁
        (ComposableArrows.homMk₁ z (𝟙 Z₀) ((congrArg (· ≫ 𝟙 Z₀) w).symm.trans (by simp)) :
          ComposableArrows.mk₁ f ⟶ ComposableArrows.mk₁ g)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ArrowsOver.ofSource_toArrow (spacesEdgeOfHom h)) (op ⦋1⦌)) _).trans
      (overcategoryArrow_spaceOverEdge z g w)

private theorem toArrow_ofTarget_spaceOverEdge {A B : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ Z₁)
    {f : A ⟶ Z₁} (w : z ≫ g = f) :
    (ArrowsOver.toArrow _).app (op ⦋1⦌)
        ((spaceOverEdge z g w).map (ArrowsOver.ofTarget (spacesEdgeOfHom h))).edge =
      arrowChain (ComposableArrows.mk₁
        (ComposableArrows.homMk₁ z (𝟙 Z₁) ((congrArg (· ≫ 𝟙 Z₁) w).symm.trans (by simp)) :
          ComposableArrows.mk₁ f ⟶ ComposableArrows.mk₁ g)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ArrowsOver.ofTarget_toArrow (spacesEdgeOfHom h)) (op ⦋1⦌)) _).trans
      (overcategoryArrow_spaceOverEdge z g w)

/-- Composition of a strict morphism over `Z₀` with a strict square. -/
theorem homMk_spaceOverEdge_comp_spacesOverMapEdge {A A' B : KanCat.{u}} {p : A ⟶ Z₀} {p' : A' ⟶ Z₀}
    {g : B ⟶ Z₁} (z : A' ⟶ A) (w' : z ≫ p = p') (k : A ⟶ B) (w : p ≫ h = k ≫ g) (k' : A' ⟶ B)
    (hk : z ≫ k = k') :
    homMk ((spaceOverEdge z p w').map (ArrowsOver.ofSource (spacesEdgeOfHom h))) ≫
        homMk (spacesOverMapEdge k w) =
      homMk (spacesOverMapEdge (p := p') (g := g) k' (by
        rw [← w', ← hk, Category.assoc, Category.assoc, w])) := by
  subst hk
  let φ₁ : ComposableArrows.mk₁ p' ⟶ ComposableArrows.mk₁ p :=
    ComposableArrows.homMk₁ z (𝟙 Z₀) ((congrArg (· ≫ 𝟙 Z₀) w').symm.trans (by simp))
  let φ₂ : ComposableArrows.mk₁ p ⟶ ComposableArrows.mk₁ g := ComposableArrows.homMk₁ k h w
  refine ArrowsOver.homMk_comp_homMk (arrowChain (ComposableArrows.mk₂ φ₁ φ₂))
    ((Δ[1] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 _))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [spacesEdgeOfHom_app_σ, arrowEndpoint_one_arrowChain]
    refine congrArg strictChain ?_
    exact ComposableArrows.ext₂ rfl rfl rfl (eq_eqToHom_comp rfl) (eq_eqToHom_comp rfl)
  · rw [δ_two_arrowChain]
    exact toArrow_ofSource_spaceOverEdge z p w'
  · rw [δ_zero_arrowChain]
    exact toArrow_spacesOverMapEdge k w
  · rw [δ_one_arrowChain, toArrow_spacesOverMapEdge]
    refine congrArg arrowChain (congrArg ComposableArrows.mk₁ (ComposableArrows.hom_ext₁ rfl ?_))
    exact (Category.id_comp h).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ArrowsOver.ofSource_toInterval (spacesEdgeOfHom h)) (op ⦋1⦌)) _).trans ?_
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · rw [toInterval_spacesOverMapEdge]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · rw [toInterval_spacesOverMapEdge]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl

/-- Composition of a strict square with a strict morphism over `Z₁`. -/
theorem homMk_spacesOverMapEdge_comp_spaceOverEdge {A B B' : KanCat.{u}} {p : A ⟶ Z₀} {g : B ⟶ Z₁}
    {g' : B' ⟶ Z₁} (k : A ⟶ B) (w : p ≫ h = k ≫ g) (z : B ⟶ B') (w' : z ≫ g' = g) (k' : A ⟶ B')
    (hk : k ≫ z = k') :
    homMk (spacesOverMapEdge k w) ≫
        homMk ((spaceOverEdge z g' w').map (ArrowsOver.ofTarget (spacesEdgeOfHom h))) =
      homMk (spacesOverMapEdge (p := p) (g := g') k' (by
        rw [← hk, Category.assoc, w', w])) := by
  subst hk
  let φ₁ : ComposableArrows.mk₁ p ⟶ ComposableArrows.mk₁ g := ComposableArrows.homMk₁ k h w
  let φ₂ : ComposableArrows.mk₁ g ⟶ ComposableArrows.mk₁ g' :=
    ComposableArrows.homMk₁ z (𝟙 Z₁) ((congrArg (· ≫ 𝟙 Z₁) w').symm.trans (by simp))
  refine ArrowsOver.homMk_comp_homMk (arrowChain (ComposableArrows.mk₂ φ₁ φ₂))
    ((Δ[1] : SSet.{u + 1}).σ 1 (SSet.yonedaEquiv (𝟙 _))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [spacesEdgeOfHom_app_σ, arrowEndpoint_one_arrowChain]
    refine congrArg strictChain ?_
    exact ComposableArrows.ext₂ rfl rfl rfl (eq_eqToHom_comp rfl) (eq_eqToHom_comp rfl)
  · rw [δ_two_arrowChain]
    exact toArrow_spacesOverMapEdge k w
  · rw [δ_zero_arrowChain]
    exact toArrow_ofTarget_spaceOverEdge z g' w'
  · rw [δ_one_arrowChain, toArrow_spacesOverMapEdge]
    refine congrArg arrowChain (congrArg ComposableArrows.mk₁ (ComposableArrows.hom_ext₁ rfl ?_))
    exact (Category.comp_id h).symm
  · rw [toInterval_spacesOverMapEdge]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ArrowsOver.ofTarget_toInterval (spacesEdgeOfHom h)) (op ⦋1⦌)) _).trans ?_
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · rw [toInterval_spacesOverMapEdge]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl

/-- The source of the morphism given by a strict square. -/
theorem spacesOverMapEdge_map_source {A B : KanCat.{u}} {p : A ⟶ Z₀} {g : B ⟶ Z₁} (k : A ⟶ B)
    (w : p ≫ h = k ≫ g) :
    ((spacesOverMapEdge k w).map (ArrowsOver.source _)).edge = (spacesEdgeOfHom k).edge :=
  IsSquareWithSides.overEdge_map_source _

/-- The edge of an identity map is degenerate. -/
theorem spacesEdgeOfHom_id (X : KanCat.{u}) :
    spacesEdgeOfHom (𝟙 X) = Edge.id (spaces.ofKan X) := by
  apply Edge.ext
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ = spaces.{u}.σ 0 (spaces.ofKan X)
  have h₀ : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      spaces.ofKan X := spaces.vertexEquiv.injective rfl
  rw [← nerve.σ₀_mk₀_eq, ← h₀]
  exact SSet.σ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _

/-- Composition with `h`, as a coCartesian morphism over `h`. -/
theorem isCocartesianEdge_spacesOverMapEdge_id {A : KanCat.{u}} {p : A ⟶ Z₀} {g : A ⟶ Z₁}
    (w : p ≫ h = 𝟙 A ≫ g) :
    IsCocartesianEdge (ArrowsOver.toInterval _)
      (SSet.yonedaEquiv.symm (spacesOverMapEdge (𝟙 A) w).edge) := by
  refine isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _
    (isCocartesianEdge_arrowTarget_of_source_const _ (spaces.ofKan A) ?_)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  refine (congrArg SSet.yonedaEquiv.symm ((spacesOverMapEdge_map_source (𝟙 A) w).trans
    (congrArg Edge.edge (spacesEdgeOfHom_id A)))).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-- The map of spaces underlying a strict morphism of the slice. -/
theorem spaceOverEdge_map_projection {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X) {f : A ⟶ X}
    (w : z ≫ g = f) :
    ((spaceOverEdge z g w).map (simplicialOvercategoryProjection _)).edge =
      (spacesEdgeOfHom z).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← δ_last_comp_sliceTotalSimplex,
    sliceTotalSimplex_spaceOverEdge]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
    (congrArg SSet.yonedaEquiv.symm (spacesTriangleOfHom z g).d₂)

end Over

end

end HigherToposTheory
