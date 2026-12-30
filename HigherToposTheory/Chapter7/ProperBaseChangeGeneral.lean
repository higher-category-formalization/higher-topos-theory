module

public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.ProperTopologicalMaps

import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.LocallyCompactLocales
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
import HigherToposTheory.Chapter7.ToposSquareCoherence
import all HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Nonabelian Proper Base Change for Arbitrary Continuous Base Maps (HTT Corollary 7.3.1.18)

Unconditional formalization of
[HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774)
(Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed p. 756, PDF p. 774):

> Let
> ```
>   X' --q'--> X
>   |p'        |p
>   Y' --q---> Y
> ```
> be a pullback diagram of locally compact Hausdorff spaces and suppose that `p` is proper. Then the
> associated diagram
> ```
>   Shv(X') --q'_*--> Shv(X)
>     |p'_*             |p_*
>   Shv(Y') --q_*---> Shv(Y)
> ```
> is left adjointable.

## Structure of the Proof

The proof follows Lurie's printed argument directly, and requires no separation or local
compactness hypotheses on `Y` or `Y'` (only that `X` be completely regular / `T35Space`, which
holds for every locally compact Hausdorff space via `t35Space_of_locallyCompact_t2`):

1. **Strict `rTop` pasting and proper-base-change helpers**:
   - Strict `3 × 2` horizontal pasting rectangles in `RTopStrict.{u}`, square transpose along
     `(β_ Δ[1] Δ[1]).hom`, horizontal pullback cancellation, and vertical pullback pasting via
     `isPullbackSquare_left_iff_outer_of_right` and `isPullbackSquare_swap`.
   - Any pullback `rTopSquare` whose right vertical edge is a proper geometric morphism is left
     adjointable in `rTop.{u}` (by padding on the right with identities to form a Cartesian
     rectangle), and `ToposSquareCoherence.toposSquareIso_of_ordinary` transfers left adjointability
     to `IsLeftAdjointableSquare (strictSquareIso w)`.
2. **Pullback of sheaf ∞-topoi in `rTop.{u}`**
   (`exists_isPullbackSquare_sheafDirectImage_of_t35Space_small`,
   `exists_isPullbackSquare_sheafDirectImage_small`):
   - Embed a `u`-small copy of `X` into its Stone–Čech compactification
     `K = ULift (StoneCech (Shrink X))`, yielding closed embeddings `i : X ↪ K × Y`
     (`ProperTopologicalMaps.isClosedEmbedding_prodMk_of_isProperMap`) and `i' : X' ↪ K × Y'` with
     `range i' = (id × q)⁻¹ (range i)`.
   - By HTT Proposition 7.3.1.11 (`LocallyCompactProductToposPullback.isPullbackSquare_of_locallyCompactProduct_sides`)
     and horizontal pullback cancellation, `Shv(K × Y') → Shv(K × Y), Shv(Y') → Shv(Y)` is a
     pullback square in `rTop.{u}`.
   - By HTT Corollary 7.3.2.10 (`ClosedSubspaceClosedComplement.categoricalEquivalences_lift_sheafDirectImage`),
     `ClosedSubtoposPullback.closedSubtopos_sheafPullback_openSubterminal`, and HTT Proposition
     7.3.2.12 (`ClosedSubtoposFiberProduct.isPullbackSquare_of_closedSubtopos_sides`), the upper
     square `Shv(X') → Shv(X), Shv(K × Y') → Shv(K × Y)` is a pullback square in `rTop.{u}`.
   - Vertical pasting yields that `Shv(X') → Shv(X), Shv(Y') → Shv(Y)` is a pullback square in
     `rTop.{u}`.
3. **HTT Corollary 7.3.1.18**:
   - Combining the `rTop` pullback square with HTT Theorem 7.3.1.16
     (`ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small`)
     yields unconditional left adjointability for arbitrary continuous base maps `q : C(Y', Y)`:
     - `isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small`,
     - `isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small`,
     - `isLeftAdjointableSquare_sheafDirectImage_properBaseChange_small`,
     - `isLeftAdjointableSquare_sheafDirectImage_of_isPullback_small`,
     - `isLeftAdjointableSquare_sheafDirectImage_properBaseChange`,
     - `isLeftAdjointableSquare_sheafDirectImage_of_isPullback`,
     - `isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed`,
     - `isLeftAdjointableSquare_sheafDirectImage_pullbackSubtype`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CellLikePullback
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.LocallyCompactProductToposPullback
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.ToposSquareCoherence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ProperBaseChangeGeneral

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Strict `rTop` Square Transpose, Rectangles, Pasting, and Ordinary Mate -/

section RTopStrictRectangles

/-- The `3 × 2` poset indexing a horizontal pasting of two squares. -/
private abbrev HorizRectPoset : Type (u + 2) := ULift.{u + 2} (Fin 3 × Fin 2)

private def horizPt (a : Fin 3) (b : Fin 2) : HorizRectPoset.{u} := ULift.up (a, b)

private def horizHom {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    horizPt.{u} a₁ b₁ ⟶ horizPt.{u} a₂ b₂ :=
  homOfLE (show (a₁, b₁) ≤ (a₂, b₂) from ⟨ha, hb⟩)

private def horizRectShapeMap :
    (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ nerve HorizRectPoset.{u} where
  app _ := ↾fun p ↦
    { obj := fun t ↦ horizPt (stdSimplex.asOrderHom p.1 t) (stdSimplex.asOrderHom p.2 t)
      map := fun {_ _} h ↦ horizHom
        ((stdSimplex.asOrderHom p.1).monotone (leOfHom h))
        ((stdSimplex.asOrderHom p.2).monotone (leOfHom h))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def horizFaceFunctor (k : Fin 3) : SquarePoset.{u + 2} ⥤ HorizRectPoset.{u} where
  obj p := horizPt ((SimplexCategory.δ k).toOrderHom p.down.1) p.down.2
  map h := horizHom ((SimplexCategory.δ k).toOrderHom.monotone (leOfHom h).1) (leOfHom h).2

private theorem horizFace_shapeMap (k : Fin 3) :
    (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ horizRectShapeMap.{u} =
      squareIsoNerve.{u + 2}.hom ≫ nerveMap (horizFaceFunctor.{u} k) := by
  apply NatTrans.ext; funext ⟨n⟩; apply ConcreteCategory.hom_ext; intro p
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def squarePosetSwap : SquarePoset.{u + 2} ⥤ SquarePoset.{u + 2} where
  obj p := ULift.up (p.down.2, p.down.1)
  map {p q} h := homOfLE (show (p.down.2, p.down.1) ≤ (q.down.2, q.down.1) from
    ⟨(leOfHom h).2, (leOfHom h).1⟩)

private theorem braiding_squareIsoNerve :
    (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ squareIsoNerve.{u + 2}.hom =
      squareIsoNerve.{u + 2}.hom ≫ nerveMap squarePosetSwap.{u} := by
  apply NatTrans.ext; funext ⟨n⟩; apply ConcreteCategory.hom_ext; intro p
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem nerveMap_comp_eq {C₁ C₂ C₃ : Type (u + 2)}
    [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext n c; rfl

private abbrev sqPt (a b : Fin 2) : SquarePoset.{u + 2} := ULift.up (a, b)

private def sqHom {a₁ a₂ b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    sqPt.{u} a₁ b₁ ⟶ sqPt.{u} a₂ b₂ :=
  homOfLE (show (a₁, b₁) ≤ (a₂, b₂) from ⟨ha, hb⟩)

private theorem commSquareDiagram_ext {C : Type*} [Category* C]
    {F G : SquarePoset.{u + 2} ⥤ C}
    (h00 : F.obj (sqPt 0 0) = G.obj (sqPt 0 0))
    (h10 : F.obj (sqPt 1 0) = G.obj (sqPt 1 0))
    (h01 : F.obj (sqPt 0 1) = G.obj (sqPt 0 1))
    (h11 : F.obj (sqPt 1 1) = G.obj (sqPt 1 1))
    (htop : F.map (sqHom (by decide : (0 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 0)) =
      eqToHom h00 ≫ G.map (sqHom (by decide) (by decide)) ≫ eqToHom h10.symm)
    (hleft : F.map (sqHom (by decide : (0 : Fin 2) ≤ 0) (by decide : (0 : Fin 2) ≤ 1)) =
      eqToHom h00 ≫ G.map (sqHom (by decide) (by decide)) ≫ eqToHom h01.symm)
    (hright : F.map (sqHom (by decide : (1 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 1)) =
      eqToHom h10 ≫ G.map (sqHom (by decide) (by decide)) ≫ eqToHom h11.symm)
    (hbot : F.map (sqHom (by decide : (0 : Fin 2) ≤ 1) (by decide : (1 : Fin 2) ≤ 1)) =
      eqToHom h01 ≫ G.map (sqHom (by decide) (by decide)) ≫ eqToHom h11.symm) :
    F = G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> assumption
  · rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩ f
    have ha : a₁ ≤ a₂ := (leOfHom f).1
    have hb : b₁ ≤ b₂ := (leOfHom f).2
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
    · have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp
    · exact hleft
    · exact htop
    · have hf : f = sqHom (by decide : (0 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 0) ≫
          sqHom (by decide : (1 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 1) :=
        Subsingleton.elim _ _
      rw [hf, F.map_comp, G.map_comp, htop, hright]
      simp [Category.assoc]
    · exact absurd hb (by decide)
    · have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp
    · exact absurd hb (by decide)
    · exact hbot
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    · have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp
    · exact hright
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    · exact absurd hb (by decide)
    · have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp

/-- Transposing a strict `rTopSquare` along `(β_ Δ[1] Δ[1]).hom` swaps top/left and right/bottom. -/
private theorem rTopSquare_swap {A B C D : RTopStrict.{u}}
    {top : A.val.1 ⟶ B.val.1} {left : A.val.1 ⟶ C.val.1}
    {right : B.val.1 ⟶ D.val.1} {bot : C.val.1 ⟶ D.val.1}
    (htop : IsGeometricMorphism top) (hleft : IsGeometricMorphism left)
    (hright : IsGeometricMorphism right) (hbot : IsGeometricMorphism bot)
    (w : top ≫ right = left ≫ bot) :
    (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ rTopSquare htop hleft hright hbot w =
      rTopSquare hleft htop hbot hright w.symm := by
  let F := commSquareDiagram (RTopStrict.hom htop) (RTopStrict.hom hleft)
    (RTopStrict.hom hright) (RTopStrict.hom hbot)
    (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
  let G := commSquareDiagram (RTopStrict.hom hleft) (RTopStrict.hom htop)
    (RTopStrict.hom hbot) (RTopStrict.hom hright)
    (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
  have hF : squarePosetSwap.{u} ⋙ F = G := by
    refine commSquareDiagram_ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
    · simp only [F, G, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (commSquareDiagram_map₂ _ _ _ _ _ _).trans (commSquareDiagram_map₁ _ _ _ _ _ _).symm
    · simp only [F, G, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (commSquareDiagram_map₁ _ _ _ _ _ _).trans (commSquareDiagram_map₂ _ _ _ _ _ _).symm
    · simp only [F, G, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (commSquareDiagram_map₄ _ _ _ _ _ _).trans (commSquareDiagram_map₃ _ _ _ _ _ _).symm
    · simp only [F, G, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (commSquareDiagram_map₃ _ _ _ _ _ _).trans (commSquareDiagram_map₄ _ _ _ _ _ _).symm
  change (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      (squareIsoNerve.hom ≫ nerveMap F ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
        rTopNerveIso.hom =
      (squareIsoNerve.hom ≫ nerveMap G ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
        rTopNerveIso.hom
  calc (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        (squareIsoNerve.hom ≫ nerveMap F ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
          rTopNerveIso.hom
      = (((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ squareIsoNerve.hom) ≫ nerveMap F ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        simp only [Category.assoc]
    _ = (squareIsoNerve.hom ≫ (nerveMap squarePosetSwap.{u} ≫ nerveMap F) ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        rw [braiding_squareIsoNerve]; simp only [Category.assoc]
    _ = (squareIsoNerve.hom ≫ nerveMap (squarePosetSwap.{u} ⋙ F) ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        rw [nerveMap_comp_eq]
    _ = (squareIsoNerve.hom ≫ nerveMap G ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        rw [hF]

private def horizRectObj {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (a : Fin 3) (b : Fin 2) : RTopStrict.{u} :=
  match a, b with
  | 0, 0 => A00
  | 1, 0 => A10
  | 2, 0 => A20
  | 0, 1 => A01
  | 1, 1 => A11
  | 2, 1 => A21

private def horizEdge {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20) (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    {a₁ a₂ : Fin 3} (b : Fin 2) (ha : a₁ ≤ a₂) :
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a₁ b ⟶
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a₂ b :=
  match a₁, a₂, b with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 𝟙 A00
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => t0
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => t0 ≫ t1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 𝟙 A10
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => t1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 𝟙 A20
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 𝟙 A01
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => b0
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => b0 ≫ b1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 𝟙 A11
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => b1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 𝟙 A21
  | ⟨1, _⟩, ⟨0, _⟩, _ => False.elim (by exact Nat.not_succ_le_zero 0 ha)
  | ⟨2, _⟩, ⟨0, _⟩, _ => False.elim (by exact Nat.not_succ_le_zero 1 ha)
  | ⟨2, _⟩, ⟨1, _⟩, _ => False.elim (by exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ha))

private def vertEdge {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    (a : Fin 3) {b₁ b₂ : Fin 2} (hb : b₁ ≤ b₂) :
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a b₁ ⟶
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a b₂ :=
  match a, b₁, b₂ with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 𝟙 A00
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => v0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 𝟙 A01
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 𝟙 A10
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => v1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 𝟙 A11
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 𝟙 A20
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => v2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 𝟙 A21
  | _, ⟨1, _⟩, ⟨0, _⟩ => False.elim (by exact Nat.not_succ_le_zero 0 hb)
  | ⟨_ + 3, h⟩, _, _ => False.elim (by omega)
  | _, ⟨_ + 2, h⟩, _ => False.elim (by omega)
  | _, _, ⟨_ + 2, h⟩ => False.elim (by omega)

private theorem horizEdge_comp {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20) (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    {a₁ a₂ a₃ : Fin 3} (b : Fin 2) (ha₁ : a₁ ≤ a₂) (ha₂ : a₂ ≤ a₃) :
    horizEdge t0 t1 b0 b1 b (ha₁.trans ha₂) =
      horizEdge t0 t1 b0 b1 b ha₁ ≫ horizEdge t0 t1 b0 b1 b ha₂ := by
  fin_cases b <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
    first
    | exact absurd ha₁ (by decide)
    | exact absurd ha₂ (by decide)
    | exact (Category.id_comp _).symm
    | exact (Category.comp_id _).symm
    | rfl

private theorem vertEdge_comp {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    (a : Fin 3) {b₁ b₂ b₃ : Fin 2} (hb₁ : b₁ ≤ b₂) (hb₂ : b₂ ≤ b₃) :
    vertEdge (A00 := A00) (A10 := A10) (A20 := A20) (A01 := A01) (A11 := A11) (A21 := A21)
        v0 v1 v2 a (hb₁.trans hb₂) =
      vertEdge (A00 := A00) (A10 := A10) (A20 := A20) (A01 := A01) (A11 := A11) (A21 := A21)
        v0 v1 v2 a hb₁ ≫
      vertEdge (A00 := A00) (A10 := A10) (A20 := A20) (A01 := A01) (A11 := A11) (A21 := A21)
        v0 v1 v2 a hb₂ := by
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
    first
    | exact absurd hb₁ (by decide)
    | exact absurd hb₂ (by decide)
    | exact (Category.id_comp _).symm
    | exact (Category.comp_id _).symm

private theorem horiz_vert_comm {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20) (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1)
    {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    horizEdge t0 t1 b0 b1 b₁ ha ≫ vertEdge v0 v1 v2 a₂ hb =
      vertEdge v0 v1 v2 a₁ hb ≫ horizEdge t0 t1 b0 b1 b₂ ha := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    first
    | exact absurd ha (by decide)
    | exact absurd hb (by decide)
    | exact (Category.comp_id _).trans (Category.id_comp _).symm
    | exact (Category.id_comp _).trans (Category.comp_id _).symm
    | exact wL
    | exact wR
    | exact (Category.assoc _ _ _).trans
        ((congrArg (t0 ≫ ·) wR).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ b1) wL).trans (Category.assoc _ _ _))))

private def horizRectMap {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20)
    (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a₁ b₁ ⟶
    horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
      (A01 := A01) (A11 := A11) (A21 := A21) a₂ b₂ :=
  horizEdge t0 t1 b0 b1 b₁ ha ≫ vertEdge v0 v1 v2 a₂ hb

private theorem horizRectMap_comp {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20)
    (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1)
    {a₁ a₂ a₃ : Fin 3} {b₁ b₂ b₃ : Fin 2}
    (ha₁ : a₁ ≤ a₂) (hb₁ : b₁ ≤ b₂) (ha₂ : a₂ ≤ a₃) (hb₂ : b₂ ≤ b₃) :
    horizRectMap t0 t1 b0 b1 v0 v1 v2 (ha₁.trans ha₂) (hb₁.trans hb₂) =
      horizRectMap t0 t1 b0 b1 v0 v1 v2 ha₁ hb₁ ≫
        horizRectMap t0 t1 b0 b1 v0 v1 v2 ha₂ hb₂ := by
  dsimp only [horizRectMap]
  rw [horizEdge_comp t0 t1 b0 b1 b₁ ha₁ ha₂,
    vertEdge_comp v0 v1 v2 a₃ hb₁ hb₂,
    Category.assoc, ← Category.assoc (horizEdge t0 t1 b0 b1 b₁ ha₂),
    horiz_vert_comm t0 t1 b0 b1 v0 v1 v2 wL wR ha₂ hb₁,
    Category.assoc, Category.assoc]

/-- A strict `3 × 2` horizontal pasting diagram in `RTopStrict.{u}` as a functor
`HorizRectPoset.{u} ⥤ RTopStrict.{u}`. -/
private def horizRectFunctor {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    (t0 : A00 ⟶ A10) (t1 : A10 ⟶ A20)
    (b0 : A01 ⟶ A11) (b1 : A11 ⟶ A21)
    (v0 : A00 ⟶ A01) (v1 : A10 ⟶ A11) (v2 : A20 ⟶ A21)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1) :
    HorizRectPoset.{u} ⥤ RTopStrict.{u} where
  obj p := horizRectObj (A00 := A00) (A10 := A10) (A20 := A20)
    (A01 := A01) (A11 := A11) (A21 := A21) p.down.1 p.down.2
  map h := horizRectMap t0 t1 b0 b1 v0 v1 v2 (leOfHom h).1 (leOfHom h).2
  map_id := by
    rintro ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> exact Category.id_comp _
  map_comp h₁ h₂ :=
    horizRectMap_comp t0 t1 b0 b1 v0 v1 v2 wL wR
      (leOfHom h₁).1 (leOfHom h₁).2 (leOfHom h₂).1 (leOfHom h₂).2

/-- A strict `3 × 2` horizontal pasting rectangle in `rTop.{u}`. -/
private def rTopHorizRect {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1) :
    (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  (horizRectShapeMap.{u} ≫
    nerveMap (horizRectFunctor (RTopStrict.hom ht0) (RTopStrict.hom ht1)
      (RTopStrict.hom hb0) (RTopStrict.hom hb1)
      (RTopStrict.hom hv0) (RTopStrict.hom hv1) (RTopStrict.hom hv2)
      (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wL])
      (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wR])) ≫
    ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom

private theorem rTopHorizRect_face {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1)
    (k : Fin 3) {G : SquarePoset.{u + 2} ⥤ RTopStrict.{u}}
    (hG : horizFaceFunctor.{u} k ⋙
      horizRectFunctor (RTopStrict.hom ht0) (RTopStrict.hom ht1)
        (RTopStrict.hom hb0) (RTopStrict.hom hb1)
        (RTopStrict.hom hv0) (RTopStrict.hom hv1) (RTopStrict.hom hv2)
        (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wL])
        (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wR]) = G) :
    (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫
        rTopHorizRect ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR =
      (squareIsoNerve.hom ≫ nerveMap G ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
        rTopNerveIso.hom := by
  let H := horizRectFunctor (RTopStrict.hom ht0) (RTopStrict.hom ht1)
    (RTopStrict.hom hb0) (RTopStrict.hom hb1)
    (RTopStrict.hom hv0) (RTopStrict.hom hv1) (RTopStrict.hom hv2)
    (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wL])
    (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [wR])
  change (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (horizRectShapeMap.{u} ≫ nerveMap H ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
        rTopNerveIso.hom = _
  calc (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫
        (horizRectShapeMap.{u} ≫ nerveMap H ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
          rTopNerveIso.hom
      = (((stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ horizRectShapeMap.{u}) ≫
          nerveMap H ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        simp only [Category.assoc]
    _ = (squareIsoNerve.hom ≫ (nerveMap (horizFaceFunctor.{u} k) ≫ nerveMap H) ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        rw [horizFace_shapeMap k]; simp only [Category.assoc]
    _ = (squareIsoNerve.hom ≫ nerveMap (horizFaceFunctor.{u} k ⋙ H) ≫
          ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom := by
        rw [nerveMap_comp_eq]
    _ = (squareIsoNerve.hom ≫ nerveMap G ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
          rTopNerveIso.hom := by
        rw [hG]

private theorem rTopHorizRect_left {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1) :
    leftSquareInclusion ≫ rTopHorizRect ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR =
      rTopSquare ht0 hv0 hv1 hb0 wL := by
  refine rTopHorizRect_face ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR 2 ?_
  refine commSquareDiagram_ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans (commSquareDiagram_map₁ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₂ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₃ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans (commSquareDiagram_map₄ _ _ _ _ _ _).symm

private theorem rTopHorizRect_right {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1) :
    rightSquareInclusion ≫ rTopHorizRect ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR =
      rTopSquare ht1 hv1 hv2 hb1 wR := by
  refine rTopHorizRect_face ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR 0 ?_
  refine commSquareDiagram_ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans (commSquareDiagram_map₁ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₂ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₃ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans (commSquareDiagram_map₄ _ _ _ _ _ _).symm

private theorem rTopHorizRect_outer {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1) :
    outerSquareInclusion ≫ rTopHorizRect ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR =
      rTopSquare (CellLikePullback.isGeometricMorphism_comp ht0 ht1) hv0 hv2
        (CellLikePullback.isGeometricMorphism_comp hb0 hb1)
        (by rw [Category.assoc, wR, ← Category.assoc, wL, Category.assoc]) := by
  refine rTopHorizRect_face ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR 1 ?_
  refine commSquareDiagram_ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans
      ((RTopStrict.hom_comp ht0 ht1).trans (commSquareDiagram_map₁ _ _ _ _ _ _).symm)
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₂ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (commSquareDiagram_map₃ _ _ _ _ _ _).symm
  · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans
      ((RTopStrict.hom_comp hb0 hb1).trans (commSquareDiagram_map₄ _ _ _ _ _ _).symm)

/-- Horizontal pullback cancellation for strict `rTopSquare`s: if the right square and the outer
rectangle are pullbacks in `rTop.{u}`, then the left square is a pullback in `rTop.{u}`. -/
private theorem isPullbackSquare_rTopSquare_of_horiz_cancel
    {A00 A10 A20 A01 A11 A21 : RTopStrict.{u}}
    {t0 : A00.val.1 ⟶ A10.val.1} {t1 : A10.val.1 ⟶ A20.val.1}
    {b0 : A01.val.1 ⟶ A11.val.1} {b1 : A11.val.1 ⟶ A21.val.1}
    {v0 : A00.val.1 ⟶ A01.val.1} {v1 : A10.val.1 ⟶ A11.val.1} {v2 : A20.val.1 ⟶ A21.val.1}
    (ht0 : IsGeometricMorphism t0) (ht1 : IsGeometricMorphism t1)
    (hb0 : IsGeometricMorphism b0) (hb1 : IsGeometricMorphism b1)
    (hv0 : IsGeometricMorphism v0) (hv1 : IsGeometricMorphism v1) (hv2 : IsGeometricMorphism v2)
    (wL : t0 ≫ v1 = v0 ≫ b0) (wR : t1 ≫ v2 = v1 ≫ b1)
    (hRight : IsPullbackSquare (rTopSquare ht1 hv1 hv2 hb1 wR))
    (hOuter : IsPullbackSquare (rTopSquare (CellLikePullback.isGeometricMorphism_comp ht0 ht1)
      hv0 hv2 (CellLikePullback.isGeometricMorphism_comp hb0 hb1)
      (by rw [Category.assoc, wR, ← Category.assoc, wL, Category.assoc]))) :
    IsPullbackSquare (rTopSquare ht0 hv0 hv1 hb0 wL) := by
  let R := rTopHorizRect ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR
  have hL := rTopHorizRect_left ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR
  have hR := rTopHorizRect_right ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR
  have hO := rTopHorizRect_outer ht0 ht1 hb0 hb1 hv0 hv1 hv2 wL wR
  rw [← hL]
  exact (isPullbackSquare_left_iff_outer_of_right R (hR.symm ▸ hRight)).2 (hO.symm ▸ hOuter)

/-- Vertical pullback pasting for strict `rTopSquare`s: if the top square and the bottom square are
pullbacks in `rTop.{u}`, then their vertical composite is a pullback in `rTop.{u}`. -/
private theorem isPullbackSquare_rTopSquare_of_vert_paste
    {A00 A10 A01 A11 A02 A12 : RTopStrict.{u}}
    {h0 : A00.val.1 ⟶ A10.val.1} {h1 : A01.val.1 ⟶ A11.val.1} {h2 : A02.val.1 ⟶ A12.val.1}
    {l0 : A00.val.1 ⟶ A01.val.1} {l1 : A01.val.1 ⟶ A02.val.1}
    {r0 : A10.val.1 ⟶ A11.val.1} {r1 : A11.val.1 ⟶ A12.val.1}
    (hh0 : IsGeometricMorphism h0) (hh1 : IsGeometricMorphism h1) (hh2 : IsGeometricMorphism h2)
    (hl0 : IsGeometricMorphism l0) (hl1 : IsGeometricMorphism l1)
    (hr0 : IsGeometricMorphism r0) (hr1 : IsGeometricMorphism r1)
    (wT : h0 ≫ r0 = l0 ≫ h1) (wB : h1 ≫ r1 = l1 ≫ h2)
    (hTop : IsPullbackSquare (rTopSquare hh0 hl0 hr0 hh1 wT))
    (hBot : IsPullbackSquare (rTopSquare hh1 hl1 hr1 hh2 wB)) :
    IsPullbackSquare (rTopSquare hh0 (CellLikePullback.isGeometricMorphism_comp hl0 hl1)
      (CellLikePullback.isGeometricMorphism_comp hr0 hr1) hh2
      (by rw [← Category.assoc, wT, Category.assoc, wB, Category.assoc])) := by
  let R := rTopHorizRect hl0 hl1 hr0 hr1 hh0 hh1 hh2 wT.symm wB.symm
  have hL : leftSquareInclusion ≫ R =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ rTopSquare hh0 hl0 hr0 hh1 wT :=
    (rTopHorizRect_left hl0 hl1 hr0 hr1 hh0 hh1 hh2 wT.symm wB.symm).trans
      (rTopSquare_swap hh0 hl0 hr0 hh1 wT).symm
  have hR : rightSquareInclusion ≫ R =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ rTopSquare hh1 hl1 hr1 hh2 wB :=
    (rTopHorizRect_right hl0 hl1 hr0 hr1 hh0 hh1 hh2 wT.symm wB.symm).trans
      (rTopSquare_swap hh1 hl1 hr1 hh2 wB).symm
  have hO : outerSquareInclusion ≫ R =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        rTopSquare hh0 (CellLikePullback.isGeometricMorphism_comp hl0 hl1)
          (CellLikePullback.isGeometricMorphism_comp hr0 hr1) hh2
          (by rw [← Category.assoc, wT, Category.assoc, wB, Category.assoc]) :=
    (rTopHorizRect_outer hl0 hl1 hr0 hr1 hh0 hh1 hh2 wT.symm wB.symm).trans
      (rTopSquare_swap hh0 (CellLikePullback.isGeometricMorphism_comp hl0 hl1)
        (CellLikePullback.isGeometricMorphism_comp hr0 hr1) hh2 _).symm
  have hTopSwap : IsPullbackSquare (leftSquareInclusion ≫ R) := by
    rw [hL]; exact (isPullbackSquare_swap _).2 hTop
  have hBotSwap : IsPullbackSquare (rightSquareInclusion ≫ R) := by
    rw [hR]; exact (isPullbackSquare_swap _).2 hBot
  have hOuterSwap : IsPullbackSquare (outerSquareInclusion ≫ R) :=
    (isPullbackSquare_left_iff_outer_of_right R hBotSwap).1 hTopSwap
  rw [hO] at hOuterSwap
  exact (isPullbackSquare_swap _).1 hOuterSwap

/-- Helper comparing two `rTopSquare`s with strictly equal morphism legs. -/
private theorem rTopSquare_congr {A B C D : RTopStrict.{u}}
    {t₁ t₂ : A.val.1 ⟶ B.val.1} {l₁ l₂ : A.val.1 ⟶ C.val.1}
    {r₁ r₂ : B.val.1 ⟶ D.val.1} {b₁ b₂ : C.val.1 ⟶ D.val.1}
    (ht₁ : IsGeometricMorphism t₁) (hl₁ : IsGeometricMorphism l₁)
    (hr₁ : IsGeometricMorphism r₁) (hb₁ : IsGeometricMorphism b₁)
    (ht₂ : IsGeometricMorphism t₂) (hl₂ : IsGeometricMorphism l₂)
    (hr₂ : IsGeometricMorphism r₂) (hb₂ : IsGeometricMorphism b₂)
    (w₁ : t₁ ≫ r₁ = l₁ ≫ b₁) (w₂ : t₂ ≫ r₂ = l₂ ≫ b₂)
    (ht : t₁ = t₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (hb : b₁ = b₂) :
    rTopSquare ht₁ hl₁ hr₁ hb₁ w₁ = rTopSquare ht₂ hl₂ hr₂ hb₂ w₂ := by
  subst ht hl hr hb
  rfl

/-- Helper: if an edge `e : Δ[1] ⟶ rTop.{u}` equals `geometricMorphismEdge φ` for a categorical
equivalence `φ.pushforward`, then the transported edge functor is a categorical equivalence. -/
private theorem categoricalEquivalences_of_edge_eq {P Q : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} P Q)
    (hφ : SSet.categoricalEquivalences φ.pushforward)
    {e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}} (he : e = geometricMorphismEdge φ)
    {v₀ v₁ : (largeCatInfinity.{u}) _⦋0⦌}
    (h₀ : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
      catInfinity.vertexEquiv.{u + 1} v₀)
    (h₁ : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
      catInfinity.vertexEquiv.{u + 1} v₁) :
    SSet.categoricalEquivalences
      (eqToHom (congrArg Subtype.val h₀).symm ≫
        edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι)) ≫
        eqToHom (congrArg Subtype.val h₁)) := by
  subst he
  obtain ⟨_, _, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
  rw [hfun]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hφ
          (SSet.categoricalEquivalences.of_isIso _)))
      (SSet.categoricalEquivalences.of_isIso _))

/-- A strict `rTopSquare` whose vertical edges are categorical equivalences is a pullback square in
`rTop.{u}`. -/
private theorem isPullbackSquare_rTopSquare_of_isEquivalence_vertical {A B C D : SSet.{u + 1}}
    (top : GeometricMorphism.{u, u + 1} A B) (left : GeometricMorphism.{u, u + 1} A C)
    (right : GeometricMorphism.{u, u + 1} B D) (bot : GeometricMorphism.{u, u + 1} C D)
    (w : top.pushforward ≫ right.pushforward = left.pushforward ≫ bot.pushforward)
    (hLeft : SSet.categoricalEquivalences left.pushforward)
    (hRight : SSet.categoricalEquivalences right.pushforward) :
    IsPullbackSquare (rTopSquare (A := RTopStrict.of top.sourceTopos)
      (B := RTopStrict.of top.targetTopos) (C := RTopStrict.of left.targetTopos)
      (D := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top)
      (isGeometricMorphism_of_geometricMorphism left)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism bot) w) := by
  rw [← isPullbackSquare_swap, rTopSquare_swap]
  let σ' := rTopSquare (A := RTopStrict.of top.sourceTopos)
    (B := RTopStrict.of left.targetTopos) (C := RTopStrict.of top.targetTopos)
    (D := RTopStrict.of right.targetTopos)
    (isGeometricMorphism_of_geometricMorphism left)
    (isGeometricMorphism_of_geometricMorphism top)
    (isGeometricMorphism_of_geometricMorphism bot)
    (isGeometricMorphism_of_geometricMorphism right) w.symm
  obtain ⟨hTopE, hBotE, -, -⟩ := rTopSquare_edges left top bot right w.symm
  exact isPullbackSquare_of_isEquivalence_horizontal σ'
    (categoricalEquivalences_of_edge_eq left hLeft hTopE
      (squareTopEdge_src σ') (squareTopEdge_tgt σ'))
    (categoricalEquivalences_of_edge_eq right hRight hBotE
      (squareBottomEdge_src σ') (squareBottomEdge_tgt σ'))

/-- If a strict `rTopSquare` is a pullback square in `rTop.{u}` and its right vertical edge is a
proper geometric morphism (`IsProperGeometricMorphism`), then the square is left adjointable in
`rTop.{u}` (`IsLeftAdjointableToposSquare`). -/
private theorem isLeftAdjointableToposSquare_rTopSquare_of_isProper {A B C D : SSet.{u + 1}}
    (top : GeometricMorphism.{u, u + 1} A B) (left : GeometricMorphism.{u, u + 1} A C)
    (right : GeometricMorphism.{u, u + 1} B D) (bot : GeometricMorphism.{u, u + 1} C D)
    (w : top.pushforward ≫ right.pushforward = left.pushforward ≫ bot.pushforward)
    (hPB : IsPullbackSquare (rTopSquare (A := RTopStrict.of top.sourceTopos)
      (B := RTopStrict.of top.targetTopos) (C := RTopStrict.of left.targetTopos)
      (D := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top)
      (isGeometricMorphism_of_geometricMorphism left)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism bot) w))
    (hProp : IsProperGeometricMorphism right) :
    IsLeftAdjointableToposSquare (rTopSquare (A := RTopStrict.of top.sourceTopos)
      (B := RTopStrict.of top.targetTopos) (C := RTopStrict.of left.targetTopos)
      (D := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top)
      (isGeometricMorphism_of_geometricMorphism left)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism bot) w) := by
  let idB := identityGeometricMorphism right.sourceTopos
  let idD := identityGeometricMorphism right.targetTopos
  have wId : idB.pushforward ≫ right.pushforward = right.pushforward ≫ idD.pushforward := by
    simp [idB, idD, identityGeometricMorphism]
  let A00 := RTopStrict.of top.sourceTopos
  let A10 := RTopStrict.of top.targetTopos
  let A01 := RTopStrict.of left.targetTopos
  let A11 := RTopStrict.of right.targetTopos
  let R := rTopHorizRect (A00 := A00) (A10 := A10) (A20 := A10)
    (A01 := A01) (A11 := A11) (A21 := A11)
    (isGeometricMorphism_of_geometricMorphism top)
    (isGeometricMorphism_of_geometricMorphism idB)
    (isGeometricMorphism_of_geometricMorphism bot)
    (isGeometricMorphism_of_geometricMorphism idD)
    (isGeometricMorphism_of_geometricMorphism left)
    (isGeometricMorphism_of_geometricMorphism right)
    (isGeometricMorphism_of_geometricMorphism right) w wId
  have hL := rTopHorizRect_left (A00 := A00) (A10 := A10) (A20 := A10)
    (A01 := A01) (A11 := A11) (A21 := A11)
    (isGeometricMorphism_of_geometricMorphism top)
    (isGeometricMorphism_of_geometricMorphism idB)
    (isGeometricMorphism_of_geometricMorphism bot)
    (isGeometricMorphism_of_geometricMorphism idD)
    (isGeometricMorphism_of_geometricMorphism left)
    (isGeometricMorphism_of_geometricMorphism right)
    (isGeometricMorphism_of_geometricMorphism right) w wId
  have hR := rTopHorizRect_right (A00 := A00) (A10 := A10) (A20 := A10)
    (A01 := A01) (A11 := A11) (A21 := A11)
    (isGeometricMorphism_of_geometricMorphism top)
    (isGeometricMorphism_of_geometricMorphism idB)
    (isGeometricMorphism_of_geometricMorphism bot)
    (isGeometricMorphism_of_geometricMorphism idD)
    (isGeometricMorphism_of_geometricMorphism left)
    (isGeometricMorphism_of_geometricMorphism right)
    (isGeometricMorphism_of_geometricMorphism right) w wId
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ R) := by
    rw [hR]
    let σR := rTopSquare (A := A10) (B := A10) (C := A11) (D := A11)
      (isGeometricMorphism_of_geometricMorphism idB)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism idD) wId
    obtain ⟨hTopE, hBotE, -, -⟩ := rTopSquare_edges idB right right idD wId
    exact isPullbackSquare_of_isEquivalence_horizontal σR
      (categoricalEquivalences_of_edge_eq idB (SSet.categoricalEquivalences.id_mem B) hTopE
        (squareTopEdge_src σR) (squareTopEdge_tgt σR))
      (categoricalEquivalences_of_edge_eq idD (SSet.categoricalEquivalences.id_mem D) hBotE
        (squareBottomEdge_src σR) (squareBottomEdge_tgt σR))
  have hRightEdge : rectangleRightEdge R = geometricMorphismEdge right := by
    rw [rectangleRightEdge, hR]
    exact (rTopSquare_edges idB right right idD wId).2.2.2
  have hRes := hProp R ⟨hL.symm ▸ hPB, hRightPB⟩ hRightEdge
  rwa [hL] at hRes

/-- Transfer `IsLeftAdjointableToposSquare` on a strict `rTopSquare` to
`IsLeftAdjointableSquare (strictSquareIso w)` via `ToposSquareCoherence.toposSquareIso_of_ordinary`. -/
private theorem isLeftAdjointableSquare_of_isLeftAdjointableToposSquare_rTopSquare
    {A B C D : SSet.{u + 1}}
    (top : GeometricMorphism.{u, u + 1} A B) (left : GeometricMorphism.{u, u + 1} A C)
    (right : GeometricMorphism.{u, u + 1} B D) (bot : GeometricMorphism.{u, u + 1} C D)
    (w : top.pushforward ≫ right.pushforward = left.pushforward ≫ bot.pushforward)
    (hAdj : IsLeftAdjointableToposSquare (rTopSquare (A := RTopStrict.of top.sourceTopos)
      (B := RTopStrict.of top.targetTopos) (C := RTopStrict.of left.targetTopos)
      (D := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top)
      (isGeometricMorphism_of_geometricMorphism left)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism bot) w)) :
    IsLeftAdjointableSquare (strictSquareIso w) := by
  let σ := rTopSquare (A := RTopStrict.of top.sourceTopos)
    (B := RTopStrict.of top.targetTopos) (C := RTopStrict.of left.targetTopos)
    (D := RTopStrict.of right.targetTopos)
    (isGeometricMorphism_of_geometricMorphism top)
    (isGeometricMorphism_of_geometricMorphism left)
    (isGeometricMorphism_of_geometricMorphism right)
    (isGeometricMorphism_of_geometricMorphism bot) w
  have hOrd : ∃ g : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶
      nerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}),
      g ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
        σ ≫ rTop.{u}.ι := by
    let F := commSquareDiagram
      (RTopStrict.hom (X := RTopStrict.of top.sourceTopos) (Y := RTopStrict.of top.targetTopos)
        (isGeometricMorphism_of_geometricMorphism top))
      (RTopStrict.hom (X := RTopStrict.of top.sourceTopos) (Y := RTopStrict.of left.targetTopos)
        (isGeometricMorphism_of_geometricMorphism left))
      (RTopStrict.hom (X := RTopStrict.of top.targetTopos) (Y := RTopStrict.of right.targetTopos)
        (isGeometricMorphism_of_geometricMorphism right))
      (RTopStrict.hom (X := RTopStrict.of left.targetTopos) (Y := RTopStrict.of right.targetTopos)
        (isGeometricMorphism_of_geometricMorphism bot))
      (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
    let incE : EnrichedFunctor SSet.{u + 2}
        (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
      rTopSubcategory.{u}.inclusion
    refine ⟨squareIsoNerve.hom ≫ nerveMap F ≫ nerveMap (underlyingFunctor incE), ?_⟩
    have hNat :
        ordinaryToSimplicialNerve RTopStrict.{u} ≫
            simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion =
          nerveMap (underlyingFunctor incE) ≫
            ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
      ordinaryToSimplicialNerve_comp_map incE
    calc (squareIsoNerve.hom ≫ nerveMap F ≫ nerveMap (underlyingFunctor incE)) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
        = squareIsoNerve.hom ≫ nerveMap F ≫
            (nerveMap (underlyingFunctor incE) ≫
              ordinaryToSimplicialNerve
                (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) := by
          simp only [Category.assoc]
      _ = squareIsoNerve.hom ≫ nerveMap F ≫
            (ordinaryToSimplicialNerve RTopStrict.{u} ≫
              simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) := by
          rw [← hNat]
      _ = σ ≫ rTop.{u}.ι := by
          dsimp only [σ, rTopSquare, F]
          simp only [Category.assoc, rTopNerveIso_hom_ι]
  obtain ⟨wσ, hwσ⟩ := toposSquareIso_of_ordinary σ hOrd
  unfold IsLeftAdjointableToposSquare at hAdj
  rw [hwσ] at hAdj
  obtain ⟨hTop, hBot, hLeft, hRight⟩ := rTopSquare_edges top left right bot w
  have hEqChain : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : SSet.{u + 1}}
      (e₁ : A₁ = A₂) (e₂ : A₂ = A₃) (f₁ : B₃ = B₂) (f₂ : B₂ = B₁) (g : A₃ ⟶ B₃),
      eqToHom e₁ ≫ (eqToHom e₂ ≫ g ≫ eqToHom f₁) ≫ eqToHom f₂ =
        eqToHom (e₁.trans e₂) ≫ g ≫ eqToHom (f₁.trans f₂) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl _; simp
  have hSide : ∀ {P Q : SSet.{u + 1}} (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
      (φ : GeometricMorphism.{u, u + 1} P Q) (he : e = geometricMorphismEdge φ)
      {v₀ v₁ : (largeCatInfinity.{u}) _⦋0⦌}
      (h₀ : catInfinity.vertexEquiv.{u + 1}
        ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
        catInfinity.vertexEquiv.{u + 1} v₀)
      (h₁ : catInfinity.vertexEquiv.{u + 1}
        ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
        catInfinity.vertexEquiv.{u + 1} v₁),
      ∃ (e₀ : vertexCarrier v₀ = P) (e₁ : vertexCarrier v₁ = Q),
        eqToHom (congrArg Subtype.val h₀).symm ≫
          edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι)) ≫
          eqToHom (congrArg Subtype.val h₁) =
        eqToHom e₀ ≫ φ.pushforward ≫ eqToHom e₁.symm := by
    rintro P Q e φ rfl v₀ v₁ h₀ h₁
    obtain ⟨hs, ht, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
    refine ⟨congrArg Subtype.val (h₀.symm.trans hs), congrArg Subtype.val (h₁.symm.trans ht), ?_⟩
    rw [hfun]
    exact hEqChain (congrArg Subtype.val h₀).symm (congrArg Subtype.val hs)
      (congrArg Subtype.val ht).symm (congrArg Subtype.val h₁) φ.pushforward
  obtain ⟨h00, h10, hTopEq⟩ := hSide (squareTopEdge σ) top hTop
    (squareTopEdge_src σ) (squareTopEdge_tgt σ)
  obtain ⟨h01, h11, hBotEq⟩ := hSide (squareBottomEdge σ) bot hBot
    (squareBottomEdge_src σ) (squareBottomEdge_tgt σ)
  obtain ⟨h00', h01', hLeftEq⟩ := hSide (squareLeftEdge σ) left hLeft
    (squareLeftEdge_src σ) (squareLeftEdge_tgt σ)
  obtain ⟨h10', h11', hRightEq⟩ := hSide (squareRightEdge σ) right hRight
    (squareRightEdge_src σ) (squareRightEdge_tgt σ)
  have hTransport : ∀ {A' B' A'' B'' A₀' B₀' A₀ B₀ : SSet.{u + 1}}
      (eA' : A' = A₀') (eB' : B' = B₀') (eA : A'' = A₀) (eB : B'' = B₀)
      {q' : A' ⟶ B'} {p' : A' ⟶ A''} {p : B' ⟶ B''} {q : A'' ⟶ B''}
      {q'₀ : A₀' ⟶ B₀'} {p'₀ : A₀' ⟶ A₀} {p₀ : B₀' ⟶ B₀} {q₀ : A₀ ⟶ B₀}
      (hq' : q' = eqToHom eA' ≫ q'₀ ≫ eqToHom eB'.symm)
      (hp' : p' = eqToHom eA' ≫ p'₀ ≫ eqToHom eA.symm)
      (hp : p = eqToHom eB' ≫ p₀ ≫ eqToHom eB.symm)
      (hq : q = eqToHom eA ≫ q₀ ≫ eqToHom eB.symm)
      (w₁ : q' ≫ p = p' ≫ q) (w₀ : q'₀ ≫ p₀ = p'₀ ≫ q₀),
      IsLeftAdjointableSquare (strictSquareIso w₁) →
      IsLeftAdjointableSquare (strictSquareIso w₀) := by
    rintro A' B' A'' B'' A₀' B₀' A₀ B₀ rfl rfl rfl rfl q' p' p q q'₀ p'₀ p₀ q₀ hq' hp' hp hq w₁ w₀ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hq' hp' hp hq
    subst hq' hp' hp hq
    exact h
  exact hTransport h00 h10 h01 h11 hTopEq hLeftEq hRightEq hBotEq wσ w hAdj

/-- Helper: the `(1, 1)`-corner of a square in `rTop.{u}` whose right edge is
`geometricMorphismEdge φ` equals `toposVertex φ.targetTopos`. -/
private theorem squareCorner11_eq_toposVertex {P Q : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} P Q)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hRight : squareRightEdge σ = geometricMorphismEdge φ) :
    σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = toposVertex φ.targetTopos := by
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ =
      SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    dsimp only [squareRightEdge]
    rw [← Category.assoc]
    have hV : stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) =
        SSet.const (squareShapeVertex 1 1) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl)
        (stdSimplex.obj₀Equiv.injective rfl)
    rw [hV, SSet.const_comp]
  have h1 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ rTop.{u}.ι)) h0
  rw [Category.assoc, hRight, SSet.const_comp, SSet.yonedaEquiv_const,
    stdSimplex.yonedaEquiv_δ_comp] at h1
  obtain ⟨-, ht, -⟩ := edgeFunctor_geometricMorphismEdge φ
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  change catInfinity.vertexEquiv.{u + 1}
      (rTop.{u}.ι.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) = _
  rw [← h1, ht]
  exact (Equiv.apply_symm_apply _ _).symm

end RTopStrictRectangles

/-! ### Section 2: Topological Pullback & Local-Compactness Helpers -/

section TopologicalHelpers

/-- Every locally compact Hausdorff topological space is Tychonoff (`T35Space`), via its one-point
compactification. -/
theorem t35Space_of_locallyCompact_t2 {X : Type v} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] : T35Space X :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.t35Space

/-- A categorical pullback square in `TopCat` induces a topological embedding into the product
whose image is the equalizer `{ (x, y') | p x = q y' }`. -/
theorem isPullback_topCat_data {X' X Y' Y : Type v}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    (∀ x', p (q' x') = q (p' x')) ∧
      Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')) ∧
      (∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') := by
  have hComm : ∀ x', p (q' x') = q (p' x') := fun x' ↦
    congrArg (fun f : TopCat.of X' ⟶ TopCat.of Y ↦ f x') hPB.w
  let Z : Type v := { z : X × Y' // p z.1 = q z.2 }
  let fstZ : TopCat.of Z ⟶ TopCat.of X :=
    TopCat.ofHom ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let sndZ : TopCat.of Z ⟶ TopCat.of Y' :=
    TopCat.ofHom ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hW : fstZ ≫ TopCat.ofHom p = sndZ ≫ TopCat.ofHom q := by
    ext z; exact z.2
  have hCone : CategoryTheory.IsPullback fstZ sndZ (TopCat.ofHom p) (TopCat.ofHom q) := by
    refine ⟨⟨hW⟩, ⟨PullbackCone.IsLimit.mk hW
      (fun s ↦ TopCat.ofHom ⟨fun a ↦ ⟨(s.fst a, s.snd a),
          congrArg (fun f : s.pt ⟶ TopCat.of Y ↦ f a) s.condition⟩,
        Continuous.subtype_mk (s.fst.hom.continuous.prodMk s.snd.hom.continuous) _⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
    ext a
    · exact congrArg (fun f : s.pt ⟶ TopCat.of X ↦ f a) hm₁
    · exact congrArg (fun f : s.pt ⟶ TopCat.of Y' ↦ f a) hm₂
  let eIso : TopCat.of X' ≅ TopCat.of Z := hPB.isoIsPullback _ _ hCone
  let eHomeo : X' ≃ₜ Z := TopCat.homeoOfIso eIso
  have he_fst : ∀ x', (eHomeo x').1.1 = q' x' := fun x' ↦
    congrArg (fun f : TopCat.of X' ⟶ TopCat.of X ↦ f x') (hPB.isoIsPullback_hom_fst _ _ hCone)
  have he_snd : ∀ x', (eHomeo x').1.2 = p' x' := fun x' ↦
    congrArg (fun f : TopCat.of X' ⟶ TopCat.of Y' ↦ f x') (hPB.isoIsPullback_hom_snd _ _ hCone)
  have hFun : (fun x' : X' ↦ (q' x', p' x')) = Subtype.val ∘ eHomeo := by
    funext x'
    exact Prod.ext (he_fst x').symm (he_snd x').symm
  refine ⟨hComm, hFun ▸ Topology.IsEmbedding.subtypeVal.comp eHomeo.isEmbedding, fun x y' hxy ↦ ?_⟩
  let z : Z := ⟨(x, y'), hxy⟩
  refine ⟨eHomeo.symm z, ?_, ?_⟩
  · rw [← he_fst, eHomeo.apply_symm_apply]
  · rw [← he_snd, eHomeo.apply_symm_apply]

end TopologicalHelpers

/-! ### Section 3: Pullback Square of Sheaf ∞-Topoi in `rTop.{u}` -/

section SheafToposPullback

private theorem subcomplex_eqToIso_hom_ι {Y : SSet.{u + 1}} {A B : Y.Subcomplex} (h : A = B) :
    (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
  subst h; exact Category.id_comp _

/-- Helper: given an open subset `U` of `Z` and an inducing map `f : W ⟶ Z` with image `Uᶜ`,
`f_*` lifts to a categorical equivalence `Shv(W) ⟶ Shv(Z)/U` in `rTop`. -/
private theorem exists_closedSubtopos_equiv_of_isInducing
    {W Z : Type (u + 1)} [TopologicalSpace W] [TopologicalSpace Z] [Small.{u} W] [Small.{u} Z]
    (f : C(W, Z)) (U : Opens Z) (hf : Topology.IsInducing f) (hU : Set.range f = (U : Set Z)ᶜ) :
    ∃ (e : GeometricMorphism.{u, u + 1} (sheavesOfSpace W spaces.{u} : SSet.{u + 1})
        (closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U) :
          SSet.{u + 1})),
      categoricalEquivalences e.pushforward ∧
      e.pushforward ≫
          (closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U)).ι =
        sheafDirectImage f spaces.{u} := by
  have hEq : closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U) =
      closedComplement (openSubterminal U) :=
    closedSubtopos_eq_closedComplement (sheavesOfSpace Z spaces.{u} : SSet.{u + 1})
      (openSubterminal U)
  have hLe : Subcomplex.range (sheafDirectImage f spaces.{u}) ≤
      closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U) :=
    hEq.symm ▸ range_sheafDirectImage_le_closedComplement f U hf hU
  let eMap : (sheavesOfSpace W spaces.{u} : SSet.{u + 1}) ⟶
      (closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U) :
        SSet.{u + 1}) :=
    Subcomplex.lift (sheafDirectImage f spaces.{u}) hLe
  have heCat : categoricalEquivalences eMap := by
    have hCat0 := categoricalEquivalences_lift_sheafDirectImage f U hf hU
    have hFac : eMap ≫ (Subcomplex.eqToIso hEq).hom =
        Subcomplex.lift (sheafDirectImage f spaces.{u})
          (range_sheafDirectImage_le_closedComplement f U hf hU) := by
      apply (cancel_mono (closedComplement (openSubterminal U)).ι).1
      rw [Category.assoc, subcomplex_eqToIso_hom_ι hEq, Subcomplex.lift_ι, Subcomplex.lift_ι]
    have hCatComp : categoricalEquivalences (eMap ≫ (Subcomplex.eqToIso hEq).hom) := by
      rw [hFac]; exact hCat0
    have hCompInv := categoricalEquivalences.comp_mem _ _ hCatComp
      (categoricalEquivalences.of_isIso (Subcomplex.eqToIso hEq).inv)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hCompInv
    exact hCompInv
  let hW := isInfinityTopos_sheavesOfSpace W
  let hC := isInfinityTopos_closedSubtopos (isInfinityTopos_sheavesOfSpace Z) (openSubterminal U)
  let : (sheavesOfSpace W spaces.{u} : SSet.{u + 1}).Quasicategory := hW.quasicategory
  let : (closedSubtopos (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) (openSubterminal U) :
      SSet.{u + 1}).Quasicategory := hC.quasicategory
  obtain ⟨eL, heAdj, heLex⟩ := isGeometricPushforward_of_categoricalEquivalences heCat
  exact ⟨⟨hW, hC, eMap, eL, heAdj, heLex⟩, heCat, Subcomplex.lift_ι (sheafDirectImage f spaces.{u}) hLe⟩

/-- Helper: transporting a closed-subtopos equivalence across a subcomplex equality
`closedSubtopos X V = closedSubtopos X U`. -/
private theorem exists_closedSubtopos_equiv_of_eq
    {W X : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W) (hX : IsInfinityTopos.{u, u + 1} X)
    {U V : X _⦋0⦌} (hSub : closedSubtopos X V = closedSubtopos X U)
    {g : W ⟶ X}
    (h : ∃ e : GeometricMorphism.{u, u + 1} W (closedSubtopos X U : SSet.{u + 1}),
      categoricalEquivalences e.pushforward ∧ e.pushforward ≫ (closedSubtopos X U).ι = g) :
    ∃ e' : GeometricMorphism.{u, u + 1} W (closedSubtopos X V : SSet.{u + 1}),
      categoricalEquivalences e'.pushforward ∧ e'.pushforward ≫ (closedSubtopos X V).ι = g := by
  obtain ⟨e, heCat, heComp⟩ := h
  let iso : (closedSubtopos X U : SSet.{u + 1}) ≅ (closedSubtopos X V : SSet.{u + 1}) :=
    Subcomplex.eqToIso hSub.symm
  let e'Map : W ⟶ (closedSubtopos X V : SSet.{u + 1}) := e.pushforward ≫ iso.hom
  have he'Cat : categoricalEquivalences e'Map :=
    categoricalEquivalences.comp_mem _ _ heCat (categoricalEquivalences.of_isIso _)
  let hV := isInfinityTopos_closedSubtopos hX V
  let : W.Quasicategory := hW.quasicategory
  let : (closedSubtopos X V : SSet.{u + 1}).Quasicategory := hV.quasicategory
  obtain ⟨e'L, he'Adj, he'Lex⟩ := isGeometricPushforward_of_categoricalEquivalences he'Cat
  refine ⟨⟨hW, hV, e'Map, e'L, he'Adj, he'Lex⟩, he'Cat, ?_⟩
  rw [Category.assoc, subcomplex_eqToIso_hom_ι hSub.symm, heComp]

/-- Internal `rTopSquare` version of the pullback square in `rTop.{u}` for proper base change. -/
private theorem isPullbackSquare_sheafDirectImage_rTopSquare_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace X'))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace X))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y'))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
      (sheafDirectImage_square spaces.{u} hComm)) := by
  -- Step 1: Compactify `X` via `K = ULift.{u + 1} (StoneCech (Shrink.{u} X))`.
  let eqv : X ≃ Shrink.{u} X := equivShrink.{u} X
  let _ : TopologicalSpace (Shrink.{u} X) :=
    TopologicalSpace.induced eqv.symm ‹TopologicalSpace X›
  let e₀ : X ≃ₜ Shrink.{u} X :=
    { toEquiv := eqv
      continuous_toFun := by
        rw [continuous_induced_rng]
        convert continuous_id
        ext x; exact eqv.symm_apply_apply x
      continuous_invFun := continuous_induced_dom }
  have _ : T35Space (Shrink.{u} X) := e₀.symm.isEmbedding.t35Space
  let K₀ : Type u := StoneCech (Shrink.{u} X)
  let K : Type (u + 1) := ULift.{u + 1} K₀
  have _ : CompactSpace K := Homeomorph.ulift.symm.compactSpace
  have _ : T2Space K := Homeomorph.ulift.symm.t2Space
  have hKLoc : IsLocallyCompactHTT K :=
    (isLocallyCompactHTT_iff_locallyCompactSpace K).2 inferInstance
  let qFun : X → K := fun x ↦ ULift.up (stoneCechUnit (e₀ x))
  have hqEmb : Topology.IsEmbedding qFun :=
    Homeomorph.ulift.symm.isEmbedding.comp (isEmbedding_stoneCechUnit.comp e₀.isEmbedding)
  -- Step 2: Closed graph embeddings `i : X ↪ K × Y` and `i' : X' ↪ K × Y'`.
  have hiClosed : Topology.IsClosedEmbedding (fun x : X ↦ (qFun x, p x)) :=
    isClosedEmbedding_prodMk_of_isProperMap hqEmb hp
  let iMap : C(X, K × Y) := ⟨fun x ↦ (qFun x, p x), hiClosed.continuous⟩
  let idqMap : C(K × Y', K × Y) := ContinuousMap.prodMap (ContinuousMap.id K) q
  have hi'Emb : Topology.IsEmbedding (fun x' : X' ↦ (qFun (q' x'), p' x')) := by
    have hEq : (fun x' : X' ↦ (qFun (q' x'), p' x')) =
        Prod.map qFun id ∘ (fun x' : X' ↦ (q' x', p' x')) := rfl
    rw [hEq]
    exact (hqEmb.prodMap Topology.IsEmbedding.id).comp hEmb
  let i'Map : C(X', K × Y') := ⟨fun x' ↦ (qFun (q' x'), p' x'), hi'Emb.continuous⟩
  have hRange_preimage : idqMap ⁻¹' (Set.range iMap) = Set.range i'Map := by
    ext ⟨k, y'⟩
    constructor
    · rintro ⟨x, hx⟩
      have hk : qFun x = k := congrArg Prod.fst hx
      have hpq : p x = q y' := congrArg Prod.snd hx
      obtain ⟨x', hq'x', hp'x'⟩ := hSurj x y' hpq
      exact ⟨x', Prod.ext (by simp [i'Map, hq'x', hk]) (by simp [i'Map, hp'x'])⟩
    · rintro ⟨x', hx'⟩
      have hk : qFun (q' x') = k := congrArg Prod.fst hx'
      have hy' : p' x' = y' := congrArg Prod.snd hx'
      exact ⟨q' x', Prod.ext (by simp [idqMap, iMap, hk]) (by simp [idqMap, iMap, hComm, hy'])⟩
  have hUpperComm : ∀ x', idqMap (i'Map x') = iMap (q' x') := fun x' ↦
    Prod.ext rfl (hComm x').symm
  -- Step 3: Lower square `Shv(K × Y') → Shv(K × Y), Shv(Y') → Shv(Y)` is a pullback in `rTop.{u}`
  -- by HTT Proposition 7.3.1.11 + horizontal pullback cancellation.
  let πKY' : C(K × Y', K) := ContinuousMap.fst
  let πKY : C(K × Y, K) := ContinuousMap.fst
  let πY' : C(K × Y', Y') := ContinuousMap.snd
  let πY : C(K × Y, Y) := ContinuousMap.snd
  let cK : C(K, PUnit.{u + 2}) := ContinuousMap.const K PUnit.unit
  let cY' : C(Y', PUnit.{u + 2}) := ContinuousMap.const Y' PUnit.unit
  let cY : C(Y, PUnit.{u + 2}) := ContinuousMap.const Y PUnit.unit
  have wLR : (sheafGeometricMorphism πKY).pushforward ≫ (sheafGeometricMorphism cK).pushforward =
      (sheafGeometricMorphism πY).pushforward ≫ (sheafGeometricMorphism cY).pushforward :=
    sheafDirectImage_square spaces.{u} (fun _ ↦ rfl)
  have wLL : (sheafGeometricMorphism idqMap).pushforward ≫ (sheafGeometricMorphism πY).pushforward =
      (sheafGeometricMorphism πY').pushforward ≫ (sheafGeometricMorphism q).pushforward :=
    sheafDirectImage_square spaces.{u} (fun _ ↦ rfl)
  have wLO : (sheafGeometricMorphism πKY').pushforward ≫ (sheafGeometricMorphism cK).pushforward =
      (sheafGeometricMorphism πY').pushforward ≫ (sheafGeometricMorphism cY').pushforward :=
    sheafDirectImage_square spaces.{u} (fun _ ↦ rfl)
  have hLowerRightPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y)))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace K))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY)) wLR) := by
    let σ := rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y)))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace K))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY)) wLR
    obtain ⟨hTop, -, hLeft, hRight⟩ := rTopSquare_edges
      (sheafGeometricMorphism πKY) (sheafGeometricMorphism πY)
      (sheafGeometricMorphism cK) (sheafGeometricMorphism cY) wLR
    exact isPullbackSquare_of_locallyCompactProduct_sides hKLoc σ hTop hLeft
      ((squareCorner11_eq_toposVertex (sheafGeometricMorphism cK) hRight).symm ▸
        isFinal_sheavesOfSpace_punit_rTop)
  have hLowerOuterPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y')))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace K))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y'))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))
      (CellLikePullback.isGeometricMorphism_comp
        (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap))
        (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY)))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      (CellLikePullback.isGeometricMorphism_comp
        (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
        (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY)))
      (by rw [Category.assoc, wLR, ← Category.assoc, wLL, Category.assoc])) := by
    have hCompTop : (sheafGeometricMorphism idqMap).pushforward ≫
        (sheafGeometricMorphism πKY).pushforward = (sheafGeometricMorphism πKY').pushforward :=
      (sheafDirectImage_comp (p := idqMap) (C := spaces.{u}) πKY).symm
    have hCompBot : (sheafGeometricMorphism q).pushforward ≫
        (sheafGeometricMorphism cY).pushforward = (sheafGeometricMorphism cY').pushforward :=
      (sheafDirectImage_comp (p := q) (C := spaces.{u}) cY).symm
    rw [rTopSquare_congr _ _ _ _
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY'))
      _ wLO hCompTop rfl rfl hCompBot]
    let σ := rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y')))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace K))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y'))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY')) wLO
    obtain ⟨hTop, -, hLeft, hRight⟩ := rTopSquare_edges
      (sheafGeometricMorphism πKY') (sheafGeometricMorphism πY')
      (sheafGeometricMorphism cK) (sheafGeometricMorphism cY') wLO
    exact isPullbackSquare_of_locallyCompactProduct_sides hKLoc σ hTop hLeft
      ((squareCorner11_eq_toposVertex (sheafGeometricMorphism cK) hRight).symm ▸
        isFinal_sheavesOfSpace_punit_rTop)
  have hLowerPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y')))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y)))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y'))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q)) wLL) :=
    isPullbackSquare_rTopSquare_of_horiz_cancel
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πKY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism cK))
      wLL wLR hLowerRightPB hLowerOuterPB
  -- Step 4: Upper square `Shv(X') → Shv(X), Shv(K × Y') → Shv(K × Y)` is a pullback in `rTop.{u}`
  -- by HTT Corollary 7.3.2.10 + Proposition 7.3.2.12 + vertical pasting with equivalences.
  let U_open : Opens (K × Y) := ⟨(Set.range iMap)ᶜ, hiClosed.isClosed_range.isOpen_compl⟩
  let U_obj : (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌ := openSubterminal U_open
  let πGM : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) :=
    sheafGeometricMorphism idqMap
  let V_obj : (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    πGM.inverseImage.app (op ⦋0⦌) U_obj
  have hSubtoposEq :
      closedSubtopos (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1}) V_obj =
        closedSubtopos (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1})
          (openSubterminal (U_open.comap idqMap)) :=
    closedSubtopos_sheafPullback_openSubterminal idqMap U_open
  obtain ⟨eX, heXCat, heXComp⟩ :=
    exists_closedSubtopos_equiv_of_isInducing iMap U_open hiClosed.isInducing (compl_compl _).symm
  obtain ⟨eX', heX'Cat, heX'Comp⟩ :=
    exists_closedSubtopos_equiv_of_eq (isInfinityTopos_sheavesOfSpace X')
      (isInfinityTopos_sheavesOfSpace (K × Y')) hSubtoposEq
      (exists_closedSubtopos_equiv_of_isInducing i'Map (U_open.comap idqMap) hi'Emb.isInducing
        (by
          change Set.range i'Map = (idqMap ⁻¹' (Set.range iMap)ᶜ)ᶜ
          rw [Set.preimage_compl, compl_compl, hRange_preimage]))
  obtain ⟨iSubL, hiSubL, hiSubLex⟩ :=
    isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace (K × Y')) V_obj
  obtain ⟨jSubL, hjSubL, hjSubLex⟩ :=
    isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace (K × Y)) U_obj
  obtain ⟨rSubL, hrSubL, hrSubLex⟩ :=
    isGeometricMorphism_closedSubtoposDirectImage
      (exists_isInfinityLimit_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace (K × Y)))
      πGM.adjunction πGM.leftExact U_obj
  let iSub : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1}) V_obj : SSet.{u + 1})
      (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1}) :=
    ⟨isInfinityTopos_closedSubtopos (isInfinityTopos_sheavesOfSpace (K × Y')) V_obj,
      isInfinityTopos_sheavesOfSpace (K × Y'), _, iSubL, hiSubL, hiSubLex⟩
  let jSub : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U_obj : SSet.{u + 1})
      (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) :=
    ⟨isInfinityTopos_closedSubtopos (isInfinityTopos_sheavesOfSpace (K × Y)) U_obj,
      isInfinityTopos_sheavesOfSpace (K × Y), _, jSubL, hjSubL, hjSubLex⟩
  let rSub : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace (K × Y') spaces.{u} : SSet.{u + 1}) V_obj : SSet.{u + 1})
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U_obj : SSet.{u + 1}) :=
    ⟨iSub.sourceTopos, jSub.sourceTopos, _, rSubL, hrSubL, hrSubLex⟩
  have wClosedSub : rSub.pushforward ≫ jSub.pushforward = iSub.pushforward ≫ πGM.pushforward :=
    closedSubtoposDirectImage_ι πGM.adjunction U_obj
  have wEquivSq : (sheafGeometricMorphism q').pushforward ≫ eX.pushforward =
      eX'.pushforward ≫ rSub.pushforward := by
    apply (cancel_mono jSub.pushforward).1
    rw [Category.assoc, Category.assoc, wClosedSub, ← Category.assoc eX'.pushforward]
    change sheafDirectImage q' spaces.{u} ≫ (eX.pushforward ≫ _) =
      (eX'.pushforward ≫ _) ≫ sheafDirectImage idqMap spaces.{u}
    rw [heXComp, heX'Comp]
    exact (sheafDirectImage_square spaces.{u} hUpperComm).symm
  have hEquivSqPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace X'))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace X))
      (C := RTopStrict.of iSub.sourceTopos)
      (D := RTopStrict.of jSub.sourceTopos)
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
      (isGeometricMorphism_of_geometricMorphism eX')
      (isGeometricMorphism_of_geometricMorphism eX)
      (isGeometricMorphism_of_geometricMorphism rSub) wEquivSq) :=
    isPullbackSquare_rTopSquare_of_isEquivalence_vertical
      (sheafGeometricMorphism q') eX' eX rSub wEquivSq heX'Cat heXCat
  have hClosedSubPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of iSub.sourceTopos)
      (B := RTopStrict.of jSub.sourceTopos)
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y')))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y)))
      (isGeometricMorphism_of_geometricMorphism rSub)
      (isGeometricMorphism_of_geometricMorphism iSub)
      (isGeometricMorphism_of_geometricMorphism jSub)
      (isGeometricMorphism_of_geometricMorphism πGM) wClosedSub) := by
    obtain ⟨hTop, hBot, hLeft, hRight⟩ := rTopSquare_edges rSub iSub jSub πGM wClosedSub
    exact isPullbackSquare_of_closedSubtopos_sides πGM U_obj rfl rfl hTop hBot hLeft hRight
  have wUpper : (sheafGeometricMorphism q').pushforward ≫
        (sheafGeometricMorphism iMap).pushforward =
      (sheafGeometricMorphism i'Map).pushforward ≫ (sheafGeometricMorphism idqMap).pushforward :=
    (sheafDirectImage_square spaces.{u} hUpperComm).symm
  have hUpperPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace X'))
      (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace X))
      (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y')))
      (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace (K × Y)))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism i'Map))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism iMap))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap)) wUpper) := by
    have hPasted := isPullbackSquare_rTopSquare_of_vert_paste
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
      (isGeometricMorphism_of_geometricMorphism rSub)
      (isGeometricMorphism_of_geometricMorphism πGM)
      (isGeometricMorphism_of_geometricMorphism eX')
      (isGeometricMorphism_of_geometricMorphism iSub)
      (isGeometricMorphism_of_geometricMorphism eX)
      (isGeometricMorphism_of_geometricMorphism jSub)
      wEquivSq wClosedSub hEquivSqPB hClosedSubPB
    rwa [rTopSquare_congr _ _ _ _
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism i'Map))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism iMap))
      (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap))
      _ wUpper rfl heX'Comp heXComp rfl] at hPasted
  -- Step 5: Vertical pasting of upper and lower pullback squares gives the main pullback square!
  have hFinalPasted := isPullbackSquare_rTopSquare_of_vert_paste
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism idqMap))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism i'Map))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism iMap))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism πY))
    wUpper wLL hUpperPB hLowerPB
  have hLeftComp : (sheafGeometricMorphism i'Map).pushforward ≫
      (sheafGeometricMorphism πY').pushforward = (sheafGeometricMorphism p').pushforward :=
    (sheafDirectImage_comp (p := i'Map) (C := spaces.{u}) πY').symm
  have hRightComp : (sheafGeometricMorphism iMap).pushforward ≫
      (sheafGeometricMorphism πY).pushforward = (sheafGeometricMorphism p).pushforward :=
    (sheafDirectImage_comp (p := iMap) (C := spaces.{u}) πY).symm
  rwa [rTopSquare_congr _ _ _ _
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
    _ (sheafDirectImage_square spaces.{u} hComm) rfl hLeftComp hRightComp rfl] at hFinalPasted

/-- **Pullback square in `rTop.{u}` for proper base change (HTT Corollary 7.3.1.18, `rTop` form).**
Let `X', X, Y', Y : Type (u + 1)` be `u`-small topological spaces with `X` Tychonoff (`T35Space X`,
in particular any locally compact Hausdorff space), `p : C(X, Y)` proper, `q : C(Y', Y)` arbitrary
continuous, and `q' : C(X', X)`, `p' : C(X', Y')` exhibiting `X'` as the topological pullback of
`p` along `q`. Then there exists a pullback square `σ : Δ¹ ⊗ Δ¹ ⟶ rTop.{u}` with boundary edges
`q'_*, p'_*, p_*, q_*`. -/
theorem exists_isPullbackSquare_sheafDirectImage_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ = geometricMorphismEdge (sheafGeometricMorphism q') ∧
      squareLeftEdge σ = geometricMorphismEdge (sheafGeometricMorphism p') ∧
      squareRightEdge σ = geometricMorphismEdge (sheafGeometricMorphism p) ∧
      squareBottomEdge σ = geometricMorphismEdge (sheafGeometricMorphism q) ∧
      IsPullbackSquare σ := by
  let σ := rTopSquare
    (A := RTopStrict.of (isInfinityTopos_sheavesOfSpace X'))
    (B := RTopStrict.of (isInfinityTopos_sheavesOfSpace X))
    (C := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y'))
    (D := RTopStrict.of (isInfinityTopos_sheavesOfSpace Y))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p'))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism p))
    (isGeometricMorphism_of_geometricMorphism (sheafGeometricMorphism q))
    (sheafDirectImage_square spaces.{u} hComm)
  obtain ⟨hTop, hBot, hLeft, hRight⟩ := rTopSquare_edges
    (sheafGeometricMorphism q') (sheafGeometricMorphism p')
    (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafDirectImage_square spaces.{u} hComm)
  exact ⟨σ, hTop, hLeft, hRight, hBot,
    isPullbackSquare_sheafDirectImage_rTopSquare_of_t35Space_small hp hComm hEmb hSurj⟩

/-- **Pullback square in `rTop.{u}` for locally compact Hausdorff spaces (HTT Corollary 7.3.1.18).** -/
theorem exists_isPullbackSquare_sheafDirectImage_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ = geometricMorphismEdge (sheafGeometricMorphism q') ∧
      squareLeftEdge σ = geometricMorphismEdge (sheafGeometricMorphism p') ∧
      squareRightEdge σ = geometricMorphismEdge (sheafGeometricMorphism p) ∧
      squareBottomEdge σ = geometricMorphismEdge (sheafGeometricMorphism q) ∧
      IsPullbackSquare σ :=
  have : T35Space X := t35Space_of_locallyCompact_t2
  exists_isPullbackSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj

end SheafToposPullback

/-! ### Section 4: Main Theorems — HTT Corollary 7.3.1.18 (Nonabelian Proper Base Change) -/

section MainTheorems

/-- **HTT Corollary 7.3.1.18 (`u`-small `T35Space` / `IsProperMap` form).**
For `u`-small topological spaces `X', X, Y', Y : Type (u + 1)` with `X` Tychonoff (`T35Space X`),
a proper map `p : C(X, Y)`, an arbitrary continuous map `q : C(Y', Y)`, and `X'` exhibiting the
topological pullback of `p` along `q`, the direct-image square of sheaf ∞-topoi is left adjointable:
`q^* p_* ≃ p'_* (q')^*`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)) := by
  have hPB := isPullbackSquare_sheafDirectImage_rTopSquare_of_t35Space_small hp hComm hEmb hSurj
  have hProp : IsProperGeometricMorphism (sheafGeometricMorphism p) :=
    isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small hp
  have hAdjTopos := isLeftAdjointableToposSquare_rTopSquare_of_isProper
    (sheafGeometricMorphism q') (sheafGeometricMorphism p')
    (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafDirectImage_square spaces.{u} hComm) hPB hProp
  exact isLeftAdjointableSquare_of_isLeftAdjointableToposSquare_rTopSquare
    (sheafGeometricMorphism q') (sheafGeometricMorphism p')
    (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafDirectImage_square spaces.{u} hComm) hAdjTopos

/-- **HTT Corollary 7.3.1.18 (`u`-small `T35Space` / `TopCat.IsPullback` form).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u}
      (isPullback_topCat_data hPB).1)) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj

/-- **HTT Corollary 7.3.1.18 (`u`-small locally compact Hausdorff form).**
For any pullback diagram of `u`-small locally compact Hausdorff spaces (in fact requiring only
`[T2Space X] [LocallyCompactSpace X]`) with `p` proper and `q` arbitrary continuous, the square of
sheaf direct images is left adjointable. -/
theorem isLeftAdjointableSquare_sheafDirectImage_properBaseChange_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)) :=
  have : T35Space X := t35Space_of_locallyCompact_t2
  isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj

/-- **HTT Corollary 7.3.1.18 (`u`-small locally compact Hausdorff `TopCat.IsPullback` form).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_isPullback_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u}
      (isPullback_topCat_data hPB).1)) :=
  have : T35Space X := t35Space_of_locallyCompact_t2
  isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small hp hPB

/-- **HTT Corollary 7.3.1.18 (`Type u` `uliftContinuousMap` form, locally compact Hausdorff).**
As elsewhere in the Book (matching `ClosedBaseChange.isLeftAdjointableSquare_sheafDirectImage_spaces`),
`Shv(-)` is formed on the lifted copy `ULift.{u + 1}` of each space in `Type u`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_properBaseChange
    {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y') :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      spaces.{u} fun w ↦ congrArg ULift.up (hComm w.down))) := by
  have : T35Space X := t35Space_of_locallyCompact_t2
  have : T35Space (ULift.{u + 1, u} X) := Homeomorph.ulift.isEmbedding.t35Space
  have hEmbLift : Topology.IsEmbedding
      (fun x' : ULift.{u + 1} X' ↦
        (uliftContinuousMap.{u, u + 1} q' x', uliftContinuousMap.{u, u + 1} p' x')) := by
    let eProd : ULift.{u + 1} X × ULift.{u + 1} Y' ≃ₜ X × Y' :=
      Homeomorph.prodCongr Homeomorph.ulift Homeomorph.ulift
    have hEq : (fun x' : ULift.{u + 1} X' ↦
        (uliftContinuousMap.{u, u + 1} q' x', uliftContinuousMap.{u, u + 1} p' x')) =
        eProd.symm ∘ (fun x' : X' ↦ (q' x', p' x')) ∘ Homeomorph.ulift := rfl
    rw [hEq]
    exact eProd.symm.isEmbedding.comp (hEmb.comp Homeomorph.ulift.isEmbedding)
  exact isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small
    (isProperMap_uliftContinuousMap hp)
    (fun w ↦ congrArg ULift.up (hComm w.down))
    hEmbLift
    (fun x y' hxy ↦
      (hSurj x.down y'.down (congrArg ULift.down hxy)).elim fun x' hx' ↦
        ⟨ULift.up x', congrArg ULift.up hx'.1, congrArg ULift.up hx'.2⟩)

/-- **HTT Corollary 7.3.1.18 (`Type u` `TopCat.IsPullback` form).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_isPullback
    {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      spaces.{u} fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  isLeftAdjointableSquare_sheafDirectImage_properBaseChange hp hComm hEmb hSurj

/-- **HTT Corollary 7.3.1.18 (`Type u` `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed
    {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      spaces.{u} fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_of_isPullback
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB

/-- **HTT Corollary 7.3.1.18 (canonical fiber-product subtype form).**
For any proper map `p : C(X, Y)` from a locally compact Hausdorff space `X` and any continuous map
`q : C(Y', Y)`, the canonical fiber product `{ z : X × Y' // p z.1 = q z.2 }` yields a left
adjointable square of sheaf direct images. -/
theorem isLeftAdjointableSquare_sheafDirectImage_pullbackSubtype
    {X Y' Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p) :
    let X' := { z : X × Y' // p z.1 = q z.2 }
    let q' : C(X', X) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩
    let p' : C(X', Y') := ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      spaces.{u} fun w ↦ congrArg ULift.up w.down.2)) :=
  isLeftAdjointableSquare_sheafDirectImage_properBaseChange hp
    (fun z ↦ z.2) Topology.IsEmbedding.subtypeVal
    (fun x y' hxy ↦ ⟨⟨(x, y'), hxy⟩, rfl, rfl⟩)

end MainTheorems

end

end HigherToposTheory.ProperBaseChangeGeneral
