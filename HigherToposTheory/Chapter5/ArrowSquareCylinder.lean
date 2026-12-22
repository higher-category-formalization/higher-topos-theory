module

public import HigherToposTheory.Chapter5.ArrowMappingSquareShapes
public import HigherToposTheory.Chapter5.CorepresentingCylinderFamily
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all LeanFormalizations.Quasicategories.CylinderMappingFiber

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Currying a map on the actual square sends its two row restrictions to
the specified cylinder endpoints of a map in the arrow category. -/
theorem mappingSquareCurry_row (C : SSet.{u}) (i : Fin 2) :
    (ihomCurryIso Δ[1] Δ[1] C).hom ≫ arrowEndpoint ((ihom (Δ[1] : SSet.{u})).obj C) i =
      (pre (mappingSquareRow i)).app C := by
  let A : SSet.{u} := Δ[1]
  let Y := (ihom (A ⊗ A)).obj C
  let γ := (ihomCurryIso A A C).hom
  have hl : γ ≫ arrowEndpoint ((ihom A).obj C) i = leftCylinderEndpoint i Y ≫ uncurry γ :=
    (congrArg (· ≫ arrowEndpoint ((ihom A).obj C) i) (curry_uncurry γ).symm).trans
      (curry_arrowEndpoint i (uncurry γ))
  have hShape : (A ◁ leftCylinderEndpoint i Y) ≫ (α_ A A Y).inv =
      mappingSquareRow i ▷ Y := by
    dsimp only [A]
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [mappingSquareRow, leftCylinderEndpoint, SSet.comp_const]
    · simp [leftCylinderEndpoint]
  apply uncurry_injective
  change uncurry (γ ≫ arrowEndpoint ((ihom A).obj C) i) = _
  rw [hl, uncurry_natural_left, uncurry_pre, show uncurry (uncurry γ) =
    (α_ A A Y).inv ≫ (ihom.ev (A ⊗ A)).app C from uncurry_uncurry_ihomCurry _ _ _,
    ← Category.assoc, hShape]

/-- The family of squares over the common parameter with the two original
rows prescribed. -/
abbrev mappingSquareFamily {C T : SSet.{u}}
    (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Over T :=
  Over.mk (pullback.snd (CartesianMonoidalCategory.lift ((pre (mappingSquareRow 0)).app C)
    ((pre (mappingSquareRow 1)).app C)) (CartesianMonoidalCategory.lift f g))

abbrev mappingSquareFamilySquare {C T : SSet.{u}}
    (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (mappingSquareFamily f g).left ⟶ (ihom (Δ[1] ⊗ (Δ[1] : SSet.{u}))).obj C :=
  pullback.fst _ _

@[reassoc]
theorem mappingSquareFamilySquare_lower {C T : SSet.{u}}
    (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    mappingSquareFamilySquare f g ≫ (pre (mappingSquareRow 0)).app C =
      (mappingSquareFamily f g).hom ≫ f := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (pullback.condition
    (f := CartesianMonoidalCategory.lift ((pre (mappingSquareRow 0)).app C)
      ((pre (mappingSquareRow 1)).app C)) (g := CartesianMonoidalCategory.lift f g))
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
  exact h

@[reassoc]
theorem mappingSquareFamilySquare_upper {C T : SSet.{u}}
    (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    mappingSquareFamilySquare f g ≫ (pre (mappingSquareRow 1)).app C =
      (mappingSquareFamily f g).hom ≫ g := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) (pullback.condition
    (f := CartesianMonoidalCategory.lift ((pre (mappingSquareRow 0)).app C)
      ((pre (mappingSquareRow 1)).app C)) (g := CartesianMonoidalCategory.lift f g))
  simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
  exact h

/-- Currying identifies the actual squares whose lower row is fixed with the
cylinder family on that fixed object of the arrow category. -/
def mappingSquareFamilyCylinderIso {C T : SSet.{u}}
    (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (corepresentingCylinderFamily x g).left ≅ (mappingSquareFamily (SSet.const x) g).left := by
  let A : SSet.{u} := Δ[1]
  let D := (ihom A).obj C
  let q := fixedSourceArrowsTarget x
  let E := corepresentingCylinderFamily x g
  let h := (IsPullback.of_hasPullback q g).paste_horiz (isPullback_fixedSourceArrowsTarget x)
  let e := ihomCurryIso A A C
  let row := CartesianMonoidalCategory.lift ((pre (mappingSquareRow 0)).app C)
    ((pre (mappingSquareRow 1)).app C)
  let coord := CartesianMonoidalCategory.lift (SSet.const x : T ⟶ D) g
  have h₁ : g ≫ (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 D)) = coord := by
    dsimp only [coord, D, A]
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have h₂ : e.inv ≫ row = arrowEndpoints D := by
    apply CartesianMonoidalCategory.hom_ext
    · have he := mappingSquareCurry_row C 0
      change e.hom ≫ arrowEndpoint D 0 = (pre (mappingSquareRow 0)).app C at he
      calc
        _ = e.inv ≫ (pre (mappingSquareRow 0)).app C :=
          (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) (lift_fst _ _))
        _ = e.inv ≫ e.hom ≫ arrowEndpoint D 0 := congrArg (e.inv ≫ ·) he.symm
        _ = _ := (e.inv_hom_id_assoc _).trans (lift_fst _ _).symm
    · have he := mappingSquareCurry_row C 1
      change e.hom ≫ arrowEndpoint D 1 = (pre (mappingSquareRow 1)).app C at he
      calc
        _ = e.inv ≫ (pre (mappingSquareRow 1)).app C :=
          (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) (lift_snd _ _))
        _ = e.inv ≫ e.hom ≫ arrowEndpoint D 1 := congrArg (e.inv ≫ ·) he.symm
        _ = _ := (e.inv_hom_id_assoc _).trans (lift_snd _ _).symm
  change IsPullback (pullback.fst q g ≫ fixedSourceArrowsInclusion x)
    (pullback.snd q g) (arrowEndpoints D) (g ≫ lift (SSet.const x) (𝟙 D)) at h
  have h' : IsPullback ((pullback.fst q g ≫ fixedSourceArrowsInclusion x) ≫ e.inv)
      (pullback.snd q g) row coord := h.of_iso (Iso.refl E.left) e.symm (Iso.refl T)
      (Iso.refl (D ⊗ D))
      (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans h₂.symm)
      ((Category.comp_id _).trans (h₁.trans (Category.id_comp _).symm))
  exact h'.isoPullback


/-- The same original cylinder comparison as an isomorphism over the
varying target parameter. -/
def mappingSquareFamilyCylinderIsoOver {C T : SSet.{u}}
    (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    corepresentingCylinderFamily x g ≅ mappingSquareFamily (SSet.const x) g := by
  refine Over.isoMk (mappingSquareFamilyCylinderIso x g) ?_
  unfold mappingSquareFamilyCylinderIso
  exact IsPullback.isoPullback_hom_snd _


end

end HigherToposTheory
