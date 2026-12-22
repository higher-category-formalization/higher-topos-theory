module

public import HigherToposTheory.Chapter5.ArrowMappingSquareShapes
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.CylinderMappingFiber

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C T : SSet.{u}}

/-- Endpoint restriction of the walking arrow, with the point cotensor
retained explicitly. -/
abbrev arrowEndCotensor (C : SSet.{u}) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ (ihom (Δ[0] : SSet.{u})).obj C :=
  (pre (stdSimplex.δ i.rev)).app C

/-- A varying family of arrows with the specified endpoints over the
given parameter. -/
abbrev arrowEndpointFamily
    (p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) : Over T :=
  Over.mk (pullback.snd
    (CartesianMonoidalCategory.lift (arrowEndCotensor C 0) (arrowEndCotensor C 1))
    (CartesianMonoidalCategory.lift p q))

/-- Inclusion of a family with prescribed endpoints into the arrow cotensor. -/
abbrev arrowFamilyArrow (p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) :
    (arrowEndpointFamily p q).left ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst _ _

@[reassoc]
theorem arrowFamilyArrow_source (p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) :
    arrowFamilyArrow p q ≫ arrowEndCotensor C 0 = (arrowEndpointFamily p q).hom ≫ p := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (pullback.condition
    (f := CartesianMonoidalCategory.lift (arrowEndCotensor C 0) (arrowEndCotensor C 1))
    (g := CartesianMonoidalCategory.lift p q))
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
  exact h

@[reassoc]
theorem arrowFamilyArrow_target (p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) :
    arrowFamilyArrow p q ≫ arrowEndCotensor C 1 = (arrowEndpointFamily p q).hom ≫ q := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) (pullback.condition
    (f := CartesianMonoidalCategory.lift (arrowEndCotensor C 0) (arrowEndCotensor C 1))
    (g := CartesianMonoidalCategory.lift p q))
  simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
  exact h

private theorem pre_triangle_comp {A B D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ D) :
    (pre b).app C ≫ (pre a).app C = (pre (a ≫ b)).app C := by
  exact (congrArg (fun f ↦ f.app C) (pre_map a b)).symm

/-- Consecutive varying arrows fit together on the actual inner horn. -/
def triangleShortEdges (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    T ⟶ (ihom (horn.{u} 2 1 : SSet.{u})).obj C :=
  (isPullback_pre_of_isPushout horn₂₁.isPushout C).lift a b h

@[reassoc]
theorem triangleShortEdges_start (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    triangleShortEdges a b h ≫ (pre horn₂₁.ι₀₁).app C = a :=
  (isPullback_pre_of_isPushout horn₂₁.isPushout C).lift_fst _ _ _

@[reassoc]
theorem triangleShortEdges_finish (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    triangleShortEdges a b h ≫ (pre horn₂₁.ι₁₂).app C = b :=
  (isPullback_pre_of_isPushout horn₂₁.isPushout C).lift_snd _ _ _

/-- The original simplicial family of fillers of the given consecutive
edges. -/
abbrev triangleFillers (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) : Over T :=
  Over.mk (pullback.snd ((pre (horn.{u} 2 1).ι).app C) (triangleShortEdges a b h))

/-- The actual triangle of a filler with the specified short edges. -/
abbrev triangleFillersTriangle (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    (triangleFillers a b h).left ⟶ (ihom (Δ[2] : SSet.{u})).obj C :=
  pullback.fst _ _

@[reassoc]
theorem triangleFillersTriangle_start (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C =
      (triangleFillers a b h).hom ≫ a := by
  have hδ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
  have hP := pullback.condition (f := (pre (horn.{u} 2 1).ι).app C)
    (g := triangleShortEdges a b h)
  rw [← hδ, ← pre_triangle_comp, ← Category.assoc, hP, Category.assoc,
    triangleShortEdges_start]
  rfl

@[reassoc]
theorem triangleFillersTriangle_finish (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C =
      (triangleFillers a b h).hom ≫ b := by
  have hδ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := horn.ι_ι _ _ _
  have hP := pullback.condition (f := (pre (horn.{u} 2 1).ι).app C)
    (g := triangleShortEdges a b h)
  rw [← hδ, ← pre_triangle_comp, ← Category.assoc, hP, Category.assoc,
    triangleShortEdges_finish]
  rfl

theorem rlp_monomorphisms_triangleFillers [C.Quasicategory]
    (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (triangleFillers a b h).hom :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp.pullback_snd _ _
    (rlp_monomorphisms_restrictMappingTriangle C)

/-- Assemble the three specified maps into the family of arrows with
prescribed endpoints. -/
def arrowFamilyLift {U : SSet.{u}}
    {p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C}
    (v : U ⟶ T) (a : U ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₀ : a ≫ arrowEndCotensor C 0 = v ≫ p)
    (h₁ : a ≫ arrowEndCotensor C 1 = v ≫ q) : U ⟶ (arrowEndpointFamily p q).left :=
  pullback.lift a v (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using h₀
    · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using h₁)

@[reassoc (attr := simp)]
theorem arrowFamilyLift_arrow {U : SSet.{u}}
    {p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C}
    (v : U ⟶ T) (a : U ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (h₀ h₁) :
    arrowFamilyLift (p := p) (q := q) v a h₀ h₁ ≫ arrowFamilyArrow p q = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem arrowFamilyLift_base {U : SSet.{u}}
    {p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C}
    (v : U ⟶ T) (a : U ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (h₀ h₁) :
    arrowFamilyLift (p := p) (q := q) v a h₀ h₁ ≫ (arrowEndpointFamily p q).hom = v :=
  pullback.lift_snd _ _ _

private theorem triangleDiagonal_source :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

private theorem triangleDiagonal_target :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- Each triangle filler restricts to the long edge in the family with
the first source and the last target as its prescribed endpoints. -/
def triangleFillersDiagonal (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    triangleFillers a b h ⟶ arrowEndpointFamily (a ≫ arrowEndCotensor C 0) (b ≫ arrowEndCotensor C 1) := by
  let E := triangleFillers a b h
  let f := triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C
  have h₀ : f ≫ arrowEndCotensor C 0 = E.hom ≫ a ≫ arrowEndCotensor C 0 := by
    have he : (pre (stdSimplex.δ (1 : Fin 3))).app C ≫ arrowEndCotensor C 0 =
        (pre (stdSimplex.δ (2 : Fin 3))).app C ≫ arrowEndCotensor C 0 :=
      (pre_triangle_comp _ _).trans
        ((congrArg (fun k ↦ (pre k).app C) triangleDiagonal_source).trans
          (pre_triangle_comp _ _).symm)
    calc
      _ = triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C ≫
          arrowEndCotensor C 0 := Category.assoc _ _ _
      _ = triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C ≫
          arrowEndCotensor C 0 := congrArg (triangleFillersTriangle a b h ≫ ·) he
      _ = _ := triangleFillersTriangle_start_assoc _ _ _ _
  have h₁ : f ≫ arrowEndCotensor C 1 = E.hom ≫ b ≫ arrowEndCotensor C 1 := by
    have he : (pre (stdSimplex.δ (1 : Fin 3))).app C ≫ arrowEndCotensor C 1 =
        (pre (stdSimplex.δ (0 : Fin 3))).app C ≫ arrowEndCotensor C 1 :=
      (pre_triangle_comp _ _).trans
        ((congrArg (fun k ↦ (pre k).app C) triangleDiagonal_target).trans
          (pre_triangle_comp _ _).symm)
    calc
      _ = triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C ≫
          arrowEndCotensor C 1 := Category.assoc _ _ _
      _ = triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C ≫
          arrowEndCotensor C 1 := congrArg (triangleFillersTriangle a b h ≫ ·) he
      _ = _ := triangleFillersTriangle_finish_assoc _ _ _ _
  exact Over.homMk (arrowFamilyLift E.hom f h₀ h₁) (arrowFamilyLift_base _ _ _ _)

@[reassoc (attr := simp)]
theorem triangleFillersDiagonal_arrow (a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0) :
    (triangleFillersDiagonal a b h).left ≫ arrowFamilyArrow
      (a ≫ arrowEndCotensor C 0) (b ≫ arrowEndCotensor C 1) =
      triangleFillersTriangle a b h ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C :=
  by simp only [triangleFillersDiagonal, Over.homMk_left, arrowFamilyLift_arrow]

/-- A triangle with the prescribed two short edge restrictions lifts to
the actual filler family. -/
def triangleFillersLift {U : SSet.{u}}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[2] : SSet.{u})).obj C)
    (h₀ : q ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C = u ≫ a)
    (h₁ : q ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C = u ≫ b) :
    U ⟶ (triangleFillers a b h).left :=
  pullback.lift q u (by
    apply (isPullback_pre_of_isPushout horn₂₁.isPushout C).hom_ext
    · have he : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
      calc
        _ = q ≫ (pre (horn₂₁.ι₀₁ ≫ (horn 2 1).ι)).app C :=
          (Category.assoc _ _ _).trans (congrArg (q ≫ ·) (pre_triangle_comp _ _))
        _ = q ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C :=
          congrArg (fun k ↦ q ≫ (pre k).app C) he
        _ = u ≫ a := h₀
        _ = _ := (congrArg (u ≫ ·) (triangleShortEdges_start a b h).symm).trans (Category.assoc _ _ _).symm
    · have he : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := horn.ι_ι _ _ _
      calc
        _ = q ≫ (pre (horn₂₁.ι₁₂ ≫ (horn 2 1).ι)).app C :=
          (Category.assoc _ _ _).trans (congrArg (q ≫ ·) (pre_triangle_comp _ _))
        _ = q ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C :=
          congrArg (fun k ↦ q ≫ (pre k).app C) he
        _ = u ≫ b := h₁
        _ = _ := (congrArg (u ≫ ·) (triangleShortEdges_finish a b h).symm).trans (Category.assoc _ _ _).symm)

@[reassoc (attr := simp)]
theorem triangleFillersLift_triangle {U : SSet.{u}}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[2] : SSet.{u})).obj C) (h₀ h₁) :
    triangleFillersLift (h := h) u q h₀ h₁ ≫ triangleFillersTriangle a b h = q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem triangleFillersLift_base {U : SSet.{u}}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[2] : SSet.{u})).obj C) (h₀ h₁) :
    triangleFillersLift (h := h) u q h₀ h₁ ≫ (triangleFillers a b h).hom = u :=
  pullback.lift_snd _ _ _

theorem arrowFamily_hom_ext {U : SSet.{u}}
    {p q : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C} {a b : U ⟶ (arrowEndpointFamily p q).left}
    (hArrow : a ≫ arrowFamilyArrow p q = b ≫ arrowFamilyArrow p q)
    (hBase : a ≫ (arrowEndpointFamily p q).hom = b ≫ (arrowEndpointFamily p q).hom) : a = b :=
  pullback.hom_ext hArrow hBase

theorem triangleFillers_hom_ext {U : SSet.{u}}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {h : a ≫ arrowEndCotensor C 1 = b ≫ arrowEndCotensor C 0}
    {v w : U ⟶ (triangleFillers a b h).left}
    (hTriangle : v ≫ triangleFillersTriangle a b h = w ≫ triangleFillersTriangle a b h)
    (hBase : v ≫ (triangleFillers a b h).hom = w ≫ (triangleFillers a b h).hom) : v = w :=
  pullback.hom_ext hTriangle hBase

end

end HigherToposTheory
