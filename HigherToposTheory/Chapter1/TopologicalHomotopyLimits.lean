module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.HomotopyRepresenters
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison
public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy limits and colimits in topological categories (HTT Remark 1.2.13.3)

[HTT Remark 1.2.13.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65)
(printed p. 47) states that homotopy limits and colimits in an arbitrary
topological category `C` are determined up to equivalence by natural weak
homotopy equivalences with homotopy limits of mapping spaces:
- `Map_C(Y, X) ≃ holim_α Map_C(Y, X_α)` for homotopy limits, and
- `Map_C(X, Y) ≃ holim_α Map_C(X_α, Y)` for homotopy colimits
(referring to Remark A.3.3.13 for the precise model-categorical formulation).

This module bridges `HomotopyRepresenters` directly to actual
`C : TopologicalCategory.{u, v}` and connects it to the Book's `IsHomotopyLimit`
predicate (via injectively fibrant replacements in the Kan–Quillen model
structure on simplicial sets):
1. `topologicalContravariantHom` and `topologicalCovariantHom` exhibit the
   mapping-space functors `(ForgetEnrichment CG C)ᵒᵖ ⥤ TopCat.{u}` and
   `ForgetEnrichment CG C ⥤ TopCat.{u}`, with natural path-component
   identifications to the probe Yoneda functors of
   `TopologicalCategory.toHomotopyCategory C`.
2. `homotopyLimit_unique_of_weakZigzag` and `homotopyColimit_unique_of_weakZigzag`
   specialize `HomotopyRepresenters` to `C : TopologicalCategory.{u, v}`: any two
   objects carrying natural weak homotopy equivalence zigzags to the same space-valued
   functor are isomorphic in `TopologicalCategory.HomotopyCategory C`.
3. For any small diagram `F : I ⥤ ForgetEnrichment CG C`, `IsTopologicalHomotopyLimit`
   (resp. `IsTopologicalHomotopyColimit`) tests whether the represented cone
   `Sing(Map_C(Y, c.pt)) ⟶ Sing(Map_C(Y, F ·))` (resp.
   `Sing(Map_C(c.pt, Y)) ⟶ Sing(Map_C(F ·, Y))`) is a homotopy limit in
   `kanQuillenModelCategory` for every `Y : C`.
4. `isTopologicalHomotopyLimit_unique` and `isTopologicalHomotopyColimit_unique`
   prove directly that any two homotopy limits (resp. homotopy colimits) of `F`
   have equivalent apices in `TopologicalCategory.HomotopyCategory C`.
5. `isTopologicalHomotopyLimit_of_homotopyEquiv` and
   `isTopologicalHomotopyColimit_of_homotopyEquiv` show invariance under
   equivalences in `TopologicalCategory.HomotopyCategory C`.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial Topology SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Representable mapping-space functors on a topological category -/

section TopologicalRepresentables

variable {C : TopologicalCategory.{u, v}}

/-- The underlying morphism in `ForgetEnrichment CompactlyGeneratedWeakHausdorff C`
corresponding to a point of the enriched hom space `x ⟶[CG] y`. -/
@[expose] def forgetEnrichmentHomOfPoint {x y : C} (p : TopologicalCategory.homSpace (C := C) x y) :
    ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} x ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} y :=
  ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
    (cgHom (ContinuousMap.const PUnit.{u + 1} p))

/-- `TopologicalCategory.toHomotopyCategory C` sends `forgetEnrichmentHomOfPoint p` to
`TopologicalCategory.classOf p`. -/
@[simp]
theorem toHomotopyCategory_map_forgetEnrichmentHomOfPoint {x y : C}
    (p : TopologicalCategory.homSpace (C := C) x y) :
    (TopologicalCategory.toHomotopyCategory C).map (forgetEnrichmentHomOfPoint (C := C) p) =
      TopologicalCategory.classOf p := by
  change TopologicalCategory.classOf
    (ConcreteCategory.hom
      ((ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
          (cgHom (ContinuousMap.const PUnit.{u + 1} p)))).hom) PUnit.unit) =
    TopologicalCategory.classOf p
  rw [ForgetEnrichment.homTo_homOf]
  rfl

/-- `TopologicalCategory.toHomotopyCategory C` is full: every morphism in `HomotopyCategory C`
is the path component of a morphism in `ForgetEnrichment CompactlyGeneratedWeakHausdorff C`. -/
instance toHomotopyCategory_full (C : TopologicalCategory.{u, v}) :
    (TopologicalCategory.toHomotopyCategory C).Full where
  map_surjective {x y} f := by
    change ZerothHomotopy (TopologicalCategory.homSpace (C := C)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} x)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} y)) at f
    rcases Quot.exists_rep f with ⟨p, rfl⟩
    exact ⟨forgetEnrichmentHomOfPoint (C := C) p,
      toHomotopyCategory_map_forgetEnrichmentHomOfPoint p⟩

private theorem underlyingPoint_comp
    {X Y Z : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopologicalCategory.underlyingPoint (C := C) (f ≫ g) =
      TopologicalCategory.composePoints (C := C)
        (TopologicalCategory.underlyingPoint (C := C) f)
        (TopologicalCategory.underlyingPoint (C := C) g) :=
  rfl

private theorem cgHom_whiskerRight_apply
    {X Y : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} {z : C}
    (f : X ⟶ Y)
    (g : TopologicalCategory.homSpace (C := C)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) z) :
    cgContinuousMap
        ((λ_ (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
          (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u}
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) z) g =
      TopologicalCategory.composePoints (C := C)
        (TopologicalCategory.underlyingPoint (C := C) f) g := by
  let x := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X
  let y := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y
  have h1 : (λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) ≫
      fst (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) =
      toUnit (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) ≫
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f := by
    rw [whiskerRight_fst, ← Category.assoc]; congr 1
  have h2 : (λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) ≫
      snd (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) =
      𝟙 (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) := by
    rw [whiskerRight_snd, leftUnitor_inv_snd]
  have hpair : ((λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z))).hom g =
      (TopologicalCategory.underlyingPoint (C := C) f, g) := by
    apply Prod.ext
    · change cgContinuousMap ((λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
          (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) ≫
          fst (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) g = _
      rw [h1]; rfl
    · change cgContinuousMap ((λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
          (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) ≫
          snd (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) g = _
      rw [h2]; rfl
  change ConcreteCategory.hom (eComp CompactlyGeneratedWeakHausdorff.{u} x y z).hom
    (((λ_ (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).inv ≫
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f ▷
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z))).hom g) = _
  rw [hpair]
  rfl

private theorem cgHom_whiskerLeft_apply
    {x : C} {Y Z : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (f : TopologicalCategory.homSpace (C := C) x
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y))
    (g : Y ⟶ Z) :
    cgContinuousMap
        ((ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).inv ≫
          ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) ◁
            ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u} x
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z)) f =
      TopologicalCategory.composePoints (C := C) f
        (TopologicalCategory.underlyingPoint (C := C) g) := by
  let y := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y
  let z := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z
  have h1 : (ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
      ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
      fst (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) =
      𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) := by
    rw [whiskerLeft_fst, rightUnitor_inv_fst]
  have h2 : (ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
      ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
      snd (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
        (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) =
      toUnit (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ≫
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g := by
    rw [whiskerLeft_snd, ← Category.assoc]; congr 1
  have hpair : ((ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
      ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g)).hom f =
      (f, TopologicalCategory.underlyingPoint (C := C) g) := by
    apply Prod.ext
    · change cgContinuousMap ((ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
          ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
            ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
          fst (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) f = _
      rw [h1]; rfl
    · change cgContinuousMap ((ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
          ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
            ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
          snd (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)
            (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)) f = _
      rw [h2]; rfl
  change ConcreteCategory.hom (eComp CompactlyGeneratedWeakHausdorff.{u} x y z).hom
    (((ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
      ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ◁
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g)).hom f) = _
  rw [hpair]
  rfl

/-- Contravariant CG mapping functor `Y ↦ Map_C(Y, X)` on `ForgetEnrichment CG C`. -/
@[expose] def cgContravariantHom (X : C) :
    (ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)ᵒᵖ ⥤
      CompactlyGeneratedWeakHausdorff.{u} where
  obj Y := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop ⟶[CompactlyGeneratedWeakHausdorff.{u}] X
  map {Y Z} f :=
    (λ_ (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop ⟶[CompactlyGeneratedWeakHausdorff.{u}] X)).inv ≫
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f.unop ▷
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop ⟶[CompactlyGeneratedWeakHausdorff.{u}] X)) ≫
      eComp CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z.unop)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop) X
  map_id Y := by
    rw [unop_id, ForgetEnrichment.homTo_id]
    exact e_id_comp CompactlyGeneratedWeakHausdorff.{u}
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop) X
  map_comp {W Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro h
    change cgContinuousMap
        ((λ_ _).inv ≫ (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (g.unop ≫ f.unop) ▷ _) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _) h =
      cgContinuousMap
        ((λ_ _).inv ≫ (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g.unop ▷ _) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _)
        (cgContinuousMap
          ((λ_ _).inv ≫ (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f.unop ▷ _) ≫
            eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _) h)
    rw [cgHom_whiskerRight_apply, cgHom_whiskerRight_apply, cgHom_whiskerRight_apply,
      underlyingPoint_comp]
    have hassoc := congrArg
      (fun k ↦ cgContinuousMap k
        (TopologicalCategory.underlyingPoint (C := C) g.unop,
          (TopologicalCategory.underlyingPoint (C := C) f.unop, h)))
      (e_assoc CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z.unop)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} W.unop) X)
    exact hassoc

/-- Covariant CG mapping functor `Y ↦ Map_C(X, Y)` on `ForgetEnrichment CG C`. -/
@[expose] def cgCovariantHom (X : C) :
    ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤
      CompactlyGeneratedWeakHausdorff.{u} where
  obj Y := X ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y
  map {Y Z} f :=
    (ρ_ (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).inv ≫
      ((X ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) ◁
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f) ≫
      eComp CompactlyGeneratedWeakHausdorff.{u} X
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z)
  map_id Y := by
    rw [ForgetEnrichment.homTo_id]
    exact e_comp_id CompactlyGeneratedWeakHausdorff.{u} X
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
  map_comp {W Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro h
    change cgContinuousMap
        ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (f ≫ g)) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _) h =
      cgContinuousMap
        ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} g) ≫
          eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _)
        (cgContinuousMap
          ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f) ≫
            eComp CompactlyGeneratedWeakHausdorff.{u} _ _ _) h)
    rw [cgHom_whiskerLeft_apply, cgHom_whiskerLeft_apply, cgHom_whiskerLeft_apply,
      underlyingPoint_comp]
    have hassoc := congrArg
      (fun k ↦ cgContinuousMap k
        (h, (TopologicalCategory.underlyingPoint (C := C) f,
          TopologicalCategory.underlyingPoint (C := C) g)))
      (e_assoc CompactlyGeneratedWeakHausdorff.{u} X
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} W)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z))
    exact hassoc.symm

private theorem cgContravariantHom_map_apply (X : C)
    {Y Z : (ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)ᵒᵖ} (f : Y ⟶ Z)
    (h : TopologicalCategory.homSpace (C := C)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop) X) :
    cgContinuousMap ((cgContravariantHom X).map f) h =
      TopologicalCategory.composePoints (C := C)
        (TopologicalCategory.underlyingPoint (C := C) f.unop) h :=
  cgHom_whiskerRight_apply f.unop h

private theorem cgCovariantHom_map_apply (X : C)
    {Y Z : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (f : Y ⟶ Z)
    (h : TopologicalCategory.homSpace (C := C) X
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)) :
    cgContinuousMap ((cgCovariantHom X).map f) h =
      TopologicalCategory.composePoints (C := C) h
        (TopologicalCategory.underlyingPoint (C := C) f) :=
  cgHom_whiskerLeft_apply h f

/-- Contravariant space-valued mapping functor `Y ↦ Map_C(Y, X)` into `TopCat`. -/
abbrev topologicalContravariantHom (X : C) :
    (ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)ᵒᵖ ⥤ TopCat.{u} :=
  cgContravariantHom X ⋙ cgForgetToTop

/-- Covariant space-valued mapping functor `Y ↦ Map_C(X, Y)` into `TopCat`. -/
abbrev topologicalCovariantHom (X : C) :
    ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤ TopCat.{u} :=
  cgCovariantHom X ⋙ cgForgetToTop

/-- Path components of `topologicalContravariantHom X` naturally match the probe Yoneda
functor of `TopologicalCategory.toHomotopyCategory C`. -/
def topologicalContravariantHom_componentsIso (X : C) :
    topologicalContravariantHom X ⋙ HomotopyRepresenters.components ≅
      HomotopyRepresenters.probes (TopologicalCategory.toHomotopyCategory C)
        (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} X) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro Y Z f
    apply ConcreteCategory.hom_ext
    intro p
    rcases Quot.exists_rep p with ⟨g, rfl⟩
    change ZerothHomotopy.mk (cgContinuousMap ((cgContravariantHom X).map f) g) =
      (TopologicalCategory.toHomotopyCategory C).map f.unop ≫ TopologicalCategory.classOf g
    rw [cgContravariantHom_map_apply, TopologicalCategory.toHomotopyCategory_map]
    rfl)

/-- Path components of `topologicalCovariantHom X` naturally match the covariant probe
functor of `TopologicalCategory.toHomotopyCategory C`. -/
def topologicalCovariantHom_componentsIso (X : C) :
    topologicalCovariantHom X ⋙ HomotopyRepresenters.components ≅
      TopologicalCategory.toHomotopyCategory C ⋙
        coyoneda.obj (op (TopologicalCategory.toHo X)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro Y Z f
    apply ConcreteCategory.hom_ext
    intro p
    rcases Quot.exists_rep p with ⟨g, rfl⟩
    change ZerothHomotopy.mk (cgContinuousMap ((cgCovariantHom X).map f) g) =
      TopologicalCategory.classOf g ≫ (TopologicalCategory.toHomotopyCategory C).map f
    rw [cgCovariantHom_map_apply, TopologicalCategory.toHomotopyCategory_map]
    rfl)

/-- **HTT Remark 1.2.13.3 (uniqueness via natural weak equivalence zigzag, limits)**:
if two objects `X, X'` of a topological category `C` admit natural weak homotopy equivalence
zigzags `Map_C(-, X) ≃ T` and `Map_C(-, X') ≃ T` to the same space-valued functor `T`, then
`X` and `X'` are equivalent in `C` (isomorphic in `TopologicalCategory.HomotopyCategory C`). -/
theorem homotopyLimit_unique_of_weakZigzag {X X' : C}
    (T : (ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)ᵒᵖ ⥤ TopCat.{u})
    (hX : HomotopyRepresenters.WeakZigzag (topologicalContravariantHom X) T)
    (hX' : HomotopyRepresenters.WeakZigzag (topologicalContravariantHom X') T) :
    Nonempty (TopologicalCategory.toHo X ≅ TopologicalCategory.toHo X') :=
  HomotopyRepresenters.limit_representers_iso (TopologicalCategory.toHomotopyCategory C)
    (topologicalContravariantHom_componentsIso X).symm
    (topologicalContravariantHom_componentsIso X').symm
    (.trans _ _ _ hX (.symm _ _ hX'))

/-- **HTT Remark 1.2.13.3 (uniqueness via natural weak equivalence zigzag, colimits)**:
dually, if `Map_C(X, -) ≃ T` and `Map_C(X', -) ≃ T` naturally in `Y`, then `X` and `X'` are
equivalent in `C` (isomorphic in `TopologicalCategory.HomotopyCategory C`). -/
theorem homotopyColimit_unique_of_weakZigzag {X X' : C}
    (T : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤ TopCat.{u})
    (hX : HomotopyRepresenters.WeakZigzag (topologicalCovariantHom X) T)
    (hX' : HomotopyRepresenters.WeakZigzag (topologicalCovariantHom X') T) :
    Nonempty (TopologicalCategory.toHo X ≅ TopologicalCategory.toHo X') :=
  HomotopyRepresenters.colimit_representers_iso (TopologicalCategory.toHomotopyCategory C)
    (topologicalCovariantHom_componentsIso X).symm
    (topologicalCovariantHom_componentsIso X').symm
    (.trans _ _ _ hX (.symm _ _ hX'))

end TopologicalRepresentables

/-! ### Homotopy limits and colimits of diagrams in a topological category (Remark 1.2.13.3 & A.3.3.13) -/

section DiagramHomotopyLimits

attribute [local instance] kanQuillenModelCategory

variable {C : TopologicalCategory.{u, v}} {I : Type u} [SmallCategory I]

/-- The represented diagram `α ↦ Sing(Map_C(Y, F α))` of simplicial sets for a diagram `F`
in a topological category `C` and a test object `Y : C`. -/
@[expose] def representedLimitDiagram (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) (Y : C) :
    I ⥤ SSet.{u} :=
  F ⋙ cgCovariantHom Y ⋙ cgSingular

/-- Precomposition by a morphism `f : Y' ⟶ Y` in `ForgetEnrichment CG C` induces a natural
transformation of represented limit diagrams `representedLimitDiagram F Y ⟶ representedLimitDiagram F Y'`. -/
def representedLimitDiagramMap (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {Y' Y : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (f : Y' ⟶ Y) :
    representedLimitDiagram F (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) ⟶
      representedLimitDiagram F (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y') where
  app α := cgSingular.map ((cgContravariantHom
    (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α))).map f.op)
  naturality α β u := by
    dsimp only [representedLimitDiagram, Functor.comp_map]
    rw [← cgSingular.map_comp, ← cgSingular.map_comp]
    congr 1
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro h
    change cgContinuousMap ((cgContravariantHom _).map f.op)
        (cgContinuousMap ((cgCovariantHom _).map (F.map u)) h) =
      cgContinuousMap ((cgCovariantHom _).map (F.map u))
        (cgContinuousMap ((cgContravariantHom _).map f.op) h)
    rw [cgContravariantHom_map_apply, cgCovariantHom_map_apply, cgCovariantHom_map_apply,
      cgContravariantHom_map_apply]
    have hassoc := congrArg
      (fun k ↦ cgContinuousMap k
        (TopologicalCategory.underlyingPoint (C := C) f,
          (h, TopologicalCategory.underlyingPoint (C := C) (F.map u))))
      (e_assoc CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α))
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj β)))
    exact hassoc.symm

/-- The represented cone `Sing(Map_C(Y, c.pt)) ⟶ Sing(Map_C(Y, F ·))` induced by a cone `c`
over `F` in `ForgetEnrichment CG C`. -/
@[expose] def representedLimitCone {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (c : Cone F) (Y : C) : Cone (representedLimitDiagram F Y) :=
  (cgCovariantHom Y ⋙ cgSingular).mapCone c

/-- **HTT Remark 1.2.13.3 / Remark A.3.3.13 (homotopy limit in a topological category)**:
a cone `c` over `F` exhibits `c.pt` as a homotopy limit of `F` in `C` if for every test
object `Y : C`, the represented cone `Sing(Map_C(Y, c.pt)) ⟶ Sing(Map_C(Y, F ·))` is a
homotopy limit in the Kan–Quillen model structure on simplicial sets. -/
@[expose] def IsTopologicalHomotopyLimit {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (c : Cone F) : Prop :=
  ∀ Y : C, @IsHomotopyLimit I _ SSet.{u} _ kanQuillenModelCategory.{u} _
    (representedLimitDiagram F Y) (representedLimitCone c Y)

/-- The dual represented diagram `αᵒᵖ ↦ Sing(Map_C(F α, Y))` for homotopy colimits. -/
@[expose] def representedColimitDiagram (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) (Y : C) :
    Iᵒᵖ ⥤ SSet.{u} :=
  F.op ⋙ cgContravariantHom Y ⋙ cgSingular

/-- Postcomposition by `f : Y ⟶ Y'` induces a natural transformation of represented
colimit diagrams `representedColimitDiagram F Y ⟶ representedColimitDiagram F Y'`. -/
def representedColimitDiagramMap (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {Y Y' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (f : Y ⟶ Y') :
    representedColimitDiagram F (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) ⟶
      representedColimitDiagram F (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y') where
  app α := cgSingular.map ((cgCovariantHom
    (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α.unop))).map f)
  naturality α β u := by
    dsimp only [representedColimitDiagram, Functor.comp_map]
    rw [← cgSingular.map_comp, ← cgSingular.map_comp]
    congr 1
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro h
    change cgContinuousMap ((cgCovariantHom _).map f)
        (cgContinuousMap ((cgContravariantHom _).map (F.map u.unop).op) h) =
      cgContinuousMap ((cgContravariantHom _).map (F.map u.unop).op)
        (cgContinuousMap ((cgCovariantHom _).map f) h)
    rw [cgCovariantHom_map_apply, cgContravariantHom_map_apply, cgContravariantHom_map_apply,
      cgCovariantHom_map_apply]
    have hassoc := congrArg
      (fun k ↦ cgContinuousMap k
        (TopologicalCategory.underlyingPoint (C := C) (F.map u.unop),
          (h, TopologicalCategory.underlyingPoint (C := C) f)))
      (e_assoc CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj β.unop))
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α.unop))
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'))
    exact hassoc

/-- The represented cone `Sing(Map_C(c.pt, Y)) ⟶ Sing(Map_C(F ·, Y))` induced by a cocone `c`
under `F` in `ForgetEnrichment CG C`. -/
@[expose] def representedColimitCone {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (c : Cocone F) (Y : C) : Cone (representedColimitDiagram F Y) where
  pt := cgSingular.obj ((cgContravariantHom Y).obj (op c.pt))
  π :=
    { app := fun α ↦ cgSingular.map ((cgContravariantHom Y).map (c.ι.app α.unop).op)
      naturality := fun α β u ↦ by
        dsimp only [Functor.const_obj_map, Category.id_comp, representedColimitDiagram,
          Functor.comp_map, Functor.op_map]
        rw [← cgSingular.map_comp, ← (cgContravariantHom Y).map_comp, ← op_comp, c.w u.unop]
        exact Category.id_comp _ }

/-- **HTT Remark 1.2.13.3 / Remark A.3.3.13 (homotopy colimit in a topological category)**:
a cocone `c` under `F` exhibits `c.pt` as a homotopy colimit of `F` in `C` if for every test
object `Y : C`, the represented cone `Sing(Map_C(c.pt, Y)) ⟶ Sing(Map_C(F ·, Y))` is a
homotopy limit in the Kan–Quillen model structure on simplicial sets. -/
@[expose] def IsTopologicalHomotopyColimit {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (c : Cocone F) : Prop :=
  ∀ Y : C, @IsHomotopyLimit Iᵒᵖ _ SSet.{u} _ kanQuillenModelCategory.{u} _
    (representedColimitDiagram F Y) (representedColimitCone c Y)

private theorem kanBoundary_rlp_local :
    @MorphismProperty.rlp SSet.{u} _ SSet.modelCategoryQuillen.I.{u} =
      @trivialFibrations SSet.{u} _ kanQuillenModelCategory.{u}.categoryWithFibrations
        kanQuillenModelCategory.{u}.categoryWithWeakEquivalences := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

private theorem kanLocallyPresentable_local : IsLocallyPresentable.{u} SSet.{u} := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

private theorem mapπ₀_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.π₀) :
    SSet.mapπ₀ (f ≫ g) x = SSet.mapπ₀ g (SSet.mapπ₀ f x) :=
  ConcreteCategory.congr_hom (SSet.π₀Functor.map_comp f g) x

private theorem bijective_mapπ₀_of_kanWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : WeakEquivalence f) :
    Function.Bijective (SSet.mapπ₀ f) := by
  have hW : simplicialGeometricWeakEquivalences f := (weakEquivalence_iff f).1 hf
  have hIso : IsIso (toKanHomotopyCategory.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hW
  exact bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory f hIso

private theorem piZero_homotopyLimit_equiv_natural {K : Type u} [SmallCategory K]
    {G G' : K ⥤ SSet.{u}} (η : G ⟶ G')
    {s₁ s₂ : Cone G} {s₁' s₂' : Cone G'}
    (R : InjectiveFibrantReplacement G)
    (R' : InjectiveFibrantReplacement G')
    (h₁ : WeakEquivalence (R.comparison s₁))
    (h₂ : WeakEquivalence (R.comparison s₂))
    (h₁' : WeakEquivalence (R'.comparison s₁'))
    (h₂' : WeakEquivalence (R'.comparison s₂'))
    (u₁ : s₁.pt ⟶ s₁'.pt) (u₂ : s₂.pt ⟶ s₂'.pt)
    (hu₁ : ∀ k, s₁.π.app k ≫ η.app k = u₁ ≫ s₁'.π.app k)
    (hu₂ : ∀ k, s₂.π.app k ≫ η.app k = u₂ ≫ s₂'.π.app k) :
    let e₁ := Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence (R.comparison s₁) h₁)
    let e₂ := Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence (R.comparison s₂) h₂)
    let e₁' := Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence (R'.comparison s₁') h₁')
    let e₂' := Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence (R'.comparison s₂') h₂')
    ∀ x : s₁.pt.π₀, SSet.mapπ₀ u₂ (e₂.symm (e₁ x)) = e₂'.symm (e₁' (SSet.mapπ₀ u₁ x)) := by
  let := kanLocallyPresentable_local.{u}
  have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  obtain ⟨M, _, _, _, _, hcof, hweak, hfib, _⟩ :=
    exists_injectiveDiagramModelCategory K SSet.{u}
      SSet.modelCategoryQuillen.I.{u} SSet.modelCategoryQuillen.J.{u}
      kanBoundary_rlp_local SSet.modelCategoryQuillen.fibrations_eq.symm
  let := M
  let d := factorizationData (trivialCofibrations (K ⥤ SSet.{u})) (fibrations (K ⥤ SSet.{u}))
    (terminal.from G)
  have hdFib : IsFibrant d.Z := (fibration_iff _).2 (by
    rw [Subsingleton.elim (terminal.from d.Z) d.p]
    exact d.hp)
  have hRFib : IsFibrant R.diagram := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst K terminalIsTerminal),
      fibration_iff, hfib]
    exact R.fibrant
  have hR'Fib : IsFibrant R'.diagram := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst K terminalIsTerminal),
      fibration_iff, hfib]
    exact R'.fibrant
  have hLiftR : HasLiftingProperty d.i (terminal.from R.diagram) :=
    hasLiftingProperty_of_wfs _ _ d.hi (mem_fibrations _)
  let sqR : CommSq R.hom d.i (terminal.from R.diagram) (terminal.from d.Z) :=
    ⟨Subsingleton.elim _ _⟩
  let lR : d.Z ⟶ R.diagram := sqR.lift
  have hlR : d.i ≫ lR = R.hom := sqR.fac_left
  have hLiftR' : HasLiftingProperty d.i (terminal.from R'.diagram) :=
    hasLiftingProperty_of_wfs _ _ d.hi (mem_fibrations _)
  let sqR' : CommSq (η ≫ R'.hom) d.i (terminal.from R'.diagram) (terminal.from d.Z) :=
    ⟨Subsingleton.elim _ _⟩
  let lR' : d.Z ⟶ R'.diagram := sqR'.lift
  have hlR' : d.i ≫ lR' = η ≫ R'.hom := sqR'.fac_left
  have hadj : IsQuillenAdjunction (constLimAdj (J := K) (C := SSet.{u})) := by
    constructor
    · intro X Y f hf; rw [hcof]; exact fun _ ↦ hf
    · intro X Y f hf
      change cofibrations (K ⥤ SSet.{u}) _ ∧ weakEquivalences (K ⥤ SSet.{u}) _
      rw [hcof, hweak]; exact ⟨fun _ ↦ hf.1, fun _ ↦ hf.2⟩
  have hdiW : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  have hRW : WeakEquivalence R.hom := (weakEquivalence_iff _).2 (hweak ▸ R.weakEquivalence)
  have hlRW : WeakEquivalence lR := weakEquivalence_of_precomp_of_fac hlR
  have hlimR : WeakEquivalence (limMap lR) := hadj.map_fibrant_weakEquivalence lR
  have hbijLimR := bijective_mapπ₀_of_kanWeakEquivalence (limMap lR) hlimR
  let c₁d : s₁.pt ⟶ limit d.Z := limit.lift d.Z ((Cone.postcompose d.i).obj s₁)
  let c₂d : s₂.pt ⟶ limit d.Z := limit.lift d.Z ((Cone.postcompose d.i).obj s₂)
  have hc₁R : c₁d ≫ limMap lR = R.comparison s₁ := by
    apply limit.hom_ext; intro k
    simp [c₁d, InjectiveFibrantReplacement.comparison, hlR]
  have hc₂R : c₂d ≫ limMap lR = R.comparison s₂ := by
    apply limit.hom_ext; intro k
    simp [c₂d, InjectiveFibrantReplacement.comparison, hlR]
  have hc₁R' : c₁d ≫ limMap lR' = u₁ ≫ R'.comparison s₁' := by
    apply limit.hom_ext; intro k
    simp only [Category.assoc, limMap_π, limit.lift_π_assoc, c₁d,
      InjectiveFibrantReplacement.comparison, Cone.postcompose_obj_π, NatTrans.comp_app]
    rw [← NatTrans.comp_app, hlR', NatTrans.comp_app, ← Category.assoc, hu₁, Category.assoc,
      limit.lift_π]
    rfl
  have hc₂R' : c₂d ≫ limMap lR' = u₂ ≫ R'.comparison s₂' := by
    apply limit.hom_ext; intro k
    simp only [Category.assoc, limMap_π, limit.lift_π_assoc, c₂d,
      InjectiveFibrantReplacement.comparison, Cone.postcompose_obj_π, NatTrans.comp_app]
    rw [← NatTrans.comp_app, hlR', NatTrans.comp_app, ← Category.assoc, hu₂, Category.assoc,
      limit.lift_π]
    rfl
  intro e₁ e₂ e₁' e₂' x
  set y : s₂.pt.π₀ := e₂.symm (e₁ x)
  have hxyR : SSet.mapπ₀ (R.comparison s₂) y = SSet.mapπ₀ (R.comparison s₁) x :=
    e₂.apply_symm_apply (e₁ x)
  have hxyD : SSet.mapπ₀ c₂d y = SSet.mapπ₀ c₁d x := by
    apply hbijLimR.1
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, hc₂R, hc₁R]
    exact hxyR
  apply e₂'.injective
  rw [Equiv.apply_symm_apply]
  change SSet.mapπ₀ (R'.comparison s₂') (SSet.mapπ₀ u₂ y) =
    SSet.mapπ₀ (R'.comparison s₁') (SSet.mapπ₀ u₁ x)
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← hc₂R', ← hc₁R', mapπ₀_comp_apply, mapπ₀_comp_apply,
    hxyD]

/-- **HTT Remark 1.2.13.3 (uniqueness of homotopy limits in a topological category)**:
if two cones `c₁, c₂ : Cone F` over a small diagram `F` in `ForgetEnrichment CG C` both
satisfy `IsTopologicalHomotopyLimit`, then their apices are equivalent in `C` (isomorphic in
`TopologicalCategory.HomotopyCategory C`). -/
theorem isTopologicalHomotopyLimit_unique {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {c₁ c₂ : Cone F} (h₁ : IsTopologicalHomotopyLimit c₁) (h₂ : IsTopologicalHomotopyLimit c₂) :
    Nonempty (TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt) ≅
      TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)) := by
  let := kanLocallyPresentable_local.{u}
  have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let rep (Y : C) : InjectiveFibrantReplacement (representedLimitDiagram F Y) :=
    Classical.choice (exists_injectiveFibrantReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedLimitDiagram F Y))
  have hW₁ (Y : C) : WeakEquivalence ((rep Y).comparison (representedLimitCone c₁ Y)) :=
    (isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedLimitCone c₁ Y) (rep Y)).1 (h₁ Y)
  have hW₂ (Y : C) : WeakEquivalence ((rep Y).comparison (representedLimitCone c₂ Y)) :=
    (isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedLimitCone c₂ Y) (rep Y)).1 (h₂ Y)
  let singToHo (Y X : C) :
      (cgSingular.obj (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] X)).π₀ ≃
        (TopologicalCategory.toHo Y ⟶ TopologicalCategory.toHo X) :=
    (SSet.π₀Functor.mapIso (cgSingularIso.app (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] X))).toEquiv.trans
      TopCat.zerothHomotopyEquiv.symm
  have hsing_nat {Y' Y : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} {X : C}
      (f : Y' ⟶ Y)
      (p : (cgSingular.obj (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] X)).π₀) :
      singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y') X
        (SSet.mapπ₀ (cgSingular.map ((cgContravariantHom X).map f.op)) p) =
        (TopologicalCategory.toHomotopyCategory C).map f ≫
          singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) X p := by
    induction p using SSet.π₀.rec with | mk v =>
    let q := TopCat.toSSetObj₀Equiv ((cgSingularIso.hom.app
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] X)).app (op ⦋0⦌) v)
    have hL : singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) X (SSet.π₀.mk v) =
        TopologicalCategory.classOf q := by
      change TopCat.zerothHomotopyEquiv.symm
        (SSet.mapπ₀ (cgSingularIso.hom.app _) (SSet.π₀.mk v)) = _
      rw [SSet.mapπ₀_mk]
      exact TopCat.zerothHomotopyEquiv_symm_mk _
    have hnatv : (cgSingularIso.hom.app ((cgContravariantHom X).obj (op Y'))).app (op ⦋0⦌)
        ((cgSingular.map ((cgContravariantHom X).map f.op)).app (op ⦋0⦌) v) =
        (TopCat.toSSet.map (cgForgetToTop.map ((cgContravariantHom X).map f.op))).app (op ⦋0⦌)
          ((cgSingularIso.hom.app ((cgContravariantHom X).obj (op Y))).app (op ⦋0⦌) v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (cgSingularIso.hom.naturality ((cgContravariantHom X).map f.op)) (op ⦋0⦌)) v
    have hR : singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y') X
          (SSet.mapπ₀ (cgSingular.map ((cgContravariantHom X).map f.op)) (SSet.π₀.mk v)) =
        TopologicalCategory.classOf (cgContinuousMap ((cgContravariantHom X).map f.op) q) := by
      rw [SSet.mapπ₀_mk]
      change TopCat.zerothHomotopyEquiv.symm
        (SSet.mapπ₀ (cgSingularIso.hom.app ((cgContravariantHom X).obj (op Y')))
          (SSet.π₀.mk _)) = _
      rw [SSet.mapπ₀_mk]
      exact (congrArg (fun z ↦ TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk z)) hnatv).trans
        (TopCat.zerothHomotopyEquiv_symm_mk _)
    rw [hL, hR]
    change TopologicalCategory.classOf (cgContinuousMap ((cgContravariantHom X).map f.op) q) = _
    rw [cgContravariantHom_map_apply, TopologicalCategory.toHomotopyCategory_map]
    rfl
  let eqComp (Y : C) :
      (cgSingular.obj (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).π₀ ≃
        (cgSingular.obj (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)).π₀ :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence _ (hW₁ Y))).trans
      (Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence _ (hW₂ Y))).symm
  let probeIso :
      HomotopyRepresenters.probes (TopologicalCategory.toHomotopyCategory C) c₁.pt ≅
        HomotopyRepresenters.probes (TopologicalCategory.toHomotopyCategory C) c₂.pt :=
    NatIso.ofComponents
      (fun Y ↦ ((singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).symm.trans
        ((eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)).trans
          (singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)))).toIso)
      (by
        intro Y Y' f
        apply ConcreteCategory.hom_ext
        intro φ
        set p := (singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).symm φ
        have hφ : φ = singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt) p :=
          (Equiv.apply_symm_apply _ φ).symm
        let u₁ := cgSingular.map ((cgContravariantHom
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).map f)
        let u₂ := cgSingular.map ((cgContravariantHom
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)).map f)
        have hnat := piZero_homotopyLimit_equiv_natural
          (representedLimitDiagramMap F f.unop)
          (rep (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop))
          (rep (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop))
          (hW₁ _) (hW₂ _) (hW₁ _) (hW₂ _) u₁ u₂
          (fun α ↦ by
            dsimp only [representedLimitCone, representedLimitDiagramMap, Functor.mapCone_π_app,
              Functor.comp_map, u₁]
            rw [← cgSingular.map_comp, ← cgSingular.map_comp]
            congr 1
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro h
            change cgContinuousMap ((cgContravariantHom _).map f)
                (cgContinuousMap ((cgCovariantHom _).map (c₁.π.app α)) h) =
              cgContinuousMap ((cgCovariantHom _).map (c₁.π.app α))
                (cgContinuousMap ((cgContravariantHom _).map f) h)
            rw [cgContravariantHom_map_apply, cgCovariantHom_map_apply, cgCovariantHom_map_apply,
              cgContravariantHom_map_apply]
            have hassoc := congrArg
              (fun k ↦ cgContinuousMap k
                (TopologicalCategory.underlyingPoint (C := C) f.unop,
                  (h, TopologicalCategory.underlyingPoint (C := C) (c₁.π.app α))))
              (e_assoc CompactlyGeneratedWeakHausdorff.{u}
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α)))
            exact hassoc.symm)
          (fun α ↦ by
            dsimp only [representedLimitCone, representedLimitDiagramMap, Functor.mapCone_π_app,
              Functor.comp_map, u₂]
            rw [← cgSingular.map_comp, ← cgSingular.map_comp]
            congr 1
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro h
            change cgContinuousMap ((cgContravariantHom _).map f)
                (cgContinuousMap ((cgCovariantHom _).map (c₂.π.app α)) h) =
              cgContinuousMap ((cgCovariantHom _).map (c₂.π.app α))
                (cgContinuousMap ((cgContravariantHom _).map f) h)
            rw [cgContravariantHom_map_apply, cgCovariantHom_map_apply, cgCovariantHom_map_apply,
              cgContravariantHom_map_apply]
            have hassoc := congrArg
              (fun k ↦ cgContinuousMap k
                (TopologicalCategory.underlyingPoint (C := C) f.unop,
                  (h, TopologicalCategory.underlyingPoint (C := C) (c₂.π.app α))))
              (e_assoc CompactlyGeneratedWeakHausdorff.{u}
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α)))
            exact hassoc.symm)
          p
        have hstep1 := hsing_nat (X := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
          f.unop p
        have hstep2 := hsing_nat (X := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
          f.unop (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop) p)
        change singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
            (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop)
              ((singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'.unop)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).symm
                ((TopologicalCategory.toHomotopyCategory C).map f.unop ≫ φ))) =
          (TopologicalCategory.toHomotopyCategory C).map f.unop ≫
            singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop)
              (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
              (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y.unop) p)
        rw [hφ, ← hstep1, Equiv.symm_apply_apply, ← hstep2]
        exact congrArg (singToHo _ _) (hnat.symm))
  exact ⟨HomotopyRepresenters.isoOfProbeIso (TopologicalCategory.toHomotopyCategory C) probeIso⟩

/-- **HTT Remark 1.2.13.3 (uniqueness of homotopy colimits in a topological category)**:
if two cocones `c₁, c₂ : Cocone F` under a small diagram `F` in `ForgetEnrichment CG C` both
satisfy `IsTopologicalHomotopyColimit`, then their apices are equivalent in `C` (isomorphic in
`TopologicalCategory.HomotopyCategory C`). -/
theorem isTopologicalHomotopyColimit_unique {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {c₁ c₂ : Cocone F} (h₁ : IsTopologicalHomotopyColimit c₁)
    (h₂ : IsTopologicalHomotopyColimit c₂) :
    Nonempty (TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt) ≅
      TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)) := by
  let := kanLocallyPresentable_local.{u}
  have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let rep (Y : C) : InjectiveFibrantReplacement (representedColimitDiagram F Y) :=
    Classical.choice (exists_injectiveFibrantReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedColimitDiagram F Y))
  have hW₁ (Y : C) : WeakEquivalence ((rep Y).comparison (representedColimitCone c₁ Y)) :=
    (isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedColimitCone c₁ Y) (rep Y)).1 (h₁ Y)
  have hW₂ (Y : C) : WeakEquivalence ((rep Y).comparison (representedColimitCone c₂ Y)) :=
    (isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp_local
      SSet.modelCategoryQuillen.fibrations_eq.symm (representedColimitCone c₂ Y) (rep Y)).1 (h₂ Y)
  let singToHo (X Y : C) :
      (cgSingular.obj (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).π₀ ≃
        (TopologicalCategory.toHo X ⟶ TopologicalCategory.toHo Y) :=
    (SSet.π₀Functor.mapIso (cgSingularIso.app (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y))).toEquiv.trans
      TopCat.zerothHomotopyEquiv.symm
  have hsing_nat {X : C} {Y Y' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
      (f : Y ⟶ Y')
      (p : (cgSingular.obj (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).π₀) :
      singToHo X (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')
        (SSet.mapπ₀ (cgSingular.map ((cgCovariantHom X).map f)) p) =
        singToHo X (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) p ≫
          (TopologicalCategory.toHomotopyCategory C).map f := by
    induction p using SSet.π₀.rec with | mk v =>
    let q := TopCat.toSSetObj₀Equiv ((cgSingularIso.hom.app
      (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).app (op ⦋0⦌) v)
    have hL : singToHo X (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) (SSet.π₀.mk v) =
        TopologicalCategory.classOf q := by
      change TopCat.zerothHomotopyEquiv.symm
        (SSet.mapπ₀ (cgSingularIso.hom.app _) (SSet.π₀.mk v)) = _
      rw [SSet.mapπ₀_mk]
      exact TopCat.zerothHomotopyEquiv_symm_mk _
    have hnatv : (cgSingularIso.hom.app ((cgCovariantHom X).obj Y')).app (op ⦋0⦌)
        ((cgSingular.map ((cgCovariantHom X).map f)).app (op ⦋0⦌) v) =
        (TopCat.toSSet.map (cgForgetToTop.map ((cgCovariantHom X).map f))).app (op ⦋0⦌)
          ((cgSingularIso.hom.app ((cgCovariantHom X).obj Y)).app (op ⦋0⦌) v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (cgSingularIso.hom.naturality ((cgCovariantHom X).map f)) (op ⦋0⦌)) v
    have hR : singToHo X (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')
          (SSet.mapπ₀ (cgSingular.map ((cgCovariantHom X).map f)) (SSet.π₀.mk v)) =
        TopologicalCategory.classOf (cgContinuousMap ((cgCovariantHom X).map f) q) := by
      rw [SSet.mapπ₀_mk]
      change TopCat.zerothHomotopyEquiv.symm
        (SSet.mapπ₀ (cgSingularIso.hom.app ((cgCovariantHom X).obj Y'))
          (SSet.π₀.mk _)) = _
      rw [SSet.mapπ₀_mk]
      exact (congrArg (fun z ↦ TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk z)) hnatv).trans
        (TopCat.zerothHomotopyEquiv_symm_mk _)
    rw [hL, hR]
    change TopologicalCategory.classOf (cgContinuousMap ((cgCovariantHom X).map f) q) = _
    rw [cgCovariantHom_map_apply, TopologicalCategory.toHomotopyCategory_map]
    rfl
  let eqComp (Y : C) :
      (cgSingular.obj (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).π₀ ≃
        (cgSingular.obj (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).π₀ :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence _ (hW₁ Y))).trans
      (Equiv.ofBijective _ (bijective_mapπ₀_of_kanWeakEquivalence _ (hW₂ Y))).symm
  let coprobeIso :
      TopologicalCategory.toHomotopyCategory C ⋙
          coyoneda.obj (op (TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt))) ≅
        TopologicalCategory.toHomotopyCategory C ⋙
          coyoneda.obj (op (TopologicalCategory.toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt))) :=
    NatIso.ofComponents
      (fun Y ↦ ((singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).symm.trans
        ((eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).trans
          (singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)))).toIso)
      (by
        intro Y Y' f
        apply ConcreteCategory.hom_ext
        intro φ
        set p := (singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)).symm φ
        have hφ : φ = singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) p :=
          (Equiv.apply_symm_apply _ φ).symm
        let u₁ := cgSingular.map ((cgCovariantHom
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)).map f)
        let u₂ := cgSingular.map ((cgCovariantHom
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)).map f)
        have hnat := piZero_homotopyLimit_equiv_natural
          (representedColimitDiagramMap F f)
          (rep (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y))
          (rep (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'))
          (hW₁ _) (hW₂ _) (hW₁ _) (hW₂ _) u₁ u₂
          (fun α ↦ by
            dsimp only [representedColimitCone, representedColimitDiagramMap, u₁]
            rw [← cgSingular.map_comp, ← cgSingular.map_comp]
            congr 1
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro h
            change cgContinuousMap ((cgCovariantHom _).map f)
                (cgContinuousMap ((cgContravariantHom _).map (c₁.ι.app α.unop).op) h) =
              cgContinuousMap ((cgContravariantHom _).map (c₁.ι.app α.unop).op)
                (cgContinuousMap ((cgCovariantHom _).map f) h)
            rw [cgCovariantHom_map_apply, cgContravariantHom_map_apply, cgContravariantHom_map_apply,
              cgCovariantHom_map_apply]
            have hassoc := congrArg
              (fun k ↦ cgContinuousMap k
                (TopologicalCategory.underlyingPoint (C := C) (c₁.ι.app α.unop),
                  (h, TopologicalCategory.underlyingPoint (C := C) f)))
              (e_assoc CompactlyGeneratedWeakHausdorff.{u}
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α.unop))
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'))
            exact hassoc)
          (fun α ↦ by
            dsimp only [representedColimitCone, representedColimitDiagramMap, u₂]
            rw [← cgSingular.map_comp, ← cgSingular.map_comp]
            congr 1
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro h
            change cgContinuousMap ((cgCovariantHom _).map f)
                (cgContinuousMap ((cgContravariantHom _).map (c₂.ι.app α.unop).op) h) =
              cgContinuousMap ((cgContravariantHom _).map (c₂.ι.app α.unop).op)
                (cgContinuousMap ((cgCovariantHom _).map f) h)
            rw [cgCovariantHom_map_apply, cgContravariantHom_map_apply, cgContravariantHom_map_apply,
              cgCovariantHom_map_apply]
            have hassoc := congrArg
              (fun k ↦ cgContinuousMap k
                (TopologicalCategory.underlyingPoint (C := C) (c₂.ι.app α.unop),
                  (h, TopologicalCategory.underlyingPoint (C := C) f)))
              (e_assoc CompactlyGeneratedWeakHausdorff.{u}
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (F.obj α.unop))
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y'))
            exact hassoc)
          p
        have hstep1 := hsing_nat (X := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
          f p
        have hstep2 := hsing_nat (X := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
          f (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) p)
        change singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')
            (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')
              ((singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₁.pt)
                (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y')).symm
                (φ ≫ (TopologicalCategory.toHomotopyCategory C).map f))) =
          singToHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} c₂.pt)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
            (eqComp (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) p) ≫
            (TopologicalCategory.toHomotopyCategory C).map f
        rw [hφ, ← hstep1, Equiv.symm_apply_apply, ← hstep2]
        exact congrArg (singToHo _ _) (hnat.symm))
  let Q := TopologicalCategory.toHomotopyCategory C
  let f : Q.obj c₁.pt ⟶ Q.obj c₂.pt := coprobeIso.inv.app c₂.pt (𝟙 _)
  let g : Q.obj c₂.pt ⟶ Q.obj c₁.pt := coprobeIso.hom.app c₁.pt (𝟙 _)
  have act {x' y' z' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
      (t : Q ⋙ coyoneda.obj (op (Q.obj x')) ⟶ Q ⋙ coyoneda.obj (op (Q.obj y')))
      (k : Q.obj x' ⟶ Q.obj z') : t.app z' k = t.app x' (𝟙 _) ≫ k := by
    obtain ⟨l, rfl⟩ := Q.map_surjective k
    have ht := ConcreteCategory.congr_hom (t.naturality l) (𝟙 (Q.obj x'))
    change t.app z' (𝟙 _ ≫ Q.map l) = t.app x' (𝟙 _) ≫ Q.map l at ht
    simpa only [Category.id_comp] using ht
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · have hfg : f ≫ g = coprobeIso.inv.app c₁.pt g := (act coprobeIso.inv g).symm
    rw [hfg]
    exact congrArg (fun k ↦ k (𝟙 _)) (coprobeIso.hom_inv_id_app c₁.pt)
  · have hgf : g ≫ f = coprobeIso.hom.app c₂.pt f := (act coprobeIso.hom f).symm
    rw [hgf]
    exact congrArg (fun k ↦ k (𝟙 _)) (coprobeIso.inv_hom_id_app c₂.pt)

/-! ### Invariance under homotopy equivalence in `C` -/

private def singularEdgeOfPath {X : CompactlyGeneratedWeakHausdorff.{u}} {a b : X.obj}
    (p : Path a b) : (Δ[1] : SSet.{u}) ⟶ cgSingular.obj X :=
  SSet.yonedaEquiv.symm
    ((cgSingularIso.inv.app X).app (op ⦋1⦌)
      ((TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋1⦌)).symm
        ⟨fun w ↦ p (Convexity.StdSimplex.homeomorphI w),
          p.continuous.comp Convexity.StdSimplex.homeomorphI.continuous⟩))

private lemma singularEdgeOfPath_δ1 {X : CompactlyGeneratedWeakHausdorff.{u}} {a b : X.obj}
    (p : Path a b) :
    stdSimplex.δ (1 : Fin 2) ≫ singularEdgeOfPath p =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let e₀ := ((evaluation _ _).obj (op ⦋0⦌)).mapIso (cgSingularIso.app X)
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1
  apply (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)).injective
  ext w
  dsimp only [e₀, evaluation_obj_map]
  have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ singularEdgeOfPath p) =
      (cgSingular.obj X).δ 1 (SSet.yonedaEquiv (singularEdgeOfPath p)) :=
    ConcreteCategory.congr_hom
      ((singularEdgeOfPath p).naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (stdSimplex.objEquiv.symm (𝟙 _))
  let a' : cgForgetToTop.obj X := a
  change (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)
      ((cgSingularIso.hom.app X).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ singularEdgeOfPath p)))) w =
    (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)
      ((cgSingularIso.hom.app X).app (op ⦋0⦌)
        ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a')))) w
  have hinv0 : (cgSingularIso.hom.app X).app (op ⦋0⦌)
      ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a')) =
      TopCat.toSSetObj₀Equiv.symm a' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app X).inv_hom_id (op ⦋0⦌)) _
  rw [hδ, hinv0]
  have h1 : (cgSingularIso.hom.app X).app (op ⦋0⦌)
      ((cgSingular.obj X).δ 1 (SSet.yonedaEquiv (singularEdgeOfPath p))) =
      (TopCat.toSSet.obj (cgForgetToTop.obj X)).δ 1
        ((cgSingularIso.hom.app X).app (op ⦋1⦌) (SSet.yonedaEquiv (singularEdgeOfPath p))) :=
    ConcreteCategory.congr_hom ((cgSingularIso.hom.app X).naturality
      (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv (singularEdgeOfPath p))
  rw [h1]
  dsimp only [singularEdgeOfPath]
  rw [Equiv.apply_symm_apply]
  have hinv1 : (cgSingularIso.hom.app X).app (op ⦋1⦌)
      ((cgSingularIso.inv.app X).app (op ⦋1⦌)
        ((TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋1⦌)).symm
          ⟨fun w ↦ p (Convexity.StdSimplex.homeomorphI w),
            p.continuous.comp Convexity.StdSimplex.homeomorphI.continuous⟩)) =
      (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋1⦌)).symm
        ⟨fun w ↦ p (Convexity.StdSimplex.homeomorphI w),
          p.continuous.comp Convexity.StdSimplex.homeomorphI.continuous⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app X).inv_hom_id (op ⦋1⦌)) _
  rw [hinv1, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  change p (Convexity.StdSimplex.homeomorphI
    (Convexity.StdSimplex.map (1 : Fin 2).succAbove w)) = a
  have h0 : Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (1 : Fin 2).succAbove w) = 0 := by
    rw [← Convexity.StdSimplex.homeomorphI_single_zero]
    congr 1
    rw [Subsingleton.elim w (Convexity.StdSimplex.single 0),
      Convexity.StdSimplex.map_single]
    rfl
  rw [h0, p.source]

private lemma singularEdgeOfPath_δ0 {X : CompactlyGeneratedWeakHausdorff.{u}} {a b : X.obj}
    (p : Path a b) :
    stdSimplex.δ (0 : Fin 2) ≫ singularEdgeOfPath p =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm b))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let e₀ := ((evaluation _ _).obj (op ⦋0⦌)).mapIso (cgSingularIso.app X)
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1
  apply (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)).injective
  ext w
  dsimp only [e₀, evaluation_obj_map]
  have hδ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ singularEdgeOfPath p) =
      (cgSingular.obj X).δ 0 (SSet.yonedaEquiv (singularEdgeOfPath p)) :=
    ConcreteCategory.congr_hom
      ((singularEdgeOfPath p).naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (stdSimplex.objEquiv.symm (𝟙 _))
  let b' : cgForgetToTop.obj X := b
  change (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)
      ((cgSingularIso.hom.app X).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ singularEdgeOfPath p)))) w =
    (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋0⦌)
      ((cgSingularIso.hom.app X).app (op ⦋0⦌)
        ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm b')))) w
  have hinv0 : (cgSingularIso.hom.app X).app (op ⦋0⦌)
      ((cgSingularIso.inv.app X).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm b')) =
      TopCat.toSSetObj₀Equiv.symm b' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app X).inv_hom_id (op ⦋0⦌)) _
  rw [hδ, hinv0]
  have h1 : (cgSingularIso.hom.app X).app (op ⦋0⦌)
      ((cgSingular.obj X).δ 0 (SSet.yonedaEquiv (singularEdgeOfPath p))) =
      (TopCat.toSSet.obj (cgForgetToTop.obj X)).δ 0
        ((cgSingularIso.hom.app X).app (op ⦋1⦌) (SSet.yonedaEquiv (singularEdgeOfPath p))) :=
    ConcreteCategory.congr_hom ((cgSingularIso.hom.app X).naturality
      (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv (singularEdgeOfPath p))
  rw [h1]
  dsimp only [singularEdgeOfPath]
  rw [Equiv.apply_symm_apply]
  have hinv1 : (cgSingularIso.hom.app X).app (op ⦋1⦌)
      ((cgSingularIso.inv.app X).app (op ⦋1⦌)
        ((TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋1⦌)).symm
          ⟨fun w ↦ p (Convexity.StdSimplex.homeomorphI w),
            p.continuous.comp Convexity.StdSimplex.homeomorphI.continuous⟩)) =
      (TopCat.toSSetObjEquiv (cgForgetToTop.obj X) (op ⦋1⦌)).symm
        ⟨fun w ↦ p (Convexity.StdSimplex.homeomorphI w),
          p.continuous.comp Convexity.StdSimplex.homeomorphI.continuous⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app X).inv_hom_id (op ⦋1⦌)) _
  rw [hinv1, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  change p (Convexity.StdSimplex.homeomorphI
    (Convexity.StdSimplex.map (0 : Fin 2).succAbove w)) = b
  have h1' : Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (0 : Fin 2).succAbove w) = 1 := by
    rw [← Convexity.StdSimplex.homeomorphI_single_one]
    congr 1
    rw [Subsingleton.elim w (Convexity.StdSimplex.single 0),
      Convexity.StdSimplex.map_single]
    rfl
  rw [h1', p.target]

private lemma cgSingular_const_eq_homTo {A B : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    (k : A ⟶ B) :
    SSet.const (X := (Δ[0] : SSet.{u}))
        ((cgSingularIso.inv.app
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} A ⟶[CompactlyGeneratedWeakHausdorff.{u}]
            ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} B)).app (op ⦋0⦌)
          (TopCat.toSSetObj₀Equiv.symm (TopologicalCategory.underlyingPoint (C := C) k))) =
      toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
        cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k) := by
  let H := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} A ⟶[CompactlyGeneratedWeakHausdorff.{u}]
    ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} B
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let e₀ := ((evaluation _ _).obj (op ⦋0⦌)).mapIso (cgSingularIso.app H)
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1
  apply TopCat.toSSetObj₀Equiv.injective
  let p₀ : cgForgetToTop.obj H := TopologicalCategory.underlyingPoint (C := C) k
  have hinv : (cgSingularIso.hom.app H).app (op ⦋0⦌)
      ((cgSingularIso.inv.app H).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm p₀)) =
      TopCat.toSSetObj₀Equiv.symm p₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app H).inv_hom_id (op ⦋0⦌)) _
  change TopCat.toSSetObj₀Equiv ((cgSingularIso.hom.app H).app (op ⦋0⦌)
      ((cgSingularIso.inv.app H).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm p₀))) =
    TopCat.toSSetObj₀Equiv ((cgSingularIso.hom.app H).app (op ⦋0⦌)
      ((cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)).app (op ⦋0⦌)
        ((Functor.LaxMonoidal.ε cgSingular).app (op ⦋0⦌) PUnit.unit)))
  rw [hinv, Equiv.apply_symm_apply]
  have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cgSingularIso.hom.naturality (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k))
    (op ⦋0⦌)) ((Functor.LaxMonoidal.ε cgSingular).app (op ⦋0⦌) PUnit.unit)
  simp only [NatTrans.comp_app, types_comp_apply] at hnat
  rw [hnat]
  rfl

private lemma cgSingular_homotopy_of_path_post {Y : C}
    {A B : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {f g : A ⟶ B}
    (p : Path (TopologicalCategory.underlyingPoint (C := C) f)
      (TopologicalCategory.underlyingPoint (C := C) g)) :
    Nonempty (SSet.Homotopy
      (cgSingular.map ((cgCovariantHom Y).map f))
      (cgSingular.map ((cgCovariantHom Y).map g))) := by
  let a := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} A
  let b := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} B
  let S := cgSingular.obj (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
  let H : S ⊗ (Δ[1] : SSet.{u}) ⟶ cgSingular.obj (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] b) :=
    (S ◁ singularEdgeOfPath p) ≫
      Functor.LaxMonoidal.μ cgSingular (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
        (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b) ≫
      cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} Y a b)
  have hEnd (k : A ⟶ B) :
      lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫
        (S ◁ SSet.const (X := (Δ[0] : SSet.{u}))
          ((cgSingularIso.inv.app (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)).app (op ⦋0⦌)
            (TopCat.toSSetObj₀Equiv.symm (TopologicalCategory.underlyingPoint (C := C) k)))) ≫
        Functor.LaxMonoidal.μ cgSingular (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
          (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b) ≫
        cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} Y a b) =
      cgSingular.map ((cgCovariantHom Y).map k) := by
    rw [cgSingular_const_eq_homTo k]
    have h1 : lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫
        (S ◁ (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular)) =
        (ρ_ S).inv ≫ (S ◁ Functor.LaxMonoidal.ε cgSingular) := by
      rw [whiskerLeft_comp, ← Category.assoc]
      congr 1
    have h2 : S ◁ (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
        cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) =
        (S ◁ (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular)) ≫
        (S ◁ cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) := by
      rw [← whiskerLeft_comp, Category.assoc]
    have hleft : (lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫
        (S ◁ (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
          cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)))) ≫
        Functor.LaxMonoidal.μ cgSingular (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
          (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b) =
        cgSingular.map ((ρ_ (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)).inv ≫
          ((Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a) ◁
            ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) := by
      calc (lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫
            (S ◁ (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
              cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)))) ≫
            Functor.LaxMonoidal.μ cgSingular (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
              (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)
          = ((ρ_ S).inv ≫ (S ◁ Functor.LaxMonoidal.ε cgSingular) ≫
              Functor.LaxMonoidal.μ cgSingular (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)
                (𝟙_ CompactlyGeneratedWeakHausdorff.{u})) ≫
              cgSingular.map ((Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a) ◁
                ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k) := by
            rw [h2, ← Category.assoc, h1, Category.assoc, Category.assoc,
              Functor.LaxMonoidal.μ_natural_right, ← Category.assoc, ← Category.assoc,
              Category.assoc (ρ_ S).inv]
        _ = cgSingular.map (ρ_ (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)).inv ≫
              cgSingular.map ((Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a) ◁
                ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k) := by
            rw [← Functor.LaxMonoidal.right_unitality_inv cgSingular]
        _ = cgSingular.map ((ρ_ (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a)).inv ≫
              ((Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] a) ◁
                ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) :=
            (cgSingular.map_comp _ _).symm
    rw [← Category.assoc, ← Category.assoc, hleft, ← cgSingular.map_comp, Category.assoc]
    rfl
  refine ⟨{
    h := H
    h₀ := by
      change SSet.ι₀ (X := S) ≫ H = cgSingular.map ((cgCovariantHom Y).map f)
      have hi : SSet.ι₀ (X := S) =
          lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫ (S ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
      dsimp only [H]
      rw [hi, Category.assoc, ← whiskerLeft_comp_assoc, singularEdgeOfPath_δ1]
      exact hEnd f
    h₁ := by
      change SSet.ι₁ (X := S) ≫ H = cgSingular.map ((cgCovariantHom Y).map g)
      have hi : SSet.ι₁ (X := S) =
          lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫ (S ◁ stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
      dsimp only [H]
      rw [hi, Category.assoc, ← whiskerLeft_comp_assoc, singularEdgeOfPath_δ0]
      exact hEnd g
    rel := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨e, _⟩; exact e.property.elim }⟩

private lemma cgSingular_homotopy_of_path_pre {Y : C}
    {A B : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {f g : A ⟶ B}
    (p : Path (TopologicalCategory.underlyingPoint (C := C) f)
      (TopologicalCategory.underlyingPoint (C := C) g)) :
    Nonempty (SSet.Homotopy
      (cgSingular.map ((cgContravariantHom Y).map f.op))
      (cgSingular.map ((cgContravariantHom Y).map g.op))) := by
  let a := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} A
  let b := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} B
  let S := cgSingular.obj (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)
  let H : S ⊗ (Δ[1] : SSet.{u}) ⟶ cgSingular.obj (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) :=
    (β_ S (Δ[1] : SSet.{u})).hom ≫
      (singularEdgeOfPath p ▷ S) ≫
      Functor.LaxMonoidal.μ cgSingular (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)
        (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) ≫
      cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} a b Y)
  have hEnd (k : A ⟶ B) :
      lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫
        (SSet.const (X := (Δ[0] : SSet.{u}))
          ((cgSingularIso.inv.app (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)).app (op ⦋0⦌)
            (TopCat.toSSetObj₀Equiv.symm (TopologicalCategory.underlyingPoint (C := C) k))) ▷ S) ≫
        Functor.LaxMonoidal.μ cgSingular (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)
          (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) ≫
        cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} a b Y) =
      cgSingular.map ((cgContravariantHom Y).map k.op) := by
    rw [cgSingular_const_eq_homTo k]
    have h1 : lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫
        ((toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular) ▷ S) =
        (λ_ S).inv ≫ (Functor.LaxMonoidal.ε cgSingular ▷ S) := by
      rw [comp_whiskerRight, ← Category.assoc]
      congr 1
    have h2 : (toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
        cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) ▷ S =
        ((toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular) ▷ S) ≫
        (cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k) ▷ S) := by
      rw [← comp_whiskerRight, Category.assoc]
    have hleft : (lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫
        ((toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
          cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) ▷ S)) ≫
        Functor.LaxMonoidal.μ cgSingular (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)
          (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) =
        cgSingular.map ((λ_ (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).inv ≫
          (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k ▷
            (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y))) := by
      calc (lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫
            ((toUnit (Δ[0] : SSet.{u}) ≫ Functor.LaxMonoidal.ε cgSingular ≫
              cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k)) ▷ S)) ≫
            Functor.LaxMonoidal.μ cgSingular (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)
              (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)
          = ((λ_ S).inv ≫ (Functor.LaxMonoidal.ε cgSingular ▷ S) ≫
              Functor.LaxMonoidal.μ cgSingular (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
                (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)) ≫
              cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k ▷
                (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)) := by
            rw [h2, ← Category.assoc, h1, Category.assoc, Category.assoc,
              Functor.LaxMonoidal.μ_natural_left, ← Category.assoc, ← Category.assoc,
              Category.assoc (λ_ S).inv]
        _ = cgSingular.map (λ_ (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).inv ≫
              cgSingular.map (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k ▷
                (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)) := by
            rw [← Functor.LaxMonoidal.left_unitality_inv cgSingular]
        _ = cgSingular.map ((λ_ (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y)).inv ≫
              (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} k ▷
                (b ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y))) :=
            (cgSingular.map_comp _ _).symm
    rw [← Category.assoc, ← Category.assoc, hleft, ← cgSingular.map_comp, Category.assoc]
    rfl
  refine ⟨{
    h := H
    h₀ := by
      change SSet.ι₀ (X := S) ≫ H = cgSingular.map ((cgContravariantHom Y).map f.op)
      have hi : SSet.ι₀ (X := S) ≫ (β_ S (Δ[1] : SSet.{u})).hom =
          lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫ (stdSimplex.δ (1 : Fin 2) ▷ S) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
      dsimp only [H]
      rw [← Category.assoc, hi, Category.assoc, ← comp_whiskerRight_assoc, singularEdgeOfPath_δ1]
      exact hEnd f
    h₁ := by
      change SSet.ι₁ (X := S) ≫ H = cgSingular.map ((cgContravariantHom Y).map g.op)
      have hi : SSet.ι₁ (X := S) ≫ (β_ S (Δ[1] : SSet.{u})).hom =
          lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫ (stdSimplex.δ (0 : Fin 2) ▷ S) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
      dsimp only [H]
      rw [← Category.assoc, hi, Category.assoc, ← comp_whiskerRight_assoc, singularEdgeOfPath_δ0]
      exact hEnd g
    rel := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨e, _⟩; exact e.property.elim }⟩

private lemma weakEquivalence_cgSingular_covariantHom_of_isIso_ho
    {X' X : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (g : X' ⟶ X)
    (hg : IsIso ((TopologicalCategory.toHomotopyCategory C).map g)) (Y : C) :
    WeakEquivalence (cgSingular.map ((cgCovariantHom Y).map g)) := by
  obtain ⟨h, hh⟩ := (TopologicalCategory.toHomotopyCategory C).map_surjective
    (inv ((TopologicalCategory.toHomotopyCategory C).map g))
  have hgh : Joined (TopologicalCategory.underlyingPoint (C := C) (g ≫ h))
      (TopologicalCategory.underlyingPoint (C := C) (𝟙 X')) := by
    rw [← TopologicalCategory.classOf_eq_iff]
    change (TopologicalCategory.toHomotopyCategory C).map (g ≫ h) =
      (TopologicalCategory.toHomotopyCategory C).map (𝟙 X')
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hh, IsIso.hom_inv_id]
  have hhg : Joined (TopologicalCategory.underlyingPoint (C := C) (h ≫ g))
      (TopologicalCategory.underlyingPoint (C := C) (𝟙 X)) := by
    rw [← TopologicalCategory.classOf_eq_iff]
    change (TopologicalCategory.toHomotopyCategory C).map (h ≫ g) =
      (TopologicalCategory.toHomotopyCategory C).map (𝟙 X)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hh, IsIso.inv_hom_id]
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (cgSingular.map ((cgCovariantHom Y).map g)) := by
    refine ⟨cgSingular.map ((cgCovariantHom Y).map h), ?_, ?_⟩
    · rw [← cgSingular.map_comp, ← (cgCovariantHom Y).map_comp]
      simpa only [(cgCovariantHom Y).map_id, cgSingular.map_id] using
        cgSingular_homotopy_of_path_post (Y := Y) hgh.somePath
    · rw [← cgSingular.map_comp, ← (cgCovariantHom Y).map_comp]
      simpa only [(cgCovariantHom Y).map_id, cgSingular.map_id] using
        cgSingular_homotopy_of_path_post (Y := Y) hhg.somePath
  exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse hInv)

private lemma weakEquivalence_cgSingular_contravariantHom_of_isIso_ho
    {X X' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (g : X ⟶ X')
    (hg : IsIso ((TopologicalCategory.toHomotopyCategory C).map g)) (Y : C) :
    WeakEquivalence (cgSingular.map ((cgContravariantHom Y).map g.op)) := by
  obtain ⟨h, hh⟩ := (TopologicalCategory.toHomotopyCategory C).map_surjective
    (inv ((TopologicalCategory.toHomotopyCategory C).map g))
  have hgh : Joined (TopologicalCategory.underlyingPoint (C := C) (g ≫ h))
      (TopologicalCategory.underlyingPoint (C := C) (𝟙 X)) := by
    rw [← TopologicalCategory.classOf_eq_iff]
    change (TopologicalCategory.toHomotopyCategory C).map (g ≫ h) =
      (TopologicalCategory.toHomotopyCategory C).map (𝟙 X)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hh, IsIso.hom_inv_id]
  have hhg : Joined (TopologicalCategory.underlyingPoint (C := C) (h ≫ g))
      (TopologicalCategory.underlyingPoint (C := C) (𝟙 X')) := by
    rw [← TopologicalCategory.classOf_eq_iff]
    change (TopologicalCategory.toHomotopyCategory C).map (h ≫ g) =
      (TopologicalCategory.toHomotopyCategory C).map (𝟙 X')
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hh, IsIso.inv_hom_id]
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (cgSingular.map ((cgContravariantHom Y).map g.op)) := by
    refine ⟨cgSingular.map ((cgContravariantHom Y).map h.op), ?_, ?_⟩
    · rw [← cgSingular.map_comp, ← (cgContravariantHom Y).map_comp, ← op_comp]
      simpa only [op_id, (cgContravariantHom Y).map_id, cgSingular.map_id] using
        cgSingular_homotopy_of_path_pre (Y := Y) hhg.somePath
    · rw [← cgSingular.map_comp, ← (cgContravariantHom Y).map_comp, ← op_comp]
      simpa only [op_id, (cgContravariantHom Y).map_id, cgSingular.map_id] using
        cgSingular_homotopy_of_path_pre (Y := Y) hgh.somePath
  exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse hInv)

/-- **HTT Remark 1.2.13.3 (equivalence invariance of homotopy limits)**:
if `c` exhibits a homotopy limit of `F` in `C` and `g : X' ⟶ c.pt` is an equivalence in
`TopologicalCategory.HomotopyCategory C`, then the pulled-back cone `c.extend g` also
exhibits a homotopy limit of `F`. -/
theorem isTopologicalHomotopyLimit_of_homotopyEquiv
    {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {c : Cone F} (hc : IsTopologicalHomotopyLimit c)
    {X' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (g : X' ⟶ c.pt)
    (hg : IsIso ((TopologicalCategory.toHomotopyCategory C).map g)) :
    IsTopologicalHomotopyLimit (c.extend g) := by
  intro Y
  obtain ⟨R, hR⟩ := hc Y
  refine ⟨R, ?_⟩
  have hcomp : R.comparison (representedLimitCone (c.extend g) Y) =
      cgSingular.map ((cgCovariantHom Y).map g) ≫ R.comparison (representedLimitCone c Y) := by
    apply limit.hom_ext
    intro α
    simp only [InjectiveFibrantReplacement.comparison, limit.lift_π, Category.assoc,
      representedLimitCone, Functor.mapCone_π_app, Cone.postcompose_obj_π, NatTrans.comp_app,
      Functor.comp_map]
    rw [← cgSingular.map_comp_assoc, ← (cgCovariantHom Y).map_comp]
    rfl
  rw [hcomp]
  have hW := weakEquivalence_cgSingular_covariantHom_of_isIso_ho g hg Y
  exact (weakEquivalence_iff _).2
    ((weakEquivalences SSet.{u}).comp_mem _ _ (mem_weakEquivalences _) (mem_weakEquivalences _))

/-- **HTT Remark 1.2.13.3 (equivalence invariance of homotopy colimits)**:
if `c` exhibits a homotopy colimit of `F` in `C` and `g : c.pt ⟶ X'` is an equivalence in
`TopologicalCategory.HomotopyCategory C`, then the pushed-out cocone `c.extend g` also
exhibits a homotopy colimit of `F`. -/
theorem isTopologicalHomotopyColimit_of_homotopyEquiv
    {F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
    {c : Cocone F} (hc : IsTopologicalHomotopyColimit c)
    {X' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (g : c.pt ⟶ X')
    (hg : IsIso ((TopologicalCategory.toHomotopyCategory C).map g)) :
    IsTopologicalHomotopyColimit (c.extend g) := by
  intro Y
  obtain ⟨R, hR⟩ := hc Y
  refine ⟨R, ?_⟩
  have hcomp : R.comparison (representedColimitCone (c.extend g) Y) =
      cgSingular.map ((cgContravariantHom Y).map g.op) ≫ R.comparison (representedColimitCone c Y) := by
    apply limit.hom_ext
    intro α
    simp only [InjectiveFibrantReplacement.comparison, limit.lift_π, Category.assoc,
      representedColimitCone, Cone.postcompose_obj_π, NatTrans.comp_app]
    rw [← cgSingular.map_comp_assoc, ← (cgContravariantHom Y).map_comp, ← op_comp]
    rfl
  rw [hcomp]
  have hW := weakEquivalence_cgSingular_contravariantHom_of_isIso_ho g hg Y
  exact (weakEquivalence_iff _).2
    ((weakEquivalences SSet.{u}).comp_mem _ _ (mem_weakEquivalences _) (mem_weakEquivalences _))

end DiagramHomotopyLimits

end

end HigherToposTheory
