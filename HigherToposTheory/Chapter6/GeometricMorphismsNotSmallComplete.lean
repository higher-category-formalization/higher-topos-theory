module

public import HigherToposTheory.Chapter6.GeometricMorphismCategories
public import HigherToposTheory.Chapter6.GeometricMorphismsNotSmall
public import HigherToposTheory.Chapter6.OneTopoiGeometricMorphisms
public import HigherToposTheory.Chapter6.OrdinaryToposCharacterization
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Preadditive.CommGrp_

import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Complete formalization of HTT Warning 6.3.1.12

[HTT Warning 6.3.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)
(April 9, 2017, printed p. 602):

1. If `X` and `Y` are ∞-topoi, the ∞-category `Fun_*(X, Y)` of geometric morphisms from `X` to `Y`
   is not necessarily small or even equivalent to a small ∞-category. We connect the ∞-topos
   non-smallness theorems of `HigherToposTheory.Chapter6.GeometricMorphismsNotSmall` directly to
   the mounted HTT Definition 6.3.1.10 API (`HigherToposTheory.funGeometricMorphisms`).
2. In classical topos theory, there is a classifying Grothendieck topos `ClassifyingToposAb.{u}`
   for abelian groups (`IsOrdinaryTopos.{u} ClassifyingToposAb.{u}`, with universal abelian group
   object `universalAbGroup : CommGrp ClassifyingToposAb.{u}`) such that for **every** ordinary
   Grothendieck topos `E` (`IsOrdinaryTopos.{u} E`), the opposite of the category of geometric
   morphisms `OrdinaryGeometricMorphisms E ClassifyingToposAb.{u}` (whose morphisms are natural
   transformations of direct images, matching HTT Remark 6.3.1.11 and
   `OneTopoiGeometricMorphisms.lean`) is equivalent to the category `CommGrp E` of internal
   abelian group objects in `E`, carrying each geometric morphism to the pullback of
   `universalAbGroup` along its inverse image functor.
3. Specializing to `E = Type u` yields
   `(OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u})ᵒᵖ ≌ AddCommGrpCat.{u}` and
   `¬ EssentiallySmall.{u} (OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u})`.

## Attribution

The classical classifying-topos construction for abelian groups over arbitrary ordinary
Grothendieck topoi without assuming enough points (small site of finitely generated = finitely
presented `ℤ`-modules, internal Hom representation via finite presentations, pointwise filtered
colimit + sheafification for left exact Yoneda extensions, and the direct-image opposite variance
for `OrdinaryGeometricMorphisms`) follows the mathematical and Mathlib-reuse blueprint by `Yonoha`
at <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3883#issuecomment-8020607283>.
All Lean definitions and proofs below are freshly formalized here.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u v u₁ v₁

namespace HigherToposTheory.GeometricMorphismsNotSmall

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Non-smallness on the official HTT 6.3.1.10 API (`funGeometricMorphisms`) -/

/-- **HTT Warning 6.3.1.12 on `funGeometricMorphisms` (homotopy category).**
The homotopy category of `funGeometricMorphisms 𝒮 𝒫(N(FinSetᵒᵖ))` is not essentially `u`-small. -/
theorem not_essentiallySmall_homotopyCategory_funGeometricMorphisms :
    ¬ EssentiallySmall.{u}
      (funGeometricMorphisms.{u, u + 1} spaces.{u} classifyingToposOfSets.{u} :
        SSet.{u + 1}).HomotopyCategory := by
  rw [funGeometricMorphisms_eq_geometricMorphisms
    isInfinityTopos_spaces.{u} isInfinityTopos_classifyingToposOfSets.{u}]
  exact not_essentiallySmall_homotopyCategory_closedComplementSubtopos_geometricMorphisms.{u}

/-- **HTT Warning 6.3.1.12 on `funGeometricMorphisms`.**
The ∞-category `funGeometricMorphisms 𝒮 𝒫(N(FinSetᵒᵖ))` (HTT Definition 6.3.1.10) is not
essentially `u`-small. -/
theorem not_isEssentiallySmallQuasicategory_funGeometricMorphisms :
    ¬ IsEssentiallySmallQuasicategory.{u}
      (funGeometricMorphisms.{u, u + 1} spaces.{u} classifyingToposOfSets.{u} :
        SSet.{u + 1}) := by
  rw [funGeometricMorphisms_eq_geometricMorphisms
    isInfinityTopos_spaces.{u} isInfinityTopos_classifyingToposOfSets.{u}]
  exact not_isEssentiallySmallQuasicategory_closedComplementSubtopos_geometricMorphisms.{u}

/-- **HTT Warning 6.3.1.12 (existential statement on `funGeometricMorphisms`).**
There exist ∞-topoi `X` and `Y` such that `funGeometricMorphisms X Y` (and its homotopy category)
is not essentially `u`-small. -/
theorem exists_infinityTopoi_not_essentiallySmall_funGeometricMorphisms :
    ∃ (X Y : SSet.{u + 1}),
      IsInfinityTopos.{u, u + 1} X ∧ IsInfinityTopos.{u, u + 1} Y ∧
        ¬ IsEssentiallySmallQuasicategory.{u} (funGeometricMorphisms.{u, u + 1} X Y : SSet.{u + 1}) ∧
        ¬ EssentiallySmall.{u} (funGeometricMorphisms.{u, u + 1} X Y : SSet.{u + 1}).HomotopyCategory :=
  ⟨spaces.{u}, classifyingToposOfSets.{u},
    isInfinityTopos_spaces.{u}, isInfinityTopos_classifyingToposOfSets.{u},
    not_isEssentiallySmallQuasicategory_funGeometricMorphisms.{u},
    not_essentiallySmall_homotopyCategory_funGeometricMorphisms.{u}⟩

/-! ### Section 2: Small site of finitely presented abelian groups and its classifying topos -/

/-- A `u`-small model of the category of finitely generated (= finitely presented) abelian groups. -/
abbrev FGAbSmall : Type u := AsSmall.{u} (FGModuleRepr.{0} ℤ)

/-- The opposite of `FGAbSmall.{u}`, a `u`-small category with all finite limits serving as the
site of the classifying topos for abelian groups. -/
abbrev FGAbSite : Type u := FGAbSmall.{u}ᵒᵖ

/-- The classical classifying Grothendieck topos for abelian groups: presheaves of `u`-small sets
on `FGAbSite.{u}` (equivalently, covariant functors `FGAbSmall.{u} ⥤ Type u`). -/
abbrev ClassifyingToposAb : Type (u + 1) := FGAbSite.{u}ᵒᵖ ⥤ Type u

/-- Equivalence between the `u`-small model `FGAbSmall.{u}` and `FGModuleCat.{0} ℤ`. -/
def fgAbSmallEquivFGModuleCat : FGAbSmall.{u} ≌ FGModuleCat.{0} ℤ :=
  AsSmall.equiv.symm.trans (FGModuleRepr.embed.{0, 0} ℤ).asEquivalence

instance hasFiniteColimits_fgAbSmall : HasFiniteColimits FGAbSmall.{u} :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence fgAbSmallEquivFGModuleCat.{u}.functor⟩

instance hasFiniteLimits_fgAbSite : HasFiniteLimits FGAbSite.{u} :=
  ⟨fun _ _ _ ↦ Limits.hasLimitsOfShape_op_of_hasColimitsOfShape⟩

instance addCommGroup_hom_fgAbSmall (X Y : FGAbSmall.{u}) : AddCommGroup (X ⟶ Y) :=
  (fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.homEquiv (X := X) (Y := Y)).addCommGroup

private lemma fgAbSmallEquiv_map_add {X Y : FGAbSmall.{u}} (f g : X ⟶ Y) :
    fgAbSmallEquivFGModuleCat.{u}.functor.map (f + g) =
      fgAbSmallEquivFGModuleCat.{u}.functor.map f +
        fgAbSmallEquivFGModuleCat.{u}.functor.map g := by
  let e := fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.homEquiv (X := X) (Y := Y)
  change e (e.symm (e f + e g)) = e f + e g
  exact e.apply_symm_apply _

instance preadditive_fgAbSmall : Preadditive FGAbSmall.{u} where
  homGroup := addCommGroup_hom_fgAbSmall
  add_comp _ _ _ f f' g := by
    apply fgAbSmallEquivFGModuleCat.{u}.functor.map_injective
    simp only [Functor.map_comp, fgAbSmallEquiv_map_add, Preadditive.add_comp]
  comp_add _ _ _ f g g' := by
    apply fgAbSmallEquivFGModuleCat.{u}.functor.map_injective
    simp only [Functor.map_comp, fgAbSmallEquiv_map_add, Preadditive.comp_add]

instance additive_fgAbSmallEquivFunctor : fgAbSmallEquivFGModuleCat.{u}.functor.Additive where
  map_add := fgAbSmallEquiv_map_add _ _

instance preadditive_fgAbSite : Preadditive FGAbSite.{u} :=
  inferInstance

instance cartesianMonoidalCategory_fgAbSite : CartesianMonoidalCategory FGAbSite.{u} :=
  CartesianMonoidalCategory.ofHasFiniteProducts

instance braidedCategory_fgAbSite : BraidedCategory FGAbSite.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The object of `FGAbSmall.{u}` representing the free rank-1 abelian group `ℤ`. -/
def fgAbSmallZ : FGAbSmall.{u} :=
  fgAbSmallEquivFGModuleCat.{u}.inverse.obj (FGModuleCat.of ℤ ℤ)

/-- The object of `FGAbSite.{u}` corresponding to `ℤ`. -/
def fgAbSiteZ : FGAbSite.{u} := op fgAbSmallZ.{u}

/-- The canonical isomorphism between the `ℤ`-module represented by `fgAbSmallZ` and `ℤ`. -/
def fgAbSmallZIso : fgAbSmallEquivFGModuleCat.{u}.functor.obj fgAbSmallZ.{u} ≅ FGModuleCat.of ℤ ℤ :=
  fgAbSmallEquivFGModuleCat.{u}.counitIso.app (FGModuleCat.of ℤ ℤ)

/-- The canonical internal abelian group structure on `fgAbSiteZ` in the additive category
`FGAbSite.{u}`. -/
def fgAbSiteZCommGrp : CommGrp FGAbSite.{u} :=
  (Preadditive.toCommGrp FGAbSite.{u}).obj fgAbSiteZ.{u}

/-- `ClassifyingToposAb.{u}` is an ordinary Grothendieck topos (`IsOrdinaryTopos.{u}`). -/
theorem isOrdinaryTopos_classifyingToposAb : IsOrdinaryTopos.{u} ClassifyingToposAb.{u} :=
  ⟨FGAbSite.{u}, inferInstance, ⊥,
    ⟨(sheafBotEquivalence (C := FGAbSite.{u}) (Type u)).symm⟩⟩

/-- `Type u` is an ordinary Grothendieck topos (`IsOrdinaryTopos.{u} (Type u)`). -/
theorem isOrdinaryTopos_type : IsOrdinaryTopos.{u} (Type u) := by
  let e : Type u ≌ (PUnit.{u + 1}ᵒᵖ ⥤ Type u) :=
    { functor :=
        { obj := fun X ↦ (Functor.const PUnit.{u + 1}ᵒᵖ).obj X
          map := fun f ↦ (Functor.const PUnit.{u + 1}ᵒᵖ).map f }
      inverse := (evaluation PUnit.{u + 1}ᵒᵖ (Type u)).obj (op PUnit.unit)
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents
          (fun x ↦ eqToIso (by cases x with | op a => cases a; rfl))
          (fun {x y} f ↦ by
            cases x with | op a =>
            cases y with | op b =>
            cases a; cases b
            have hf : f = 𝟙 (op PUnit.unit) := Subsingleton.elim _ _
            subst hf
            simp))
        (fun {F G} α ↦ by
          ext x
          cases x with | op a => cases a; rfl) }
  exact ⟨PUnit.{u + 1}, inferInstance, ⊥,
    ⟨e.trans (sheafBotEquivalence (C := PUnit.{u + 1}) (Type u)).symm⟩⟩

/-- The universal abelian group object `j(ℤ)` in `ClassifyingToposAb.{u}`, obtained by applying the
Yoneda embedding to `fgAbSiteZCommGrp`. -/
def universalAbGroup : CommGrp ClassifyingToposAb.{u} :=
  letI : (yoneda (C := FGAbSite.{u})).Braided := Functor.Braided.ofChosenFiniteProducts _
  yoneda.mapCommGrp.obj fgAbSiteZCommGrp.{u}

/-! ### Section 3: Equivalence `(FGAbSite.{u} ⥤ₗ E) ≌ CommGrp E` -/

section LexEquivCommGrp

open CategoryTheory.MonObj

variable {E : Type u₁} [Category.{v₁} E] [HasFiniteLimits E]
  [CartesianMonoidalCategory E] [BraidedCategory E]

/-- For an internal commutative group object `G : CommGrp E`, the hom-set `T ⟶ G.X` carries a
canonical `CommGroup` structure. -/
local instance homCommGroup (G : CommGrp E) (T : E) : CommGroup (T ⟶ G.X) :=
  { Hom.group (X := T) (G := G.X) with
    mul_comm := fun f g ↦ by
      change lift f g ≫ μ[G.X] = lift g f ≫ μ[G.X]
      calc lift f g ≫ μ[G.X]
          = lift f g ≫ (β_ G.X G.X).hom ≫ μ[G.X] := by rw [IsCommMonObj.mul_comm]
        _ = (lift f g ≫ (β_ G.X G.X).hom) ≫ μ[G.X] := by rw [Category.assoc]
        _ = lift g f ≫ μ[G.X] := by
            congr 1
            apply CartesianMonoidalCategory.hom_ext <;> simp }

/-- Precomposition with `h : T' ⟶ T` is a `ℤ`-linear map on `Additive (T ⟶ G.X)`. -/
private def precompLinearMap (G : CommGrp E) {T' T : E} (h : T' ⟶ T) :
    Additive (T ⟶ G.X) →ₗ[ℤ] Additive (T' ⟶ G.X) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f ↦ Additive.ofMul (h ≫ Additive.toMul f)
      map_zero' := by
        apply Additive.toMul.injective
        change h ≫ (toUnit T ≫ η[G.X]) = toUnit T' ≫ η[G.X]
        rw [← Category.assoc, toUnit_unique (h ≫ toUnit T) (toUnit T')]
      map_add' := fun f g ↦ by
        apply Additive.toMul.injective
        change h ≫ (lift (Additive.toMul f) (Additive.toMul g) ≫ μ[G.X]) =
          lift (h ≫ Additive.toMul f) (h ≫ Additive.toMul g) ≫ μ[G.X]
        rw [← Category.assoc, comp_lift] }

/-- Postcomposition with a morphism `φ : G ⟶ H` in `CommGrp E` is a `ℤ`-linear map on
`Additive (T ⟶ G.X)`. -/
private def postcompLinearMap {G H : CommGrp E} (φ : G ⟶ H) (T : E) :
    Additive (T ⟶ G.X) →ₗ[ℤ] Additive (T ⟶ H.X) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f ↦ Additive.ofMul (Additive.toMul f ≫ φ.hom.hom.hom)
      map_zero' := by
        apply Additive.toMul.injective
        change (toUnit T ≫ η[G.X]) ≫ φ.hom.hom.hom = toUnit T ≫ η[H.X]
        rw [Category.assoc, IsMonHom.one_hom]
      map_add' := fun f g ↦ by
        apply Additive.toMul.injective
        change (lift (Additive.toMul f) (Additive.toMul g) ≫ μ[G.X]) ≫ φ.hom.hom.hom =
          lift (Additive.toMul f ≫ φ.hom.hom.hom)
            (Additive.toMul g ≫ φ.hom.hom.hom) ≫ μ[H.X]
        rw [Category.assoc, IsMonHom.mul_hom, lift_map_assoc] }

/-- Underlying `ℤ`-module of an object `B : FGAbSmall.{u}`. -/
private abbrev fgAbMod (B : FGAbSmall.{u}) : ModuleCat.{0} ℤ :=
  (fgAbSmallEquivFGModuleCat.{u}.functor.obj B).obj

/-- Underlying `ℤ`-linear map of a morphism `f : B₁ ⟶ B₂` in `FGAbSmall.{u}`. -/
private abbrev fgAbMap {B₁ B₂ : FGAbSmall.{u}} (f : B₁ ⟶ B₂) :
    (fgAbMod B₁ : Type 0) →ₗ[ℤ] (fgAbMod B₂ : Type 0) :=
  (fgAbSmallEquivFGModuleCat.{u}.functor.map f).hom.hom

/-- Explicit `ℤ`-linear equivalence `fgAbMod fgAbSmallZ.{u} ≃ₗ[ℤ] ℤ`. -/
private def fgAbZEquiv : (fgAbMod fgAbSmallZ.{u} : Type 0) ≃ₗ[ℤ] ℤ :=
  ((ObjectProperty.ι (fun M : ModuleCat.{0} ℤ ↦ Module.Finite ℤ M)).mapIso fgAbSmallZIso.{u}).toLinearEquiv

private lemma fgAbSite_hom_ext {A B : FGAbSite.{u}} {f g : A ⟶ B}
    (h : ∀ x : fgAbMod B.unop, fgAbMap f.unop x = fgAbMap g.unop x) : f = g := by
  apply Quiver.Hom.unop_inj
  apply fgAbSmallEquivFGModuleCat.{u}.functor.map_injective
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

private lemma fgAbMap_id (B : FGAbSmall.{u}) (x : fgAbMod B) :
    fgAbMap (𝟙 B) x = x := by
  change (fgAbSmallEquivFGModuleCat.{u}.functor.map (𝟙 B)).hom.hom x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma fgAbMap_comp {B₁ B₂ B₃ : FGAbSmall.{u}} (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃)
    (x : fgAbMod B₁) : fgAbMap (f ≫ g) x = fgAbMap g (fgAbMap f x) := by
  change (fgAbSmallEquivFGModuleCat.{u}.functor.map (f ≫ g)).hom.hom x = _
  rw [Functor.map_comp]
  rfl

private lemma fgAbMap_zero {B₁ B₂ : FGAbSmall.{u}} (x : fgAbMod B₁) :
    fgAbMap (0 : B₁ ⟶ B₂) x = 0 := by
  change (fgAbSmallEquivFGModuleCat.{u}.functor.map (0 : B₁ ⟶ B₂)).hom.hom x = 0
  rw [Functor.map_zero]
  rfl

private lemma fgAbMap_add {B₁ B₂ : FGAbSmall.{u}} (f g : B₁ ⟶ B₂) (x : fgAbMod B₁) :
    fgAbMap (f + g) x = fgAbMap f x + fgAbMap g x := by
  change (fgAbSmallEquivFGModuleCat.{u}.functor.map (f + g)).hom.hom x = _
  rw [Functor.map_add]
  rfl

/-- The contravariant presheaf on `E` sending `T` to `Hom_ℤ(B, Additive (T ⟶ G.X))`. -/
private def abHomPresheaf (G : CommGrp E) (B : FGAbSmall.{u}) : Eᵒᵖ ⥤ Type v₁ where
  obj T := (fgAbMod B : Type 0) →ₗ[ℤ] Additive (T.unop ⟶ G.X)
  map h := TypeCat.ofHom fun ψ ↦ (precompLinearMap G h.unop).comp ψ
  map_id _ := by
    ext ψ b
    exact Category.id_comp _
  map_comp {X Y Z} f g := by
    ext ψ b
    exact Category.assoc g.unop f.unop (Additive.toMul (ψ b))

/-- Integer-matrix action `(G.X)^n ⟶ (G.X)^m` induced by a `ℤ`-linear map
`f : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)`. -/
private def matrixAction (G : CommGrp E) {m n : ℕ}
    (f : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    (∏ᶜ fun _ : Fin n ↦ G.X) ⟶ (∏ᶜ fun _ : Fin m ↦ G.X) :=
  Pi.lift fun j ↦
    Additive.toMul (∑ i : Fin n, (f (Pi.single j 1) i) •
      Additive.ofMul (Pi.π (fun _ : Fin n ↦ G.X) i))

/-- The zero/unit morphism `(G.X)^n ⟶ (G.X)^m`. -/
private def zeroMatrixAction (G : CommGrp E) (m n : ℕ) :
    (∏ᶜ fun _ : Fin n ↦ G.X) ⟶ (∏ᶜ fun _ : Fin m ↦ G.X) :=
  Pi.lift fun _ ↦ (toUnit _ ≫ η[G.X])

omit [HasFiniteLimits E] in
private lemma precomp_matrixAction (G : CommGrp E) {m n : ℕ}
    (f : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) {T : E} (u : T ⟶ ∏ᶜ fun _ : Fin n ↦ G.X) (j : Fin m) :
    Additive.ofMul (u ≫ matrixAction G f ≫ Pi.π (fun _ : Fin m ↦ G.X) j) =
      ∑ i : Fin n, (f (Pi.single j 1) i) •
        Additive.ofMul (u ≫ Pi.π (fun _ : Fin n ↦ G.X) i) := by
  have hpi : matrixAction G f ≫ Pi.π (fun _ : Fin m ↦ G.X) j =
      Additive.toMul (∑ i : Fin n, (f (Pi.single j 1) i) •
        Additive.ofMul (Pi.π (fun _ : Fin n ↦ G.X) i)) := by
    simp [matrixAction]
  rw [hpi]
  change precompLinearMap G u (∑ i : Fin n, (f (Pi.single j 1) i) •
      Additive.ofMul (Pi.π (fun _ : Fin n ↦ G.X) i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  rfl

omit [HasFiniteLimits E] in
private lemma precomp_zeroMatrixAction (G : CommGrp E) {m n : ℕ} {T : E}
    (u : T ⟶ ∏ᶜ fun _ : Fin n ↦ G.X) (j : Fin m) :
    Additive.ofMul (u ≫ zeroMatrixAction G m n ≫ Pi.π (fun _ : Fin m ↦ G.X) j) = 0 := by
  have hpi : zeroMatrixAction G m n ≫ Pi.π (fun _ : Fin m ↦ G.X) j = toUnit _ ≫ η[G.X] := by
    simp [zeroMatrixAction]
  rw [hpi]
  apply Additive.toMul.injective
  change u ≫ (toUnit _ ≫ η[G.X]) = toUnit T ≫ η[G.X]
  rw [← Category.assoc, toUnit_unique (u ≫ toUnit _) (toUnit T)]

/-- Every presheaf `abHomPresheaf G B` is representable in `E` via a finite presentation
`ℤ^m → ℤ^n → B → 0`. -/
private instance isRepresentable_abHomPresheaf (G : CommGrp E) (B : FGAbSmall.{u}) :
    (abHomPresheaf G B).IsRepresentable := by
  let M : Type 0 := fgAbMod B
  have : Module.Finite ℤ M := inferInstanceAs (Module.Finite ℤ (fgAbSmallEquivFGModuleCat.{u}.functor.obj B))
  have : Module.FinitePresentation ℤ M := Module.finitePresentation_of_finite ℤ M
  obtain ⟨n, m, π, f, hπsurj, hexact⟩ := Module.FinitePresentation.exists_fin' ℤ M
  have hker : LinearMap.ker π = LinearMap.range f := by
    ext x
    exact hexact x
  let qEquiv : ((Fin n → ℤ) ⧸ LinearMap.ker π) ≃ₗ[ℤ] M :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker π) π le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
       fun y ↦ let ⟨x, hx⟩ := hπsurj y; ⟨Submodule.Quotient.mk x, hx⟩⟩
  have hqEquiv_symm : ∀ v : Fin n → ℤ, qEquiv.symm (π v) = Submodule.Quotient.mk v := fun v ↦
    qEquiv.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  let obj : E := equalizer (matrixAction G f) (zeroMatrixAction G m n)
  let toLin {T : E} (t : T ⟶ obj) : M →ₗ[ℤ] Additive (T ⟶ G.X) := by
    let g : (Fin n → ℤ) →ₗ[ℤ] Additive (T ⟶ G.X) :=
      LinearMap.lsum ℤ (fun _ : Fin n ↦ ℤ) ℤ
        (fun i ↦ LinearMap.toSpanSingleton ℤ _
          (Additive.ofMul (t ≫ equalizer.ι _ _ ≫ Pi.π (fun _ : Fin n ↦ G.X) i)))
    have hgf : ∀ v : Fin m → ℤ, g (f v) = 0 := by
      have hbasis : ∀ j : Fin m, g (f (Pi.single j 1)) = 0 := by
        intro j
        have hcond : (t ≫ equalizer.ι (matrixAction G f) (zeroMatrixAction G m n)) ≫
            matrixAction G f ≫ Pi.π (fun _ : Fin m ↦ G.X) j =
            (t ≫ equalizer.ι (matrixAction G f) (zeroMatrixAction G m n)) ≫
            zeroMatrixAction G m n ≫ Pi.π (fun _ : Fin m ↦ G.X) j := by
          simp only [Category.assoc]
          rw [equalizer.condition_assoc]
        have hsum := congrArg Additive.ofMul hcond
        rw [precomp_matrixAction G f (t ≫ equalizer.ι _ _) j,
          precomp_zeroMatrixAction G (t ≫ equalizer.ι _ _) j] at hsum
        simpa [g, LinearMap.lsum_apply, LinearMap.toSpanSingleton_apply, Category.assoc]
          using hsum
      intro v
      rw [← Finset.univ_sum_single v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsingle : Pi.single (M := fun _ : Fin m ↦ ℤ) j (v j) =
          v j • Pi.single (M := fun _ : Fin m ↦ ℤ) j (1 : ℤ) := by
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [hsingle, map_zsmul, map_zsmul, hbasis j, smul_zero]
    have hker_le : LinearMap.ker π ≤ LinearMap.ker g := by
      rw [hker]
      rintro x ⟨v, rfl⟩
      exact hgf v
    exact (Submodule.liftQ (LinearMap.ker π) g hker_le).comp qEquiv.symm.toLinearMap
  have htoLin_apply : ∀ {T : E} (t : T ⟶ obj) (v : Fin n → ℤ),
      toLin t (π v) = ∑ i : Fin n, v i •
        Additive.ofMul (t ≫ equalizer.ι (matrixAction G f) (zeroMatrixAction G m n) ≫
          Pi.π (fun _ : Fin n ↦ G.X) i) := fun t v ↦ by
    dsimp only [toLin]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hqEquiv_symm, Submodule.liftQ_apply]
    simp [LinearMap.lsum_apply, LinearMap.toSpanSingleton_apply]
  let fromLin {T : E} (ψ : M →ₗ[ℤ] Additive (T ⟶ G.X)) : T ⟶ obj := by
    let u : T ⟶ ∏ᶜ fun _ : Fin n ↦ G.X :=
      Pi.lift fun i ↦ Additive.toMul (ψ (π (Pi.single i 1)))
    refine equalizer.lift u ?_
    apply Pi.hom_ext
    intro j
    apply Additive.ofMul.injective
    rw [Category.assoc, Category.assoc, precomp_matrixAction G f u j,
      precomp_zeroMatrixAction G u j]
    have hu : ∀ i : Fin n,
        Additive.ofMul (u ≫ Pi.π (fun _ : Fin n ↦ G.X) i) = ψ (π (Pi.single i 1)) := by
      intro i; simp [u]
    simp_rw [hu, ← map_zsmul, ← map_sum]
    have hlin : ∑ i : Fin n, f (Pi.single j 1) i • Pi.single (M := fun _ : Fin n ↦ ℤ) i (1 : ℤ) =
        f (Pi.single j 1) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hlin]
    have hmem : f (Pi.single j 1) ∈ LinearMap.ker π := by
      rw [hker]; exact ⟨Pi.single j 1, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, map_zero]
  let rep : (abHomPresheaf G B).RepresentableBy obj :=
    { homEquiv := fun {T} ↦
        { toFun := toLin
          invFun := fromLin
          left_inv := fun t ↦ by
            apply equalizer.hom_ext
            apply Pi.hom_ext
            intro i
            have h1 : fromLin (toLin t) ≫ equalizer.ι (matrixAction G f) (zeroMatrixAction G m n) ≫
                Pi.π (fun _ : Fin n ↦ G.X) i = Additive.toMul (toLin t (π (Pi.single i 1))) := by
              dsimp only [fromLin]
              rw [equalizer.lift_ι_assoc]
              simp
            rw [Category.assoc, Category.assoc, h1, htoLin_apply]
            simp [Pi.single_apply]
          right_inv := fun (ψ : M →ₗ[ℤ] Additive (T ⟶ G.X)) ↦ by
            apply LinearMap.ext; intro b
            obtain ⟨v, rfl⟩ := hπsurj b
            rw [htoLin_apply]
            have h1 : ∀ i : Fin n,
                Additive.ofMul (fromLin ψ ≫ equalizer.ι (matrixAction G f) (zeroMatrixAction G m n) ≫
                  Pi.π (fun _ : Fin n ↦ G.X) i) = ψ (π (Pi.single i 1)) := fun i ↦ by
              dsimp only [fromLin]
              rw [equalizer.lift_ι_assoc]
              simp
            simp_rw [h1, ← map_zsmul, ← map_sum]
            congr 1; congr 1
            ext k
            simp [Finset.sum_apply, Pi.single_apply] }
      homEquiv_comp := fun {T' T} h t ↦ by
        apply LinearMap.ext; intro b
        obtain ⟨v, rfl⟩ := hπsurj b
        change toLin (h ≫ t) (π v) = precompLinearMap G h (toLin t (π v))
        rw [htoLin_apply, htoLin_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul]
        congr 1
        apply Additive.toMul.injective
        exact Category.assoc _ _ _ }
  exact rep.isRepresentable

/-- Chosen representing object for `abHomPresheaf G B` in `E`. -/
private abbrev abHomObj (G : CommGrp E) (B : FGAbSmall.{u}) : E :=
  (abHomPresheaf G B).reprX

/-- The representing natural bijection `(T ⟶ abHomObj G B) ≃ (M_B →ₗ[ℤ] Additive (T ⟶ G.X))`. -/
private abbrev abHomRep (G : CommGrp E) (B : FGAbSmall.{u}) :
    (abHomPresheaf G B).RepresentableBy (abHomObj G B) :=
  (abHomPresheaf G B).representableBy

/-- The representing natural bijection `(T ⟶ abHomObj G B) ≃ (M_B →ₗ[ℤ] Additive (T ⟶ G.X))`. -/
private def abHomEquiv (G : CommGrp E) (B : FGAbSmall.{u}) (T : E) :
    (T ⟶ abHomObj G B) ≃ ((fgAbMod B : Type 0) →ₗ[ℤ] Additive (T ⟶ G.X)) :=
  (abHomRep G B).homEquiv

private lemma abHomEquiv_comp (G : CommGrp E) (B : FGAbSmall.{u}) {T' T : E}
    (h : T' ⟶ T) (t : T ⟶ abHomObj G B) :
    abHomEquiv G B T' (h ≫ t) = (precompLinearMap G h).comp (abHomEquiv G B T t) :=
  (abHomRep G B).homEquiv_comp h t

/-- The functor `FGAbSite.{u} ⥤ E` associated to an internal abelian group `G : CommGrp E`. -/
private def abHomFunctor (G : CommGrp E) : FGAbSite.{u} ⥤ E where
  obj B := abHomObj G B.unop
  map {B₁ B₂} f :=
    (abHomEquiv G B₂.unop (abHomObj G B₁.unop)).symm
      ((abHomEquiv G B₁.unop (abHomObj G B₁.unop) (𝟙 (abHomObj G B₁.unop))).comp (fgAbMap f.unop))
  map_id B := by
    apply (abHomEquiv G B.unop _).injective
    rw [Equiv.apply_symm_apply]
    apply LinearMap.ext; intro b
    simp [fgAbMap]
  map_comp {B₁ B₂ B₃} f g := by
    apply (abHomEquiv G B₃.unop _).injective
    rw [Equiv.apply_symm_apply, abHomEquiv_comp, Equiv.apply_symm_apply]
    have hcomp := abHomEquiv_comp G B₂.unop
      ((abHomEquiv G B₂.unop (abHomObj G B₁.unop)).symm
        ((abHomEquiv G B₁.unop _ (𝟙 _)).comp (fgAbMap f.unop)))
      (𝟙 (abHomObj G B₂.unop))
    rw [Category.comp_id, Equiv.apply_symm_apply] at hcomp
    apply LinearMap.ext; intro b
    exact LinearMap.congr_fun hcomp (fgAbMap g.unop b)

private lemma abHomEquiv_map (G : CommGrp E) {B₁ B₂ : FGAbSite.{u}} (f : B₁ ⟶ B₂)
    {T : E} (t : T ⟶ abHomObj G B₁.unop) :
    abHomEquiv G B₂.unop T (t ≫ (abHomFunctor.{u} G).map f) =
      (abHomEquiv G B₁.unop T t).comp (fgAbMap f.unop) := by
  rw [abHomEquiv_comp]
  dsimp only [abHomFunctor]
  rw [Equiv.apply_symm_apply]
  apply LinearMap.ext; intro b
  have h := abHomEquiv_comp G B₁.unop t (𝟙 (abHomObj G B₁.unop))
  rw [Category.comp_id] at h
  exact (LinearMap.congr_fun h (fgAbMap f.unop b)).symm

/-- `abHomFunctor G` preserves finite limits (via finite products and equalizers). -/
private instance preservesFiniteLimits_abHomFunctor (G : CommGrp E) :
    PreservesFiniteLimits (abHomFunctor.{u} G) := by
  let U : FGAbSmall.{u} ⥤ ModuleCat.{0} ℤ :=
    fgAbSmallEquivFGModuleCat.{u}.functor ⋙ forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
  have : Limits.PreservesFiniteColimits U := ⟨fun _ _ _ ↦ inferInstance⟩
  -- 1. Finite products
  have : PreservesFiniteProducts (abHomFunctor.{u} G) := by
    refine ⟨fun n ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
    have hcOp : IsColimit (coconeLeftOpOfCone c) := isColimitCoconeLeftOpOfCone K hc
    have hUCol : IsColimit (U.mapCocone (coconeLeftOpOfCone c)) := isColimitOfPreserves U hcOp
    let projCocone (j : Discrete (Fin n)) : Cocone (K.leftOp ⋙ U) :=
      Cocone.mk (U.obj (K.obj j).unop)
        { app := fun i ↦
            if h : i.unop = j then eqToHom (by subst h; rfl) else 0
          naturality := fun {i₁ i₂} f ↦ by
            have hf : i₁ = i₂ := Opposite.unop_injective (Discrete.ext (Discrete.eq_of_hom f.unop).symm)
            subst hf
            have hf1 : f = 𝟙 i₁ := Subsingleton.elim _ _
            subst hf1
            simp }
    let proj (j : Discrete (Fin n)) : U.obj c.pt.unop ⟶ U.obj (K.obj j).unop :=
      hUCol.desc (projCocone j)
    have hι_proj (i j : Discrete (Fin n)) :
        U.map (c.π.app i).unop ≫ proj j =
          if h : i = j then eqToHom (by subst h; rfl) else 0 := by
      simpa [proj, projCocone] using hUCol.fac (projCocone j) (op i)
    have hsum_id : ∑ j : Discrete (Fin n), proj j ≫ U.map (c.π.app j).unop = 𝟙 (U.obj c.pt.unop) := by
      apply hUCol.hom_ext
      intro i
      rw [Preadditive.comp_sum]
      change ∑ j : Discrete (Fin n), U.map (c.π.app i.unop).unop ≫ proj j ≫ U.map (c.π.app j).unop =
        U.map (c.π.app i.unop).unop ≫ 𝟙 (U.obj c.pt.unop)
      rw [Finset.sum_eq_single i.unop]
      · rw [← Category.assoc, hι_proj]
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
        exact (Category.comp_id _).symm
      · intro j _ hji
        rw [← Category.assoc, hι_proj]
        have hne : ¬ i.unop = j := fun h ↦ hji h.symm
        simp only [hne, ↓reduceDIte, Limits.zero_comp]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    refine IsLimit.mk
      (fun s ↦
        (abHomEquiv G c.pt.unop s.pt).symm
          (∑ j : Discrete (Fin n),
            (abHomEquiv G (K.obj j).unop s.pt (s.π.app j)).comp (proj j).hom))
      (fun s i ↦ by
        apply (abHomEquiv G (K.obj i).unop s.pt).injective
        change abHomEquiv G (K.obj i).unop s.pt
          ((abHomEquiv G c.pt.unop s.pt).symm _ ≫ (abHomFunctor.{u} G).map (c.π.app i)) = _
        rw [abHomEquiv_map, Equiv.apply_symm_apply]
        apply LinearMap.ext; intro b
        simp only [LinearMap.comp_apply, LinearMap.sum_apply]
        rw [Finset.sum_eq_single i]
        · have h := ConcreteCategory.congr_hom (hι_proj i i) b
          simp only [↓reduceDIte] at h
          change (abHomEquiv G (K.obj i).unop s.pt (s.π.app i))
            ((U.map (c.π.app i).unop ≫ proj i) b) = _
          rw [h]; rfl
        · intro j _ hji
          have h := ConcreteCategory.congr_hom (hι_proj i j) b
          have hne : ¬ i = j := fun h' ↦ hji h'.symm
          simp only [hne, ↓reduceDIte] at h
          change (abHomEquiv G (K.obj j).unop s.pt (s.π.app j))
            ((U.map (c.π.app i).unop ≫ proj j) b) = 0
          rw [h]; exact map_zero _
        · intro hi; exact absurd (Finset.mem_univ _) hi)
      (fun s m hm ↦ by
        apply (abHomEquiv G c.pt.unop s.pt).injective
        rw [Equiv.apply_symm_apply]
        apply LinearMap.ext; intro b
        have hid : (∑ j : Discrete (Fin n), (U.map (c.π.app j).unop).hom ((proj j).hom b)) = b := by
          have h := ConcreteCategory.congr_hom hsum_id (b : U.obj c.pt.unop)
          simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_id,
            LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
          exact h
        conv_lhs => rw [← hid, map_sum]
        simp only [LinearMap.sum_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmj := congrArg (abHomEquiv G (K.obj j).unop s.pt) (hm j)
        change abHomEquiv G (K.obj j).unop s.pt (m ≫ (abHomFunctor.{u} G).map (c.π.app j)) = _ at hmj
        rw [abHomEquiv_map] at hmj
        exact LinearMap.congr_fun hmj ((proj j).hom b))
  -- 2. Equalizers
  have : PreservesLimitsOfShape WalkingParallelPair (abHomFunctor.{u} G) := by
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    have hcOp : IsColimit (coconeLeftOpOfCone c) := isColimitCoconeLeftOpOfCone K hc
    have hUCol : IsColimit (U.mapCocone (coconeLeftOpOfCone c)) := isColimitOfPreserves U hcOp
    let a : U.obj (K.obj .one).unop ⟶ U.obj (K.obj .zero).unop :=
      U.map (K.map WalkingParallelPairHom.left).unop
    let b : U.obj (K.obj .one).unop ⟶ U.obj (K.obj .zero).unop :=
      U.map (K.map WalkingParallelPairHom.right).unop
    let M₀ : Type 0 := U.obj (K.obj .zero).unop
    let R : Submodule ℤ M₀ := LinearMap.range (a.hom - b.hom)
    let Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (M₀ ⧸ R)
    let qMap : U.obj (K.obj .zero).unop ⟶ Q := ModuleCat.ofHom R.mkQ
    have hq_w : a ≫ qMap = b ≫ qMap := by
      ext x
      change Submodule.Quotient.mk (a x) = Submodule.Quotient.mk (b x)
      rw [Submodule.Quotient.eq]
      exact ⟨x, rfl⟩
    let qCocone : Cocone (K.leftOp ⋙ U) :=
      Cocone.mk Q
        { app := fun j ↦ match j with
            | op .zero => qMap
            | op .one => a ≫ qMap
          naturality := fun {j₁ j₂} f ↦ by
            rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
            rcases f with ⟨f⟩
            match j₁, j₂, f with
            | .zero, .zero, .id _ => simp
            | .one, .one, .id _ => simp
            | .one, .zero, .left => simp [a]
            | .one, .zero, .right => simp [b, hq_w] }
    have hqCol : IsColimit qCocone :=
      IsColimit.mk
        (fun s ↦ ModuleCat.ofHom (Submodule.liftQ R (s.ι.app (op .zero)).hom (by
          rintro _ ⟨x, rfl⟩
          have hwL := ConcreteCategory.congr_hom (s.w (Quiver.Hom.op WalkingParallelPairHom.left)) x
          have hwR := ConcreteCategory.congr_hom (s.w (Quiver.Hom.op WalkingParallelPairHom.right)) x
          change (s.ι.app (op .zero)) (a x - b x) = 0
          rw [map_sub, sub_eq_zero]
          exact hwL.trans hwR.symm)))
        (fun s j ↦ by
          rcases j with ⟨j⟩
          cases j
          · ext x; rfl
          · ext x
            exact ConcreteCategory.congr_hom (s.w (Quiver.Hom.op WalkingParallelPairHom.left)) x)
        (fun s m hm ↦ by
          apply ModuleCat.hom_ext
          apply LinearMap.ext; intro y
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R y
          exact ConcreteCategory.congr_hom (hm (op .zero)) x)
    let isoQ : U.obj c.pt.unop ≅ Q := hUCol.coconePointUniqueUpToIso hqCol
    have hiso_fac : U.map (c.π.app .zero).unop ≫ isoQ.hom = qMap :=
      hUCol.comp_coconePointUniqueUpToIso_hom hqCol (op .zero)
    have hker (s : Cone (K ⋙ abHomFunctor.{u} G)) :
        R ≤ LinearMap.ker (abHomEquiv G (K.obj .zero).unop s.pt (s.π.app .zero)) := by
      rintro _ ⟨x, rfl⟩
      have hwL := congrArg (abHomEquiv G (K.obj .one).unop s.pt)
        (s.w WalkingParallelPairHom.left)
      have hwR := congrArg (abHomEquiv G (K.obj .one).unop s.pt)
        (s.w WalkingParallelPairHom.right)
      change abHomEquiv G (K.obj .one).unop s.pt
        (s.π.app .zero ≫ (abHomFunctor.{u} G).map (K.map WalkingParallelPairHom.left)) = _ at hwL
      change abHomEquiv G (K.obj .one).unop s.pt
        (s.π.app .zero ≫ (abHomFunctor.{u} G).map (K.map WalkingParallelPairHom.right)) = _ at hwR
      rw [abHomEquiv_map] at hwL hwR
      have hx := (LinearMap.congr_fun hwL x).trans (LinearMap.congr_fun hwR x).symm
      change (abHomEquiv G (K.obj .zero).unop s.pt (s.π.app .zero)) (a.hom x - b.hom x) = 0
      rw [map_sub, sub_eq_zero]
      exact hx
    refine IsLimit.mk
      (fun s ↦
        (abHomEquiv G c.pt.unop s.pt).symm
          ((Submodule.liftQ R (abHomEquiv G (K.obj .zero).unop s.pt (s.π.app .zero))
            (hker s)).comp isoQ.hom.hom))
      (fun s j ↦ by
        have hfac0 : (abHomEquiv G c.pt.unop s.pt).symm
            ((Submodule.liftQ R
              (abHomEquiv G (K.obj .zero).unop s.pt (s.π.app .zero)) (hker s)).comp isoQ.hom.hom) ≫
            (abHomFunctor.{u} G).map (c.π.app .zero) = s.π.app .zero := by
          apply (abHomEquiv G (K.obj .zero).unop s.pt).injective
          change abHomEquiv G (K.obj .zero).unop s.pt
            ((abHomEquiv G c.pt.unop s.pt).symm _ ≫ (abHomFunctor.{u} G).map (c.π.app .zero)) = _
          rw [abHomEquiv_map, Equiv.apply_symm_apply]
          apply LinearMap.ext; intro x
          have hx := ConcreteCategory.congr_hom hiso_fac x
          rw [LinearMap.comp_apply, LinearMap.comp_apply]
          change (Submodule.liftQ R _ _) (isoQ.hom (U.map (c.π.app .zero).unop x)) = _
          rw [show isoQ.hom (U.map (c.π.app .zero).unop x) = qMap x from hx]
          rfl
        cases j
        · exact hfac0
        · have hw := c.w WalkingParallelPairHom.left
          change _ ≫ (abHomFunctor.{u} G).map (c.π.app .one) = s.π.app .one
          rw [← hw, Functor.map_comp, ← Category.assoc, hfac0]
          exact s.w WalkingParallelPairHom.left)
      (fun s m hm ↦ by
        apply (abHomEquiv G c.pt.unop s.pt).injective
        rw [Equiv.apply_symm_apply]
        apply LinearMap.ext; intro y
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective R (isoQ.hom y)
        have hy : y = U.map (c.π.app .zero).unop x := by
          apply (ConcreteCategory.bijective_of_isIso isoQ.hom).1
          rw [← hx]
          exact (ConcreteCategory.congr_hom hiso_fac x).symm
        rw [hy]
        have hm0 := congrArg (abHomEquiv G (K.obj .zero).unop s.pt) (hm .zero)
        change abHomEquiv G (K.obj .zero).unop s.pt
          (m ≫ (abHomFunctor.{u} G).map (c.π.app .zero)) = _ at hm0
        rw [abHomEquiv_map] at hm0
        have hcomp := LinearMap.congr_fun hm0 x
        have hqx := ConcreteCategory.congr_hom hiso_fac x
        rw [LinearMap.comp_apply]
        change (abHomEquiv G c.pt.unop s.pt m) (U.map (c.π.app .zero).unop x) =
          (Submodule.liftQ R _ _) (isoQ.hom (U.map (c.π.app .zero).unop x))
        rw [show isoQ.hom (U.map (c.π.app .zero).unop x) = qMap x from hqx]
        exact hcomp)
  exact Limits.preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (abHomFunctor.{u} G)

/-- Functor `CommGrp E ⥤ (FGAbSite.{u} ⥤ₗ E)`. -/
private def abHomLex : CommGrp E ⥤ (FGAbSite.{u} ⥤ₗ E) where
  obj G := LeftExactFunctor.of (abHomFunctor.{u} G)
  map {G H} φ := ObjectProperty.homMk
    { app := fun B ↦
        (abHomEquiv H B.unop (abHomObj G B.unop)).symm
          ((postcompLinearMap φ (abHomObj G B.unop)).comp
            (abHomEquiv G B.unop (abHomObj G B.unop) (𝟙 (abHomObj G B.unop))))
      naturality := fun {B₁ B₂} f ↦ by
        apply (abHomEquiv H B₂.unop (abHomObj G B₁.unop)).injective
        change abHomEquiv H B₂.unop _ ((abHomFunctor.{u} G).map f ≫ _) =
          abHomEquiv H B₂.unop _ (_ ≫ (abHomFunctor.{u} H).map f)
        rw [abHomEquiv_map, abHomEquiv_comp]
        dsimp only [abHomFunctor]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply LinearMap.ext; intro b
        have h1' : abHomEquiv G B₂.unop ((abHomFunctor.{u} G).obj B₁) ((abHomFunctor.{u} G).map f) =
            (precompLinearMap G ((abHomFunctor.{u} G).map f)).comp
              (abHomEquiv G B₂.unop ((abHomFunctor.{u} G).obj B₂) (𝟙 ((abHomFunctor.{u} G).obj B₂))) := by
          have h1 := abHomEquiv_comp G B₂.unop
            ((abHomFunctor.{u} G).map f) (𝟙 ((abHomFunctor.{u} G).obj B₂))
          rw [Category.comp_id] at h1
          exact h1
        have h2 := abHomEquiv_map G f (𝟙 (abHomObj G B₁.unop))
        rw [Category.id_comp] at h2
        have h3 : precompLinearMap G ((abHomFunctor.{u} G).map f)
            (abHomEquiv G B₂.unop (abHomObj G B₂.unop) (𝟙 (abHomObj G B₂.unop)) b) =
            (abHomEquiv G B₁.unop (abHomObj G B₁.unop) (𝟙 (abHomObj G B₁.unop)))
              (fgAbMap f.unop b) :=
          LinearMap.congr_fun (h1'.symm.trans h2) b
        change precompLinearMap H ((abHomFunctor.{u} G).map f)
          (postcompLinearMap φ (abHomObj G B₂.unop) (abHomEquiv G B₂.unop _ (𝟙 _) b)) =
          postcompLinearMap φ (abHomObj G B₁.unop)
            ((abHomEquiv G B₁.unop _ (𝟙 _)) (fgAbMap f.unop b))
        rw [← h3]
        apply Additive.toMul.injective
        exact (Category.assoc _ _ _).symm }
  map_id G := by
    apply ObjectProperty.hom_ext
    ext B
    apply (abHomEquiv G B.unop (abHomObj G B.unop)).injective
    change abHomEquiv G B.unop (abHomObj G B.unop)
        ((abHomEquiv G B.unop (abHomObj G B.unop)).symm
          ((postcompLinearMap (𝟙 G) (abHomObj G B.unop)).comp
            (abHomEquiv G B.unop (abHomObj G B.unop) (𝟙 (abHomObj G B.unop))))) =
      abHomEquiv G B.unop (abHomObj G B.unop) (𝟙 (abHomObj G B.unop))
    rw [Equiv.apply_symm_apply]
    apply LinearMap.ext; intro b
    exact congrArg Additive.ofMul (Category.comp_id _)
  map_comp {G₁ G₂ G₃} φ ψ := by
    apply ObjectProperty.hom_ext
    ext B
    apply (abHomEquiv G₃ B.unop (abHomObj G₁ B.unop)).injective
    change abHomEquiv G₃ B.unop (abHomObj G₁ B.unop)
        ((abHomEquiv G₃ B.unop (abHomObj G₁ B.unop)).symm
          ((postcompLinearMap (φ ≫ ψ) (abHomObj G₁ B.unop)).comp
            (abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop))))) =
      abHomEquiv G₃ B.unop (abHomObj G₁ B.unop)
        ((abHomEquiv G₂ B.unop (abHomObj G₁ B.unop)).symm
            ((postcompLinearMap φ (abHomObj G₁ B.unop)).comp
              (abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop)))) ≫
          (abHomEquiv G₃ B.unop (abHomObj G₂ B.unop)).symm
            ((postcompLinearMap ψ (abHomObj G₂ B.unop)).comp
              (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop)))))
    rw [Equiv.apply_symm_apply, abHomEquiv_comp, Equiv.apply_symm_apply]
    apply LinearMap.ext; intro b
    let m₁ : abHomObj G₁ B.unop ⟶ abHomObj G₂ B.unop :=
      (abHomEquiv G₂ B.unop (abHomObj G₁ B.unop)).symm
        ((postcompLinearMap φ (abHomObj G₁ B.unop)).comp
          (abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop))))
    have h1 := abHomEquiv_comp G₂ B.unop m₁ (𝟙 (abHomObj G₂ B.unop))
    rw [Category.comp_id] at h1
    have h1' : (postcompLinearMap φ (abHomObj G₁ B.unop)).comp
        (abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop))) =
        (precompLinearMap G₂ m₁).comp
          (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop))) := by
      dsimp only [m₁] at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    have h2 := LinearMap.congr_fun h1' b
    change _ = precompLinearMap G₃ m₁ (postcompLinearMap ψ (abHomObj G₂ B.unop)
      (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop)) b))
    have hcomm : precompLinearMap G₃ m₁
        (postcompLinearMap ψ (abHomObj G₂ B.unop)
          (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop)) b)) =
        postcompLinearMap ψ (abHomObj G₁ B.unop)
          (precompLinearMap G₂ m₁
            (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop)) b)) := by
      apply Additive.toMul.injective
      exact (Category.assoc _ _ _).symm
    rw [hcomm]
    change postcompLinearMap (φ ≫ ψ) (abHomObj G₁ B.unop)
        (abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop)) b) =
      postcompLinearMap ψ (abHomObj G₁ B.unop)
        (((precompLinearMap G₂ m₁).comp
          (abHomEquiv G₂ B.unop (abHomObj G₂ B.unop) (𝟙 (abHomObj G₂ B.unop)))) b)
    rw [← h2]
    apply Additive.toMul.injective
    exact (Category.assoc
      (Additive.toMul ((abHomEquiv G₁ B.unop (abHomObj G₁ B.unop) (𝟙 (abHomObj G₁ B.unop))) b))
      φ.hom.hom.hom ψ.hom.hom.hom).symm

/-- Forward evaluation functor `(FGAbSite.{u} ⥤ₗ E) ⥤ CommGrp E` sending `F` to `F(ℤ)` with its
induced internal abelian group structure. -/
private def evalZ : (FGAbSite.{u} ⥤ₗ E) ⥤ CommGrp E where
  obj F := (Functor.mapCommGrpFunctor.obj F).obj fgAbSiteZCommGrp.{u}
  map α := (Functor.mapCommGrpFunctor.map α).app fgAbSiteZCommGrp.{u}
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The canonical isomorphism `(abHomObj G fgAbSmallZ) ≅ G.X` in `E`. -/
private def abHomZObjIso (G : CommGrp E) : abHomObj G fgAbSmallZ.{u} ≅ G.X where
  hom := Additive.toMul
    ((abHomEquiv G fgAbSmallZ.{u} (abHomObj G fgAbSmallZ.{u}) (𝟙 _))
      (fgAbZEquiv.{u}.symm (1 : ℤ)))
  inv := (abHomEquiv G fgAbSmallZ.{u} G.X).symm
    ((LinearMap.toSpanSingleton ℤ (Additive (G.X ⟶ G.X)) (Additive.ofMul (𝟙 G.X))).comp
      fgAbZEquiv.{u}.toLinearMap)
  hom_inv_id := by
    apply (abHomEquiv G fgAbSmallZ.{u} (abHomObj G fgAbSmallZ.{u})).injective
    rw [abHomEquiv_comp, Equiv.apply_symm_apply]
    apply LinearMap.ext; intro b
    have hb : b = (fgAbZEquiv.{u} b) • (fgAbZEquiv.{u}.symm (1 : ℤ)) := by
      rw [← map_smul, smul_eq_mul, _root_.mul_one, LinearEquiv.symm_apply_apply]
    conv_rhs => rw [hb, map_zsmul]
    change precompLinearMap G _ (fgAbZEquiv.{u} b • Additive.ofMul (𝟙 G.X)) = _
    rw [map_zsmul]
    congr 1
    apply Additive.toMul.injective
    exact Category.comp_id _
  inv_hom_id := by
    apply Additive.ofMul.injective
    have h := abHomEquiv_comp G fgAbSmallZ.{u}
      ((abHomEquiv G fgAbSmallZ.{u} G.X).symm
        ((LinearMap.toSpanSingleton ℤ (Additive (G.X ⟶ G.X)) (Additive.ofMul (𝟙 G.X))).comp
          fgAbZEquiv.{u}.toLinearMap))
      (𝟙 (abHomObj G fgAbSmallZ.{u}))
    rw [Category.comp_id, Equiv.apply_symm_apply] at h
    have h1 := LinearMap.congr_fun h (fgAbZEquiv.{u}.symm (1 : ℤ))
    simpa [LinearMap.toSpanSingleton_apply, precompLinearMap] using h1.symm

private lemma abHomZObjIso_hom_precomp (G : CommGrp E) {T : E}
    (t : T ⟶ abHomObj G fgAbSmallZ.{u}) :
    Additive.ofMul (t ≫ (abHomZObjIso G).hom) =
      abHomEquiv G fgAbSmallZ.{u} T t (fgAbZEquiv.{u}.symm (1 : ℤ)) := by
  have h := abHomEquiv_comp G fgAbSmallZ.{u} t (𝟙 (abHomObj G fgAbSmallZ.{u}))
  rw [Category.comp_id] at h
  exact (LinearMap.congr_fun h (fgAbZEquiv.{u}.symm (1 : ℤ))).symm

omit [HasFiniteLimits E] in
attribute [local instance] Functor.Braided.ofChosenFiniteProducts in
/-- For any `F : FGAbSite.{u} ⥤ₗ E`, its underlying functor maps `0` and `+` on morphisms into
`fgAbSiteZ` to `1` and `*` in `CommGrp E` (for `evalZ.obj F`). -/
private lemma evalZ_map_zero (F : FGAbSite.{u} ⥤ₗ E) {A : FGAbSite.{u}} :
    F.obj.map (0 : A ⟶ fgAbSiteZ.{u}) =
      toUnit (F.obj.obj A) ≫ η[(evalZ.obj F).X] := by
  have h0 : (0 : A ⟶ fgAbSiteZ.{u}) = toUnit A ≫ (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}) :=
    (Limits.comp_zero (f := toUnit A)).symm
  have h1 : F.obj.map (0 : A ⟶ fgAbSiteZ.{u}) =
      F.obj.map (toUnit A) ≫ F.obj.map (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}) := by
    rw [← Functor.map_comp, ← h0]
  have hunit : F.obj.map (toUnit A) = toUnit (F.obj.obj A) ≫ Functor.LaxMonoidal.ε F.obj := by
    have : IsTerminal (F.obj.obj (𝟙_ FGAbSite.{u})) :=
      (isTerminalTensorUnit (C := FGAbSite.{u})).isTerminalObj F.obj _
    exact this.hom_ext _ _
  have hη : η[(evalZ.obj F).X] =
      Functor.LaxMonoidal.ε F.obj ≫ F.obj.map (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}) := by
    dsimp only [evalZ, fgAbSiteZCommGrp, Functor.mapCommGrpFunctor_obj]
    rfl
  rw [h1, hunit, Category.assoc, hη]

omit [HasFiniteLimits E] in
attribute [local instance] Functor.Braided.ofChosenFiniteProducts in
private lemma evalZ_map_add (F : FGAbSite.{u} ⥤ₗ E) {A : FGAbSite.{u}}
    (u v : A ⟶ fgAbSiteZ.{u}) :
    F.obj.map (u + v) =
      lift (F.obj.map u) (F.obj.map v) ≫ μ[(evalZ.obj F).X] := by
  have hadd : u + v = lift u v ≫ (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u}) := by
    rw [Preadditive.comp_add, lift_fst, lift_snd]
  have hlift : F.obj.map (lift u v) =
      lift (F.obj.map u) (F.obj.map v) ≫ Functor.LaxMonoidal.μ F.obj fgAbSiteZ.{u} fgAbSiteZ.{u} := by
    have hprod : IsLimit (BinaryFan.mk
        (F.obj.map (fst fgAbSiteZ.{u} fgAbSiteZ.{u}))
        (F.obj.map (snd fgAbSiteZ.{u} fgAbSiteZ.{u}))) :=
      isLimitOfHasBinaryProductOfPreservesLimit F.obj fgAbSiteZ.{u} fgAbSiteZ.{u}
    refine BinaryFan.IsLimit.hom_ext hprod ?_ ?_
    · simp only [BinaryFan.mk_fst, Category.assoc, ← Functor.map_comp, lift_fst]
      have hμ : Functor.LaxMonoidal.μ F.obj fgAbSiteZ.{u} fgAbSiteZ.{u} ≫
          F.obj.map (fst fgAbSiteZ.{u} fgAbSiteZ.{u}) = fst (F.obj.obj fgAbSiteZ.{u}) (F.obj.obj fgAbSiteZ.{u}) := by
        simp
      rw [hμ, lift_fst]
    · simp only [BinaryFan.mk_snd, Category.assoc, ← Functor.map_comp, lift_snd]
      have hμ : Functor.LaxMonoidal.μ F.obj fgAbSiteZ.{u} fgAbSiteZ.{u} ≫
          F.obj.map (snd fgAbSiteZ.{u} fgAbSiteZ.{u}) = snd (F.obj.obj fgAbSiteZ.{u}) (F.obj.obj fgAbSiteZ.{u}) := by
        simp
      rw [hμ, lift_snd]
  have hμeq : μ[(evalZ.obj F).X] =
      Functor.LaxMonoidal.μ F.obj fgAbSiteZ.{u} fgAbSiteZ.{u} ≫
        F.obj.map (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u}) := by
    dsimp only [evalZ, fgAbSiteZCommGrp, Functor.mapCommGrpFunctor_obj]
    rfl
  rw [hadd, Functor.map_comp, hlift, Category.assoc, hμeq]

/-- Counit isomorphism `abHomLex ⋙ evalZ ≅ 𝟭 (CommGrp E)`. -/
private def lexCommGrpCounitIso : abHomLex.{u} (E := E) ⋙ evalZ ≅ 𝟭 (CommGrp E) := by
  refine NatIso.ofComponents (fun G ↦ CommGrp.mkIso (abHomZObjIso G) ?_ ?_) ?_
  · -- unit preservation
    have h0' : (abHomFunctor.{u} G).map (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}) =
        toUnit (abHomObj G (unop (𝟙_ FGAbSite.{u}))) ≫ η[(evalZ.obj (abHomLex.{u}.obj G)).X] :=
      evalZ_map_zero (abHomLex.{u}.obj G) (A := 𝟙_ FGAbSite.{u})
    have hterm : IsTerminal (abHomObj G (unop (𝟙_ FGAbSite.{u}))) :=
      (isTerminalTensorUnit (C := FGAbSite.{u})).isTerminalObj (abHomFunctor.{u} G) _
    have hε : toUnit (𝟙_ E) ≫ η[(evalZ.obj (abHomLex.{u}.obj G)).X] =
        hterm.from (𝟙_ E) ≫ (abHomFunctor.{u} G).map (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}) := by
      rw [h0', ← Category.assoc, toUnit_unique (hterm.from (𝟙_ E) ≫ toUnit _) (toUnit (𝟙_ E))]
    have hto : toUnit (𝟙_ E) = 𝟙 (𝟙_ E) := toUnit_unique _ _
    rw [← Category.id_comp η[(evalZ.obj (abHomLex.{u}.obj G)).X], ← hto, hε]
    apply Additive.ofMul.injective
    change Additive.ofMul ((hterm.from (𝟙_ E) ≫ (abHomFunctor.{u} G).map (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u})) ≫
        (abHomZObjIso G).hom) = Additive.ofMul η[G.X]
    rw [abHomZObjIso_hom_precomp, abHomEquiv_map]
    rw [LinearMap.comp_apply, show (0 : 𝟙_ FGAbSite.{u} ⟶ fgAbSiteZ.{u}).unop = 0 from rfl,
      fgAbMap_zero, map_zero]
    apply Additive.toMul.injective
    change toUnit (𝟙_ E) ≫ η[G.X] = η[G.X]
    rw [hto, Category.id_comp]
  · -- multiplication preservation
    have hprod := isLimitOfHasBinaryProductOfPreservesLimit (abHomFunctor.{u} G) fgAbSiteZ.{u} fgAbSiteZ.{u}
    let p : abHomObj G fgAbSmallZ.{u} ⊗ abHomObj G fgAbSmallZ.{u} ⟶
        abHomObj G (unop (fgAbSiteZ.{u} ⊗ fgAbSiteZ.{u})) :=
      BinaryFan.IsLimit.lift hprod (fst _ _) (snd _ _)
    have hp1 : p ≫ (abHomFunctor.{u} G).map (fst fgAbSiteZ.{u} fgAbSiteZ.{u}) =
        fst (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u}) :=
      hprod.fac (BinaryFan.mk (fst _ _) (snd _ _)) ⟨.left⟩
    have hp2 : p ≫ (abHomFunctor.{u} G).map (snd fgAbSiteZ.{u} fgAbSiteZ.{u}) =
        snd (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u}) :=
      hprod.fac (BinaryFan.mk (fst _ _) (snd _ _)) ⟨.right⟩
    have hadd : (abHomFunctor.{u} G).map (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u}) =
        lift ((abHomFunctor.{u} G).map (fst fgAbSiteZ.{u} fgAbSiteZ.{u}))
          ((abHomFunctor.{u} G).map (snd fgAbSiteZ.{u} fgAbSiteZ.{u})) ≫
          μ[(evalZ.obj (abHomLex.{u}.obj G)).X] :=
      evalZ_map_add (abHomLex.{u}.obj G)
        (fst fgAbSiteZ.{u} fgAbSiteZ.{u}) (snd fgAbSiteZ.{u} fgAbSiteZ.{u})
    have hadd' : p ≫ (abHomFunctor.{u} G).map (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u}) =
        μ[(evalZ.obj (abHomLex.{u}.obj G)).X] := by
      rw [hadd, ← Category.assoc, comp_lift, hp1, hp2]
      change lift (fst (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u}))
          (snd (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u})) ≫
          μ[(evalZ.obj (abHomLex.{u}.obj G)).X] = _
      rw [lift_fst_snd, Category.id_comp]
    rw [← hadd']
    apply Additive.ofMul.injective
    change Additive.ofMul ((p ≫ (abHomFunctor.{u} G).map (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u})) ≫
        (abHomZObjIso G).hom) = Additive.ofMul (((abHomZObjIso G).hom ⊗ₘ (abHomZObjIso G).hom) ≫ μ[G.X])
    rw [abHomZObjIso_hom_precomp, abHomEquiv_map]
    rw [LinearMap.comp_apply, show (fst fgAbSiteZ.{u} fgAbSiteZ.{u} + snd fgAbSiteZ.{u} fgAbSiteZ.{u}).unop =
        (fst fgAbSiteZ.{u} fgAbSiteZ.{u}).unop + (snd fgAbSiteZ.{u} fgAbSiteZ.{u}).unop from rfl,
      fgAbMap_add, map_add]
    have hl : (abHomEquiv G (unop (fgAbSiteZ.{u} ⊗ fgAbSiteZ.{u}))
        (abHomObj G fgAbSmallZ.{u} ⊗ abHomObj G fgAbSmallZ.{u}) p)
        (fgAbMap (fst fgAbSiteZ.{u} fgAbSiteZ.{u}).unop (fgAbZEquiv.{u}.symm 1)) =
        Additive.ofMul (fst (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u}) ≫ (abHomZObjIso G).hom) := by
      rw [abHomZObjIso_hom_precomp, ← hp1, abHomEquiv_map, LinearMap.comp_apply]
      rfl
    have hr : (abHomEquiv G (unop (fgAbSiteZ.{u} ⊗ fgAbSiteZ.{u}))
        (abHomObj G fgAbSmallZ.{u} ⊗ abHomObj G fgAbSmallZ.{u}) p)
        (fgAbMap (snd fgAbSiteZ.{u} fgAbSiteZ.{u}).unop (fgAbZEquiv.{u}.symm 1)) =
        Additive.ofMul (snd (abHomObj G fgAbSmallZ.{u}) (abHomObj G fgAbSmallZ.{u}) ≫ (abHomZObjIso G).hom) := by
      rw [abHomZObjIso_hom_precomp, ← hp2, abHomEquiv_map, LinearMap.comp_apply]
      rfl
    change (abHomEquiv G (unop (fgAbSiteZ.{u} ⊗ fgAbSiteZ.{u}))
        (abHomObj G fgAbSmallZ.{u} ⊗ abHomObj G fgAbSmallZ.{u}) p)
        (fgAbMap (fst fgAbSiteZ.{u} fgAbSiteZ.{u}).unop (fgAbZEquiv.{u}.symm 1)) +
      (abHomEquiv G (unop (fgAbSiteZ.{u} ⊗ fgAbSiteZ.{u}))
        (abHomObj G fgAbSmallZ.{u} ⊗ abHomObj G fgAbSmallZ.{u}) p)
        (fgAbMap (snd fgAbSiteZ.{u} fgAbSiteZ.{u}).unop (fgAbZEquiv.{u}.symm 1)) = _
    rw [hl, hr]
    apply Additive.toMul.injective
    change lift (fst _ _ ≫ (abHomZObjIso G).hom) (snd _ _ ≫ (abHomZObjIso G).hom) ≫ μ[G.X] =
      ((abHomZObjIso G).hom ⊗ₘ (abHomZObjIso G).hom) ≫ μ[G.X]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · -- naturality
    intro G H φ
    apply CommGrp.hom_ext
    change ((abHomLex.{u}.map φ).hom.app fgAbSiteZ.{u}) ≫ (abHomZObjIso H).hom =
      (abHomZObjIso G).hom ≫ φ.hom.hom.hom
    apply Additive.ofMul.injective
    rw [abHomZObjIso_hom_precomp]
    change (abHomEquiv H fgAbSmallZ.{u} (abHomObj G fgAbSmallZ.{u})
        ((abHomEquiv H fgAbSmallZ.{u} (abHomObj G fgAbSmallZ.{u})).symm
          ((postcompLinearMap φ (abHomObj G fgAbSmallZ.{u})).comp
            (abHomEquiv G fgAbSmallZ.{u} (abHomObj G fgAbSmallZ.{u}) (𝟙 (abHomObj G fgAbSmallZ.{u}))))))
        (fgAbZEquiv.{u}.symm 1) = Additive.ofMul ((abHomZObjIso G).hom ≫ φ.hom.hom.hom)
    rw [Equiv.apply_symm_apply]
    rfl

/-- Element-classifying morphism `op B ⟶ fgAbSiteZ` in `FGAbSite.{u}` corresponding to
`b : fgAbMod B`. -/
private def elemHom (B : FGAbSmall.{u}) (b : fgAbMod B) : op B ⟶ fgAbSiteZ.{u} :=
  (fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.preimage
    (ObjectProperty.homMk
      (ModuleCat.ofHom
        ((LinearMap.toSpanSingleton ℤ (fgAbMod B) b).comp fgAbZEquiv.{u}.toLinearMap)))).op

private lemma fgAbMap_elemHom (B : FGAbSmall.{u}) (b : fgAbMod B) (x : fgAbMod fgAbSmallZ.{u}) :
    fgAbMap (elemHom B b).unop x = (fgAbZEquiv.{u} x) • b := by
  dsimp only [fgAbMap, elemHom]
  rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
  rfl

private lemma elemHom_zero (B : FGAbSmall.{u}) : elemHom B 0 = 0 := by
  apply fgAbSite_hom_ext; intro x
  rw [fgAbMap_elemHom, show (0 : op B ⟶ fgAbSiteZ.{u}).unop = 0 from rfl, fgAbMap_zero, smul_zero]

private lemma elemHom_add (B : FGAbSmall.{u}) (b₁ b₂ : fgAbMod B) :
    elemHom B (b₁ + b₂) = elemHom B b₁ + elemHom B b₂ := by
  apply fgAbSite_hom_ext; intro x
  rw [fgAbMap_elemHom, show (elemHom B b₁ + elemHom B b₂).unop = (elemHom B b₁).unop + (elemHom B b₂).unop from rfl,
    fgAbMap_add, fgAbMap_elemHom, fgAbMap_elemHom, smul_add]

private lemma elemHom_nat {B₁ B₂ : FGAbSmall.{u}} (f : B₂ ⟶ B₁) (b : fgAbMod B₂) :
    f.op ≫ elemHom B₂ b = elemHom B₁ (fgAbMap f b) := by
  apply fgAbSite_hom_ext; intro x
  rw [show (f.op ≫ elemHom B₂ b).unop = (elemHom B₂ b).unop ≫ f from rfl,
    fgAbMap_comp, fgAbMap_elemHom, fgAbMap_elemHom, map_zsmul]

private lemma elemHom_Z_one : elemHom fgAbSmallZ.{u} (fgAbZEquiv.{u}.symm (1 : ℤ)) = 𝟙 fgAbSiteZ.{u} := by
  apply fgAbSite_hom_ext; intro x
  change fgAbMod fgAbSmallZ.{u} at x
  change fgAbMap (elemHom fgAbSmallZ.{u} (fgAbZEquiv.{u}.symm (1 : ℤ))).unop x =
    fgAbMap (𝟙 fgAbSmallZ.{u}) x
  rw [fgAbMap_elemHom, fgAbMap_id, ← map_smul, smul_eq_mul, _root_.mul_one,
    LinearEquiv.symm_apply_apply]

/-- Unit component `F(op B) ⟶ abHomObj (evalZ F) B` for `F : FGAbSite.{u} ⥤ₗ E`. -/
private def lexUnitApp (F : FGAbSite.{u} ⥤ₗ E) (B : FGAbSmall.{u}) :
    F.obj.obj (op B) ⟶ abHomObj (evalZ.obj F) B :=
  (abHomEquiv (evalZ.obj F) B (F.obj.obj (op B))).symm
    (AddMonoidHom.toIntLinearMap
      { toFun := fun b ↦ Additive.ofMul (F.obj.map (elemHom B b))
        map_zero' := by
          rw [elemHom_zero, evalZ_map_zero]
          rfl
        map_add' := fun b₁ b₂ ↦ by
          rw [elemHom_add, evalZ_map_add]
          rfl })

/-- Unit natural transformation `F ⟶ abHomLex (evalZ F)` for `F : FGAbSite.{u} ⥤ₗ E`. -/
private def lexUnitNatTrans (F : FGAbSite.{u} ⥤ₗ E) :
    F ⟶ (evalZ ⋙ abHomLex.{u}).obj F :=
  ObjectProperty.homMk
    { app := fun B ↦ lexUnitApp F B.unop
      naturality := fun {B₁ B₂} f ↦ by
        apply (abHomEquiv (evalZ.obj F) B₂.unop (F.obj.obj B₁)).injective
        change abHomEquiv (evalZ.obj F) B₂.unop _ (F.obj.map f ≫ lexUnitApp F B₂.unop) =
          abHomEquiv (evalZ.obj F) B₂.unop _ (lexUnitApp F B₁.unop ≫ (abHomFunctor.{u} (evalZ.obj F)).map f)
        rw [abHomEquiv_comp, abHomEquiv_map]
        dsimp only [lexUnitApp]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply LinearMap.ext; intro b
        apply Additive.toMul.injective
        change F.obj.map f ≫ F.obj.map (elemHom B₂.unop b) =
          F.obj.map (elemHom B₁.unop (fgAbMap f.unop b))
        rw [← Functor.map_comp, ← Quiver.Hom.op_unop f, elemHom_nat]
        rfl }

private lemma isIso_lexUnitApp_Z (F : FGAbSite.{u} ⥤ₗ E) :
    IsIso (lexUnitApp F fgAbSmallZ.{u}) := by
  have hcomp : lexUnitApp F fgAbSmallZ.{u} ≫ (abHomZObjIso (evalZ.obj F)).hom = 𝟙 _ := by
    apply Additive.ofMul.injective
    rw [abHomZObjIso_hom_precomp]
    dsimp only [lexUnitApp]
    rw [Equiv.apply_symm_apply]
    change Additive.ofMul (F.obj.map (elemHom fgAbSmallZ.{u} (fgAbZEquiv.{u}.symm 1))) =
      Additive.ofMul (𝟙 (F.obj.obj fgAbSiteZ.{u}))
    rw [elemHom_Z_one]
    exact congrArg Additive.ofMul (CategoryTheory.Functor.map_id F.obj fgAbSiteZ.{u})
  exact ⟨⟨(abHomZObjIso (evalZ.obj F)).hom, hcomp,
    (cancel_mono (abHomZObjIso (evalZ.obj F)).hom).1 (by rw [Category.assoc, hcomp, Category.comp_id, Category.id_comp])⟩⟩

/-- For every `B : FGAbSmall.{u}`, `lexUnitApp F B` is an isomorphism in `E`. -/
private lemma isIso_lexUnitApp (F : FGAbSite.{u} ⥤ₗ E) (B : FGAbSmall.{u}) :
    IsIso (lexUnitApp F B) := by
  let τ : F.obj ⟶ abHomFunctor.{u} (evalZ.obj F) := (lexUnitNatTrans F).hom
  have hZ : IsIso (τ.app fgAbSiteZ.{u}) := isIso_lexUnitApp_Z F
  -- Step 1: Every finite product `∏_{Fin n} fgAbSiteZ` has `τ` an isomorphism.
  have hProd : ∀ n : ℕ, IsIso (τ.app (∏ᶜ fun _ : Fin n ↦ fgAbSiteZ.{u})) := fun n ↦ by
    let P := ∏ᶜ fun _ : Fin n ↦ fgAbSiteZ.{u}
    have hFlim : IsLimit (Fan.mk (F.obj.obj P) fun i ↦ F.obj.map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i)) :=
      isLimitOfHasProductOfPreservesLimit F.obj (fun _ : Fin n ↦ fgAbSiteZ.{u})
    have hHlim : IsLimit (Fan.mk ((abHomFunctor.{u} (evalZ.obj F)).obj P)
        fun i ↦ (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i)) :=
      isLimitOfHasProductOfPreservesLimit (abHomFunctor.{u} (evalZ.obj F)) (fun _ : Fin n ↦ fgAbSiteZ.{u})
    let invM : (abHomFunctor.{u} (evalZ.obj F)).obj P ⟶ F.obj.obj P :=
      Fan.IsLimit.lift hFlim fun i ↦
        (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) ≫
          inv (τ.app fgAbSiteZ.{u})
    refine ⟨⟨invM, ?_, ?_⟩⟩
    · refine Fan.IsLimit.hom_ext hFlim _ _ fun i ↦ ?_
      change (τ.app P ≫ invM) ≫ F.obj.map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) =
        𝟙 (F.obj.obj P) ≫ F.obj.map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i)
      rw [Category.assoc, Category.id_comp]
      have hfac : invM ≫ F.obj.map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) =
          (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) ≫
            inv (τ.app fgAbSiteZ.{u}) :=
        Fan.IsLimit.fac hFlim _ i
      rw [hfac, ← τ.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    · refine Fan.IsLimit.hom_ext hHlim _ _ fun i ↦ ?_
      change (invM ≫ τ.app P) ≫ (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) =
        𝟙 ((abHomFunctor.{u} (evalZ.obj F)).obj P) ≫
          (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i)
      rw [Category.assoc, Category.id_comp, ← τ.naturality]
      have hfac : invM ≫ F.obj.map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) =
          (abHomFunctor.{u} (evalZ.obj F)).map (Pi.π (fun _ : Fin n ↦ fgAbSiteZ.{u}) i) ≫
            inv (τ.app fgAbSiteZ.{u}) :=
        Fan.IsLimit.fac hFlim _ i
      rw [reassoc_of% hfac, IsIso.inv_hom_id, Category.comp_id]
  -- Step 2: Arbitrary `B` via finite presentation `ℤ^m → ℤ^n → M_B → 0` (equalizer in `FGAbSite`).
  let M : Type 0 := fgAbMod B
  have : Module.Finite ℤ M := inferInstanceAs (Module.Finite ℤ (fgAbSmallEquivFGModuleCat.{u}.functor.obj B))
  have : Module.FinitePresentation ℤ M := Module.finitePresentation_of_finite ℤ M
  obtain ⟨n, m, π, f, hπsurj, hexact⟩ := Module.FinitePresentation.exists_fin' ℤ M
  let Zn : FGAbSite.{u} := ∏ᶜ fun _ : Fin n ↦ fgAbSiteZ.{u}
  let Zm : FGAbSite.{u} := ∏ᶜ fun _ : Fin m ↦ fgAbSiteZ.{u}
  -- Identify `fgAbMod Zn.unop ≃ₗ[ℤ] (Fin n → ℤ)` via finite coproduct in `ModuleCat ℤ`.
  let eFin (k : ℕ) : (fgAbMod (∏ᶜ fun _ : Fin k ↦ fgAbSiteZ.{u}).unop : Type 0) ≃ₗ[ℤ] (Fin k → ℤ) := by
    let K : Discrete (Fin k) ⥤ FGAbSite.{u} := Discrete.functor (fun _ ↦ fgAbSiteZ.{u})
    let U : FGAbSmall.{u} ⥤ ModuleCat.{0} ℤ :=
      fgAbSmallEquivFGModuleCat.{u}.functor ⋙ forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
    have : Limits.PreservesFiniteColimits U := ⟨fun _ _ _ ↦ inferInstance⟩
    have hUCol : IsColimit (U.mapCocone (coconeLeftOpOfCone (limit.cone K))) :=
      isColimitOfPreserves U (isColimitCoconeLeftOpOfCone K (limit.isLimit K))
    let targetCocone : Cocone (K.leftOp ⋙ U) :=
      Cocone.mk (ModuleCat.of ℤ (Fin k → ℤ))
        { app := fun i ↦ ModuleCat.ofHom
            ((LinearMap.single ℤ (fun _ : Fin k ↦ ℤ) i.unop.as).comp fgAbZEquiv.{u}.toLinearMap)
          naturality := fun {i₁ i₂} g ↦ by
            have hg : i₁ = i₂ := Opposite.unop_injective (Discrete.ext (Discrete.eq_of_hom g.unop).symm)
            subst hg
            have hg1 : g = 𝟙 i₁ := Subsingleton.elim _ _
            subst hg1
            simp }
    have hTargetCol : IsColimit targetCocone :=
      IsColimit.mk
        (fun s ↦
          let fᵢ (i : Fin k) : (s.pt : Type 0) := (s.ι.app (op ⟨i⟩)).hom (fgAbZEquiv.{u}.symm 1)
          ModuleCat.ofHom (Fintype.linearCombination ℤ fᵢ))
        (fun s i ↦ by
          apply ModuleCat.hom_ext
          apply LinearMap.ext; intro x
          have hx : x = (fgAbZEquiv.{u} x) • (fgAbZEquiv.{u}.symm 1) := by
            rw [← map_smul, smul_eq_mul, _root_.mul_one, LinearEquiv.symm_apply_apply]
          change Fintype.linearCombination ℤ
              (fun j : Fin k ↦ ((s.ι.app (op ⟨j⟩)).hom (fgAbZEquiv.{u}.symm 1) : (s.pt : Type 0)))
              (Pi.single (M := fun _ : Fin k ↦ ℤ) i.unop.as (fgAbZEquiv.{u} x)) = (s.ι.app i).hom x
          rw [Fintype.linearCombination_apply, Finset.sum_eq_single i.unop.as
            (fun j _ hj ↦ by
              rw [Pi.single_eq_of_ne hj]
              have h0 := (s.ι.app (op ⟨j⟩)).hom.map_smul (0 : ℤ) (fgAbZEquiv.{u}.symm 1)
              rw [zero_smul, map_zero] at h0
              exact h0.symm)
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [Pi.single_eq_same]
          conv_rhs => rw [hx, LinearMap.map_smul])
        (fun s m hm ↦ by
          apply ModuleCat.hom_ext
          apply LinearMap.ext; intro v
          change m.hom v = Fintype.linearCombination ℤ
            (fun i : Fin k ↦ ((s.ι.app (op ⟨i⟩)).hom (fgAbZEquiv.{u}.symm 1) : (s.pt : Type 0))) v
          rw [Fintype.linearCombination_apply]
          conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmi := ConcreteCategory.congr_hom (hm (op ⟨i⟩)) (fgAbZEquiv.{u}.symm (v i))
          have hv : fgAbZEquiv.{u}.symm (v i) = (v i) • fgAbZEquiv.{u}.symm 1 := by
            rw [← map_smul, smul_eq_mul, _root_.mul_one]
          have h2 := (s.ι.app (op ⟨i⟩)).hom.map_smul (v i) (fgAbZEquiv.{u}.symm 1)
          rw [← hv] at h2
          change m.hom (Pi.single (M := fun _ : Fin k ↦ ℤ) i (fgAbZEquiv.{u} (fgAbZEquiv.{u}.symm (v i)))) =
            (s.ι.app (op ⟨i⟩)).hom (fgAbZEquiv.{u}.symm (v i)) at hmi
          rw [LinearEquiv.apply_symm_apply] at hmi
          exact hmi.trans h2)
    exact (hUCol.coconePointUniqueUpToIso hTargetCol).toLinearEquiv
  let fSite : Zn ⟶ Zm :=
    (fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.preimage
      (ObjectProperty.homMk (ModuleCat.ofHom
        (((eFin n).symm.toLinearMap.comp f).comp (eFin m).toLinearMap)))).op
  let πSite : op B ⟶ Zn :=
    (fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.preimage
      (ObjectProperty.homMk (ModuleCat.ofHom (π.comp (eFin n).toLinearMap)))).op
  have hForkW : πSite ≫ fSite = πSite ≫ (0 : Zn ⟶ Zm) := by
    apply fgAbSite_hom_ext; intro x
    rw [show (πSite ≫ fSite).unop = fSite.unop ≫ πSite.unop from rfl,
      show (πSite ≫ (0 : Zn ⟶ Zm)).unop = (0 : Zm.unop ⟶ Zn.unop) ≫ πSite.unop from rfl,
      fgAbMap_comp, fgAbMap_comp, fgAbMap_zero, map_zero]
    have hf : fgAbMap fSite.unop x = (eFin n).symm (f (eFin m x)) := by
      dsimp only [fgAbMap, fSite]
      rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
      rfl
    have hπ : ∀ y, fgAbMap πSite.unop y = π (eFin n y) := fun y ↦ by
      dsimp only [fgAbMap, πSite]
      rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
      rfl
    rw [hf, hπ, LinearEquiv.apply_symm_apply]
    exact (hexact (f (eFin m x))).2 ⟨eFin m x, rfl⟩
  -- `Fork.ofι πSite hForkW` is a limit fork in `FGAbSite.{u}` because `π` is the cokernel of `f`!
  have hForkLim : IsLimit (Fork.ofι πSite hForkW) := by
    let qEquiv : ((Fin n → ℤ) ⧸ LinearMap.ker π) ≃ₗ[ℤ] M :=
      LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker π) π le_rfl)
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
         fun y ↦ let ⟨x, hx⟩ := hπsurj y; ⟨Submodule.Quotient.mk x, hx⟩⟩
    have hqEquiv_symm : ∀ v : Fin n → ℤ, qEquiv.symm (π v) = Submodule.Quotient.mk v := fun v ↦
      qEquiv.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    have hker_le (s : Fork fSite 0) :
        LinearMap.ker π ≤ LinearMap.ker ((fgAbMap s.ι.unop).comp (eFin n).symm.toLinearMap) := by
      intro x hx
      obtain ⟨v, rfl⟩ := (hexact x).1 hx
      have hsw := congrArg (fun k ↦ fgAbMap k.unop ((eFin m).symm v)) s.condition
      have hfmap : fgAbMap fSite.unop ((eFin m).symm v) = (eFin n).symm (f v) := by
        dsimp only [fgAbMap, fSite]
        rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
        change (eFin n).symm (f ((eFin m) ((eFin m).symm v))) = (eFin n).symm (f v)
        rw [LinearEquiv.apply_symm_apply]
      change fgAbMap s.ι.unop ((eFin n).symm (f v)) = 0
      rw [← hfmap]
      rw [show (s.ι ≫ fSite).unop = fSite.unop ≫ s.ι.unop from rfl,
        show (s.ι ≫ (0 : Zn ⟶ Zm)).unop = (0 : Zm.unop ⟶ Zn.unop) ≫ s.ι.unop from rfl,
        fgAbMap_comp, fgAbMap_comp, fgAbMap_zero, map_zero] at hsw
      exact hsw
    let liftLin (s : Fork fSite 0) : M →ₗ[ℤ] fgAbMod s.pt.unop :=
      (Submodule.liftQ (LinearMap.ker π) ((fgAbMap s.ι.unop).comp (eFin n).symm.toLinearMap)
        (hker_le s)).comp qEquiv.symm.toLinearMap
    let liftSite (s : Fork fSite 0) : s.pt ⟶ op B :=
      (fgAbSmallEquivFGModuleCat.{u}.fullyFaithfulFunctor.preimage
        (ObjectProperty.homMk (ModuleCat.ofHom (liftLin s)))).op
    have hlift_map (s : Fork fSite 0) (v : Fin n → ℤ) :
        fgAbMap (liftSite s).unop (π v) = fgAbMap s.ι.unop ((eFin n).symm v) := by
      have h1 : fgAbMap (liftSite s).unop (π v) = liftLin s (π v) := by
        dsimp only [fgAbMap, liftSite]
        rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
        rfl
      rw [h1]
      change (Submodule.liftQ (LinearMap.ker π) ((fgAbMap s.ι.unop).comp (eFin n).symm.toLinearMap)
        (hker_le s)) (qEquiv.symm (π v)) = _
      rw [hqEquiv_symm]
      rfl
    have hπ_map (x : fgAbMod Zn.unop) : fgAbMap πSite.unop x = π (eFin n x) := by
      dsimp only [fgAbMap, πSite]
      rw [Quiver.Hom.unop_op, Functor.FullyFaithful.map_preimage]
      rfl
    refine Fork.IsLimit.mk _ liftSite
      (fun s ↦ by
        apply fgAbSite_hom_ext; intro x
        change fgAbMap (liftSite s ≫ πSite).unop x = fgAbMap s.ι.unop x
        rw [show (liftSite s ≫ πSite).unop = πSite.unop ≫ (liftSite s).unop from rfl,
          fgAbMap_comp, hπ_map, hlift_map, LinearEquiv.symm_apply_apply])
      (fun s m hm ↦ by
        apply fgAbSite_hom_ext; intro y
        obtain ⟨v, rfl⟩ := hπsurj y
        have hhm := congrArg (fun k ↦ fgAbMap k.unop ((eFin n).symm v)) hm
        change fgAbMap m.unop (π v) = fgAbMap (liftSite s).unop (π v)
        rw [hlift_map]
        have hπv : fgAbMap πSite.unop ((eFin n).symm v) = π v := by
          rw [hπ_map, LinearEquiv.apply_symm_apply]
        rw [← hπv]
        change fgAbMap (m ≫ πSite).unop ((eFin n).symm v) = fgAbMap s.ι.unop ((eFin n).symm v) at hhm
        rw [show (m ≫ πSite).unop = πSite.unop ≫ m.unop from rfl, fgAbMap_comp] at hhm
        exact hhm)
  -- Now transport the equalizer along `F.obj` and `abHomFunctor (evalZ.obj F)`!
  have hFLim := isLimitMapConeForkEquiv F.obj hForkW (isLimitOfPreserves F.obj hForkLim)
  have hHLim := isLimitMapConeForkEquiv (abHomFunctor.{u} (evalZ.obj F)) hForkW
    (isLimitOfPreserves (abHomFunctor.{u} (evalZ.obj F)) hForkLim)
  have : IsIso (τ.app Zn) := hProd n
  have : IsIso (τ.app Zm) := hProd m
  let invB : (abHomFunctor.{u} (evalZ.obj F)).obj (op B) ⟶ F.obj.obj (op B) :=
    Fork.IsLimit.lift hFLim
      ((abHomFunctor.{u} (evalZ.obj F)).map πSite ≫ inv (τ.app Zn))
      (by
        apply (cancel_mono (τ.app Zm)).1
        simp only [Category.assoc]
        rw [τ.naturality fSite, τ.naturality (0 : Zn ⟶ Zm),
          IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc,
          ← Functor.map_comp, hForkW, Functor.map_comp])
  have hfac : invB ≫ F.obj.map πSite = (abHomFunctor.{u} (evalZ.obj F)).map πSite ≫ inv (τ.app Zn) :=
    Fork.IsLimit.lift_ι hFLim
  refine ⟨⟨invB, ?_, ?_⟩⟩
  · refine Fork.IsLimit.hom_ext hFLim ?_
    change (τ.app (op B) ≫ invB) ≫ F.obj.map πSite = 𝟙 (F.obj.obj (op B)) ≫ F.obj.map πSite
    rw [Category.assoc, Category.id_comp, hfac, ← τ.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  · refine Fork.IsLimit.hom_ext hHLim ?_
    change (invB ≫ τ.app (op B)) ≫ (abHomFunctor.{u} (evalZ.obj F)).map πSite =
      𝟙 ((abHomFunctor.{u} (evalZ.obj F)).obj (op B)) ≫ (abHomFunctor.{u} (evalZ.obj F)).map πSite
    rw [Category.assoc, Category.id_comp, ← τ.naturality, reassoc_of% hfac, IsIso.inv_hom_id, Category.comp_id]

/-- Unit isomorphism `𝟭 (FGAbSite.{u} ⥤ₗ E) ≅ evalZ ⋙ abHomLex`. -/
private def lexCommGrpUnitIso : 𝟭 (FGAbSite.{u} ⥤ₗ E) ≅ evalZ ⋙ abHomLex.{u} :=
  NatIso.ofComponents
    (fun F ↦
      have : ∀ B : FGAbSite.{u}, IsIso ((lexUnitNatTrans F).hom.app B) :=
        fun B ↦ isIso_lexUnitApp F B.unop
      have : IsIso (lexUnitNatTrans F).hom := NatIso.isIso_of_isIso_app _
      ObjectProperty.isoMk _ (asIso (lexUnitNatTrans F).hom))
    (fun {F₁ F₂} α ↦ by
      apply ObjectProperty.hom_ext
      ext B
      apply (abHomEquiv (evalZ.obj F₂) B.unop (F₁.obj.obj B)).injective
      change abHomEquiv (evalZ.obj F₂) B.unop _ (α.hom.app B ≫ lexUnitApp F₂ B.unop) =
        abHomEquiv (evalZ.obj F₂) B.unop _ (lexUnitApp F₁ B.unop ≫
          (abHomEquiv (evalZ.obj F₂) B.unop (abHomObj (evalZ.obj F₁) B.unop)).symm
            ((postcompLinearMap (evalZ.map α) (abHomObj (evalZ.obj F₁) B.unop)).comp
              (abHomEquiv (evalZ.obj F₁) B.unop (abHomObj (evalZ.obj F₁) B.unop)
                (𝟙 (abHomObj (evalZ.obj F₁) B.unop)))))
      rw [abHomEquiv_comp, abHomEquiv_comp, Equiv.apply_symm_apply]
      apply LinearMap.ext; intro b
      apply Additive.toMul.injective
      have h1 := abHomEquiv_comp (evalZ.obj F₁) B.unop (lexUnitApp F₁ B.unop)
        (𝟙 (abHomObj (evalZ.obj F₁) B.unop))
      rw [Category.comp_id] at h1
      have h2 := LinearMap.congr_fun h1 b
      dsimp only [lexUnitApp] at h2
      rw [Equiv.apply_symm_apply] at h2
      have hL : Additive.toMul (((precompLinearMap (evalZ.obj F₂) (α.hom.app B)).comp
          (abHomEquiv (evalZ.obj F₂) B.unop (F₂.obj.obj B) (lexUnitApp F₂ B.unop))) b) =
          α.hom.app B ≫ F₂.obj.map (elemHom B.unop b) := by
        dsimp only [lexUnitApp]
        rw [LinearMap.comp_apply, Equiv.apply_symm_apply]
        rfl
      have hR : Additive.toMul (((precompLinearMap (evalZ.obj F₂) (lexUnitApp F₁ B.unop)).comp
          ((postcompLinearMap (evalZ.map α) (abHomObj (evalZ.obj F₁) B.unop)).comp
            (abHomEquiv (evalZ.obj F₁) B.unop (abHomObj (evalZ.obj F₁) B.unop)
              (𝟙 (abHomObj (evalZ.obj F₁) B.unop))))) b) =
          F₁.obj.map (elemHom B.unop b) ≫ α.hom.app fgAbSiteZ.{u} := by
        have h2' : Additive.toMul ((precompLinearMap (evalZ.obj F₁) (lexUnitApp F₁ B.unop))
            ((abHomEquiv (evalZ.obj F₁) B.unop (abHomObj (evalZ.obj F₁) B.unop)
              (𝟙 (abHomObj (evalZ.obj F₁) B.unop))) b)) = F₁.obj.map (elemHom B.unop b) :=
          congrArg Additive.toMul h2.symm
        change lexUnitApp F₁ B.unop ≫
          (Additive.toMul ((abHomEquiv (evalZ.obj F₁) B.unop (abHomObj (evalZ.obj F₁) B.unop)
            (𝟙 (abHomObj (evalZ.obj F₁) B.unop))) b) ≫ α.hom.app fgAbSiteZ.{u}) = _
        rw [← Category.assoc]
        exact congrArg (· ≫ α.hom.app fgAbSiteZ.{u}) h2'
      rw [hL, hR]
      exact (α.hom.naturality (elemHom B.unop b)).symm)

/-- **Algebraic models equivalence:** For any category `E` with finite limits (equipped with
Cartesian monoidal structure), the category `FGAbSite.{u} ⥤ₗ E` of finite-limit-preserving functors
from the site of finitely presented abelian groups into `E` is equivalent to `CommGrp E`. -/
def lexFGAbEquivCommGrp : (FGAbSite.{u} ⥤ₗ E) ≌ CommGrp E :=
  CategoryTheory.Equivalence.mk evalZ abHomLex.{u} lexCommGrpUnitIso lexCommGrpCounitIso

end LexEquivCommGrp

/-! ### Section 4: Left-exact Yoneda extension for arbitrary ordinary Grothendieck topoi -/

section OrdinaryToposLexExtension

variable (C : Type u) [SmallCategory C] [HasFiniteLimits C]

section SheafTarget

variable {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)

/-- Restricted Yoneda direct-image functor `Sheaf J (Type u) ⥤ (Cᵒᵖ ⥤ Type u)` associated to
`F : C ⥤ₗ Sheaf J (Type u)`. -/
private def lexDirectImage (F : C ⥤ₗ Sheaf J (Type u)) : Sheaf J (Type u) ⥤ (Cᵒᵖ ⥤ Type u) where
  obj T :=
    { obj := fun c ↦ F.obj.obj c.unop ⟶ T
      map := fun f ↦ TypeCat.ofHom fun g ↦ F.obj.map f.unop ≫ g
      map_id := fun _ ↦ by ext g; simp
      map_comp := fun _ _ ↦ by ext g; simp }
  map {T₁ T₂} α :=
    { app := fun _ ↦ TypeCat.ofHom fun g ↦ g ≫ α
      naturality := fun _ _ _ ↦ by ext g; simp }
  map_id _ := by ext _ g; simp
  map_comp _ _ := by ext _ g; simp

/-- Pointwise evaluation `C ⥤ Type u` of `F : C ⥤ₗ Sheaf J (Type u)` at `s : Sᵒᵖ`. -/
private abbrev evalFiber (F : C ⥤ₗ Sheaf J (Type u)) (s : Sᵒᵖ) : C ⥤ Type u :=
  F.obj ⋙ sheafToPresheaf J (Type u) ⋙ (evaluation Sᵒᵖ (Type u)).obj s

private instance preservesFiniteLimits_evalFiber (F : C ⥤ₗ Sheaf J (Type u)) (s : Sᵒᵖ) :
    PreservesFiniteLimits (evalFiber C J F s) :=
  inferInstance

private instance isFiltered_evalFiber_elements_op (F : C ⥤ₗ Sheaf J (Type u)) (s : Sᵒᵖ) :
    CategoryTheory.IsFiltered (evalFiber C J F s).Elementsᵒᵖ :=
  let : CategoryTheory.IsCofiltered (evalFiber C J F s).Elements :=
    Functor.isCofiltered_elements (evalFiber C J F s)
  inferInstance

/-- Transition functor on categories of elements induced by `α : s ⟶ s'` in `Sᵒᵖ`. -/
private def elementsTransition (F : C ⥤ₗ Sheaf J (Type u)) {s s' : Sᵒᵖ} (α : s ⟶ s') :
    (evalFiber C J F s).Elements ⥤ (evalFiber C J F s').Elements where
  obj e := { obj := e.obj, val := (F.obj.obj e.obj).obj.map α e.val }
  map {e₁ e₂} f :=
    { hom := f.hom
      map_val := by
        have hnat := ConcreteCategory.congr_hom ((F.obj.map f.hom).hom.naturality α) e₁.val
        exact hnat.trans (congrArg ((F.obj.obj e₂.obj).obj.map α) f.map_val) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pointwise filtered-colimit pre-inverse-image `(Cᵒᵖ ⥤ Type u) ⥤ (Sᵒᵖ ⥤ Type u)`. -/
private def preInverseImage (F : C ⥤ₗ Sheaf J (Type u)) : (Cᵒᵖ ⥤ Type u) ⥤ (Sᵒᵖ ⥤ Type u) where
  obj P :=
    { obj := fun s ↦ colimit ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
      map := fun {s s'} α ↦
        colimit.desc ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
          (Cocone.mk (colimit ((Functor.Elements.π (evalFiber C J F s')).op ⋙ P))
            { app := fun e ↦
                colimit.ι ((Functor.Elements.π (evalFiber C J F s')).op ⋙ P)
                  (op ((elementsTransition C J F α).obj e.unop))
              naturality := fun {e₁ e₂} f ↦ by
                dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
                  Functor.Elements.π_obj, Functor.Elements.π_map, elementsTransition]
                exact colimit.w ((Functor.Elements.π (evalFiber C J F s')).op ⋙ P)
                  ((elementsTransition C J F α).map f.unop).op })
      map_id := fun s ↦ by
        apply colimit.hom_ext; intro e
        simp only [colimit.ι_desc, Category.comp_id]
        let u : (elementsTransition C J F (𝟙 s)).obj e.unop ⟶ e.unop :=
          { hom := 𝟙 e.unop.obj
            map_val := by
              have h1 := ConcreteCategory.congr_hom ((F.obj.obj e.unop.obj).obj.map_id s) e.unop.val
              have h2 := ConcreteCategory.congr_hom
                (congrArg (fun k : F.obj.obj e.unop.obj ⟶ F.obj.obj e.unop.obj ↦ k.hom.app s)
                  (F.obj.map_id e.unop.obj)) e.unop.val
              exact (congrArg ((F.obj.map (𝟙 e.unop.obj)).hom.app s) h1).trans h2 }
        have hw := colimit.w ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P) u.op
        change P.map (𝟙 (op e.unop.obj)) ≫
            colimit.ι ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
              (op ((elementsTransition C J F (𝟙 s)).obj e.unop)) =
          colimit.ι ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P) e at hw
        rw [P.map_id, Category.id_comp] at hw
        exact hw
      map_comp := fun {s₁ s₂ s₃} α β ↦ by
        apply colimit.hom_ext; intro e
        simp only [colimit.ι_desc, colimit.ι_desc_assoc]
        let u : (elementsTransition C J F (α ≫ β)).obj e.unop ⟶
            (elementsTransition C J F β).obj ((elementsTransition C J F α).obj e.unop) :=
          { hom := 𝟙 e.unop.obj
            map_val := by
              have h1 := ConcreteCategory.congr_hom ((F.obj.obj e.unop.obj).obj.map_comp α β) e.unop.val
              have h2 := ConcreteCategory.congr_hom
                (congrArg (fun k : F.obj.obj e.unop.obj ⟶ F.obj.obj e.unop.obj ↦ k.hom.app s₃)
                  (F.obj.map_id e.unop.obj))
                ((F.obj.obj e.unop.obj).obj.map β ((F.obj.obj e.unop.obj).obj.map α e.unop.val))
              exact (congrArg ((F.obj.map (𝟙 e.unop.obj)).hom.app s₃) h1).trans h2 }
        have hw := colimit.w ((Functor.Elements.π (evalFiber C J F s₃)).op ⋙ P) u.op
        change P.map (𝟙 (op e.unop.obj)) ≫
            colimit.ι ((Functor.Elements.π (evalFiber C J F s₃)).op ⋙ P)
              (op ((elementsTransition C J F (α ≫ β)).obj e.unop)) =
          colimit.ι ((Functor.Elements.π (evalFiber C J F s₃)).op ⋙ P)
            (op ((elementsTransition C J F β).obj ((elementsTransition C J F α).obj e.unop))) at hw
        rw [P.map_id, Category.id_comp] at hw
        exact hw }
  map {P Q} τ :=
    { app := fun s ↦
        colim.map (Functor.whiskerLeft (Functor.Elements.π (evalFiber C J F s)).op τ)
      naturality := fun {s s'} α ↦ by
        apply colimit.hom_ext; intro e
        simp [colimit.ι_desc_assoc]
        rfl }
  map_id P := by
    apply NatTrans.ext; funext s
    apply colimit.hom_ext; intro e
    simp
  map_comp {P Q R} τ θ := by
    apply NatTrans.ext; funext s
    apply colimit.hom_ext; intro e
    simp

/-- `preInverseImage C J F` preserves all finite limits because filtered colimits in `Type u`
commute with finite limits (`filtered_colim_preservesFiniteLimits_of_types`). -/
private instance preservesFiniteLimits_preInverseImage (F : C ⥤ₗ Sheaf J (Type u)) :
    PreservesFiniteLimits (preInverseImage C J F) := by
  refine ⟨fun K _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  refine evaluationJointlyReflectsLimits _ fun s ↦ ?_
  let G : (Cᵒᵖ ⥤ Type u) ⥤ Type u :=
    (Functor.whiskeringLeft (evalFiber C J F s).Elementsᵒᵖ Cᵒᵖ (Type u)).obj
      (Functor.Elements.π (evalFiber C J F s)).op ⋙ colim
  haveI : PreservesLimitsOfShape K G :=
    letI : PreservesFiniteLimits (colim (J := (evalFiber C J F s).Elementsᵒᵖ) (C := Type u)) :=
      filtered_colim_preservesFiniteLimits_of_types
    inferInstance
  have hGlim : IsLimit (G.mapCone c) := isLimitOfPreserves G hc
  exact IsLimit.equivOfNatIsoOfIso (Iso.refl _) _ _
    (Cone.ext (Iso.refl _) (fun _ ↦ by simp [G])) hGlim

/-- The left exact inverse image functor `(Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u)` obtained by
sheafifying `preInverseImage C J F`. -/
private def lexInverseImage (F : C ⥤ₗ Sheaf J (Type u)) : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u) :=
  preInverseImage C J F ⋙ presheafToSheaf J (Type u)

private instance preservesFiniteLimits_lexInverseImage (F : C ⥤ₗ Sheaf J (Type u)) :
    PreservesFiniteLimits (lexInverseImage C J F) :=
  Limits.comp_preservesFiniteLimits (preInverseImage C J F) (presheafToSheaf J (Type u))

/-- Cocone used to construct the backward direction of `preInverseImageHomEquiv`. -/
private def preInverseImageCocone (F : C ⥤ₗ Sheaf J (Type u))
    (P : Cᵒᵖ ⥤ Type u) (T : Sheaf J (Type u)) (ψ : P ⟶ (lexDirectImage C J F).obj T)
    (s : Sᵒᵖ) : Cocone ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P) :=
  Cocone.mk (T.obj.obj s)
    { app := fun e ↦ TypeCat.ofHom fun p ↦ ((ψ.app (op e.unop.obj) p).hom.app s) e.unop.val
      naturality := fun {e₁ e₂} f ↦ by
        ext p
        have hnat := ConcreteCategory.congr_hom (ψ.naturality f.unop.hom.op) p
        have hval := ConcreteCategory.congr_hom
          (congrArg (fun k : F.obj.obj e₂.unop.obj ⟶ T ↦ k.hom.app s) hnat) e₂.unop.val
        exact hval.trans (congrArg ((ψ.app (op e₁.unop.obj) p).hom.app s) f.unop.map_val) }

/-- Direct Hom bijection `(preInverseImage C J F).obj P ⟶ T.obj ≃ (P ⟶ (lexDirectImage C J F).obj T)`. -/
private def preInverseImageHomEquiv (F : C ⥤ₗ Sheaf J (Type u))
    (P : Cᵒᵖ ⥤ Type u) (T : Sheaf J (Type u)) :
    ((preInverseImage C J F).obj P ⟶ (sheafToPresheaf J (Type u)).obj T) ≃
      (P ⟶ (lexDirectImage C J F).obj T) where
  toFun τ :=
    { app := fun c ↦ TypeCat.ofHom fun p ↦
        ⟨{ app := fun s ↦ TypeCat.ofHom fun x ↦
              τ.app s (colimit.ι ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
                (op ({ obj := c.unop, val := x } : (evalFiber C J F s).Elements)) p)
           naturality := fun {s s'} α ↦ by
             ext x
             have hnat := ConcreteCategory.congr_hom (τ.naturality α)
               (colimit.ι ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
                 (op ({ obj := c.unop, val := x } : (evalFiber C J F s).Elements)) p)
             have hcol : colimit.ι ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
                   (op ({ obj := c.unop, val := x } : (evalFiber C J F s).Elements)) ≫
                   ((preInverseImage C J F).obj P).map α =
                 colimit.ι ((Functor.Elements.π (evalFiber C J F s')).op ⋙ P)
                   (op ({ obj := c.unop, val := (F.obj.obj c.unop).obj.map α x } :
                     (evalFiber C J F s').Elements)) :=
               colimit.ι_desc _ _
             have hcolp := ConcreteCategory.congr_hom hcol p
             exact (congrArg (τ.app s') hcolp.symm).trans hnat }⟩
      naturality := fun {c₁ c₂} f ↦ by
        ext p
        apply InducedCategory.hom_ext
        ext s x
        have hw := ConcreteCategory.congr_hom
          (colimit.w ((Functor.Elements.π (evalFiber C J F s)).op ⋙ P)
            (show (op ({ obj := c₁.unop, val := (F.obj.map f.unop).hom.app s x } :
              (evalFiber C J F s).Elements)) ⟶
              op ({ obj := c₂.unop, val := x } : (evalFiber C J F s).Elements) from
              Quiver.Hom.op { hom := f.unop, map_val := rfl })) p
        exact congrArg (τ.app s) hw }
  invFun ψ :=
    { app := fun s ↦ colimit.desc _ (preInverseImageCocone C J F P T ψ s)
      naturality := fun {s s'} α ↦ by
        apply colimit.hom_ext; intro e
        ext p
        simp [preInverseImage, elementsTransition, preInverseImageCocone] }
  left_inv τ := by
    apply NatTrans.ext; funext s
    apply colimit.hom_ext; intro e
    cases e with | op e =>
    cases e
    ext p
    simp [preInverseImageCocone]
    rfl
  right_inv ψ := by
    ext c p
    apply InducedCategory.hom_ext
    ext s x
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc (preInverseImageCocone C J F P T ψ s)
        (op ({ obj := c.unop, val := x } : (evalFiber C J F s).Elements))) p

/-- The adjunction `lexInverseImage C J F ⊣ lexDirectImage C J F`. -/
private def lexAdjunction (F : C ⥤ₗ Sheaf J (Type u)) :
    lexInverseImage C J F ⊣ lexDirectImage C J F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P T ↦
        ((sheafificationAdjunction J (Type u)).homEquiv ((preInverseImage C J F).obj P) T).trans
          (preInverseImageHomEquiv C J F P T)
      homEquiv_naturality_left_symm := fun {P' P T} f g ↦ by
        change ((sheafificationAdjunction J (Type u)).homEquiv _ T).symm
            ((preInverseImageHomEquiv C J F P' T).symm (f ≫ g)) =
          (presheafToSheaf J (Type u)).map ((preInverseImage C J F).map f) ≫
            ((sheafificationAdjunction J (Type u)).homEquiv _ T).symm
              ((preInverseImageHomEquiv C J F P T).symm g)
        rw [← (sheafificationAdjunction J (Type u)).homEquiv_naturality_left_symm]
        congr 1
        apply NatTrans.ext; funext s
        apply colimit.hom_ext; intro e
        ext p
        simp [preInverseImage, preInverseImageHomEquiv, preInverseImageCocone]
      homEquiv_naturality_right := fun {P T T'} f g ↦ by
        change (preInverseImageHomEquiv C J F P T')
            (((sheafificationAdjunction J (Type u)).homEquiv _ T') (f ≫ g)) = _
        rw [(sheafificationAdjunction J (Type u)).homEquiv_naturality_right]
        ext c p
        apply InducedCategory.hom_ext
        ext s x
        simp [preInverseImageHomEquiv, lexDirectImage]
        rfl }

private lemma isOrdinaryGeometricPushforward_lexDirectImage (F : C ⥤ₗ Sheaf J (Type u)) :
    IsOrdinaryGeometricPushforward (lexDirectImage C J F) :=
  ⟨lexInverseImage C J F, ⟨lexAdjunction C J F⟩, inferInstance⟩

/-- Contravariant functor `(C ⥤ₗ Sheaf J (Type u)) ⥤ (OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u))ᵒᵖ`. -/
private def lexToGeomOpSheaf :
    (C ⥤ₗ Sheaf J (Type u)) ⥤
      (OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u))ᵒᵖ where
  obj F := op ⟨lexDirectImage C J F, isOrdinaryGeometricPushforward_lexDirectImage C J F⟩
  map {F₁ F₂} α := Quiver.Hom.op (ObjectProperty.homMk
    { app := fun T ↦
        { app := fun c ↦ TypeCat.ofHom fun g ↦ α.hom.app c.unop ≫ g
          naturality := fun {c₁ c₂} f ↦ by
            ext g
            simp [lexDirectImage, α.hom.naturality_assoc] }
      naturality := fun _ _ _ ↦ by ext _ g; simp [lexDirectImage] })
  map_id _ := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext _ _ g; simp
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext _ _ g; simp

private instance faithful_lexToGeomOpSheaf : (lexToGeomOpSheaf C J).Faithful where
  map_injective {F₁ F₂} {α β} h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext c
    have h1 := congrArg (fun k ↦ (k.unop.hom.app (F₂.obj.obj c)).app (op c) (𝟙 (F₂.obj.obj c))) h
    simpa [lexToGeomOpSheaf] using h1

private instance full_lexToGeomOpSheaf : (lexToGeomOpSheaf C J).Full where
  map_surjective {F₁ F₂} τ := by
    let α : F₁.obj ⟶ F₂.obj :=
      { app := fun c ↦ (τ.unop.hom.app (F₂.obj.obj c)).app (op c) (𝟙 (F₂.obj.obj c))
        naturality := fun {c₁ c₂} f ↦ by
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (τ.unop.hom.naturality (F₂.obj.map f)) (op c₁)) (𝟙 (F₂.obj.obj c₁))
          have h2 := ConcreteCategory.congr_hom
            ((τ.unop.hom.app (F₂.obj.obj c₂)).naturality f.op) (𝟙 (F₂.obj.obj c₂))
          change (τ.unop.hom.app (F₂.obj.obj c₂)).app (op c₁) (𝟙 (F₂.obj.obj c₁) ≫ F₂.obj.map f) =
            (τ.unop.hom.app (F₂.obj.obj c₁)).app (op c₁) (𝟙 (F₂.obj.obj c₁)) ≫ F₂.obj.map f at h1
          change (τ.unop.hom.app (F₂.obj.obj c₂)).app (op c₁) (F₂.obj.map f ≫ 𝟙 (F₂.obj.obj c₂)) =
            F₁.obj.map f ≫ (τ.unop.hom.app (F₂.obj.obj c₂)).app (op c₂) (𝟙 (F₂.obj.obj c₂)) at h2
          rw [Category.id_comp] at h1
          rw [Category.comp_id] at h2
          exact h2.symm.trans h1 }
    refine ⟨ObjectProperty.homMk α, ?_⟩
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext T c g
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (τ.unop.hom.naturality g) c) (𝟙 (F₂.obj.obj c.unop))
    change (τ.unop.hom.app T).app c (𝟙 (F₂.obj.obj c.unop) ≫ g) =
      (τ.unop.hom.app (F₂.obj.obj c.unop)).app c (𝟙 (F₂.obj.obj c.unop)) ≫ g at hnat
    rw [Category.id_comp] at hnat
    exact hnat.symm

private instance essSurj_lexToGeomOpSheaf : (lexToGeomOpSheaf C J).EssSurj where
  mem_essImage R := by
    rcases R with ⟨⟨R, ⟨L, ⟨adj⟩, hL⟩⟩⟩
    let F : C ⥤ₗ Sheaf J (Type u) := LeftExactFunctor.of (yoneda ⋙ L)
    refine ⟨F, ⟨(Iso.op (ObjectProperty.isoMk _ (NatIso.ofComponents (fun T ↦ NatIso.ofComponents (fun c ↦
      Equiv.toIso ((adj.homEquiv (yoneda.obj c.unop) T).trans
        (CategoryTheory.yonedaEquiv (F := R.obj T) (X := c.unop))))
      (fun {c₁ c₂} f ↦ by
        ext g
        have h1 := adj.homEquiv_naturality_left (yoneda.map f.unop) g
        have h2 := congrArg (fun k ↦ (k.app c₂) (𝟙 c₂.unop)) h1
        have h3 := ConcreteCategory.congr_hom
          ((adj.homEquiv (yoneda.obj c₁.unop) T g).naturality f) (𝟙 c₁.unop)
        change ((adj.homEquiv (yoneda.obj c₂.unop) T) (L.map (yoneda.map f.unop) ≫ g)).app c₂ (𝟙 c₂.unop) =
          (R.obj T).map f (((adj.homEquiv (yoneda.obj c₁.unop) T) g).app c₁ (𝟙 c₁.unop))
        rw [h2]
        simpa [Category.id_comp, Category.comp_id] using h3))
      (fun {T₁ T₂} α ↦ by
        ext c g
        have h1 := adj.homEquiv_naturality_right g α
        exact congrArg (fun k ↦ (k.app c) (𝟙 c.unop)) h1)))).symm⟩⟩

private instance isEquivalence_lexToGeomOpSheaf : (lexToGeomOpSheaf C J).IsEquivalence := {}

/-- Equivalence `(OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u))ᵒᵖ ≌ (C ⥤ₗ Sheaf J (Type u))`. -/
private def ordinaryGeometricMorphismsOpSheafEquivLex :
    (OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u))ᵒᵖ ≌ (C ⥤ₗ Sheaf J (Type u)) :=
  (lexToGeomOpSheaf C J).asEquivalence.symm

omit [HasFiniteLimits C] in
/-- Yoneda restriction of `lexInverseImage C J FSh` recovers `FSh.obj`. -/
private lemma yoneda_comp_lexInverseImage_iso (FSh : C ⥤ₗ Sheaf J (Type u)) :
    Nonempty (yoneda ⋙ lexInverseImage C J FSh ≅ FSh.obj) := by
  let e (c : C) (T : Sheaf J (Type u)) :
      ((lexInverseImage C J FSh).obj (yoneda.obj c) ⟶ T) ≃ (FSh.obj.obj c ⟶ T) :=
    ((lexAdjunction C J FSh).homEquiv (yoneda.obj c) T).trans
      (CategoryTheory.yonedaEquiv (F := (lexDirectImage C J FSh).obj T) (X := c))
  have he_right (c : C) {T₁ T₂ : Sheaf J (Type u)}
      (g : (lexInverseImage C J FSh).obj (yoneda.obj c) ⟶ T₁) (α : T₁ ⟶ T₂) :
      e c T₂ (g ≫ α) = e c T₁ g ≫ α := by
    have h1 := (lexAdjunction C J FSh).homEquiv_naturality_right g α
    exact congrArg (fun k ↦ (k.app (op c)) (𝟙 c)) h1
  have he_left {c₁ c₂ : C} (f : c₁ ⟶ c₂) (T : Sheaf J (Type u))
      (g : (lexInverseImage C J FSh).obj (yoneda.obj c₂) ⟶ T) :
      e c₁ T ((lexInverseImage C J FSh).map (yoneda.map f) ≫ g) = FSh.obj.map f ≫ e c₂ T g := by
    have h1 := (lexAdjunction C J FSh).homEquiv_naturality_left (yoneda.map f) g
    have h2 := congrArg (fun k ↦ (k.app (op c₁)) (𝟙 c₁)) h1
    have h3 := ConcreteCategory.congr_hom
      (((lexAdjunction C J FSh).homEquiv (yoneda.obj c₂) T g).naturality f.op) (𝟙 c₂)
    change ((lexAdjunction C J FSh).homEquiv (yoneda.obj c₁) T
        ((lexInverseImage C J FSh).map (yoneda.map f) ≫ g)).app (op c₁) (𝟙 c₁) =
      FSh.obj.map f ≫
        ((lexAdjunction C J FSh).homEquiv (yoneda.obj c₂) T g).app (op c₂) (𝟙 c₂)
    rw [h2]
    simpa [lexDirectImage, Category.id_comp, Category.comp_id] using h3
  refine ⟨NatIso.ofComponents (fun c ↦
    { hom := (e c (FSh.obj.obj c)).symm (𝟙 (FSh.obj.obj c))
      inv := e c ((lexInverseImage C J FSh).obj (yoneda.obj c))
        (𝟙 ((lexInverseImage C J FSh).obj (yoneda.obj c)))
      hom_inv_id := by
        apply (e c ((lexInverseImage C J FSh).obj (yoneda.obj c))).injective
        rw [he_right, Equiv.apply_symm_apply, Category.id_comp]
        rfl
      inv_hom_id := by
        rw [← he_right c (𝟙 _) ((e c (FSh.obj.obj c)).symm (𝟙 (FSh.obj.obj c))),
          Category.id_comp, Equiv.apply_symm_apply] })
    (fun {c₁ c₂} f ↦ by
      apply (e c₁ (FSh.obj.obj c₂)).injective
      change e c₁ (FSh.obj.obj c₂) ((lexInverseImage C J FSh).map (yoneda.map f) ≫
          (e c₂ (FSh.obj.obj c₂)).symm (𝟙 (FSh.obj.obj c₂))) =
        e c₁ (FSh.obj.obj c₂) ((e c₁ (FSh.obj.obj c₁)).symm (𝟙 (FSh.obj.obj c₁)) ≫ FSh.obj.map f)
      rw [he_left, he_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Category.comp_id, Category.id_comp])⟩

end SheafTarget

/-- Transparent left-equivalence congruence on `OrdinaryGeometricMorphisms`, sending `G ↦ e.inverse ⋙ G`. -/
private def ordinaryGeometricMorphismsCongrLeft {E : Type u₁} [Category.{v₁} E]
    {S : Type u} [SmallCategory S] {J : GrothendieckTopology S}
    (e : E ≌ Sheaf J (Type u)) :
    OrdinaryGeometricMorphisms E (Cᵒᵖ ⥤ Type u) ≌
      OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u) :=
  CategoryTheory.Equivalence.mk
    { obj := fun G ↦ ⟨e.inverse ⋙ G.obj,
        (IsOrdinaryGeometricPushforward.of_isEquivalence e.inverse).comp G.property⟩
      map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft e.inverse α.hom)
      map_id := fun _ ↦ by apply ObjectProperty.hom_ext; exact Functor.whiskerLeft_id e.inverse
      map_comp := fun _ _ ↦ by apply ObjectProperty.hom_ext; exact Functor.whiskerLeft_comp e.inverse _ _ }
    { obj := fun G ↦ ⟨e.functor ⋙ G.obj,
        (IsOrdinaryGeometricPushforward.of_isEquivalence e.functor).comp G.property⟩
      map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft e.functor α.hom)
      map_id := fun _ ↦ by apply ObjectProperty.hom_ext; exact Functor.whiskerLeft_id e.functor
      map_comp := fun _ _ ↦ by apply ObjectProperty.hom_ext; exact Functor.whiskerLeft_comp e.functor _ _ }
    (NatIso.ofComponents
      (fun G ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerRight e.unitIso G.obj))
      (fun {G₁ G₂} α ↦ by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext X
        exact (α.hom.naturality (e.unitIso.hom.app X)).symm))
    (NatIso.ofComponents
      (fun G ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerRight e.counitIso G.obj))
      (fun {G₁ G₂} α ↦ by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext X
        exact (α.hom.naturality (e.counitIso.hom.app X)).symm))

/-- **Left-exact Yoneda extension equivalence for arbitrary ordinary Grothendieck topoi:**
For any `u`-small finitely complete site `C` and **any** ordinary Grothendieck topos `E`
(`IsOrdinaryTopos.{u} E`, with no enough-points assumption), the opposite of the category of
ordinary geometric morphisms `E ⟶ (Cᵒᵖ ⥤ Type u)` is equivalent to `C ⥤ₗ E`. -/
def ordinaryGeometricMorphismsOpEquivLex {E : Type u₁} [Category.{v₁} E]
    (hE : IsOrdinaryTopos.{u} E) :
    (OrdinaryGeometricMorphisms E (Cᵒᵖ ⥤ Type u))ᵒᵖ ≌ (C ⥤ₗ E) := by
  let S := hE.choose
  letI : SmallCategory S := hE.choose_spec.choose
  let J := hE.choose_spec.choose_spec.choose
  let e : E ≌ Sheaf J (Type u) := hE.choose_spec.choose_spec.choose_spec.some
  let eLex : (C ⥤ₗ Sheaf J (Type u)) ≌ (C ⥤ₗ E) :=
    CategoryTheory.Equivalence.mk
      ((LeftExactFunctor.whiskeringRight C (Sheaf J (Type u)) E).obj
        (LeftExactFunctor.of e.inverse))
      ((LeftExactFunctor.whiskeringRight C E (Sheaf J (Type u))).obj
        (LeftExactFunctor.of e.functor))
      (NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
        (Functor.isoWhiskerLeft F.obj e.counitIso.symm))
        (fun {F₁ F₂} α ↦ by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c
          exact e.counitIso.inv.naturality (α.hom.app c)))
      (NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
        (Functor.isoWhiskerLeft F.obj e.unitIso.symm))
        (fun {F₁ F₂} α ↦ by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c
          exact e.unitIso.inv.naturality (α.hom.app c)))
  exact ((ordinaryGeometricMorphismsCongrLeft C e).op).trans
    ((ordinaryGeometricMorphismsOpSheafEquivLex C J).trans eLex)

/-- For any ordinary geometric morphism `G : E ⟶ (Cᵒᵖ ⥤ Type u)` with left adjoint `L`, the
left exact functor `(ordinaryGeometricMorphismsOpEquivLex C hE).functor.obj (op G)` is naturally
isomorphic to `yoneda ⋙ L`. -/
private lemma ordinaryGeometricMorphismsOpEquivLex_obj_iso {E : Type u₁} [Category.{v₁} E]
    (hE : IsOrdinaryTopos.{u} E)
    (G : OrdinaryGeometricMorphisms E (Cᵒᵖ ⥤ Type u))
    (L : (Cᵒᵖ ⥤ Type u) ⥤ E) (adj : L ⊣ G.obj) :
    Nonempty (((ordinaryGeometricMorphismsOpEquivLex C hE).functor.obj (op G)).obj ≅ yoneda ⋙ L) := by
  let S := hE.choose
  let : SmallCategory S := hE.choose_spec.choose
  let J := hE.choose_spec.choose_spec.choose
  let e : E ≌ Sheaf J (Type u) := hE.choose_spec.choose_spec.choose_spec.some
  let GSh : OrdinaryGeometricMorphisms (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u) :=
    (ordinaryGeometricMorphismsCongrLeft C e).functor.obj G
  let FSh : C ⥤ₗ Sheaf J (Type u) :=
    (ordinaryGeometricMorphismsOpSheafEquivLex C J).functor.obj (op GSh)
  have hR : lexDirectImage C J FSh ≅ GSh.obj :=
    ((ObjectProperty.ι _).mapIso
      ((lexToGeomOpSheaf C J).asEquivalence.counitIso.app (op GSh)).unop).symm
  let LSh : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u) := L ⋙ e.functor
  let adjSh : LSh ⊣ GSh.obj := adj.comp e.toAdjunction
  let adjFSh : lexInverseImage C J FSh ⊣ GSh.obj :=
    (lexAdjunction C J FSh).ofNatIsoRight hR
  let isoL : lexInverseImage C J FSh ≅ LSh := adjFSh.leftAdjointUniq adjSh
  obtain ⟨isoY⟩ := yoneda_comp_lexInverseImage_iso C J FSh
  let isoSh : FSh.obj ≅ yoneda ⋙ LSh := isoY.symm ≪≫ Functor.isoWhiskerLeft yoneda isoL
  exact ⟨Functor.isoWhiskerRight isoSh e.inverse ≪≫
    Functor.associator yoneda L (e.functor ⋙ e.inverse) ≪≫
    Functor.isoWhiskerLeft yoneda (Functor.isoWhiskerLeft L e.unitIso.symm)⟩

end OrdinaryToposLexExtension

/-! ### Section 5: Classical classifying topos for abelian groups (HTT Warning 6.3.1.12) -/

/-- **HTT Warning 6.3.1.12 (classical classifying topos for abelian groups).**
For every ordinary Grothendieck topos `E` (`IsOrdinaryTopos.{u} E`) equipped with Cartesian
monoidal structure, the opposite of `OrdinaryGeometricMorphisms E ClassifyingToposAb.{u}` is
equivalent to the category `CommGrp E` of internal abelian group objects of `E`. -/
def ordinaryGeometricMorphismsOpEquivCommGrp {E : Type u₁} [Category.{v₁} E]
    [CartesianMonoidalCategory E] [BraidedCategory E] (hE : IsOrdinaryTopos.{u} E) :
    (OrdinaryGeometricMorphisms E ClassifyingToposAb.{u})ᵒᵖ ≌ CommGrp E :=
  letI : HasFiniteLimits E := hE.hasFiniteLimits
  (ordinaryGeometricMorphismsOpEquivLex FGAbSite.{u} hE).trans lexFGAbEquivCommGrp

/-- Unbundled version for any ordinary Grothendieck topos `E` without assuming a pre-existing
`CartesianMonoidalCategory` instance. -/
theorem exists_ordinaryGeometricMorphismsOp_equiv_commGrp {E : Type u₁} [Category.{v₁} E]
    (hE : IsOrdinaryTopos.{u} E) :
    letI : HasFiniteLimits E := hE.hasFiniteLimits
    letI : CartesianMonoidalCategory E := CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory E := BraidedCategory.ofCartesianMonoidalCategory
    Nonempty ((OrdinaryGeometricMorphisms E ClassifyingToposAb.{u})ᵒᵖ ≌ CommGrp E) :=
  letI : HasFiniteLimits E := hE.hasFiniteLimits
  letI : CartesianMonoidalCategory E := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory E := BraidedCategory.ofCartesianMonoidalCategory
  ⟨ordinaryGeometricMorphismsOpEquivCommGrp hE⟩

attribute [local instance] Functor.Braided.ofChosenFiniteProducts in
/-- For any ordinary geometric morphism `G : E ⟶ ClassifyingToposAb.{u}` with left exact left
adjoint `L`, the equivalence `ordinaryGeometricMorphismsOpEquivCommGrp` carries `op G` to an
internal abelian group isomorphic to the pullback `L.mapCommGrp.obj universalAbGroup` of the
universal abelian group object. -/
theorem nonempty_iso_mapCommGrp_universalAbGroup {E : Type u₁} [Category.{v₁} E]
    [CartesianMonoidalCategory E] [BraidedCategory E] (hE : IsOrdinaryTopos.{u} E)
    (G : OrdinaryGeometricMorphisms E ClassifyingToposAb.{u})
    (L : ClassifyingToposAb.{u} ⥤ E) (adj : L ⊣ G.obj) [PreservesFiniteLimits L] :
    Nonempty ((ordinaryGeometricMorphismsOpEquivCommGrp hE).functor.obj (op G) ≅
      L.mapCommGrp.obj universalAbGroup.{u}) := by
  let : HasFiniteLimits E := hE.hasFiniteLimits
  let F : FGAbSite.{u} ⥤ₗ E := (ordinaryGeometricMorphismsOpEquivLex FGAbSite.{u} hE).functor.obj (op G)
  obtain ⟨isoF⟩ := ordinaryGeometricMorphismsOpEquivLex_obj_iso FGAbSite.{u} hE G L adj
  exact ⟨(Functor.mapCommGrpNatIso isoF).app fgAbSiteZCommGrp.{u} ≪≫
    (Functor.mapCommGrpCompIso (F := yoneda (C := FGAbSite.{u})) (G := L)).app fgAbSiteZCommGrp.{u}⟩

/-- **HTT Warning 6.3.1.12 (`Set` specialization).**
When `E = Type u`, the opposite of `OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u}` is
equivalent to `AddCommGrpCat.{u}`, the category of `u`-small abelian groups. -/
def ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat :
    (OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u})ᵒᵖ ≌ AddCommGrpCat.{u} :=
  (ordinaryGeometricMorphismsOpEquivCommGrp isOrdinaryTopos_type.{u}).trans
    (commGrpTypeEquivalenceCommGrp.trans commGroupAddCommGroupEquivalence)

/-- **HTT Warning 6.3.1.12 (classical non-smallness).**
The ordinary category `OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u}` of geometric
morphisms from `Set` (`Type u`) into the classifying topos `ClassifyingToposAb.{u}` for abelian
groups is not essentially `u`-small. -/
theorem not_essentiallySmall_ordinaryGeometricMorphisms_type_classifyingToposAb :
    ¬ EssentiallySmall.{u} (OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u}) := by
  intro hSmall
  have hOp : EssentiallySmall.{u} (OrdinaryGeometricMorphisms (Type u) ClassifyingToposAb.{u})ᵒᵖ :=
    inferInstance
  have hAb : EssentiallySmall.{u} AddCommGrpCat.{u} :=
    (essentiallySmall_congr ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{u}).1 hOp
  exact not_essentiallySmall_addCommGrpCat.{u} hAb

end

end HigherToposTheory.GeometricMorphismsNotSmall
