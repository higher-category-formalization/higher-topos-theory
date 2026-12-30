module

public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Composition of probes through a sieve

For the pointwise descent comparison in HTT Warning 7.2.2.31, a probe of a
sieve arrow factors through its domain. Composing the two arrows is right
adjoint to inserting an identity at the probe. This calculation works for
any functor between small categories, in particular the Wieland orbit inclusion.

The application is the finite-action presentation in the
[site comparison handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905#issuecomment-8040862895)
for [HTT Warning 7.2.2.31, printed p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754).
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.SieveFactorization

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
    (i : C ⥤ D) {X : D} (R : Sieve X)

local notation "Eligible" => ObjectProperty.FullSubcategory (fun a : CostructuredArrow i X ↦ R (Comma.hom a))
local notation "Factors" => Comma i R.arrows.diagram

/-- Compose the inner probe with the outer sieve arrow. -/
def compose : Factors ⥤ Eligible where
  obj a := ⟨CostructuredArrow.mk (a.hom ≫ a.right.obj.hom),
    R.downward_closed a.right.property a.hom⟩
  map {a b} f := ObjectProperty.homMk (CostructuredArrow.homMk f.left (by
    change i.map f.left ≫ b.hom ≫ b.right.obj.hom = a.hom ≫ a.right.obj.hom
    rw [← Category.assoc, f.w, Category.assoc]
    exact congrArg (a.hom ≫ ·) (Over.w f.right.hom)))

/-- Factor an eligible arrow through its own domain by the identity. -/
def identityFactor : Eligible ⥤ Factors where
  obj a := ⟨a.obj.left, R.arrows.categoryMk a.obj.hom a.property, 𝟙 _⟩
  map f := ⟨f.hom.left, ObjectProperty.homMk (Over.homMk (i.map f.hom.left)
    (CostructuredArrow.w f.hom)), by simp⟩

/-- Composing after inserting the identity gives back the original eligible arrow. -/
def identityUnit : 𝟭 Eligible ⟶ identityFactor i R ⋙ compose i R where
  app a := ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 a.obj.left) (by simp [identityFactor, compose]))
  naturality _ _ f := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
    simp

/-- From the identity factorization of a composite to the given factorization,
the probe map is the identity and the map of middle objects is the inner probe. -/
def compositionCounit : compose i R ⋙ identityFactor i R ⟶ 𝟭 Factors where
  app a := ⟨𝟙 a.left, ObjectProperty.homMk (Over.homMk a.hom rfl), by
    change i.map (𝟙 _) ≫ a.hom = 𝟙 _ ≫ a.hom
    rw [i.map_id]⟩
  naturality a b f := by
    apply Comma.hom_ext
    · change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp
    · apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact f.w

/-- The identity factorization is left adjoint to composition. -/
def identityFactorAdj : identityFactor i R ⊣ compose i R where
  unit := identityUnit i R
  counit := compositionCounit i R
  left_triangle_components a := by
    apply Comma.hom_ext
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp
    · apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      change i.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp
  right_triangle_components a := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- The genuine total category of probes into domains of arrows of the sieve. -/
abbrev Total := Grothendieck (R.arrows.diagram ⋙ CostructuredArrow.functor i)

/-- Flatten the total category to eligible probes by composing the two arrows. -/
def totalCompose : Total i R ⥤ Eligible :=
  (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).functor ⋙ compose i R

/-- Insert an identity probe in the total category. -/
def totalIdentity : Eligible ⥤ Total i R :=
  identityFactor i R ⋙ (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).inverse

/-- In the total category identity factorizations are left adjoint to composition. -/
def totalAdj : totalIdentity i R ⊣ totalCompose i R :=
  (identityFactorAdj i R).comp
    (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).symm.toAdjunction

@[simp] theorem totalCompose_obj_hom (a : Total i R) :
    ((totalCompose i R).obj a).obj.hom = a.fiber.hom ≫ a.base.obj.hom := rfl

@[simp] theorem totalCompose_map_left {a b : Total i R} (f : a ⟶ b) :
    ((totalCompose i R).map f).hom.left = f.fiber.left := rfl

/-- Project to the original probe before composition. -/
abbrev totalProj : Total i R ⥤ C :=
  CostructuredArrow.grothendieckPrecompFunctorToComma i R.arrows.diagram ⋙ Comma.fst _ _

theorem totalCompose_proj :
    totalCompose i R ⋙ (ObjectProperty.ι _ ⋙ CostructuredArrow.proj i X) = totalProj i R := rfl

@[simp] theorem counit_probe (a : Factors) :
    ((identityFactorAdj i R).counit.app a).left = 𝟙 a.left := rfl

@[simp] theorem counit_middle (a : Factors) :
    ((identityFactorAdj i R).counit.app a).right.hom.left = a.hom := rfl

private theorem totalCounit_eq (a : Total i R) :
    (totalAdj i R).counit.app a = (CostructuredArrow.commaToGrothendieckPrecompFunctor i
      R.arrows.diagram).map ((identityFactorAdj i R).counit.app
        ((CostructuredArrow.grothendieckPrecompFunctorToComma i R.arrows.diagram).obj a)) := by
  rw [totalAdj, Adjunction.comp_counit_app]
  exact Category.comp_id _

@[simp] theorem totalCounit_middle (a : Total i R) :
    ((totalAdj i R).counit.app a).base.hom.left = a.fiber.hom := by
  rw [totalCounit_eq]
  rfl

@[simp] theorem totalCounit_probe (a : Total i R) :
    ((totalAdj i R).counit.app a).fiber.left = 𝟙 a.fiber.left := by
  rw [totalCounit_eq]
  rfl

/-- The identity lift is a section up to the identity isomorphism on the probe. -/
def totalSectionIso : 𝟭 Eligible ≅ totalIdentity i R ⋙ totalCompose i R :=
  NatIso.ofComponents (fun a ↦ ObjectProperty.isoMk _ (CostructuredArrow.isoMk
    (Iso.refl a.obj.left) (by
      change i.map (𝟙 _) ≫ 𝟙 _ ≫ a.obj.hom = a.obj.hom
      simp))) (fun f ↦ by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
    simp)

section Inclusion

variable {R} {S : Sieve X}

/-- Enlarge the outer sieve without changing the inner probe. -/
def totalInclusion (h : R ≤ S) : Total i R ⥤ Total i S :=
  Grothendieck.pre (S.arrows.diagram ⋙ CostructuredArrow.functor i)
    (ObjectProperty.ιOfLE (P := fun a : Over X ↦ R a.hom)
      (P' := fun a : Over X ↦ S a.hom) (fun a ha ↦ h a.hom ha))

/-- Enlarge the eligible subcategory without changing the composite arrow. -/
abbrev eligibleInclusion (h : R ≤ S) :=
  ObjectProperty.ιOfLE
    (P := fun a : CostructuredArrow i X ↦ R a.hom) (P' := fun a ↦ S a.hom)
    (fun a ha ↦ h a.hom ha)

/-- Flattening commutes with sieve enlargement, including the inclusion into the top sieve. -/
theorem totalCompose_inclusion (h : R ≤ S) :
    totalInclusion i h ⋙ totalCompose i S =
      totalCompose i R ⋙ eligibleInclusion i h := rfl

end Inclusion

end HigherToposTheory.SieveFactorization
