module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Choices of Cartesian monoidal structure

For [HTT Example A.1.3.1, April 2017, printed pp. 793–794](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=811),
Mathlib constructs the Cartesian monoidal structure from chosen limit cones. The
choice of cones labels the carrier so that two such structures can be compared
in the same statement. The comparison is the identity of the underlying
category equipped with the canonical finite-product comparison isomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace HigherToposTheory

/-- A choice of a terminal cone and a binary product cone for each pair. -/
structure CartesianMonoidalChoices (C : Type u) [Category.{v} C] where
  terminal : LimitCone (Functor.empty.{0} C)
  product : ∀ X Y : C, LimitCone (pair X Y)

namespace CartesianMonoidalChoices

variable {C : Type u} [Category.{v} C]

/-- The original category, labelled by its choices of products. -/
@[expose]
def carrier (_ : CartesianMonoidalChoices C) : Type u := C

instance (P : CartesianMonoidalChoices C) : Category.{v} P.carrier :=
  inferInstanceAs (Category.{v} C)

/-- The chosen terminal object and binary products give the Cartesian monoidal structure. -/
instance cartesianMonoidalCategory (P : CartesianMonoidalChoices C) :
    CartesianMonoidalCategory P.carrier :=
  CartesianMonoidalCategory.ofChosenFiniteProducts P.terminal P.product

/-- The choices supplied by the finite-product existence instances. -/
@[expose]
noncomputable def ofHasFiniteProducts [HasFiniteProducts C] : CartesianMonoidalChoices C :=
  ⟨getLimitCone (.empty C), fun X Y ↦ getLimitCone (pair X Y)⟩

theorem cartesianMonoidalCategory_ofHasFiniteProducts [HasFiniteProducts C] :
    cartesianMonoidalCategory (ofHasFiniteProducts (C := C)) =
      (show CartesianMonoidalCategory (ofHasFiniteProducts (C := C)).carrier from
        CartesianMonoidalCategory.ofHasFiniteProducts) := rfl

variable (P Q : CartesianMonoidalChoices C)

theorem tensorObj_eq_product (X Y : P.carrier) : X ⊗ Y = (P.product X Y).cone.pt := rfl

theorem tensorUnit_eq_terminal : (𝟙_ P.carrier) = P.terminal.cone.pt := rfl

theorem associator_hom_fst (X Y Z : P.carrier) :
    (α_ X Y Z).hom ≫ BinaryFan.fst (P.product X (Y ⊗ Z : P.carrier)).cone =
      BinaryFan.fst (P.product (X ⊗ Y : P.carrier) Z).cone ≫ BinaryFan.fst (P.product X Y).cone :=
  CartesianMonoidalCategory.associator_hom_fst X Y Z

theorem associator_hom_snd_fst (X Y Z : P.carrier) :
    (α_ X Y Z).hom ≫ BinaryFan.snd (P.product X (Y ⊗ Z : P.carrier)).cone ≫
      BinaryFan.fst (P.product Y Z).cone =
        BinaryFan.fst (P.product (X ⊗ Y : P.carrier) Z).cone ≫ BinaryFan.snd (P.product X Y).cone :=
  CartesianMonoidalCategory.associator_hom_snd_fst X Y Z

theorem associator_hom_snd_snd (X Y Z : P.carrier) :
    (α_ X Y Z).hom ≫ BinaryFan.snd (P.product X (Y ⊗ Z : P.carrier)).cone ≫
      BinaryFan.snd (P.product Y Z).cone = BinaryFan.snd (P.product (X ⊗ Y : P.carrier) Z).cone :=
  CartesianMonoidalCategory.associator_hom_snd_snd X Y Z

theorem leftUnitor_hom (X : P.carrier) :
    (λ_ X).hom = BinaryFan.snd (P.product P.terminal.cone.pt X).cone :=
  CartesianMonoidalCategory.leftUnitor_hom X

theorem rightUnitor_hom (X : P.carrier) :
    (ρ_ X).hom = BinaryFan.fst (P.product X P.terminal.cone.pt).cone :=
  CartesianMonoidalCategory.rightUnitor_hom X

/-- The comparison equivalence has the identity as both underlying functors. -/
@[expose]
def comparison : P.carrier ≌ Q.carrier := CategoryTheory.Equivalence.refl (C := C)

theorem comparison_functor : (comparison P Q).functor = (show P.carrier ⥤ Q.carrier from 𝟭 C) := rfl

theorem comparison_inverse : (comparison P Q).inverse = (show Q.carrier ⥤ P.carrier from 𝟭 C) := rfl

noncomputable instance comparisonMonoidal : (comparison P Q).functor.Monoidal := by
  let : PreservesFiniteProducts (comparison P Q).functor :=
    inferInstanceAs (PreservesFiniteProducts (𝟭 C))
  exact Functor.Monoidal.ofChosenFiniteProducts _

noncomputable instance comparisonInverseMonoidal : (comparison P Q).inverse.Monoidal :=
  (comparison P Q).inverseMonoidal

instance comparisonIsMonoidal : (comparison P Q).IsMonoidal := inferInstance

theorem comparisonMonoidal_unique (M : (comparison P Q).functor.Monoidal) :
    M = comparisonMonoidal P Q := Subsingleton.elim _ _

/-- The lax comparison from the new chosen product to the old chosen product. -/
noncomputable def tensorComparison (X Y : P.carrier) :
    ((comparison P Q).functor.obj X ⊗ (comparison P Q).functor.obj Y) ≅
      (comparison P Q).functor.obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (comparison P Q).functor X Y

/-- The comparison from the new terminal object to the old terminal object. -/
noncomputable def unitComparison : (𝟙_ Q.carrier) ≅ (comparison P Q).functor.obj (𝟙_ P.carrier) :=
  Functor.Monoidal.εIso (comparison P Q).functor

@[reassoc]
theorem tensorComparison_hom_fst (X Y : P.carrier) :
    (tensorComparison P Q X Y).hom ≫ BinaryFan.fst (P.product X Y).cone =
      BinaryFan.fst (Q.product X Y).cone :=
  Functor.Monoidal.μ_fst (comparison P Q).functor X Y

@[reassoc]
theorem tensorComparison_hom_snd (X Y : P.carrier) :
    (tensorComparison P Q X Y).hom ≫ BinaryFan.snd (P.product X Y).cone =
      BinaryFan.snd (Q.product X Y).cone :=
  Functor.Monoidal.μ_snd (comparison P Q).functor X Y

theorem tensorComparison_hom_unique (X Y : P.carrier)
    (f : (Q.product X Y).cone.pt ⟶ (P.product X Y).cone.pt)
    (h₁ : f ≫ BinaryFan.fst (P.product X Y).cone = BinaryFan.fst (Q.product X Y).cone)
    (h₂ : f ≫ BinaryFan.snd (P.product X Y).cone = BinaryFan.snd (Q.product X Y).cone) :
    f = (tensorComparison P Q X Y).hom :=
  BinaryFan.IsLimit.hom_ext (P.product X Y).isLimit
    (h₁.trans (tensorComparison_hom_fst P Q X Y).symm)
    (h₂.trans (tensorComparison_hom_snd P Q X Y).symm)

theorem unitComparison_hom_unique (f : Q.terminal.cone.pt ⟶ P.terminal.cone.pt) :
    f = (unitComparison P Q).hom :=
  P.terminal.isLimit.hom_ext (fun j ↦ PEmpty.elim j.as)

theorem comparisonInverse_μ (X Y : P.carrier) :
    Functor.LaxMonoidal.μ (comparison P Q).inverse ((comparison P Q).functor.obj X)
      ((comparison P Q).functor.obj Y) = (tensorComparison P Q X Y).inv := by
  have h := (comparison P Q).unitIso_hom_app_tensor_comp_inverse_map_δ_functor X Y
  change 𝟙 (X ⊗ Y) ≫ (tensorComparison P Q X Y).inv =
    (𝟙 X ⊗ₘ 𝟙 Y) ≫ Functor.LaxMonoidal.μ (comparison P Q).inverse _ _ at h
  erw [Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
  exact h.symm

theorem comparisonInverse_ε : Functor.LaxMonoidal.ε (comparison P Q).inverse =
    (unitComparison P Q).inv := by
  have h := (comparison P Q).unitIso_hom_app_comp_inverse_map_η_functor
  change 𝟙 (𝟙_ P.carrier) ≫ (unitComparison P Q).inv =
    Functor.LaxMonoidal.ε (comparison P Q).inverse at h
  exact h.symm.trans (Category.id_comp _)

end CartesianMonoidalChoices
end HigherToposTheory
