module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-!
# Group objects along a morphism and along a fully faithful functor

Two statements on group objects in a category with finite products.

- `existsUnique_grpObj_isMonHom`: let `E` be a group object and `τ : E ⟶ t` a morphism. If the maps
  from `t`, `t ⊗ t` and `(t ⊗ t) ⊗ t` to `t` correspond to the maps from the powers of `E` by
  precomposition with `τ`, then `t` has exactly one structure of a group object for which `τ` is a
  homomorphism. If `E` is commutative, then so is `t` (`isCommMonObj_of_isMonHom`).
- `existsUnique_grpObj_of_fullyFaithful`: let `F` be a fully faithful functor. If `F.obj a` is a
  group object, then `a` has exactly one structure of a group object for which `F` is multiplicative
  on the maps to `a`. The functor need not preserve products. Commutativity is reflected
  (`isCommMonObj_of_faithful`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v u

namespace HigherToposTheory

variable {H : Type u} [Category.{v} H] [CartesianMonoidalCategory H] {E t : H}

/-- **Descent of a group object.** Let `E` be a group object and `τ : E ⟶ t` a morphism such that
precomposition with `τ`, `τ ⊗ τ` and `(τ ⊗ τ) ⊗ τ` is injective on maps to `t`. Suppose that the
inverse and the multiplication of `E`, followed by `τ`, factor through `τ` and `τ ⊗ τ`. Then `t` has
exactly one structure of a group object for which `τ` is a homomorphism. -/
theorem existsUnique_grpObj_isMonHom [GrpObj E] {τ : E ⟶ t}
    (h₁ : Function.Injective fun r : t ⟶ t ↦ τ ≫ r) (hι : ∃ i : t ⟶ t, τ ≫ i = ι[E] ≫ τ)
    (h₂ : Function.Bijective fun r : t ⊗ t ⟶ t ↦ (τ ⊗ₘ τ) ≫ r)
    (h₃ : Function.Injective fun r : (t ⊗ t) ⊗ t ⟶ t ↦ ((τ ⊗ₘ τ) ⊗ₘ τ) ≫ r) :
    ∃! G : GrpObj t, letI := G; IsMonHom τ := by
  obtain ⟨m, hm⟩ := h₂.2 (μ[E] ≫ τ)
  obtain ⟨i, hi⟩ := hι
  dsimp only at hm
  have hm' {Z : H} (a b : Z ⟶ E) : lift (a ≫ τ) (b ≫ τ) ≫ m = (a * b) ≫ τ := by
    rw [← lift_map_assoc, hm, Hom.mul_def, Category.assoc]
  let p₁ : (E ⊗ E) ⊗ E ⟶ E := fst _ _ ≫ fst _ _
  let p₂ : (E ⊗ E) ⊗ E ⟶ E := fst _ _ ≫ snd _ _
  let p₃ : (E ⊗ E) ⊗ E ⟶ E := snd _ _
  let G : GrpObj t :=
    { one := η[E] ≫ τ
      mul := m
      inv := i
      one_mul := by
        rw [← cancel_epi (λ_ t).inv, Iso.inv_hom_id]
        refine h₁ ?_
        have e : τ ≫ (λ_ t).inv ≫ (η[E] ≫ τ) ▷ t = lift ((1 : E ⟶ E) ≫ τ) (𝟙 E ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
        dsimp only
        rw [← Category.assoc, ← Category.assoc, Category.assoc τ, e, hm', one_mul,
          Category.id_comp, Category.comp_id]
      mul_one := by
        rw [← cancel_epi (ρ_ t).inv, Iso.inv_hom_id]
        refine h₁ ?_
        have e : τ ≫ (ρ_ t).inv ≫ t ◁ (η[E] ≫ τ) = lift (𝟙 E ≫ τ) ((1 : E ⟶ E) ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
        dsimp only
        rw [← Category.assoc, ← Category.assoc, Category.assoc τ, e, hm', mul_one,
          Category.id_comp, Category.comp_id]
      mul_assoc := by
        refine h₃ ?_
        have e₁ : ((τ ⊗ₘ τ) ⊗ₘ τ) ≫ m ▷ t = lift ((p₁ * p₂) ≫ τ) (p₃ ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [← hm', Category.assoc, whiskerRight_fst, tensorHom_fst_assoc, lift_fst,
              ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext <;> simp [p₁, p₂]
          · simp [p₃]
        have e₂ : ((τ ⊗ₘ τ) ⊗ₘ τ) ≫ (α_ t t t).hom ≫ t ◁ m =
            lift (p₁ ≫ τ) ((p₂ * p₃) ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [p₁]
          · rw [← hm', Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd,
              ← Category.assoc, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext <;> simp [p₂, p₃]
        dsimp only
        calc
          _ = (((τ ⊗ₘ τ) ⊗ₘ τ) ≫ m ▷ t) ≫ m := (Category.assoc _ _ _).symm
          _ = (((τ ⊗ₘ τ) ⊗ₘ τ) ≫ (α_ t t t).hom ≫ t ◁ m) ≫ m := by
            rw [e₁, e₂, hm', hm', mul_assoc]
          _ = _ := by simp only [Category.assoc]
      left_inv := by
        refine h₁ ?_
        have e : τ ≫ lift i (𝟙 t) = lift ((𝟙 E)⁻¹ ≫ τ) (𝟙 E ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.inv_def, hi]
        change τ ≫ lift i (𝟙 t) ≫ m = τ ≫ toUnit t ≫ η[E] ≫ τ
        rw [← Category.assoc, e, hm', inv_mul_cancel, Hom.one_def]
        simp
      right_inv := by
        refine h₁ ?_
        have e : τ ≫ lift (𝟙 t) i = lift (𝟙 E ≫ τ) ((𝟙 E)⁻¹ ≫ τ) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.inv_def, hi]
        change τ ≫ lift (𝟙 t) i ≫ m = τ ≫ toUnit t ≫ η[E] ≫ τ
        rw [← Category.assoc, e, hm', mul_inv_cancel, Hom.one_def]
        simp }
  refine ⟨G, ⟨rfl, hm.symm⟩, fun G' hG' ↦ GrpObj.ext _ _ (MonObj.ext _ _ ?_)⟩
  exact h₂.1 (hG'.mul_hom.symm.trans hm.symm)

/-- A monoid object `t` is commutative if it receives a homomorphism `τ` from a commutative monoid
object such that precomposition with `τ ⊗ τ` is injective on maps to `t`. -/
theorem isCommMonObj_of_isMonHom [BraidedCategory H] [MonObj E] [IsCommMonObj E] [MonObj t]
    (τ : E ⟶ t) [IsMonHom τ] (h₂ : Function.Injective fun r : t ⊗ t ⟶ t ↦ (τ ⊗ₘ τ) ≫ r) :
    IsCommMonObj t where
  mul_comm := by
    apply h₂
    dsimp only
    rw [← IsMonHom.mul_hom, BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
      IsCommMonObj.mul_comm_assoc]

/-- Let `F` be a fully faithful functor and let `F.obj a` be a group object. Then `a` has exactly
one structure of a group object such that `F` is multiplicative on the maps to `a`. -/
theorem existsUnique_grpObj_of_fullyFaithful {A : Type*} [Category.{v} A]
    [CartesianMonoidalCategory A] {F : A ⥤ H} (hF : F.FullyFaithful) (a : A) [GrpObj (F.obj a)] :
    ∃! G : GrpObj a, letI := G; ∀ {Z : A} (f g : Z ⟶ a), F.map (f * g) = F.map f * F.map g := by
  let α : ((F.op ⋙ yonedaGrpObj (F.obj a)) ⋙ forget _).RepresentableBy a :=
    { homEquiv := hF.homEquiv
      homEquiv_comp := fun f g ↦ F.map_comp f g }
  let G : GrpObj a := GrpObj.ofRepresentableBy a _ α
  have hG {Z : A} (f g : Z ⟶ a) : F.map (f * g) = F.map f * F.map g :=
    map_mul ((yonedaGrpObjIsoOfRepresentableBy a _ α).hom.app (Opposite.op Z)).hom f g
  -- The multiplication is the product of the two projections.
  have key (G' : GrpObj a)
      (hG' : ∀ {Z : A} (f g : Z ⟶ a), F.map (f * g) = F.map f * F.map g) :
      F.map μ[a] = F.map (fst a a) * F.map (snd a a) := by
    rw [← hG', Hom.mul_def, lift_fst_snd, Category.id_comp]
  exact ⟨G, fun f g ↦ hG f g, fun G' hG' ↦ GrpObj.ext _ _ (MonObj.ext _ _
    (hF.map_injective ((key G' hG').trans (key G hG).symm)))⟩

/-- A group object `a` is commutative if `F.obj a` is, for a faithful functor `F` which is
multiplicative on the maps to `a`. -/
theorem isCommMonObj_of_faithful {A : Type*} [Category.{v} A] [CartesianMonoidalCategory A]
    [BraidedCategory A] [BraidedCategory H] (F : A ⥤ H) [F.Faithful] (a : A) [MonObj a]
    [MonObj (F.obj a)] [IsCommMonObj (F.obj a)]
    (hF : ∀ {Z : A} (f g : Z ⟶ a), F.map (f * g) = F.map f * F.map g) : IsCommMonObj a :=
  (isCommMonObj_iff_isMulCommutative a).2 fun Z ↦ ⟨⟨fun f g ↦ F.map_injective <| by
    have := (isCommMonObj_iff_isMulCommutative (F.obj a)).1 inferInstance (F.obj Z)
    rw [hF, hF, this.1.1 (F.map f) (F.map g)]⟩⟩

end HigherToposTheory
