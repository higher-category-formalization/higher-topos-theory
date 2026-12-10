module

public import Mathlib.CategoryTheory.Action
public import Mathlib.Algebra.Group.End

/-!
# The conjugation groupoid of group homomorphisms

This constructs the groupoid in *Higher Topos Theory*, Example 1.1.1.1,
printed page 2 of the April 2017 edition.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory

universe u v

variable (G : Type u) (H : Type v) [Group G] [Group H]

/-- The action on homomorphisms obtained by postcomposition with inner automorphisms. -/
@[instance_reducible]
def conjugationAction : MulAction H (G →* H) where
  smul h φ := (MulAut.conj h).toMonoidHom.comp φ
  one_smul φ := by
    ext g
    change 1 * φ g * (1 : H)⁻¹ = φ g
    simp
  mul_smul h k φ := by
    ext g
    change h * k * φ g * (h * k)⁻¹ = h * (k * φ g * k⁻¹) * h⁻¹
    simp [mul_assoc]

attribute [local instance] conjugationAction

/-- Group homomorphisms with conjugating elements as morphisms. The action of a group
provides the groupoid structure, including inverse morphisms. -/
abbrev ConjugationGroupoid := ActionCategory H (G →* H)

/-- The objects of the conjugation groupoid are exactly the homomorphisms `G →* H`. -/
def conjugationObjEquiv : (G →* H) ≃ ConjugationGroupoid G H :=
  ActionCategory.objEquiv H (G →* H)

variable {G H}

/-- A morphism is an element of `H` that conjugates the source homomorphism to the target. -/
def conjugationHomEquiv (φ ψ : G →* H) :
    (conjugationObjEquiv G H φ ⟶ conjugationObjEquiv G H ψ) ≃
      { h : H // ∀ g : G, h * φ g * h⁻¹ = ψ g } where
  toFun f := by
    have hf : (MulAut.conj f.hom).toMonoidHom.comp φ = ψ := f.map_val
    exact ⟨f.hom, fun g ↦ DFunLike.congr_fun hf g⟩
  invFun h := by
    refine ⟨h.val, ?_⟩
    change (MulAut.conj h.val).toMonoidHom.comp φ = ψ
    exact MonoidHom.ext h.property
  left_inv f := by cases f; rfl
  right_inv h := by cases h; rfl

/-- Isomorphism of the objects represented by two homomorphisms is exactly conjugacy. -/
theorem conjugationIso_iff (φ ψ : G →* H) :
    Nonempty (conjugationObjEquiv G H φ ≅ conjugationObjEquiv G H ψ) ↔
      ∃ h : H, ∀ g : G, h * φ g * h⁻¹ = ψ g := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(conjugationHomEquiv φ ψ e.hom).val,
      (conjugationHomEquiv φ ψ e.hom).property⟩
  · rintro ⟨h, hh⟩
    exact ⟨asIso ((conjugationHomEquiv φ ψ).symm ⟨h, hh⟩)⟩

example [Nontrivial H] :
    ∃ f : conjugationObjEquiv G H (1 : G →* H) ⟶ conjugationObjEquiv G H 1,
      f ≠ 𝟙 _ := by
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  refine ⟨(conjugationHomEquiv (1 : G →* H) 1).symm ⟨h, by intro g; simp⟩, ?_⟩
  intro heq
  exact hh (congr_arg (fun f ↦ f.hom) heq)

end HigherToposTheory
