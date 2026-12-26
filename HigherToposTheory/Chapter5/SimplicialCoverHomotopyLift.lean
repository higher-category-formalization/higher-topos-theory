module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Deck equivariance of the lifted simplicial prism

These constructions supply equivariant homotopy data for the Wall finiteness
obstruction in HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

namespace simplicialCover

/-- The forward change of cover along a homotopy commutes with deck transformations. -/
lemma mulLeft_homotopyIso_hom {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (g : G) :
    mulLeft α₀ g ≫ (homotopyIso H).hom = (homotopyIso H).hom ≫ mulLeft α₁ g := by
  ext n ⟨σ, x⟩
  exact Prod.ext rfl (mul_assoc g x _)

/-- The inverse change of cover along a homotopy commutes with deck transformations. -/
lemma mulLeft_homotopyIso_inv {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (g : G) :
    mulLeft α₁ g ≫ (homotopyIso H).inv = (homotopyIso H).inv ≫ mulLeft α₀ g := by
  ext n ⟨σ, x⟩
  exact Prod.ext rfl (mul_assoc g x _)

/-- A deck transformation on the lifted prism acts on its cover factor and
commutes with the prism map. -/
lemma mulLeft_liftHomotopy {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) :
    (mulLeft (f₀ ≫ α) g ▷ Δ[1]) ≫ (liftHomotopy α H).h =
      (liftHomotopy α H).h ≫ mulLeft α g := by
  ext n ⟨⟨σ, x⟩, τ⟩
  change ((mulLeft (f₀ ≫ α) g ▷ Δ[1]) ≫ (liftHomotopy α H).h).app n ((σ, x), τ) =
    ((liftHomotopy α H).h ≫ mulLeft α g).app n ((σ, x), τ)
  simp only [NatTrans.comp_app]
  refine Prod.ext rfl ?_
  change (if stdSimplex.asOrderHom τ 0 = 0 then g * x
    else (g * x) * (homotopyVertexLabel (homotopyPostcomp H α) (simplexVertex σ 0))⁻¹) =
      g * (if stdSimplex.asOrderHom τ 0 = 0 then x
        else x * (homotopyVertexLabel (homotopyPostcomp H α) (simplexVertex σ 0))⁻¹)
  split_ifs <;> simp only [mul_assoc]

end simplicialCover

end HigherToposTheory
