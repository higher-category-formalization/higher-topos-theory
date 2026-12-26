module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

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

/-- Each combinatorial component of the lifted prism commutes with the deck action,
even though it raises simplicial degree. -/
lemma mulLeft_liftHomotopy_component {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) {n : ℕ} (i : Fin (n + 1)) :
    (mulLeft (f₀ ≫ α) g).app (op ⦋n⦌) ≫
        (liftHomotopy α H).toSimplicialObjectHomotopy.h i =
      (liftHomotopy α H).toSimplicialObjectHomotopy.h i ≫
        (mulLeft α g).app (op ⦋n + 1⦌) := by
  ext x
  let K := liftHomotopy α H
  let p := (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1
  change ((yonedaEquiv.symm ((mulLeft (f₀ ≫ α) g).app _ x) ▷ Δ[1] ≫ K.h).app _ p) =
    (((yonedaEquiv.symm x ▷ Δ[1] ≫ K.h) ≫ mulLeft α g).app _ p)
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    mulLeft_liftHomotopy α H g, ← Category.assoc]

/-- The alternating-face chain homotopy of the lifted prism commutes with the
integral chain action of each deck transformation. -/
lemma mulLeft_liftHomotopy_chainComponent {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) (i j : ℕ) :
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    let K := SSet.Homotopy.chainComplexMap (liftHomotopy α H) R
    (SSet.chainComplexMap (mulLeft (f₀ ≫ α) g) R).f i ≫ K.hom i j =
      K.hom i j ≫ (SSet.chainComplexMap (mulLeft α g) R).f j := by
  let F := Limits.sigmaConst.obj coeffInt.{u}
  let K := (liftHomotopy α H).toSimplicialObjectHomotopy.whiskerRight F
  change F.map ((mulLeft (f₀ ≫ α) g).app (op ⦋i⦌)) ≫
      SimplicialObject.Homotopy.ToChainHomotopy.hom K i j =
    SimplicialObject.Homotopy.ToChainHomotopy.hom K i j ≫
      F.map ((mulLeft α g).app (op ⦋j⦌))
  by_cases hij : i + 1 = j
  · subst j
    simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
      Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, mulLeft_liftHomotopy_component]
  · simp [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero K i j hij]

end simplicialCover

end HigherToposTheory
