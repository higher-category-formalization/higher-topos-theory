module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.PullbackComparisonFactors
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

private theorem first_vertex (j : Fin 3) (hj : j ≠ 0) :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ.{u} j =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  have hk : k = 0 := Fin.eq_zero _
  subst k
  fin_cases j <;> first | contradiction | rfl

private theorem last_vertex (j : Fin 3) (hj : j ≠ 2) :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ.{u} j =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  have hk : k = 0 := Fin.eq_zero _
  subst k
  fin_cases j <;> first | contradiction | rfl

private theorem homotopy_square_faces :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 = leftCylinderEndpoint 0 I ∧
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 = SSet.ι₁ ∧
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 = SSet.ι₀ ∧
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 = leftCylinderEndpoint 1 I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective <;>
    apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- An inner fibration transports an actual edge across a square whose
vertical sides are degenerate. The lifted comparison has the same endpoints,
with two triangles exhibiting the equality of its homotopy class. -/
theorem exists_edge_over_parallelHomotopy {D B : SSet.{u}} [B.Quasicategory]
    (p : D ⟶ B) [InnerFibration p] (F : (I : SSet.{u}) ⟶ D)
    (H : (I : SSet.{u}) ⊗ I ⟶ B)
    (hF : SSet.ι₁ ≫ H = F ≫ p)
    (h₀ : leftCylinderEndpoint 0 I ≫ H =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ≫ p)
    (h₁ : leftCylinderEndpoint 1 I ≫ H =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ≫ p) :
    ∃ (G : (I : SSet.{u}) ⟶ D) (A C : (Δ[2] : SSet.{u}) ⟶ D),
      G ≫ p = SSet.ι₀ ≫ H ∧
      stdSimplex.δ (2 : Fin 3) ≫ A =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∧
      stdSimplex.δ (0 : Fin 3) ≫ A = F ∧
      stdSimplex.δ (1 : Fin 3) ≫ C = stdSimplex.δ (1 : Fin 3) ≫ A ∧
      stdSimplex.δ (0 : Fin 3) ≫ C =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∧
      stdSimplex.δ (2 : Fin 3) ≫ C = G ∧
      stdSimplex.δ (1 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (0 : Fin 2) ≫ F := by
  let s : (I : SSet.{u}) ⟶ D := SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))
  let t : (I : SSet.{u}) ⟶ D := SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))
  have hs : stdSimplex.δ (0 : Fin 2) ≫ s = stdSimplex.δ (1 : Fin 2) ≫ F := by
    dsimp only [s]
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hs' : stdSimplex.δ (1 : Fin 2) ≫ s = stdSimplex.δ (1 : Fin 2) ≫ F := by
    dsimp only [s]
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have ht : stdSimplex.δ (0 : Fin 2) ≫ t = stdSimplex.δ (0 : Fin 2) ≫ F := by
    dsimp only [t]
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have ht' : stdSimplex.δ (1 : Fin 2) ≫ t = stdSimplex.δ (0 : Fin 2) ≫ F := by
    dsimp only [t]
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨hA₂, hA₀, hC₂, hC₀⟩ := homotopy_square_faces.{u}
  let q := squareTriangle 0 ≫ H
  let r := squareTriangle 1 ≫ H
  let P := horn₂₁.isPushout.{u}
  let a := P.desc s F hs
  have ha₂ : horn₂₁.ι₀₁ ≫ a = s := P.inl_desc _ _ _
  have ha₀ : horn₂₁.ι₁₂ ≫ a = F := P.inr_desc _ _ _
  have sq : CommSq a (horn 2 1).ι p q := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι]
      change s ≫ p = stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 ≫ H
      rw [← Category.assoc, hA₂, h₀]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι]
      change F ≫ p = stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 0 ≫ H
      rw [← Category.assoc, hA₀, hF]⟩
  have hl := mem_innerFibrations p (horn 2 1).ι (innerHornInclusions.intro 1 (by decide) (by decide))
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  have hL₂ : stdSimplex.δ (2 : Fin 3) ≫ l.l = s := by
    rw [← horn.ι_ι (1 : Fin 3) (2 : Fin 3) (by decide), Category.assoc, l.fac_left, ha₂]
  have hL₀ : stdSimplex.δ (0 : Fin 3) ≫ l.l = F := by
    rw [← horn.ι_ι (1 : Fin 3) (0 : Fin 3) (by decide), Category.assoc, l.fac_left, ha₀]
  let f := stdSimplex.δ (1 : Fin 3) ≫ l.l
  have hf : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ t := by
    dsimp only [f]
    rw [← Category.assoc, last_vertex 1 (by decide), Category.assoc, hL₀, ht]
  have htCart : IsCartesianEdge p t :=
    (isCartesianEdge_iff_shared p t).2 ((isPCartesianEdge_iff_shared p _).1 (isPCartesianEdge_const p _))
  obtain ⟨c, hc₀, hc₁, hc⟩ := htCart.exists_triangle f hf r
    (by dsimp only [r]; rw [← Category.assoc, hC₀, h₁])
    (by
      dsimp only [r, f]
      rw [Category.assoc, l.fac_right]
      dsimp only [q]
      rw [← Category.assoc, ← Category.assoc, triangle_diagonal, triangle_diagonal])
  refine ⟨stdSimplex.δ (2 : Fin 3) ≫ c, l.l, c, ?_, hL₂, hL₀, hc₁, hc₀, rfl, ?_, ?_⟩
  · rw [Category.assoc, hc]
    dsimp only [r]
    rw [← Category.assoc, hC₂]
  · rw [← Category.assoc, ← first_vertex 1 (by decide), Category.assoc, hc₁]
    dsimp only [f]
    rw [← Category.assoc, first_vertex 1 (by decide), Category.assoc, hL₂, hs']
  · have he : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      fin_cases k; rfl
    rw [← Category.assoc, he, Category.assoc, hc₀, ht']

/-- A homotopy on the base relative to its endpoints corrects the given
comparison without changing inversion of its evaluated apex. -/
theorem exists_inverted_edge_over_parallelHomotopy {D B X Y : SSet.{u}}
    [B.Quasicategory] [Y.Quasicategory] (p : D ⟶ B) [InnerFibration p]
    (E : D ⟶ X) (L : X ⟶ Y) (F : (I : SSet.{u}) ⟶ D)
    (H : (I : SSet.{u}) ⊗ I ⟶ B)
    (hF : SSet.ι₁ ≫ H = F ≫ p)
    (h₀ : leftCylinderEndpoint 0 I ≫ H =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ≫ p)
    (h₁ : leftCylinderEndpoint 1 I ≫ H =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ≫ p)
    (hInv : F ≫ E ∈ invertedArrows L) :
    ∃ G : (I : SSet.{u}) ⟶ D, G ≫ p = SSet.ι₀ ≫ H ∧
      stdSimplex.δ (1 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (0 : Fin 2) ≫ F ∧ G ≫ E ∈ invertedArrows L := by
  obtain ⟨G, A, C, hG, hA₂, hA₀, hC₁, hC₀, hC₂, hs, ht⟩ :=
    exists_edge_over_parallelHomotopy p F H hF h₀ h₁
  have hLong := inverted_long_of_triangle L (A ≫ E)
    (by
      rw [← Category.assoc, hA₂, SSet.const_comp]
      exact inverted_const L _)
    (by rwa [← Category.assoc, hA₀])
  refine ⟨G, hG, hs, ht, ?_⟩
  have hFirst := inverted_first_of_triangle L (C ≫ E)
    (by
      rw [← Category.assoc, hC₀, SSet.const_comp]
      exact inverted_const L _)
    (by simpa only [← Category.assoc, hC₁] using hLong)
  simpa only [← Category.assoc, hC₂] using hFirst

end HigherToposTheory
