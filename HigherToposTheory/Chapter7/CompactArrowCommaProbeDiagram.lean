module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeSquare
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# Fixed-boundary diagrams for probe transport

The strict cotensor fibre represents families over the fixed base
diagram with the two prescribed sides. Shape restriction computes
precomposition of the represented families.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

@[expose] def fixedProbeDiagramBoundary {L A E B : SSet.{v}} (p : E ⟶ B) (s t : A ⟶ L) :
    (ihom L).obj E ⟶ (ihom L).obj B ⊗ ((ihom A).obj E ⊗ (ihom A).obj E) :=
  lift ((ihom L).map p) (lift ((pre s).app E) ((pre t).app E))

@[expose] def fixedProbeDiagramVertex {L A E B : SSet.{v}}
    (g : L ⟶ B) (l r : A ⟶ E) :
    ((ihom L).obj B ⊗ ((ihom A).obj E ⊗ (ihom A).obj E)) _⦋0⦌ :=
  (functionSpaceVertexEquiv L B g, functionSpaceVertexEquiv A E l, functionSpaceVertexEquiv A E r)

/-- Space of diagrams with a fixed base and two fixed restrictions. -/
abbrev fixedProbeDiagramSpace {L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) :=
  pullback (fixedProbeDiagramBoundary p s t)
    (SSet.const (X := (Δ[0] : SSet.{v})) (fixedProbeDiagramVertex g l r))

private def probeDiagramUncurryEquiv {K L E : SSet.{v}} :
    (K ⟶ (ihom L).obj E) ≃ (K ⊗ L ⟶ E) where
  toFun f := (β_ K L).hom ≫ uncurry f
  invFun f := curry ((β_ L K).hom ≫ f)
  left_inv f := by
    dsimp only
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]
  right_inv f := by
    dsimp only
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private theorem probeDiagramUncurryEquiv_precomp {K K' L E : SSet.{v}}
    (i : K' ⟶ K) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (i ≫ f) = (i ▷ L) ≫ probeDiagramUncurryEquiv f := by
  change (β_ K' L).hom ≫ uncurry (i ≫ f) = (i ▷ L) ≫ ((β_ K L).hom ≫ uncurry f)
  rw [uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]

private theorem probeDiagramUncurryEquiv_pre {K L A E : SSet.{v}}
    (i : A ⟶ L) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (f ≫ (pre i).app E) = K ◁ i ≫ probeDiagramUncurryEquiv f := by
  change (β_ K A).hom ≫ uncurry (f ≫ (pre i).app E) = K ◁ i ≫ ((β_ K L).hom ≫ uncurry f)
  rw [uncurry_pre_app, ← BraidedCategory.braiding_naturality_right_assoc]

private theorem probeDiagramUncurryEquiv_post {K L E B : SSet.{v}}
    (p : E ⟶ B) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (f ≫ (ihom L).map p) = probeDiagramUncurryEquiv f ≫ p := by
  change (β_ K L).hom ≫ uncurry (f ≫ (ihom L).map p) = ((β_ K L).hom ≫ uncurry f) ≫ p
  rw [uncurry_natural_right, Category.assoc]

private theorem probeDiagramUncurryEquiv_const {K L E : SSet.{v}} (f : L ⟶ E) :
    probeDiagramUncurryEquiv (SSet.const (X := K) (functionSpaceVertexEquiv L E f)) = snd K L ≫ f := by
  have h : SSet.const (X := K) (functionSpaceVertexEquiv L E f) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ functionSpaceDiagramPoint f := by
    have he : functionSpaceDiagramPoint f = SSet.const (functionSpaceVertexEquiv L E f) := by
      apply SSet.yonedaEquiv.injective
      simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [he, SSet.comp_const]
  change (β_ K L).hom ≫ uncurry _ = _
  rw [h, uncurry_functionSpaceDiagramPoint, braiding_hom_fst_assoc]

private theorem fixedProbeDiagramBoundary_iff {K L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (f : K ⟶ (ihom L).obj E) :
    f ≫ fixedProbeDiagramBoundary p s t = SSet.const (fixedProbeDiagramVertex g l r) ↔
      probeDiagramUncurryEquiv f ≫ p = snd K L ≫ g ∧
      K ◁ s ≫ probeDiagramUncurryEquiv f = snd K A ≫ l ∧
      K ◁ t ≫ probeDiagramUncurryEquiv f = snd K A ≫ r := by
  let G := (ihom L).obj B
  let H := (ihom A).obj E
  have hG : (f ≫ fixedProbeDiagramBoundary p s t) ≫ fst G (H ⊗ H) = f ≫ (ihom L).map p := by
    rw [Category.assoc, fixedProbeDiagramBoundary, lift_fst]
  have hL : ((f ≫ fixedProbeDiagramBoundary p s t) ≫ snd G (H ⊗ H)) ≫ fst H H =
      f ≫ (pre s).app E := by
    rw [Category.assoc, Category.assoc, fixedProbeDiagramBoundary, lift_snd_assoc, lift_fst]
  have hR : ((f ≫ fixedProbeDiagramBoundary p s t) ≫ snd G (H ⊗ H)) ≫ snd H H =
      f ≫ (pre t).app E := by
    rw [Category.assoc, Category.assoc, fixedProbeDiagramBoundary, lift_snd_assoc, lift_snd]
  have h (m : K ⟶ G ⊗ (H ⊗ H)) :
      m = SSet.const (fixedProbeDiagramVertex g l r) ↔
        m ≫ fst G (H ⊗ H) = SSet.const (functionSpaceVertexEquiv L B g) ∧
        (m ≫ snd G (H ⊗ H)) ≫ fst H H = SSet.const (functionSpaceVertexEquiv A E l) ∧
        (m ≫ snd G (H ⊗ H)) ≫ snd H H = SSet.const (functionSpaceVertexEquiv A E r) := by
    constructor
    · rintro rfl
      simp only [SSet.const_comp]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h₀, h₁, h₂⟩
      apply CartesianMonoidalCategory.hom_ext
      · exact h₀
      · apply CartesianMonoidalCategory.hom_ext
        · exact h₁
        · exact h₂
  rw [h, hG, hL, hR]
  rw [← probeDiagramUncurryEquiv_post, ← probeDiagramUncurryEquiv_pre, ← probeDiagramUncurryEquiv_pre,
    ← probeDiagramUncurryEquiv_const, ← probeDiagramUncurryEquiv_const, ← probeDiagramUncurryEquiv_const]
  exact and_congr ((Equiv.apply_eq_iff_eq _).symm) (and_congr ((Equiv.apply_eq_iff_eq _).symm) ((Equiv.apply_eq_iff_eq _).symm))

/-- A map into the constraint fibre is a parametric diagram whose three
prescribed components are literal, with the parameter first. -/
def fixedProbeDiagramHomEquiv {K L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) :
    (K ⟶ fixedProbeDiagramSpace p g s t l r) ≃
      { d : K ⊗ L ⟶ E // d ≫ p = snd K L ≫ g ∧
        K ◁ s ≫ d = snd K A ≫ l ∧ K ◁ t ≫ d = snd K A ≫ r } :=
  (homFiberAtVertexEquiv (fixedProbeDiagramBoundary p s t) (fixedProbeDiagramVertex g l r)).trans
    (probeDiagramUncurryEquiv.subtypeEquiv (fixedProbeDiagramBoundary_iff p g s t l r))

theorem fixedProbeDiagramHomEquiv_precomp {K K' L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) (i : K' ⟶ K)
    (f : K ⟶ fixedProbeDiagramSpace p g s t l r) :
    (fixedProbeDiagramHomEquiv p g s t l r (i ≫ f)).val =
      (i ▷ L) ≫ (fixedProbeDiagramHomEquiv p g s t l r f).val := by
  change probeDiagramUncurryEquiv ((i ≫ f) ≫ pullback.fst _ _) =
    (i ▷ L) ≫ probeDiagramUncurryEquiv (f ≫ pullback.fst _ _)
  rw [Category.assoc, probeDiagramUncurryEquiv_precomp]

/-- Restrict a fixed-boundary diagram along a shape map with specified
restrictions on the two sides. -/
def fixedProbeDiagramRestriction {L L' A A' E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (k : L' ⟶ L) (s' t' : A' ⟶ L') (u v' : A' ⟶ A)
    (hs : s' ≫ k = u ≫ s) (ht : t' ≫ k = v' ≫ t) :
    fixedProbeDiagramSpace p g s t l r ⟶ fixedProbeDiagramSpace p (k ≫ g) s' t' (u ≫ l) (v' ≫ r) := by
  let X := fixedProbeDiagramSpace p g s t l r
  let D := fixedProbeDiagramHomEquiv p g s t l r (𝟙 X)
  refine (fixedProbeDiagramHomEquiv (K := X) p (k ≫ g) s' t' (u ≫ l) (v' ≫ r)).symm ?_
  refine ⟨X ◁ k ≫ D.val, ?_, ?_, ?_⟩
  · rw [Category.assoc, D.property.1, whiskerLeft_snd_assoc]
  · rw [← Category.assoc, ← whiskerLeft_comp, hs, whiskerLeft_comp, Category.assoc,
      D.property.2.1, whiskerLeft_snd_assoc]
  · rw [← Category.assoc, ← whiskerLeft_comp, ht, whiskerLeft_comp, Category.assoc,
      D.property.2.2, whiskerLeft_snd_assoc]

theorem fixedProbeDiagramHomEquiv_restriction {K L L' A A' E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (k : L' ⟶ L) (s' t' : A' ⟶ L') (u v' : A' ⟶ A)
    (hs : s' ≫ k = u ≫ s) (ht : t' ≫ k = v' ≫ t)
    (x : K ⟶ fixedProbeDiagramSpace p g s t l r) :
    (fixedProbeDiagramHomEquiv p (k ≫ g) s' t' (u ≫ l) (v' ≫ r)
      (x ≫ fixedProbeDiagramRestriction p g s t l r k s' t' u v' hs ht)).val =
        K ◁ k ≫ (fixedProbeDiagramHomEquiv p g s t l r x).val := by
  rw [fixedProbeDiagramHomEquiv_precomp]
  have h := fixedProbeDiagramHomEquiv_precomp p g s t l r x (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, MonoidalCategory.whisker_exchange_assoc]
  congr 1
  unfold fixedProbeDiagramRestriction
  rw [Equiv.apply_symm_apply]

end
end HigherToposTheory
