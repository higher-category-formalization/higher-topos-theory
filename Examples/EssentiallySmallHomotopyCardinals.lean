module

import HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter5.EssentiallySmallHomotopyCardinals
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.End
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

/-!
# Witnesses for HTT Proposition 5.4.1.2 (Condition (1) and Full 5-Way Equivalence)

Concrete positive and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter5.EssentiallySmallHomotopyCardinals` (narrow imports only):

1. **Positive non-trivial witness (`B(S₃)` at `κ = ℵ₁`)**:
   `nerve (SingleObj (Equiv.Perm (Fin 3)))` is non-abelian, non-contractible, and has
   infinitely many nondegenerate simplices (`¬ Finite`), yet satisfies
   `HasKappaSmallHomotopyInvariants` at `κ = ℵ₁ = Order.succ ℵ₀`. Applying
   `essentiallyKappaSmall_tfae` yields all five conditions of HTT Proposition 5.4.1.2,
   including essential `ℵ₁`-smallness and `ℵ₁`-compactness in `Cat_∞`.
2. **Sharp `κ = ℵ₀` negative control (`B(C₂)` at `κ = ℵ₀`)**:
   Adapted from Yonoha's verified sharp `ℵ₀` control on
   [Hub #4086 (comment 8026862650)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8026862650).
   `nerve (SingleObj (Equiv.Perm Bool))` satisfies `HasKappaSmallHomotopyInvariants _ ℵ₀`,
   is a minimal quasicategory (`isMinimalQuasicategory_nerve_singleObj`), and is not finite
   (`not_finite_nerve_of_nonidentity`), hence `¬ IsEssentiallyKappaSmall _ ℵ₀`. This proves
   that the uncountability hypothesis `Cardinal.aleph0 < κ` in `(1) ⇒ (2)` and `(1) ⇒ (3)`
   is sharp and cannot be dropped.
3. **One-object failure of the homotopy-set bound (`B(FreeMonoid ℵ₁.out)` at `κ = ℵ₁`)**:
   `nerve (SingleObj (FreeMonoid ℵ₁.out))` has only a single object isomorphism class
   (`1 < ℵ₁`), yet fails `HasKappaSmallHomotopyInvariants _ ℵ₁` at `π₀(Hom^R)` and hence
   fails `IsEssentiallyKappaSmall _ ℵ₁` via `hasKappaSmallHomotopyInvariants_of_isEssentiallyKappaSmall`.
4. **Based vs unbased positive homotopy-group discriminator (`B(S₃)`)**:
   Adapted from Yonoha's `S₃` moving witness on
   [Hub #4086 (comment 8027678402)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8027678402).
   In `Z = nerve (SingleObj (Equiv.Perm (Fin 3)))`, the transpositions `(0 1)` and `(0 2)` are
   conjugate in `S₃` yet yield distinct elements of `SimplicialHomotopyGroup Z 1 x₀`,
   confirming that `SimplicialHomotopyGroup` genuinely distinguishes based homotopy classes.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (IsKappaSmall isKappaSmall_aleph0_iff)
open scoped Simplicial

namespace EssentiallySmallHomotopyCardinalsExamples

section SingleObjNerve

variable {M : Type} [Monoid M]

/-- Extract the ordered word of `n` consecutive arrows from an `n`-simplex of `nerve (SingleObj M)`.
Adapted from Yonoha on Hub #4086 (comment 8026862650). -/
def word {n : ℕ} (s : (nerve (SingleObj M)) _⦋n⦌) : Fin n → M :=
  fun i ↦ s.map (homOfLE (Fin.castSucc_le_succ i))

noncomputable def constantWord (g : M) (n : ℕ) : (nerve (SingleObj M)) _⦋n⦌ :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ : Fin (n + 1) ↦ SingleObj.star M) (fun _ ↦ g)

@[simp]
theorem word_constantWord (g : M) (n : ℕ) (i : Fin n) :
    word (constantWord g n) i = g :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt

private theorem eqToHom_one {x y : SingleObj M} (h : x = y) :
    (eqToHom h : M) = 1 := by
  cases h; rfl

theorem degenerate_word_one {n : ℕ} (i : Fin (n + 1)) (s : (nerve (SingleObj M)) _⦋n⦌) :
    word ((nerve (SingleObj M)).σ i s) i = 1 := by
  let F : Fin (n + 2) ⥤ Fin (n + 1) := (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  change (s.map (F.map (homOfLE (Fin.castSucc_le_succ i))) : M) = 1
  have h : F.obj i.castSucc = F.obj i.succ := by
    change i.predAbove i.castSucc = i.predAbove i.succ
    simp
  have hm : F.map (homOfLE (Fin.castSucc_le_succ i)) = eqToHom h := Subsingleton.elim _ _
  rw [hm]
  let S : ComposableArrows (SingleObj M) n := s
  change (S.map (eqToHom h) : M) = 1
  exact (eqToHom_map S h).trans (eqToHom_one _)

theorem constantWord_nondegenerate (g : M) (hg : g ≠ 1) (n : ℕ) :
    constantWord g n ∈ (nerve (SingleObj M)).nonDegenerate n := by
  cases n with
  | zero => simp [SSet.nonDegenerate_zero]
  | succ n =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
    intro h
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 h
    have h' := congrArg (fun a ↦ word a i) hs
    rw [degenerate_word_one, word_constantWord] at h'
    exact hg h'.symm

noncomputable def degreeEmbedding (g : M) (hg : g ≠ 1) :
    ℕ ↪ (nerve (SingleObj M)).N where
  toFun n := SSet.N.mk (constantWord g n) (constantWord_nondegenerate g hg n)
  inj' _ _ h := congrArg (fun x : (nerve (SingleObj M)).N ↦ x.dim) h

theorem not_finite_nerve_of_nonidentity (g : M) (hg : g ≠ 1) :
    ¬ (nerve (SingleObj M)).Finite := by
  intro h
  have : Finite ℕ := Finite.of_injective (degreeEmbedding g hg) (degreeEmbedding g hg).injective
  exact not_finite ℕ

theorem word_injective (n : ℕ) :
    Function.Injective (word : (nerve (SingleObj M)) _⦋n⦌ → Fin n → M) := by
  intro a b h
  refine ComposableArrows.ext (fun i ↦ Subsingleton.elim (a.obj i) (b.obj i)) ?_
  intro i hi
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact congrFun h ⟨i, hi⟩

theorem finite_nerve_degree [Finite M] (n : ℕ) : Finite ((nerve (SingleObj M)) _⦋n⦌) :=
  Finite.of_injective (word (M := M) (n := n)) (word_injective n)

/-- Every finite monoid's one-object nerve satisfies condition (1) at every infinite cardinal `κ`
(including `κ = ℵ₀`). -/
theorem hasKappaSmallHomotopyInvariants_nerve_singleObj_of_finite [Finite M]
    {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ) :
    HasKappaSmallHomotopyInvariants (nerve (SingleObj M)) κ := by
  constructor
  · have : Subsingleton (isomorphismClasses.obj (Cat.of (nerve (SingleObj M)).HomotopyCategory)) := by
      refine ⟨fun a b ↦ ?_⟩
      refine Quotient.inductionOn₂ a b fun x y ↦ ?_
      induction x using HomotopyCategory.rec with
      | mk u =>
        induction y using HomotopyCategory.rec with
        | mk v =>
          have huv : u = v := word_injective 0 (funext fun i ↦ Fin.elim0 i)
          subst huv
          rfl
    exact hasCardinalLT_of_finite _ κ hκ
  · intro x y f n
    have : Finite ((nerve (SingleObj M)) _⦋n + 1⦌) := finite_nerve_degree (n + 1)
    have : Finite ((rightMappingSpace x y).PtSimplex n f) :=
      Finite.of_injective
        (fun p : (rightMappingSpace x y).PtSimplex n f ↦
          SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x y n p.map).val)
        (fun p q h ↦ by
          ext : 1
          apply (rightMappingSpaceStdSimplexEquiv x y n).injective
          apply Subtype.ext
          exact SSet.yonedaEquiv.injective h)
    have : Finite (SimplicialHomotopyGroup (rightMappingSpace x y) n f) :=
      Finite.of_surjective SimplicialHomotopyGroup.mk SimplicialHomotopyGroup.mk_surjective
    exact hasCardinalLT_of_finite _ κ hκ

/-- Every one-object monoid nerve `nerve (SingleObj M)` is a minimal quasicategory. -/
theorem isMinimalQuasicategory_nerve_singleObj :
    IsMinimalQuasicategory (nerve (SingleObj M)) := by
  refine ⟨(SSet.quasicategory_iff_innerFibration _).1 inferInstance, fun n σ σ' h ↦ ?_⟩
  cases n with
  | zero =>
    apply SSet.yonedaEquiv.injective
    apply word_injective 0
    funext i
    exact Fin.elim0 i
  | succ m =>
    cases m with
    | zero =>
      obtain ⟨F, h₀, h₁, hrel, -⟩ :=
        (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).1 h
      let u₀ : (Δ[2] : SSet.{0}) ⟶ (Δ[1] ⊗ Δ[1] : SSet.{0}) :=
        CartesianMonoidalCategory.lift
          (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
          (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
      let u₁ : (Δ[2] : SSet.{0}) ⟶ (Δ[1] ⊗ Δ[1] : SSet.{0}) :=
        CartesianMonoidalCategory.lift
          (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
          (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      have hdiag : stdSimplex.δ (1 : Fin 3) ≫ u₀ = stdSimplex.δ (1 : Fin 3) ≫ u₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [u₀, u₁, Category.assoc, CartesianMonoidalCategory.lift_fst]
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        · simp only [u₀, u₁, Category.assoc, CartesianMonoidalCategory.lift_snd]
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
      have hu₀_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ u₀ = SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [u₀, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
          change stdSimplex.map _ ≫ stdSimplex.map _ = _
          rw [← stdSimplex.map_comp]
          refine Eq.trans (congrArg stdSimplex.map ?_) (stdSimplex.map_id _)
          ext i; fin_cases i <;> rfl
        · simp only [u₀, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
      have hu₁_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ u₁ = SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [u₁, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
          change stdSimplex.map _ ≫ stdSimplex.map _ = _
          rw [← stdSimplex.map_comp]
          refine Eq.trans (congrArg stdSimplex.map ?_) (stdSimplex.map_id _)
          ext i; fin_cases i <;> rfl
        · simp only [u₁, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
      have hconst_vert (v : Fin 2) :
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm v)) (𝟙 (Δ[1] : SSet.{0})) ≫ F =
            SSet.const (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v)) := by
        let bv : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
          ⟨stdSimplex.obj₀Equiv.symm v, (SSet.mem_boundary_iff_notMem_range _).2
            ⟨v.rev, fun ⟨i, hi⟩ ↦ by fin_cases v <;> fin_cases i <;> exact absurd hi (by decide)⟩⟩
        have hfac : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm v))
            (𝟙 (Δ[1] : SSet.{0})) =
            CartesianMonoidalCategory.lift (SSet.const bv) (𝟙 (Δ[1] : SSet.{0})) ≫
              ((boundary 1).ι ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [bv, SSet.const_comp]
          · simp
        rw [hfac, Category.assoc, hrel, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
        rfl
      have hu₀_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ u₀ =
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{0})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [u₀, Category.assoc, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        · simp only [u₀, Category.assoc, CartesianMonoidalCategory.lift_snd]
          change stdSimplex.map _ ≫ stdSimplex.map _ = _
          rw [← stdSimplex.map_comp]
          refine Eq.trans (congrArg stdSimplex.map ?_) (stdSimplex.map_id _)
          ext i; fin_cases i <;> rfl
      have hu₁_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ u₁ =
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{0})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [u₁, Category.assoc, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        · simp only [u₁, Category.assoc, CartesianMonoidalCategory.lift_snd]
          change stdSimplex.map _ ≫ stdSimplex.map _ = _
          rw [← stdSimplex.map_comp]
          refine Eq.trans (congrArg stdSimplex.map ?_) (stdSimplex.map_id _)
          ext i; fin_cases i <;> rfl
      let t₀ : (nerve (SingleObj M)) _⦋2⦌ := SSet.yonedaEquiv (u₀ ≫ F)
      let t₁ : (nerve (SingleObj M)) _⦋2⦌ := SSet.yonedaEquiv (u₁ ≫ F)
      have hcomp (t : (nerve (SingleObj M)) _⦋2⦌) :
          word ((nerve (SingleObj M)).δ (1 : Fin 3) t) 0 =
            word ((nerve (SingleObj M)).δ (0 : Fin 3) t) 0 *
              word ((nerve (SingleObj M)).δ (2 : Fin 3) t) 0 := by
        change (t.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : M) =
          (t.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : M) *
            (t.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : M)
        exact t.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
          (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      have hδ1_eq : (nerve (SingleObj M)).δ (1 : Fin 3) t₀ =
          (nerve (SingleObj M)).δ (1 : Fin 3) t₁ := by
        dsimp only [t₀, t₁]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
          ← Category.assoc, ← Category.assoc, hdiag]
      have ht₀_δ₂ : (nerve (SingleObj M)).δ (2 : Fin 3) t₀ = SSet.yonedaEquiv σ := by
        dsimp only [t₀]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hu₀_δ₂, h₀]
      have ht₁_δ₀ : (nerve (SingleObj M)).δ (0 : Fin 3) t₁ = SSet.yonedaEquiv σ' := by
        dsimp only [t₁]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hu₁_δ₀, h₁]
      have hword_const (x : (nerve (SingleObj M)) _⦋0⦌) :
          word (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{0}) ⟶ nerve (SingleObj M))) 0 = 1 := by
        change (x.map (𝟙 (0 : Fin 1)) : M) = 1
        exact x.map_id 0
      have ht₀_δ₀ : word ((nerve (SingleObj M)).δ (0 : Fin 3) t₀) 0 = 1 := by
        dsimp only [t₀]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hu₀_δ₀, hconst_vert 1]
        exact hword_const _
      have ht₁_δ₂ : word ((nerve (SingleObj M)).δ (2 : Fin 3) t₁) 0 = 1 := by
        dsimp only [t₁]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hu₁_δ₂, hconst_vert 0]
        exact hword_const _
      have hw : word (SSet.yonedaEquiv σ) 0 = word (SSet.yonedaEquiv σ') 0 := by
        have h1 := hcomp t₀
        have h2 := hcomp t₁
        rw [ht₀_δ₂, ht₀_δ₀, one_mul] at h1
        rw [ht₁_δ₀, ht₁_δ₂, mul_one, ← hδ1_eq] at h2
        exact h1.symm.trans h2
      apply SSet.yonedaEquiv.injective
      apply word_injective 1
      funext i
      fin_cases i
      exact hw
    | succ k =>
      have hbd : (boundary (k + 2)).ι ≫ σ' = (boundary (k + 2)).ι ≫ σ :=
        IsHomotopicRelBoundary.boundary_comp_eq h
      apply SSet.yonedaEquiv.injective
      apply word_injective (k + 2)
      funext i
      let j : Fin (k + 3) := if i.val = 0 then Fin.last (k + 2) else 0
      have hj_ne₀ : j ≠ i.castSucc := by
        dsimp only [j]
        split_ifs with hi
        · intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro heq
          exact hi (congrArg Fin.val heq).symm
      have hj_ne₁ : j ≠ i.succ := by
        dsimp only [j]
        split_ifs with hi
        · intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_last, Fin.val_succ] at this
          omega
        · intro heq
          exact (Fin.succ_ne_zero i) heq.symm
      have hδle : Subcomplex.range (stdSimplex.{0}.δ j) ≤ boundary (k + 2) := by
        rw [stdSimplex.range_δ, boundary_eq_iSup]
        exact le_iSup (fun l : Fin (k + 3) ↦ stdSimplex.face {l}ᶜ) j
      have hface : stdSimplex.δ j ≫ σ' = stdSimplex.δ j ≫ σ := by
        have hlift : Subcomplex.lift (stdSimplex.δ j) hδle ≫ (boundary (k + 2)).ι =
            stdSimplex.δ j := Subcomplex.lift_ι _ _
        rw [← hlift, Category.assoc, Category.assoc, hbd]
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj_ne₀.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj_ne₁.symm
      have hab : a ≤ b := by
        have hlt : j.succAbove a ≤ j.succAbove b := by
          rw [ha, hb]; exact Fin.castSucc_le_succ i
        exact (Fin.succAbove_le_succAbove_iff).1 hlt
      have hmap_eq := congrArg (fun f : (Δ[k + 1] : SSet.{0}) ⟶ nerve (SingleObj M) ↦
        (SSet.yonedaEquiv f).map (homOfLE hab)) hface
      change ((SSet.yonedaEquiv σ).map (homOfLE (Fin.castSucc_le_succ i)) : M) =
        ((SSet.yonedaEquiv σ').map (homOfLE (Fin.castSucc_le_succ i)) : M)
      have hread (τ : (Δ[k + 2] : SSet.{0}) ⟶ nerve (SingleObj M)) :
          ((SSet.yonedaEquiv (stdSimplex.δ j ≫ τ)).map (homOfLE hab) : M) =
            ((SSet.yonedaEquiv τ).map (homOfLE (Fin.castSucc_le_succ i)) : M) := by
        rw [stdSimplex.yonedaEquiv_δ_comp]
        have hF : ∀ {x y x' y' : Fin (k + 3)} (_ : x = x') (_ : y = y')
            (hxy : x ≤ y) (hxy' : x' ≤ y'),
            ((SSet.yonedaEquiv τ).map (homOfLE hxy) : M) =
              ((SSet.yonedaEquiv τ).map (homOfLE hxy') : M) := by
          rintro _ _ _ _ rfl rfl _ _; rfl
        exact hF ha hb (Fin.succAbove_le_succAbove_iff.2 hab) (Fin.castSucc_le_succ i)
      rw [hread σ', hread σ] at hmap_eq
      exact hmap_eq.symm

/-- Readout from `SimplicialHomotopyGroup (nerve (SingleObj M)) 1 x₀` to `M`.
Adapted from Yonoha on Hub #4086 (comment 8027678402). -/
noncomputable def pi1Readout (x₀ : (nerve (SingleObj M)) _⦋0⦌) :
    SimplicialHomotopyGroup (nerve (SingleObj M)) 1 x₀ → M :=
  Quot.lift (fun p ↦ word (SSet.yonedaEquiv p.map) 0) fun p q ⟨r⟩ ↦ by
    let t : (nerve (SingleObj M)) _⦋2⦌ := SSet.yonedaEquiv r.map
    have hcomp : word ((nerve (SingleObj M)).δ (1 : Fin 3) t) 0 =
        word ((nerve (SingleObj M)).δ (0 : Fin 3) t) 0 *
          word ((nerve (SingleObj M)).δ (2 : Fin 3) t) 0 :=
      t.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    have hδ0 : word ((nerve (SingleObj M)).δ (0 : Fin 3) t) 0 = 1 := by
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ r.map = SSet.const x₀ := by
        have hr0 := r.δ_map_of_lt (0 : Fin 3) (by decide : (0 : Fin 3) < (Fin.last 1).castSucc)
        exact hr0.trans (by simp)
      rw [show (nerve (SingleObj M)).δ (0 : Fin 3) t = SSet.yonedaEquiv (SSet.const x₀) by
        dsimp only [t]; rw [← stdSimplex.yonedaEquiv_δ_comp, h0]]
      change (x₀.map (𝟙 (0 : Fin 1)) : M) = 1
      exact x₀.map_id 0
    have hδ1 : (nerve (SingleObj M)).δ (1 : Fin 3) t = SSet.yonedaEquiv p.map := by
      dsimp only [t]
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv r.δ_castSucc_map
    have hδ2 : (nerve (SingleObj M)).δ (2 : Fin 3) t = SSet.yonedaEquiv q.map := by
      dsimp only [t]
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv r.δ_succ_map
    rw [hδ1, hδ2, hδ0, one_mul] at hcomp
    exact hcomp

/-- Construct a pointed 1-simplex in `nerve (SingleObj M)` with given word `g : M`. -/
noncomputable def mkPtLoop (x₀ : (nerve (SingleObj M)) _⦋0⦌) (g : M) :
    (nerve (SingleObj M)).PtSimplex 1 x₀ where
  map := SSet.yonedaEquiv.symm (constantWord g 1)
  comm := by
    apply NatTrans.ext
    funext ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ d =>
      apply ConcreteCategory.hom_ext
      rintro ⟨u, hu⟩
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range u).1 hu
      apply word_injective d
      funext k
      have hconst : (stdSimplex.objEquiv u).toOrderHom k.castSucc =
          (stdSimplex.objEquiv u).toOrderHom k.succ := by
        have h1 : ((stdSimplex.objEquiv u).toOrderHom k.castSucc).val ≠ j.val :=
          fun h ↦ hj ⟨k.castSucc, Fin.ext h⟩
        have h2 : ((stdSimplex.objEquiv u).toOrderHom k.succ).val ≠ j.val :=
          fun h ↦ hj ⟨k.succ, Fin.ext h⟩
        apply Fin.ext
        have : ((stdSimplex.objEquiv u).toOrderHom k.castSucc).val < 2 :=
          ((stdSimplex.objEquiv u).toOrderHom k.castSucc).isLt
        have : ((stdSimplex.objEquiv u).toOrderHom k.succ).val < 2 :=
          ((stdSimplex.objEquiv u).toOrderHom k.succ).isLt
        have : j.val < 2 := j.isLt
        omega
      let S : ComposableArrows (SingleObj M) 1 := constantWord g 1
      change (S.map (homOfLE ((stdSimplex.objEquiv u).toOrderHom.monotone (Fin.castSucc_le_succ k))) : M) =
        (x₀.map (𝟙 (0 : Fin 1)) : M)
      rw [show (homOfLE ((stdSimplex.objEquiv u).toOrderHom.monotone (Fin.castSucc_le_succ k)) :
          (stdSimplex.objEquiv u).toOrderHom k.castSucc ⟶
            (stdSimplex.objEquiv u).toOrderHom k.succ) =
          eqToHom hconst from Subsingleton.elim _ _]
      exact (eqToHom_map S hconst).trans ((eqToHom_one _).trans (x₀.map_id 0).symm)

end SingleObjNerve

/-! ### 1. Positive non-trivial witness: `B(S₃)` at `κ = ℵ₁` via full 5-way TFAE -/

/-- `nerve (SingleObj (Equiv.Perm (Fin 3)))` is non-finite (infinitely many nondegenerate simplices),
yet satisfies condition (1) at `κ = ℵ₁`, and hence by `essentiallyKappaSmall_tfae` is essentially
`ℵ₁`-small, has `ℵ₁`-small minimal models, and is `ℵ₁`-compact in `Cat_∞`. -/
example :
    let C := nerve (SingleObj (Equiv.Perm (Fin 3)))
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    ¬ C.Finite ∧
    HasKappaSmallHomotopyInvariants C κ ∧
    IsEssentiallyKappaSmall C κ ∧
    IsKappaCompactObject.{1, 0, 0} κ (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩) := by
  let C := nerve (SingleObj (Equiv.Perm (Fin 3)))
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have hreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  have hgt : Cardinal.aleph0 < κ := Order.lt_succ Cardinal.aleph0.{0}
  have h1 : HasKappaSmallHomotopyInvariants C κ :=
    hasKappaSmallHomotopyInvariants_nerve_singleObj_of_finite hgt.le
  have htfae := essentiallyKappaSmall_tfae C hreg hgt
  have hnf : ¬ C.Finite :=
    not_finite_nerve_of_nonidentity (Equiv.swap (0 : Fin 3) 1) (by decide)
  exact ⟨hnf, h1, (htfae.out 1 3).1 h1, (htfae.out 1 5).1 h1⟩

/-! ### 2. Sharp `κ = ℵ₀` negative control: `B(C₂)` separates `(1)` from `(2)/(3)` at `κ = ℵ₀` -/

/-- At `κ = ℵ₀`, `nerve (SingleObj (Equiv.Perm Bool))` satisfies condition (1)
(`HasKappaSmallHomotopyInvariants _ ℵ₀`), yet is NOT essentially `ℵ₀`-small (showing that
`Cardinal.aleph0 < κ` in HTT Proposition 5.4.1.2 cannot be dropped). -/
example :
    let C := nerve (SingleObj (Equiv.Perm Bool))
    HasKappaSmallHomotopyInvariants C Cardinal.aleph0.{0} ∧
    ¬ IsEssentiallyKappaSmall C Cardinal.aleph0.{0} := by
  let C := nerve (SingleObj (Equiv.Perm Bool))
  refine ⟨hasKappaSmallHomotopyInvariants_nerve_singleObj_of_finite le_rfl, ?_⟩
  intro hess
  have hsmall : IsKappaSmall C Cardinal.aleph0.{0} :=
    (isEssentiallyKappaSmall_iff_forall_minimalModel C Cardinal.aleph0.{0}).1 hess
      C (𝟙 C) isMinimalQuasicategory_nerve_singleObj (.id C)
  have hfin : C.Finite := (isKappaSmall_aleph0_iff.{0, 0} C).1 hsmall
  exact not_finite_nerve_of_nonidentity (Equiv.swap false true) (by decide) hfin

/-! ### 3. One-object failure of homotopy-set bound (`B(FreeMonoid ℵ₁.out)` at `κ = ℵ₁`) -/

/-- `nerve (SingleObj (FreeMonoid ℵ₁.out))` has only a single object isomorphism class (`1 < ℵ₁`),
yet fails `HasKappaSmallHomotopyInvariants _ ℵ₁` and `IsEssentiallyKappaSmall _ ℵ₁`. -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    let C := nerve (SingleObj (FreeMonoid κ.out))
    HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) κ ∧
    ¬ HasKappaSmallHomotopyInvariants C κ ∧
    ¬ IsEssentiallyKappaSmall C κ := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  let M := FreeMonoid κ.out
  let C := nerve (SingleObj M)
  have hreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  have hgt : Cardinal.aleph0 < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hObj : HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) κ := by
    have : Subsingleton (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) := by
      refine ⟨fun a b ↦ ?_⟩
      refine Quotient.inductionOn₂ a b fun x y ↦ ?_
      induction x using HomotopyCategory.rec with
      | mk u =>
        induction y using HomotopyCategory.rec with
        | mk v =>
          have huv : u = v := word_injective 0 (funext fun i ↦ Fin.elim0 i)
          subst huv
          rfl
    exact hasCardinalLT_of_finite _ κ hgt.le
  have hnot1 : ¬ HasKappaSmallHomotopyInvariants C κ := by
    intro h1
    let x₀ : C _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
    have hπ₀ : HasCardinalLT (π₀ (rightMappingSpace x₀ x₀)) κ :=
      ((hasKappaSmallHomotopyInvariants_iff_piZero_and_pos C
        (Cardinal.aleph0_pos.trans hgt)).1 h1).2.1 x₀ x₀
    let rmReadout (v : (rightMappingSpace x₀ x₀) _⦋0⦌) : M :=
      word (SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0
        (SSet.yonedaEquiv.symm v)).val) 0
    let rmPiZero : π₀ (rightMappingSpace x₀ x₀) → M :=
      π₀.lift rmReadout fun v₁ v₂ e ↦ by
        let t : C _⦋2⦌ := SSet.yonedaEquiv
          (rightMappingSpaceStdSimplexEquiv x₀ x₀ 1 (SSet.yonedaEquiv.symm e.edge)).val
        have hcomp : word (C.δ (1 : Fin 3) t) 0 =
            word (C.δ (0 : Fin 3) t) 0 * word (C.δ (2 : Fin 3) t) 0 :=
          t.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
            (homOfLE (by decide : (1 : Fin 3) ≤ 2))
        have hδ2 : word (C.δ (2 : Fin 3) t) 0 = 1 := by
          have ht2 : stdSimplex.δ (2 : Fin 3) ≫
              (rightMappingSpaceStdSimplexEquiv x₀ x₀ 1 (SSet.yonedaEquiv.symm e.edge)).val =
              SSet.const x₀ := by
            have hprop := (rightMappingSpaceStdSimplexEquiv x₀ x₀ 1
              (SSet.yonedaEquiv.symm e.edge)).property.1
            have heq : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) =
                (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
              change stdSimplex.map _ = stdSimplex.map _
              congr 1; ext i; fin_cases i <;> rfl
            rw [← heq]
            exact hprop
          rw [show C.δ (2 : Fin 3) t = SSet.yonedaEquiv (SSet.const x₀) by
            dsimp only [t]; rw [← stdSimplex.yonedaEquiv_δ_comp, ht2]]
          change (x₀.map (𝟙 (0 : Fin 1))) = 𝟙 (x₀.obj 0)
          exact x₀.map_id 0
        have hδ1 : C.δ (1 : Fin 3) t = SSet.yonedaEquiv
            (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0 (SSet.yonedaEquiv.symm v₁)).val := by
          dsimp only [t]
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          have hnat := rightMappingSpaceStdSimplexEquiv_naturality x₀ x₀
            (SimplexCategory.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
          have hten : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
              (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) =
              (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
            change stdSimplex.map _ = stdSimplex.map _
            congr 1; ext i; fin_cases i <;> rfl
          rw [hten] at hnat
          rw [← hnat]
          change SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0
            (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)).val = _
          rw [e.δ_one_yonedaEquiv_symm]
        have hδ0 : C.δ (0 : Fin 3) t = SSet.yonedaEquiv
            (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0 (SSet.yonedaEquiv.symm v₂)).val := by
          dsimp only [t]
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          have hnat := rightMappingSpaceStdSimplexEquiv_naturality x₀ x₀
            (SimplexCategory.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
          have hten : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
              (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) =
              (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
            change stdSimplex.map _ = stdSimplex.map _
            congr 1; ext i; fin_cases i <;> rfl
          rw [hten] at hnat
          rw [← hnat]
          change SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0
            (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)).val = _
          rw [e.δ_zero_yonedaEquiv_symm]
        rw [hδ1, hδ0, hδ2, mul_one] at hcomp
        exact hcomp
    let mkRM (g : M) : (rightMappingSpace x₀ x₀) _⦋0⦌ :=
      SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv x₀ x₀ 0).symm
        ⟨SSet.yonedaEquiv.symm (constantWord g 1),
          by
            apply SSet.yonedaEquiv.injective
            apply word_injective 0
            funext i; exact Fin.elim0 i,
          by
            apply SSet.yonedaEquiv.injective
            apply word_injective 0
            funext i; exact Fin.elim0 i⟩)
    have hrm_mk (g : M) : rmPiZero (π₀.mk (mkRM g)) = g := by
      change word (SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x₀ x₀ 0
        (SSet.yonedaEquiv.symm (mkRM g))).val) 0 = g
      dsimp only [mkRM]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, word_constantWord]
    have hinj : Function.Injective (fun a : κ.out ↦ π₀.mk (mkRM (FreeMonoid.of a))) := by
      intro a b hab
      have h' := congrArg rmPiZero hab
      rw [hrm_mk, hrm_mk] at h'
      exact FreeMonoid.of_injective h'
    have hlt : HasCardinalLT κ.out κ := hπ₀.of_injective _ hinj
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] at hlt
    exact lt_irrefl κ hlt
  have hnotEss : ¬ IsEssentiallyKappaSmall C κ :=
    fun hess ↦ hnot1 (hasKappaSmallHomotopyInvariants_of_isEssentiallyKappaSmall hreg hess)
  exact ⟨hObj, hnot1, hnotEss⟩

/-! ### 4. Based vs unbased `π₁` discriminator on `B(S₃)` -/

/-- In `Z = nerve (SingleObj (Equiv.Perm (Fin 3)))`, the transpositions `g = (0 1)` and `h = (0 2)`
are conjugate via `k = (1 2)`, yet represent distinct elements of `SimplicialHomotopyGroup Z 1 x₀`. -/
example :
    let Z := nerve (SingleObj (Equiv.Perm (Fin 3)))
    let x₀ : Z _⦋0⦌ := nerveEquiv.symm (SingleObj.star (Equiv.Perm (Fin 3)))
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let k : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    k * g * k⁻¹ = h ∧
    SimplicialHomotopyGroup.mk (mkPtLoop x₀ g) ≠ SimplicialHomotopyGroup.mk (mkPtLoop x₀ h) := by
  let Z := nerve (SingleObj (Equiv.Perm (Fin 3)))
  let x₀ : Z _⦋0⦌ := nerveEquiv.symm (SingleObj.star (Equiv.Perm (Fin 3)))
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let k : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨by decide, fun heq ↦ ?_⟩
  have hr := congrArg (pi1Readout x₀) heq
  change word (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (constantWord g 1))) 0 =
    word (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (constantWord h 1))) 0 at hr
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, word_constantWord, word_constantWord] at hr
  exact absurd hr (by decide)

end EssentiallySmallHomotopyCardinalsExamples
