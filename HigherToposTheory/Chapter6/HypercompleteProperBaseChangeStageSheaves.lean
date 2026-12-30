module

public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import all HigherToposTheory.Chapter7.ExtensionSpaces
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Stage target spaces and extension sheaves for HTT Counterexample 6.5.4.2

This helper module builds the geometric building blocks used in
`HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample` for
[HTT Counterexample 6.5.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, printed p. 682):

1. For each `n : ℕ`, the affine `ℤ/2`-Kan complex `Z_n := affineF2 (∂Δ[n + 1])` has:
   - no extension of the canonical unit `∂Δ[n + 1] ⟶ Z_n` to `Δ[n + 1]`
     (`not_exists_extension_affineF2Unit_boundary`);
   - an extension of every map `∂Δ[k] ⟶ Z_n` to `Δ[k]` for `k ≤ n`
     (`exists_extension_affineF2_boundary`).
2. A pair homeomorphism `(Fin m → I, ∂(Fin m → I)) ≃ₜ (|Δ[m]|, |∂Δ[m]|)` transfers both
   properties to the realized target space `stageTarget n := |affineF2 (∂Δ[n + 1])|` and the
   boundary map `stageBoundaryMap n : ∂([0, 1]^{n + 1}) ⟶ stageTarget n`.
3. For each `n : ℕ`, the relative singular sheaf `stageSheaf n` on `ULift ([0, 1]^{n + 1})` has
   empty global sections and satisfies uniform box-filling in degree `k` on every open box
   `∏_{i < M} J_i × [0, 1]^{n + 1 - M}` with `M ≥ k + 1`.
-/

public section

open CategoryTheory Convexity Limits MorphismProperty Opposite SSet Set TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory unitInterval

universe u

namespace HigherToposTheory
namespace ProperBaseChangeCounterexample

noncomputable section

section SimplicialAndTargets

open scoped Simplicial

/-! ### Section 1: Affine `ℤ/2`-Kan complexes on simplex boundaries -/

/-- Augmentation homomorphism `(α →₀ ZMod 2) →+ ZMod 2` summing all coefficients. -/
private def finsuppAug {α : Type u} : (α →₀ ZMod 2) →+ ZMod 2 where
  toFun v := v.sum fun _ c ↦ c
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem finsuppAug_single {α : Type u} (a : α) (c : ZMod 2) :
    finsuppAug (Finsupp.single a c) = c := by
  simp [finsuppAug, Finsupp.sum_single_index]

private theorem finsuppAug_mapDomain {α β : Type u} (f : α → β) (v : α →₀ ZMod 2) :
    finsuppAug (Finsupp.mapDomain f v) = finsuppAug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single a c => rw [Finsupp.mapDomain_single, finsuppAug_single, finsuppAug_single]

/-- Reduced simplicial `ℤ/2`-vector space `ker(aug : freeF2 K → ℤ/2)`. -/
private def reducedF2 (K : SSet.{u}) : SSet.{u} where
  obj d := {v : K.obj d →₀ ZMod 2 // finsuppAug v = 0}
  map φ := TypeCat.ofHom fun v ↦
    ⟨Finsupp.mapDomain (K.map φ) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (𝟙 d)) v.1 = v.1
    rw [K.map_id]
    exact Finsupp.mapDomain_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (φ ≫ ψ)) v.1 =
      Finsupp.mapDomain (K.map ψ) (Finsupp.mapDomain (K.map φ) v.1)
    have hcomp : (K.map (φ ≫ ψ) : _ → _) = (K.map ψ : _ → _) ∘ (K.map φ : _ → _) :=
      funext fun x ↦ ConcreteCategory.congr_hom (K.map_comp φ ψ) x
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Affine `ℤ/2`-simplicial set `{v ∈ freeF2 K | aug v = 1}`. -/
def affineF2 (K : SSet.{u}) : SSet.{u} where
  obj d := {v : K.obj d →₀ ZMod 2 // finsuppAug v = 1}
  map φ := TypeCat.ofHom fun v ↦
    ⟨Finsupp.mapDomain (K.map φ) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (𝟙 d)) v.1 = v.1
    rw [K.map_id]
    exact Finsupp.mapDomain_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (φ ≫ ψ)) v.1 =
      Finsupp.mapDomain (K.map ψ) (Finsupp.mapDomain (K.map φ) v.1)
    have hcomp : (K.map (φ ≫ ψ) : _ → _) = (K.map ψ : _ → _) ∘ (K.map φ : _ → _) :=
      funext fun x ↦ ConcreteCategory.congr_hom (K.map_comp φ ψ) x
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Functoriality of `affineF2`. -/
def affineF2Map {K L : SSet.{u}} (f : K ⟶ L) : affineF2 K ⟶ affineF2 L where
  app d := TypeCat.ofHom fun v ↦
    ⟨Finsupp.mapDomain (f.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v.1) =
      Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v.1)
    have h1 : Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v.1) =
        Finsupp.mapDomain ((f.app d₂ : _ → _) ∘ (K.map φ : _ → _)) v.1 :=
      (Finsupp.mapDomain_comp (f := K.map φ) (g := f.app d₂)).symm
    have h2 : Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v.1) =
        Finsupp.mapDomain ((L.map φ : _ → _) ∘ (f.app d₁ : _ → _)) v.1 :=
      (Finsupp.mapDomain_comp (f := f.app d₁) (g := L.map φ)).symm
    rw [h1, h2]
    congr 1
    funext x
    exact ConcreteCategory.congr_hom (f.naturality φ) x

/-- Canonical unit `K ⟶ affineF2 K` sending a simplex `x` to `1 · x`. -/
def affineF2Unit (K : SSet.{u}) : K ⟶ affineF2 K where
  app _ := TypeCat.ofHom fun x ↦ ⟨Finsupp.single x 1, finsuppAug_single x 1⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext Finsupp.mapDomain_single.symm

private theorem yonedaEquiv_δ_comp_local {A : SSet.{u}} {n : ℕ} (j : Fin (n + 2))
    (g : (Δ[n + 1] : SSet.{u}) ⟶ A) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ g) = A.δ j (SSet.yonedaEquiv g) :=
  ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
    (SSet.yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})))

private theorem kanComplex_of_horn_filler {A : SSet.{u}}
    (h : ∀ (n : ℕ) (k : Fin (n + 2)) (f : (Λ[n + 1, k] : SSet.{u}) ⟶ A),
      ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ A, Λ[n + 1, k].ι ≫ g = f) :
    A.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n k faces compatible
  obtain ⟨g, hg⟩ := h n k compatible.desc
  refine ⟨g, fun j hj ↦ ?_⟩
  calc
    stdSimplex.δ j ≫ g = SSet.horn.ι k j hj ≫ (Λ[n + 1, k].ι ≫ g) := by simp
    _ = faces j hj := hg ▸ compatible.ι_desc j hj

private theorem kanComplex_reducedF2 (K : SSet.{u}) : (reducedF2 K).KanComplex := by
  let (d : SimplexCategoryᵒᵖ) : AddCommGroup ((reducedF2 K).obj d) :=
    inferInstanceAs (AddCommGroup (finsuppAug (α := K.obj d)).ker)
  exact SSet.kanComplex_of_map_add fun φ x y ↦ Subtype.ext
    (Finsupp.mapDomain_add (f := K.map φ) (v₁ := x.1) (v₂ := y.1))

/-- Translation isomorphism `affineF2 K ≅ reducedF2 K` given a basepoint `x₀ : K _⦋0⦌`. -/
private def affineF2IsoReducedF2 {K : SSet.{u}} (x₀ : K _⦋0⦌) :
    affineF2 K ≅ reducedF2 K where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun v ↦
        ⟨v.1 - Finsupp.single (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀) 1, by
          rw [map_sub, v.2, finsuppAug_single, sub_self]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
        change Finsupp.mapDomain (K.map φ) v.1 -
            Finsupp.single (K.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₀) 1 =
          Finsupp.mapDomain (K.map φ)
            (v.1 - Finsupp.single (K.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₀) 1)
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        congr 2
        have hcomp : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
            (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
          conv_lhs => rw [← φ.op_unop]
          rw [← op_comp]; congr 1
        have := ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const d₁.unop ⦋0⦌ 0).op φ)
          x₀
        rw [hcomp] at this
        exact this }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun v ↦
        ⟨v.1 + Finsupp.single (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀) 1, by
          rw [map_add, v.2, finsuppAug_single, zero_add]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
        change Finsupp.mapDomain (K.map φ) v.1 +
            Finsupp.single (K.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₀) 1 =
          Finsupp.mapDomain (K.map φ)
            (v.1 + Finsupp.single (K.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₀) 1)
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        congr 2
        have hcomp : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
            (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
          conv_lhs => rw [← φ.op_unop]
          rw [← op_comp]; congr 1
        have := ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const d₁.unop ⦋0⦌ 0).op φ)
          x₀
        rw [hcomp] at this
        exact this }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change (v.1 - _) + _ = v.1; abel)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change (v.1 + _) - _ = v.1; abel)

/-- Every `affineF2 K` with a basepoint is a Kan complex. -/
theorem kanComplex_affineF2_of_nonempty {K : SSet.{u}} (x₀ : K _⦋0⦌) :
    (affineF2 K).KanComplex := by
  have : (reducedF2 K).KanComplex := kanComplex_reducedF2 K
  let e := affineF2IsoReducedF2 x₀
  refine kanComplex_of_horn_filler fun n k f ↦ ?_
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (f ≫ e.hom)
  refine ⟨l ≫ e.inv, ?_⟩
  rw [← Category.assoc, ← hl, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem exists_extension_of_categoricalEquivalence_local
    {A B K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory]
    (i : A ⟶ B) [Mono i] {q : K ⟶ L} (hq : categoricalEquivalences q)
    (a : A ⟶ K) (b : B ⟶ L) (h : i ≫ b = a ≫ q) :
    ∃ c : B ⟶ K, i ≫ c = a := by
  obtain ⟨P, _, s, r, t, hsr, hst, _, ht⟩ := hq.exists_brownFactorization
  have sq : CommSq (a ≫ s) i t b := ⟨by rw [Category.assoc, hst, h]⟩
  obtain ⟨l⟩ := ((ht i (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ r, ?_⟩
  rw [← Category.assoc, l.fac_left, Category.assoc, hsr, Category.comp_id]

/-- **Non-extendability on `∂Δ[n + 1]`**: the canonical unit
`∂Δ[n + 1] ⟶ affineF2 (∂Δ[n + 1])` does not extend to `Δ[n + 1]`. -/
theorem not_exists_extension_affineF2Unit_boundary (n : ℕ) :
    ¬ ∃ h : (Δ[n + 1] : SSet.{0}) ⟶ affineF2 (∂Δ[n + 1] : SSet.{0}),
        (SSet.boundary (n + 1)).ι ≫ h = affineF2Unit (∂Δ[n + 1] : SSet.{0}) := by
  classical
  rintro ⟨h, hh⟩
  let B : SSet.{0} := (∂Δ[n + 1] : SSet.{0})
  let tau : (affineF2 B) _⦋n + 1⦌ := SSet.yonedaEquiv h
  let face0 : (Δ[n + 1] : SSet.{0}) _⦋n⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin (n + 2)))
  let c : B _⦋n⦌ → ZMod 2 := fun x ↦ if x.1 = face0 then 1 else 0
  -- Key combinatorial lemma: for any degenerate/boundary `(n+1)`-simplex `y` of `∂Δ[n+1]`,
  -- the number of faces `∂_j y` equal to `δ_0` is either `0` or `2`, hence `0` mod 2.
  have hsum_zero : ∀ y : B _⦋n + 1⦌, ∑ j : Fin (n + 2), c (B.δ j y) = 0 := by
    intro y
    let f : Fin (n + 2) →o Fin (n + 2) := (stdSimplex.objEquiv y.1).toOrderHom
    have hnot_surj : ¬ Function.Surjective f := by
      intro hsurj
      obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range y.1).1 y.2
      obtain ⟨i, hi⟩ := hsurj r
      exact hr ⟨i, hi⟩
    have hface_iff (j : Fin (n + 2)) :
        (B.δ j y).1 = face0 ↔ ∀ i : Fin (n + 1), f (j.succAbove i) = i.succ := by
      constructor
      · intro h i
        have h' := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom i) h
        exact h'
      · intro h
        apply stdSimplex.objEquiv.injective
        ext i
        exact congrArg Fin.val (h i)
    by_cases hex : ∃ j : Fin (n + 2), (B.δ j y).1 = face0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hf0 : ∀ i : Fin (n + 1), f (j₀.succAbove i) = i.succ := (hface_iff j₀).1 hj₀
      -- `f j₀` must lie in `{1, ..., n + 1}` because `f` is not surjective and already hits `{1,
      -- ..., n+1}`.
      have hfj0_ne0 : f j₀ ≠ 0 := by
        intro h0
        apply hnot_surj
        intro r
        refine Fin.cases ⟨j₀, h0⟩ (fun i ↦ ⟨j₀.succAbove i, hf0 i⟩) r
      -- Write `f j₀ = k.succ` for a unique `k : Fin (n + 1)`.
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), f j₀ = k.succ :=
        ⟨(f j₀).pred hfj0_ne0, (Fin.succ_pred _ hfj0_ne0).symm⟩
      -- The two positions with value `k.succ` are `j₀` and `j₀.succAbove k` (distinct!).
      let j₁ : Fin (n + 2) := j₀.succAbove k
      have hj_ne : j₀ ≠ j₁ := (Fin.succAbove_ne j₀ k).symm
      -- Show `(B.δ j y).1 = face0 ↔ j = j₀ ∨ j = j₁`.
      have huniq : ∀ j : Fin (n + 2), (B.δ j y).1 = face0 ↔ j = j₀ ∨ j = j₁ := by
        intro j
        rw [hface_iff]
        constructor
        · intro hj
          by_contra hne
          push Not at hne
          have hcard : (Finset.univ.filter (fun p : Fin (n + 2) ↦ f p = k.succ)).card = 2 := by
            have hset : Finset.univ.filter (fun p : Fin (n + 2) ↦ f p = k.succ) = {j₀, j₁} := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hp
                by_cases hp0 : p = j₀
                · exact Or.inl hp0
                · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp0
                  rw [hf0 i] at hp
                  exact Or.inr (congrArg j₀.succAbove (Fin.succ_injective _ hp))
              · rintro (rfl | rfl)
                · exact hk
                · exact hf0 k
            rw [hset, Finset.card_pair hj_ne]
          -- On the other hand, omitting `j ∉ {j₀, j₁}` leaves both `j₀` and `j₁` in `range
          -- j.succAbove`,
          -- contradicting injectivity of `i ↦ f (j.succAbove i) = i.succ`.
          obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hne.1.symm
          obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hne.2.symm
          have h1 : i₀.succ = k.succ := by rw [← hj i₀, hi₀, hk]
          have h2 : i₁.succ = k.succ := by rw [← hj i₁, hi₁, hf0 k]
          have hi_eq : i₀ = i₁ := Fin.succ_injective _ (h1.trans h2.symm)
          exact hj_ne (hi₀.symm.trans (congrArg j.succAbove hi_eq |>.trans hi₁))
        · rintro (rfl | rfl)
          · exact hf0
          · -- `f` is monotone, equals `k.succ` at both `j₀` and `j₁ = j₀.succAbove k`,
            -- so `j₀.1 ∈ {k.1, k.1 + 1}`, and deleting `j₁` leaves the exact same sequence `1, ...,
            -- n+1`.
            have hval_j0 : j₀.1 = k.1 ∨ j₀.1 = k.1 + 1 := by
              by_cases h1 : j₀.1 ≤ k.1
              · by_contra hne'
                have hlt_k : j₀.1 + 1 ≤ k.1 := by omega
                let mid : Fin (n + 1) := ⟨j₀.1, by omega⟩
                have hmid_eq : j₀.succAbove mid = mid.succ :=
                  Fin.succAbove_of_le_castSucc j₀ mid (by change j₀.1 ≤ j₀.1; omega)
                have hmid_lt : j₀ < j₀.succAbove mid := by
                  rw [hmid_eq]; change j₀.1 < j₀.1 + 1; omega
                have hm1 : f j₀ ≤ f (j₀.succAbove mid) := f.monotone (le_of_lt hmid_lt)
                rw [hk, hf0 mid] at hm1
                have hm1' : k.1 + 1 ≤ j₀.1 + 1 := hm1
                omega
              · by_contra hne'
                have hlt_j : k.1 + 2 ≤ j₀.1 := by omega
                let mid : Fin (n + 1) := ⟨k.1 + 1, by omega⟩
                have hmid_eq : j₀.succAbove mid = mid.castSucc :=
                  Fin.succAbove_of_castSucc_lt j₀ mid (by change k.1 + 1 < j₀.1; omega)
                have hmid_lt2 : j₀.succAbove mid < j₀ := by
                  rw [hmid_eq]; change k.1 + 1 < j₀.1; omega
                have hm1 : f (j₀.succAbove mid) ≤ f j₀ := f.monotone (le_of_lt hmid_lt2)
                rw [hk, hf0 mid] at hm1
                have hm1' : k.1 + 2 ≤ k.1 + 1 := hm1
                omega
            intro i
            rcases hval_j0 with hj0k | hj0k
            · have hj1_eq : j₁.1 = k.1 + 1 := by
                have h := Fin.succAbove_of_le_castSucc j₀ k (by change j₀.1 ≤ k.1; omega)
                change (j₀.succAbove k).1 = k.1 + 1
                rw [h]; simp
              by_cases hik : i = k
              · subst hik
                have h_eq : j₁.succAbove i = j₀ := by
                  have h := Fin.succAbove_of_castSucc_lt j₁ i (by change i.1 < j₁.1; omega)
                  rw [h]; exact Fin.ext (by simp [hj0k])
                rw [h_eq, hk]
              · have h_eq : j₁.succAbove i = j₀.succAbove i := by
                  by_cases hil : i.1 < k.1
                  · rw [Fin.succAbove_of_castSucc_lt j₁ i (by change i.1 < j₁.1; omega),
                      Fin.succAbove_of_castSucc_lt j₀ i (by change i.1 < j₀.1; omega)]
                  · have hig : k.1 + 1 ≤ i.1 := by
                      have : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
                      omega
                    rw [Fin.succAbove_of_le_castSucc j₁ i (by change j₁.1 ≤ i.1; omega),
                      Fin.succAbove_of_le_castSucc j₀ i (by change j₀.1 ≤ i.1; omega)]
                rw [h_eq, hf0 i]
            · have hj1_eq : j₁.1 = k.1 := by
                have h := Fin.succAbove_of_castSucc_lt j₀ k (by change k.1 < j₀.1; omega)
                change (j₀.succAbove k).1 = k.1
                rw [h]; simp
              by_cases hik : i = k
              · subst hik
                have h_eq : j₁.succAbove i = j₀ := by
                  have h := Fin.succAbove_of_le_castSucc j₁ i (by change j₁.1 ≤ i.1; omega)
                  rw [h]; exact Fin.ext (by simp [hj0k])
                rw [h_eq, hk]
              · have h_eq : j₁.succAbove i = j₀.succAbove i := by
                  by_cases hil : i.1 < k.1
                  · rw [Fin.succAbove_of_castSucc_lt j₁ i (by change i.1 < j₁.1; omega),
                      Fin.succAbove_of_castSucc_lt j₀ i (by change i.1 < j₀.1; omega)]
                  · have hig : k.1 + 1 ≤ i.1 := by
                      have : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
                      omega
                    rw [Fin.succAbove_of_le_castSucc j₁ i (by change j₁.1 ≤ i.1; omega),
                      Fin.succAbove_of_le_castSucc j₀ i (by change j₀.1 ≤ i.1; omega)]
                rw [h_eq, hf0 i]
      calc ∑ j : Fin (n + 2), c (B.δ j y)
          = ∑ j : Fin (n + 2), if j = j₀ ∨ j = j₁ then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [c, huniq j]
        _ = (1 : ZMod 2) + 1 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
            have hfset : Finset.univ.filter (fun j : Fin (n + 2) ↦ j = j₀ ∨ j = j₁) = {j₀, j₁} := by
              ext j; simp
            rw [hfset, Finset.card_pair hj_ne]; decide
        _ = 0 := by decide
    · push Not at hex
      exact Finset.sum_eq_zero fun j _ ↦ by simp [c, hex j]
  -- Evaluate `c` on `∑_j ∂_j tau` in two ways: `0` by `hsum_zero`, and `1` by `hh`.
  let evalC : (B _⦋n⦌ →₀ ZMod 2) →+ ZMod 2 := Finsupp.liftAddHom fun x ↦
    AddMonoidHom.mulRight (c x)
  have hLHS : ∑ j : Fin (n + 2), evalC ((affineF2 B).δ j tau).1 = 0 := by
    have hmap (j : Fin (n + 2)) (v : B _⦋n + 1⦌ →₀ ZMod 2) :
        evalC (Finsupp.mapDomain (B.δ j) v) = v.sum (fun y a ↦ a * c (B.δ j y)) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [Finsupp.mapDomain_add, map_add, hx, hy,
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      | single y a =>
        rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (zero_mul _)]
        simp [evalC]
    calc ∑ j : Fin (n + 2), evalC ((affineF2 B).δ j tau).1
        = ∑ j : Fin (n + 2), tau.1.sum (fun y a ↦ a * c (B.δ j y)) :=
          Finset.sum_congr rfl fun j _ ↦ hmap j tau.1
      _ = tau.1.sum (fun y a ↦ a * ∑ j : Fin (n + 2), c (B.δ j y)) := by
          simp only [Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_comm
      _ = 0 := by
          simp [Finsupp.sum, hsum_zero]
  have hRHS : ∑ j : Fin (n + 2), evalC ((affineF2 B).δ j tau).1 = 1 := by
    have hface (j : Fin (n + 2)) :
        ((affineF2 B).δ j tau).1 = Finsupp.single (SSet.yonedaEquiv (SSet.boundary.ι j)) 1 := by
      have h1 : SSet.yonedaEquiv (SSet.boundary.ι j ≫ affineF2Unit B) =
          (affineF2 B).δ j tau := by
        rw [← hh, ← Category.assoc, SSet.boundary.ι_ι, yonedaEquiv_δ_comp_local]
      rw [← h1]
      rfl
    have heval (j : Fin (n + 2)) :
        evalC ((affineF2 B).δ j tau).1 = if j = 0 then (1 : ZMod 2) else 0 := by
      rw [hface j]
      simp only [evalC, Finsupp.liftAddHom_apply_single, AddMonoidHom.mulRight_apply, one_mul, c]
      have hiff : (SSet.yonedaEquiv (SSet.boundary.ι j)).1 = face0 ↔ j = 0 := by
        constructor
        · intro heq
          have hι : (SSet.boundary.ι j ≫ (SSet.boundary (n + 1)).ι) = stdSimplex.δ 0 := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp]; exact heq
          rw [SSet.boundary.ι_ι] at hι
          by_contra hne
          have hj_pos : (0 : Fin (n + 1)).castSucc < j := by
            change 0 < j.1
            exact Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
          have h0_in : (0 : Fin (n + 2)) ∈ Set.range (SimplexCategory.δ j).toOrderHom := by
            refine ⟨0, ?_⟩
            change j.succAbove 0 = 0
            rw [Fin.succAbove_of_castSucc_lt j 0 hj_pos]; rfl
          have h0_not : (0 : Fin (n + 2)) ∉ Set.range (SimplexCategory.δ (0 : Fin (n +
            2))).toOrderHom := by
            rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
          have hδeq : SimplexCategory.δ j = SimplexCategory.δ (0 : Fin (n + 2)) := by
            have h1 := congrArg (fun φ ↦ stdSimplex.objEquiv (SSet.yonedaEquiv φ)) hι
            exact h1
          exact h0_not (hδeq ▸ h0_in)
        · rintro rfl
          change ((SSet.boundary (n + 1)).ι.app (op ⦋n⦌)) (SSet.yonedaEquiv (SSet.boundary.ι 0)) =
            face0
          rw [← SSet.yonedaEquiv_comp, SSet.boundary.ι_ι]
      by_cases hj : j = 0
      · subst hj
        simp [hiff]
      · simp [hj, mt hiff.1 hj]
    simp only [heval, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact zero_ne_one (hLHS.symm.trans hRHS)

/-- **Contractibility of `affineF2 (Δ[n + 1])`**: `affineF2 (Δ[n + 1])` has a simplicial
homotopy inverse to `Δ[0]`, hence every boundary `∂Δ[k] ⟶ affineF2 (Δ[n + 1])` extends. -/
private theorem exists_extension_affineF2_stdSimplex (n k : ℕ)
    (g : (∂Δ[k] : SSet.{0}) ⟶ affineF2 (Δ[n + 1] : SSet.{0})) :
    ∃ h : (Δ[k] : SSet.{0}) ⟶ affineF2 (Δ[n + 1] : SSet.{0}),
      (SSet.boundary k).ι ≫ h = g := by
  let X := affineF2 (Δ[n + 1] : SSet.{0})
  let : X.KanComplex := kanComplex_affineF2_of_nonempty (stdSimplex.obj₀Equiv.symm 0)
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let p : X ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from X
  let v0 : X _⦋0⦌ := (affineF2Unit (Δ[n + 1] : SSet.{0})).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)
  let s : (Δ[0] : SSet.{0}) ⟶ X := SSet.const v0
  -- Simplicial contraction of `Δ[n + 1]` onto vertex `0`.
  let hΔ : (Δ[n + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ (Δ[n + 1] : SSet.{0}) :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦ stdSimplex.objMk
        { toFun := fun i ↦
            if (stdSimplex.objEquiv p.2) i = 0 then 0 else (stdSimplex.objEquiv p.1) i
          monotone' := fun i j hij ↦ by
            have ht : (stdSimplex.objEquiv p.2) i ≤ (stdSimplex.objEquiv p.2) j :=
              (stdSimplex.objEquiv p.2).toOrderHom.monotone hij
            have hx : (stdSimplex.objEquiv p.1) i ≤ (stdSimplex.objEquiv p.1) j :=
              (stdSimplex.objEquiv p.1).toOrderHom.monotone hij
            dsimp only
            by_cases h1 : (stdSimplex.objEquiv p.2) i = 0
            · simp [h1]
            · by_cases h2 : (stdSimplex.objEquiv p.2) j = 0
              · exfalso
                exact h1 (le_antisymm (h2 ▸ ht) (Fin.zero_le _))
              · simp [h1, h2, hx] }
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        stdSimplex.objEquiv.injective (by ext i; rfl) }
  -- Induced homotopy `H : X ⊗ Δ[1] ⟶ X` from `p ≫ s` to `𝟙 X`.
  let H : X ⊗ (Δ[1] : SSet.{0}) ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun pt ↦
        ⟨Finsupp.mapDomain (fun α ↦ hΔ.app d (α, pt.2)) pt.1.1,
          by rw [finsuppAug_mapDomain, pt.1.2]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun pt ↦ Subtype.ext <| by
        change Finsupp.mapDomain (fun α ↦ hΔ.app d₂ (α, (Δ[1] : SSet.{0}).map φ pt.2))
            (Finsupp.mapDomain ((Δ[n + 1] : SSet.{0}).map φ) pt.1.1) =
          Finsupp.mapDomain ((Δ[n + 1] : SSet.{0}).map φ)
            (Finsupp.mapDomain (fun α ↦ hΔ.app d₁ (α, pt.2)) pt.1.1)
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl }
  have hmap_const : ∀ {α β : Type} (b : β) (v : α →₀ ZMod 2),
      Finsupp.mapDomain (fun _ : α ↦ b) v = Finsupp.single b (finsuppAug v) := by
    intro α β b v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapDomain_add, hx, hy, map_add, Finsupp.single_add]
    | single a c =>
      rw [Finsupp.mapDomain_single]
      simp [finsuppAug]
  have hH0 : SSet.ι₀ ≫ H = p ≫ s := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro v
    apply Subtype.ext
    have hconst : ∀ α : (Δ[n + 1] : SSet.{0}).obj d,
        hΔ.app d (α, (SSet.ι₀.app d v).2) =
          (Δ[n + 1] : SSet.{0}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            (stdSimplex.obj₀Equiv.symm 0) := by
      intro α; apply stdSimplex.objEquiv.injective; ext i; rfl
    have h1 : (fun α ↦ hΔ.app d (α, (SSet.ι₀.app d v).2)) =
        fun _ ↦ (Δ[n + 1] : SSet.{0}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0) := funext hconst
    change Finsupp.mapDomain (fun α ↦ hΔ.app d (α, (SSet.ι₀.app d v).2)) v.1 =
      Finsupp.mapDomain ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
        (Finsupp.single (stdSimplex.obj₀Equiv.symm 0) 1)
    rw [h1, hmap_const, Finsupp.mapDomain_single, v.2]
  have hH1 : SSet.ι₁ ≫ H = 𝟙 X := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro v
    apply Subtype.ext
    have hid : (fun α ↦ hΔ.app d (α, (SSet.ι₁.app d v).2)) = id := by
      funext α; apply stdSimplex.objEquiv.injective; ext i
      change (if (1 : Fin 2) = 0 then (0 : Fin (n + 2)) else (stdSimplex.objEquiv α) i).1 = _
      rfl
    change Finsupp.mapDomain (fun α ↦ hΔ.app d (α, (SSet.ι₁.app d v).2)) v.1 = v.1
    rw [hid, Finsupp.mapDomain_id]
  have hp_inv : HasSimplicialHomotopyInverse p :=
    ⟨s, ⟨simplicialHomotopyOfCylinder H hH0 hH1⟩,
      ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst (Δ[0] : SSet.{0}) Δ[1])
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have hp_cat : categoricalEquivalences p :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan p).2 hp_inv
  exact exists_extension_of_categoricalEquivalence_local (SSet.boundary k).ι hp_cat g
    (stdSimplex.isTerminalObj₀.from Δ[k]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **`(n - 1)`-connectedness of `affineF2 (∂Δ[n + 1])`**: for every `k ≤ n`, every map
`∂Δ[k] ⟶ affineF2 (∂Δ[n + 1])` extends to `Δ[k]`. -/
theorem exists_extension_affineF2_boundary (n : ℕ) {k : ℕ} (hk : k ≤ n)
    (g : (∂Δ[k] : SSet.{0}) ⟶ affineF2 (∂Δ[n + 1] : SSet.{0})) :
    ∃ h : (Δ[k] : SSet.{0}) ⟶ affineF2 (∂Δ[n + 1] : SSet.{0}),
      (SSet.boundary k).ι ≫ h = g := by
  let ι := (SSet.boundary (n + 1)).ι
  obtain ⟨h', hh'⟩ := exists_extension_affineF2_stdSimplex n k (g ≫ affineF2Map ι)
  -- Every `k`-simplex of `Δ[n + 1]` lies in `∂Δ[n + 1]` because `k + 1 < n + 2`.
  have hmem : ∀ α : (Δ[n + 1] : SSet.{0}) _⦋k⦌, α ∈ (∂Δ[n + 1] : SSet.Subcomplex _).obj (op ⦋k⦌) :=
    by
    intro α
    rw [SSet.mem_boundary_iff_notMem_range]
    by_contra hsurj
    push Not at hsurj
    have hcard := Fintype.card_le_of_surjective (stdSimplex.objEquiv α).toOrderHom hsurj
    simp at hcard
    omega
  let liftSimplex : (Δ[n + 1] : SSet.{0}) _⦋k⦌ → (∂Δ[n + 1] : SSet.{0}) _⦋k⦌ :=
    fun α ↦ ⟨α, hmem α⟩
  let tau' := SSet.yonedaEquiv h'
  let tau : (affineF2 (∂Δ[n + 1] : SSet.{0})) _⦋k⦌ :=
    ⟨Finsupp.mapDomain liftSimplex tau'.1, by rw [finsuppAug_mapDomain, tau'.2]⟩
  have htau_map : (affineF2Map ι).app (op ⦋k⦌) tau = tau' := by
    apply Subtype.ext
    change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain liftSimplex tau'.1) = tau'.1
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  refine ⟨SSet.yonedaEquiv.symm tau, ?_⟩
  have hmono : Mono (affineF2Map ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro u v huv
    apply Subtype.ext
    exact Finsupp.mapDomain_injective Subtype.val_injective (congrArg Subtype.val huv)
  apply (cancel_mono (affineF2Map ι)).1
  rw [Category.assoc]
  have heq : SSet.yonedaEquiv.symm tau ≫ affineF2Map ι = h' := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact htau_map
  rw [heq, hh']

/-! ### Section 2: Cube-to-simplex pair homeomorphism and realized target spaces -/

/-- The topological boundary of the unit `m`-cube `[0, 1]^m`. -/
def unitCubeBoundary (m : ℕ) : Set (Fin m → unitInterval) :=
  {x | ∃ i : Fin m, x i = 0 ∨ x i = 1}

/-- The unit `m`-cube embedded in `EuclideanSpace ℝ (Fin m)`. -/
private def cubePolytope (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)) ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

private theorem convex_cubePolytope (m : ℕ) : Convex ℝ (cubePolytope m) := by
  intro x hx y hy a b ha hb hab i _
  have h1 : x i ∈ Set.Icc (0 : ℝ) 1 := hx i trivial
  have h2 : y i ∈ Set.Icc (0 : ℝ) 1 := hy i trivial
  change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
  exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩

private theorem closed_cubePolytope (m : ℕ) : IsClosed (cubePolytope m) :=
  (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.homeomorph 2 _).continuous

private theorem compact_cubePolytope (m : ℕ) : IsCompact (cubePolytope m) := by
  have he : (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).symm ''
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) = cubePolytope m := by
    ext x
    simp only [Set.mem_image, cubePolytope, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨PiLp.homeomorph 2 _ x, hx, Homeomorph.symm_apply_apply _ x⟩
  rw [← he]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.homeomorph 2 _).symm.continuous

private theorem interior_cubePolytope (m : ℕ) :
    interior (cubePolytope m) =
      (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)) ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by
  rw [cubePolytope, ← (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x; simp [interior_Icc]

private theorem exists_cubeDiskChart (m : ℕ) :
    ∃ h : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m),
      h '' cubePolytope m = Metric.closedBall 0 1 ∧
      h '' frontier (cubePolytope m) = Metric.sphere 0 1 := by
  have hi : (interior (cubePolytope m)).Nonempty := by
    rw [interior_cubePolytope]
    exact ⟨WithLp.toLp 2 (fun _ : Fin m ↦ (1 / 2 : ℝ)), fun _ _ ↦ by
      change (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1; norm_num⟩
  obtain ⟨h, _, hDisk, hSphere⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_cubePolytope m) hi (compact_cubePolytope m).isBounded
  rw [(closed_cubePolytope m).closure_eq] at hDisk
  exact ⟨h, hDisk, hSphere⟩

private def cubeDiskChart (m : ℕ) : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m) :=
  (exists_cubeDiskChart m).choose

private def unitCubeToPolytope (m : ℕ) : (Fin m → unitInterval) ≃ₜ cubePolytope m where
  toFun x := ⟨WithLp.toLp 2 (fun i ↦ (x i : ℝ)), fun i _ ↦ (x i).2⟩
  invFun y i := ⟨y.1 i, y.2 i trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
  continuous_invFun := continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).subtype_mk _

private theorem mem_frontier_cubePolytope (m : ℕ) (x : Fin m → unitInterval) :
    (unitCubeToPolytope m x).1 ∈ frontier (cubePolytope m) ↔ x ∈ unitCubeBoundary m := by
  rw [← closure_sdiff_interior, (closed_cubePolytope m).closure_eq, interior_cubePolytope]
  simp only [Set.mem_sdiff, (unitCubeToPolytope m x).2, true_and, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Ioo, not_forall, unitCubeBoundary, Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ ?_
  have h0 : (0 : ℝ) ≤ (x i : ℝ) := (x i).2.1
  have h1 : (x i : ℝ) ≤ 1 := (x i).2.2
  change ¬ (0 < (x i : ℝ) ∧ (x i : ℝ) < 1) ↔ x i = 0 ∨ x i = 1
  constructor
  · intro h
    by_cases hx0 : (x i : ℝ) = 0
    · exact Or.inl (Subtype.ext hx0)
    · by_cases hx1 : (x i : ℝ) = 1
      · exact Or.inr (Subtype.ext hx1)
      · exact (h ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩).elim
  · rintro (h | h) ⟨ha, hb⟩
    · rw [h] at ha; exact lt_irrefl 0 ha
    · rw [h] at hb; exact lt_irrefl 1 hb

/-- Homeomorphism from the unit `m`-cube to the realized `m`-simplex `|Δ[m]|`. -/
def unitCubeSimplexHomeo (m : ℕ) : (Fin m → unitInterval) ≃ₜ toTop.obj (Δ[m] : SSet.{u}) :=
  (unitCubeToPolytope m).trans
    (((cubeDiskChart m).image (cubePolytope m)).trans
      ((Homeomorph.setCongr (exists_cubeDiskChart m).choose_spec.1).trans
        (Homeomorph.ulift.symm.trans (RealizedSimplex.diskHomeo.{u} m).symm)))

/-- Homeomorphism from the boundary of the unit `m`-cube to `|∂Δ[m]|`. -/
def unitCubeBoundarySimplexHomeo (m : ℕ) :
    unitCubeBoundary m ≃ₜ toTop.obj (∂Δ[m] : SSet.{u}) := by
  let f : unitCubeBoundary m → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun x ↦ ⟨cubeDiskChart m (unitCubeToPolytope m x.1).1, by
      rw [← (exists_cubeDiskChart m).choose_spec.2]
      exact ⟨(unitCubeToPolytope m x.1).1, (mem_frontier_cubePolytope m x.1).2 x.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply (unitCubeToPolytope m).injective
      exact Subtype.ext ((cubeDiskChart m).injective (congrArg Subtype.val hab))
    · intro y
      have hy : y.1 ∈ cubeDiskChart m '' frontier (cubePolytope m) :=
        (exists_cubeDiskChart m).choose_spec.2.symm ▸ y.2
      obtain ⟨z, hz, hzy⟩ := hy
      have hz' : z ∈ cubePolytope m := by
        have hc := frontier_subset_closure hz
        rwa [(closed_cubePolytope m).closure_eq] at hc
      let x := (unitCubeToPolytope m).symm ⟨z, hz'⟩
      have hx : (unitCubeToPolytope m x).1 = z :=
        congrArg Subtype.val ((unitCubeToPolytope m).apply_symm_apply ⟨z, hz'⟩)
      refine ⟨⟨x, (mem_frontier_cubePolytope m x).1 (hx.symm ▸ hz)⟩, Subtype.ext ?_⟩
      change cubeDiskChart m (unitCubeToPolytope m x).1 = y.1
      rw [hx, hzy]
  have hclosed : IsClosed (unitCubeBoundary m) := by
    have heq : unitCubeBoundary m = (unitCubeToPolytope m) ⁻¹'
        (Subtype.val ⁻¹' frontier (cubePolytope m)) := by
      ext x; exact (mem_frontier_cubePolytope m x).symm
    rw [heq]
    exact (isClosed_frontier.preimage continuous_subtype_val).preimage
      (unitCubeToPolytope m).continuous
  let : CompactSpace (unitCubeBoundary m) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let toSphere : unitCubeBoundary m ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
      (((cubeDiskChart m).continuous.comp
        (continuous_subtype_val.comp ((unitCubeToPolytope m).continuous.comp
          continuous_subtype_val))).subtype_mk _)
  exact toSphere.trans (Homeomorph.ulift.symm.trans (RealizedSimplex.sphereHomeo.{u} m).symm)

/-- The cube-to-simplex and boundary-to-boundary homeomorphisms intertwine the inclusions. -/
theorem unitCubeSimplexHomeo_boundary (m : ℕ) (x : unitCubeBoundary m) :
    unitCubeSimplexHomeo.{u} m x.1 =
      toTop.map (SSet.boundary.{u} m).ι (unitCubeBoundarySimplexHomeo.{u} m x) := by
  apply (RealizedSimplex.diskHomeo.{u} m).injective
  have hsq := congrArg (fun φ : toTop.obj (∂Δ[m] : SSet.{u}) ⟶ TopCat.disk.{u} m ↦
      φ (unitCubeBoundarySimplexHomeo.{u} m x))
    (RealizedSimplex.boundary_disk_square.{u} m)
  change (RealizedSimplex.diskHomeo.{u} m) (unitCubeSimplexHomeo.{u} m x.1) =
    (RealizedSimplex.diskHomeo.{u} m)
      (toTop.map (SSet.boundary.{u} m).ι (unitCubeBoundarySimplexHomeo.{u} m x))
  rw [show (RealizedSimplex.diskHomeo.{u} m)
      (toTop.map (SSet.boundary.{u} m).ι (unitCubeBoundarySimplexHomeo.{u} m x)) =
      TopCat.diskBoundaryInclusion m
        ((RealizedSimplex.sphereHomeo.{u} m) (unitCubeBoundarySimplexHomeo.{u} m x)) from hsq]
  apply ULift.ext; apply Subtype.ext
  have hL : (RealizedSimplex.diskHomeo.{u} m) (unitCubeSimplexHomeo.{u} m x.1) =
      ULift.up ⟨cubeDiskChart m (unitCubeToPolytope m x.1).1, by
        rw [← (exists_cubeDiskChart m).choose_spec.1]
        exact ⟨_, (unitCubeToPolytope m x.1).2, rfl⟩⟩ :=
    (RealizedSimplex.diskHomeo.{u} m).apply_symm_apply _
  have hR : (RealizedSimplex.sphereHomeo.{u} m) (unitCubeBoundarySimplexHomeo.{u} m x) =
      ULift.up ⟨cubeDiskChart m (unitCubeToPolytope m x.1).1, by
        rw [← (exists_cubeDiskChart m).choose_spec.2]
        exact ⟨_, (mem_frontier_cubePolytope m x.1).2 x.2, rfl⟩⟩ :=
    (RealizedSimplex.sphereHomeo.{u} m).apply_symm_apply _
  rw [hL, hR]
  rfl

/-- The realized target space `Z_n = |affineF2 (∂Δ[n + 1])|`. -/
abbrev stageTarget (n : ℕ) : Type :=
  toTop.obj (affineF2 (∂Δ[n + 1] : SSet.{0}))

/-- The continuous boundary map `f_n : ∂([0, 1]^{n + 1}) ⟶ Z_n`. -/
def stageBoundaryMap (n : ℕ) : C(unitCubeBoundary (n + 1), stageTarget n) :=
  (toTop.map (affineF2Unit (∂Δ[n + 1] : SSet.{0}))).hom.comp
    (unitCubeBoundarySimplexHomeo.{0} (n + 1) : C(_, _))

private def stageBoundary_nonempty_vertex (n : ℕ) : (∂Δ[n + 1] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, ?_⟩
    rintro ⟨i, hi⟩
    have : i = 0 := Fin.eq_zero i
    subst this
    change (0 : Fin (n + 2)) = 1 at hi
    exact Fin.zero_ne_one hi⟩

/-- **Topological non-extendability**: `stageBoundaryMap n : ∂([0, 1]^{n + 1}) ⟶ stageTarget n`
admits no continuous extension to `[0, 1]^{n + 1}`. -/
theorem not_exists_extension_stageBoundaryMap (n : ℕ) :
    ¬ ∃ f : C(Fin (n + 1) → unitInterval, stageTarget n),
        ∀ x : unitCubeBoundary (n + 1), f x.1 = stageBoundaryMap n x := by
  rintro ⟨f, hf⟩
  let K := affineF2 (∂Δ[n + 1] : SSet.{0})
  let : K.KanComplex := kanComplex_affineF2_of_nonempty (stageBoundary_nonempty_vertex n)
  let : (TopCat.toSSet.obj (toTop.obj K)).KanComplex := singularSet_kanComplex _
  let G : toTop.obj (Δ[n + 1] : SSet.{0}) ⟶ toTop.obj K :=
    TopCat.ofHom (f.comp ((unitCubeSimplexHomeo.{0} (n + 1)).symm : C(_, _)))
  have hG : toTop.map (SSet.boundary (n + 1)).ι ≫ G =
      toTop.map (affineF2Unit (∂Δ[n + 1] : SSet.{0})) := by
    apply TopCat.ext; intro y
    obtain ⟨x, rfl⟩ := (unitCubeBoundarySimplexHomeo.{0} (n + 1)).surjective y
    simp only [G, TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_ofHom]
    change f ((unitCubeSimplexHomeo.{0} (n + 1)).symm
      (toTop.map (SSet.boundary (n + 1)).ι (unitCubeBoundarySimplexHomeo.{0} (n + 1) x))) =
      stageBoundaryMap n x
    rw [← unitCubeSimplexHomeo_boundary (n + 1) x, Homeomorph.symm_apply_apply]
    exact hf x
  let η : K ⟶ TopCat.toSSet.obj (toTop.obj K) := sSetTopAdj.unit.app K
  let b : (Δ[n + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj (toTop.obj K) := (sSetTopAdj.homEquiv _ _) G
  have hb : (SSet.boundary (n + 1)).ι ≫ b = affineF2Unit _ ≫ η := by
    change (SSet.boundary (n + 1)).ι ≫ (sSetTopAdj.homEquiv _ _) G = _
    rw [← Adjunction.homEquiv_naturality_left, hG, Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality (affineF2Unit _)).symm
  have hη : categoricalEquivalences η :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan η).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan η).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
          (simplicialGeometricWeakEquivalences_unit K)))
  exact not_exists_extension_affineF2Unit_boundary n
    (exists_extension_of_categoricalEquivalence_local (SSet.boundary (n + 1)).ι hη
      (affineF2Unit _) b hb)

/-- **Topological `(n - 1)`-connectedness**: for `k ≤ n`, every continuous map
`g : |∂Δ[k]| ⟶ stageTarget n` extends continuously to `|Δ[k]|`. -/
theorem exists_continuous_extension_stageTarget (n : ℕ) {k : ℕ} (hk : k ≤ n)
    (g : C(toTop.obj (∂Δ[k] : SSet.{0}), stageTarget n)) :
    ∃ h : C(toTop.obj (Δ[k] : SSet.{0}), stageTarget n),
      ∀ x : toTop.obj (∂Δ[k] : SSet.{0}), h (toTop.map (SSet.boundary k).ι x) = g x := by
  let K := affineF2 (∂Δ[n + 1] : SSet.{0})
  let : K.KanComplex := kanComplex_affineF2_of_nonempty (stageBoundary_nonempty_vertex n)
  let : (TopCat.toSSet.obj (toTop.obj K)).KanComplex := singularSet_kanComplex _
  let η : K ⟶ TopCat.toSSet.obj (toTop.obj K) := sSetTopAdj.unit.app K
  have hη_inv : HasSimplicialHomotopyInverse η :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan η).1
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_unit K))
  obtain ⟨r, hηr, hrη⟩ := hη_inv
  have hr_cat : categoricalEquivalences r :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan r).2 ⟨η, hrη, hηr⟩
  let g' : (∂Δ[k] : SSet.{0}) ⟶ TopCat.toSSet.obj (toTop.obj K) :=
    (sSetTopAdj.homEquiv _ _) (TopCat.ofHom g)
  obtain ⟨b, hb⟩ := exists_extension_affineF2_boundary n hk (g' ≫ r)
  obtain ⟨c, hc⟩ := exists_extension_of_categoricalEquivalence_local (SSet.boundary k).ι hr_cat
    g' b hb
  refine ⟨((sSetTopAdj.homEquiv (Δ[k] : SSet.{0}) (toTop.obj K)).symm c).hom, fun x ↦ ?_⟩
  have htop : toTop.map (SSet.boundary k).ι ≫ (sSetTopAdj.homEquiv _ _).symm c =
      TopCat.ofHom g := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hc, Equiv.symm_apply_apply]
  exact congrArg (fun φ : toTop.obj (∂Δ[k] : SSet.{0}) ⟶ toTop.obj K ↦ φ x) htop

/-- Cube-boundary version of `(n - 1)`-connectedness of `stageTarget n`: for `k ≤ n`, every
continuous map `∂([0, 1]^k) ⟶ stageTarget n` extends continuously to `[0, 1]^k`. -/
theorem exists_continuous_extension_cube_stageTarget (n : ℕ) {k : ℕ} (hk : k ≤ n)
    (g : C(unitCubeBoundary k, stageTarget n)) :
    ∃ h : C(Fin k → unitInterval, stageTarget n),
      ∀ x : unitCubeBoundary k, h x.1 = g x := by
  obtain ⟨h', hh'⟩ := exists_continuous_extension_stageTarget n hk
    (g.comp ((unitCubeBoundarySimplexHomeo.{0} k).symm : C(_, _)))
  refine ⟨h'.comp (unitCubeSimplexHomeo.{0} k : C(_, _)), fun x ↦ ?_⟩
  change h' (unitCubeSimplexHomeo.{0} k x.1) = g x
  rw [unitCubeSimplexHomeo_boundary k x, hh']
  exact congrArg g ((unitCubeBoundarySimplexHomeo.{0} k).symm_apply_apply x)

end SimplicialAndTargets

/-! ### Section 3: Stage extension sheaves and uniform box fillers -/

/-- Canonical open intervals in `[0, 1]` forming a neighborhood basis of every point:
`[0, b)`, `(a, 1]`, or `(a, b)` with `0 < a < b < 1`. -/
inductive BasicUnitInterval where
  | left (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1)
  | right (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
  | mid (a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)

/-- The underlying open subset of `[0, 1]` represented by a `BasicUnitInterval`. -/
@[expose] def BasicUnitInterval.set : BasicUnitInterval → Set unitInterval
  | .left b _ _ => {t : unitInterval | (t : ℝ) < b}
  | .right a _ _ => {t : unitInterval | a < (t : ℝ)}
  | .mid a b _ _ _ => {t : unitInterval | a < (t : ℝ) ∧ (t : ℝ) < b}

theorem BasicUnitInterval.isOpen (J : BasicUnitInterval) : IsOpen J.set := by
  cases J with
  | left b _ _ => exact isOpen_lt continuous_subtype_val continuous_const
  | right a _ _ => exact isOpen_lt continuous_const continuous_subtype_val
  | mid a b _ _ _ =>
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)

private theorem BasicUnitInterval.mem_paracompactOpenBasis (J : BasicUnitInterval) :
    J.set ∈ paracompactOpenBasis unitInterval := by
  refine ⟨J.isOpen, ?_⟩
  cases J with
  | left b hb0 hb1 =>
    refine ⟨fun r : ℕ ↦ {t : unitInterval | (t : ℝ) ≤ b - 1 / (r + 1 : ℝ)},
      fun r ↦ isClosed_le continuous_subtype_val continuous_const, ?_⟩
    ext t
    simp only [BasicUnitInterval.set, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro ht
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      exact ⟨r, by linarith⟩
    · rintro ⟨r, hr⟩
      have hpos : (0 : ℝ) < 1 / (r + 1 : ℝ) := by positivity
      linarith
  | right a ha0 ha1 =>
    refine ⟨fun r : ℕ ↦ {t : unitInterval | a + 1 / (r + 1 : ℝ) ≤ (t : ℝ)},
      fun r ↦ isClosed_le continuous_const continuous_subtype_val, ?_⟩
    ext t
    simp only [BasicUnitInterval.set, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro ht
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      exact ⟨r, by linarith⟩
    · rintro ⟨r, hr⟩
      have hpos : (0 : ℝ) < 1 / (r + 1 : ℝ) := by positivity
      linarith
  | mid a b ha0 hab hb1 =>
    refine ⟨fun r : ℕ ↦
        {t : unitInterval | a + 1 / (r + 1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ b - 1 / (r + 1 : ℝ)},
      fun r ↦ (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const), ?_⟩
    ext t
    simp only [BasicUnitInterval.set, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
      exact ⟨r, by linarith [lt_of_lt_of_le hr (min_le_left _ _)],
        by linarith [lt_of_lt_of_le hr (min_le_right _ _)]⟩
    · rintro ⟨r, ha, hb⟩
      have hpos : (0 : ℝ) < 1 / (r + 1 : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩

/-- Every open neighborhood of a point `t ∈ [0, 1]` contains a `BasicUnitInterval` around `t`. -/
theorem exists_basicUnitInterval_subset {W : Set unitInterval} (hW : IsOpen W)
    {t : unitInterval} (ht : t ∈ W) :
    ∃ J : BasicUnitInterval, t ∈ J.set ∧ J.set ⊆ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW t ht
  by_cases h0 : (t : ℝ) = 0
  · let b : ℝ := min (ε / 2) (1 / 2)
    have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
    have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨.left b hb0 hb1, ?_, fun s hs ↦ hball ?_⟩
    · change (t : ℝ) < b; rw [h0]; exact hb0
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h0, sub_zero, abs_of_nonneg s.2.1]
      exact lt_of_lt_of_le hs ((min_le_left _ _).trans (by linarith))
  · by_cases h1 : (t : ℝ) = 1
    · let a : ℝ := max (1 - ε / 2) (1 / 2)
      have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have ha1 : a < 1 := max_lt (by linarith) (by norm_num)
      refine ⟨.right a ha0 ha1, ?_, fun s hs ↦ hball ?_⟩
      · change a < (t : ℝ); rw [h1]; exact ha1
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h1, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr s.2.2)]
        have : 1 - ε / 2 < (s : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs
        linarith
    · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
      let δ : ℝ := min (ε / 2) (min ((t : ℝ) / 2) ((1 - (t : ℝ)) / 2))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hδ1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ2 : δ ≤ (t : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ (1 - (t : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨.mid ((t : ℝ) - δ) ((t : ℝ) + δ) (by linarith) (by linarith) (by linarith),
        ⟨by linarith, by linarith⟩, fun s hs ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Open product box `∏_{i < M} J_i × [0, 1]^{n + 1 - M}` in `[0, 1]^{n + 1}`. -/
def cubeOpenBox {n M : ℕ} (hM : M ≤ n + 1) (J : Fin M → BasicUnitInterval) :
    Opens (Fin (n + 1) → unitInterval) :=
  ⟨{x | ∀ i : Fin M, x (Fin.castLE hM i) ∈ (J i).set}, by
    have heq : {x : Fin (n + 1) → unitInterval | ∀ i : Fin M, x (Fin.castLE hM i) ∈ (J i).set} =
        ⋂ i : Fin M, (fun x : Fin (n + 1) → unitInterval ↦ x (Fin.castLE hM i)) ⁻¹' (J i).set := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ (J i).isOpen.preimage (continuous_apply (Fin.castLE hM
      i))⟩

/-- The universe-lifted open box in `ULift.{u + 1} (ULift.{u, 0} ([0, 1]^{n + 1}))`. -/
def liftedCubeOpenBox {n M : ℕ} (hM : M ≤ n + 1) (J : Fin M → BasicUnitInterval) :
    Opens (ULift.{u + 1} (ULift.{u, 0} (Fin (n + 1) → unitInterval))) :=
  Homeomorph.ulift.symm.opensCongr (Homeomorph.ulift.symm.opensCongr (cubeOpenBox hM J))

/-- Membership characterization for `liftedCubeOpenBox`. -/
theorem mem_liftedCubeOpenBox_iff {n M : ℕ} (hM : M ≤ n + 1) (J : Fin M → BasicUnitInterval)
    (x : ULift.{u + 1} (ULift.{u, 0} (Fin (n + 1) → unitInterval))) :
    x ∈ liftedCubeOpenBox.{u} hM J ↔ ∀ i : Fin M, x.down.down (Fin.castLE hM i) ∈ (J i).set :=
  Iff.rfl

private theorem mem_liftedParacompactOpens_liftedCubeOpenBox {n M : ℕ} (hM : M ≤ n + 1)
    (J : Fin M → BasicUnitInterval) :
    liftedCubeOpenBox.{u} hM J ∈
      liftedParacompactOpens (TopCat.of (ULift.{u, 0} (Fin (n + 1) → unitInterval))) := by
  change (Homeomorph.ulift.opensCongr (liftedCubeOpenBox.{u} hM J) :
    Opens (ULift.{u, 0} (Fin (n + 1) → unitInterval))).carrier ∈ paracompactOpenBasis _
  have heq : (Homeomorph.ulift.opensCongr (liftedCubeOpenBox.{u} hM J) :
      Opens (ULift.{u, 0} (Fin (n + 1) → unitInterval))).carrier =
      ⋂ i ∈ (Finset.univ : Finset (Fin M)),
        (fun x : ULift.{u, 0} (Fin (n + 1) → unitInterval) ↦
          x.down (Fin.castLE hM i)) ⁻¹' (J i).set := by
    ext x
    simp [liftedCubeOpenBox, cubeOpenBox, Homeomorph.ulift]
  rw [heq]
  refine biInter_finset_mem_paracompactOpenBasis Finset.univ _ fun i _ ↦ ?_
  obtain ⟨hOpen, K, hClosed, hUnion⟩ := (J i).mem_paracompactOpenBasis
  let proj : ULift.{u, 0} (Fin (n + 1) → unitInterval) → unitInterval :=
    fun x ↦ x.down (Fin.castLE hM i)
  have hproj : Continuous proj := (continuous_apply _).comp continuous_uliftDown
  exact ⟨hOpen.preimage hproj, fun r ↦ proj ⁻¹' K r,
    fun r ↦ (hClosed r).preimage hproj, by rw [hUnion, Set.preimage_iUnion]⟩

section StageSheafDef

open scoped Simplicial

/-- The space of extensions over `ULift.{u, 0} ([0, 1]^{n + 1})` of `stageBoundaryMap n`. -/
private abbrev stageExtensionOver (n : ℕ) :
    Over (TopCat.of (ULift.{u, 0} (Fin (n + 1) → unitInterval))) :=
  extensionOver.{u, 0}
    (X := TopCat.of (ULift.{u, 0} (Fin (n + 1) → unitInterval)))
    (Homeomorph.ulift ⁻¹' unitCubeBoundary (n + 1))
    ((stageBoundaryMap n).comp
      ⟨fun x ↦ ⟨x.1.down, x.2⟩,
        (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _⟩)

/-- The `n`-th stage sheaf `E_n ∈ Shv(ULift ([0, 1]^{n + 1}))` of relative singular sections of
`stageExtensionOver n`. -/
def stageSheaf (n : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} (ULift.{u, 0} (Fin (n + 1) → unitInterval)))
      spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  relativeSingularSheaf (stageExtensionOver.{u} n)

/-- **Empty global sections**: `stageSheaf n` has no global sections over `[0, 1]^{n + 1}`. -/
theorem isEmpty_stageSheaf_globalSections (n : ℕ) :
    IsEmpty ((sheafSections (stageSheaf.{u} n) ⊤) _⦋0⦌) := by
  dsimp only [stageSheaf]
  rw [← not_nonempty_iff, nonempty_sheafSections_top_iff]
  rintro ⟨s, hs⟩
  let f : C(Fin (n + 1) → unitInterval, stageTarget n) :=
    ⟨fun x ↦ (s (ULift.up x)).1.2,
      continuous_snd.comp (continuous_subtype_val.comp (s.continuous.comp continuous_uliftUp))⟩
  refine not_exists_extension_stageBoundaryMap n ⟨f, fun x ↦ ?_⟩
  have hx : (s (ULift.up x.1)).1.1 = ULift.up x.1 := hs (ULift.up x.1)
  have hmem : (s (ULift.up x.1)).1.1 ∈ Homeomorph.ulift ⁻¹' unitCubeBoundary (n + 1) := by
    rw [hx]; exact x.2
  have h2 := (s (ULift.up x.1)).2 hmem
  change (s (ULift.up x.1)).1.2 = stageBoundaryMap n x
  rw [h2]
  exact congrArg (stageBoundaryMap n) (Subtype.ext (congrArg ULift.down hx))

end StageSheafDef

/-! #### Explicit retractions for uniform box fillers -/

/-- Recursive maximum of `m` real numbers and `0`, avoiding `Finset`/`OrderBot` boilerplate. -/
private def finMax : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, f => max (f 0) (finMax m fun i ↦ f i.succ)

private theorem finMax_nonneg : ∀ (m : ℕ) (f : Fin m → ℝ), 0 ≤ finMax m f
  | 0, _ => le_rfl
  | m + 1, _ => le_trans (finMax_nonneg m _) (le_max_right _ _)

private theorem le_finMax : ∀ {m : ℕ} (f : Fin m → ℝ) (i : Fin m), f i ≤ finMax m f
  | 0, _, i => i.elim0
  | m + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact le_max_left _ _
    · intro j
      exact (le_finMax (fun k ↦ f k.succ) j).trans (le_max_right _ _)

private theorem finMax_le : ∀ {m : ℕ} {f : Fin m → ℝ} {c : ℝ},
    0 ≤ c → (∀ i, f i ≤ c) → finMax m f ≤ c
  | 0, _, _, hc, _ => hc
  | _ + 1, _, _, hc, h => max_le (h 0) (finMax_le hc fun i ↦ h i.succ)

private theorem exists_eq_finMax : ∀ {m : ℕ} {f : Fin m → ℝ},
    0 < finMax m f → ∃ i : Fin m, f i = finMax m f
  | 0, _, h => (lt_irrefl 0 h).elim
  | m + 1, f, h => by
    rcases le_total (f 0) (finMax m fun i ↦ f i.succ) with hle | hle
    · have hmax : max (f 0) (finMax m fun i ↦ f i.succ) = finMax m fun i ↦ f i.succ :=
        max_eq_right hle
      rw [finMax, hmax] at h ⊢
      obtain ⟨j, hj⟩ := exists_eq_finMax h
      exact ⟨j.succ, hj⟩
    · have hmax : max (f 0) (finMax m fun i ↦ f i.succ) = f 0 := max_eq_left hle
      exact ⟨0, by rw [finMax, hmax]⟩

private theorem continuous_finMax {α : Type*} [TopologicalSpace α] :
    ∀ {m : ℕ} {f : α → Fin m → ℝ},
      (∀ i, Continuous fun z ↦ f z i) → Continuous fun z ↦ finMax m (f z)
  | 0, _, _ => continuous_const
  | _ + 1, _, hf => (hf 0).max (continuous_finMax fun i ↦ hf i.succ)

/-- Gluing two continuous maps defined on two closed subsets covering a space. -/
private theorem continuous_of_closed_cover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (f : α → β) (hfA : Continuous fun x : A ↦ f x.1) (hfB : Continuous fun x : B ↦ f x.1) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have heq : f ⁻¹' C = (Subtype.val '' ((fun x : A ↦ f x.1) ⁻¹' C)) ∪
      (Subtype.val '' ((fun x : B ↦ f x.1) ⁻¹' C)) := by
    ext x
    simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · intro hx
      rcases hAB x with hxA | hxB
      · exact Or.inl ⟨hxA, hx⟩
      · exact Or.inr ⟨hxB, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  rw [heq]
  exact (hA.isClosedMap_subtype_val _ (hC.preimage hfA)).union
    (hB.isClosedMap_subtype_val _ (hC.preimage hfB))

private theorem isClosed_unitCubeBoundary (m : ℕ) : IsClosed (unitCubeBoundary m) := by
  have heq : unitCubeBoundary m =
      ⋃ i : Fin m, ((fun x : Fin m → unitInterval ↦ x i) ⁻¹' {0}) ∪
        ((fun x : Fin m → unitInterval ↦ x i) ⁻¹' {1}) := by
    ext x; simp [unitCubeBoundary]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply i))

/-- Helper: boundary-gauge for a single coordinate in `[0, 1]`. -/
private theorem two_abs_sub_half_le_one (t : unitInterval) : 2 * |(t : ℝ) - 1 / 2| ≤ 1 := by
  rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
  gcongr
  rw [abs_le]
  exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private theorem two_abs_sub_half_eq_one_iff (t : unitInterval) :
    2 * |(t : ℝ) - 1 / 2| = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have habs : |(t : ℝ) - 1 / 2| = 1 / 2 := by linarith
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
    · right; apply Subtype.ext; change (t : ℝ) = 1; linarith
    · left; apply Subtype.ext; change (t : ℝ) = 0; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- **Case 2 uniform box filler**: if some coordinate `i₀ < M` has `J i₀` equal to `[0, b)` or
`(a, 1]`, then `V × [0, 1]^k` retracts explicitly onto `(V ∩ ∂) × [0, 1]^k ∪ V × ∂([0, 1]^k)`
for EVERY `k : ℕ` (no dimension restriction needed!). -/
private theorem exists_cube_box_filler_edge {n M k : ℕ} (hM : M ≤ n + 1)
    (J : Fin M → BasicUnitInterval)
    (hedge : ∃ i₀ : Fin M, match J i₀ with | .mid _ _ _ _ _ => False | _ => True)
    (g : C(cubeOpenBox hM J × unitCubeBoundary k, stageTarget n))
    (hg : ∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
      g (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) :
    ∃ h : C(cubeOpenBox hM J × (Fin k → unitInterval), stageTarget n),
      (∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k), h (x, y.1) = g (x, y)) ∧
      (∀ (x : cubeOpenBox hM J) (y : Fin k → unitInterval) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
        h (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) := by
  classical
  let V := cubeOpenBox hM J
  -- Coordinate gauge in `[0, 1]` on `V`.
  let coordGauge (j : Fin (n + 1)) (t : unitInterval) : ℝ :=
    if hj : j.1 < M then
      match J ⟨j.1, hj⟩ with
      | .left b _ _ => (b - (t : ℝ)) / b
      | .right a _ _ => ((t : ℝ) - a) / (1 - a)
      | .mid _ _ _ _ _ => 0
    else
      2 * |(t : ℝ) - 1 / 2|
  have hcg_cont (j : Fin (n + 1)) : Continuous fun t : unitInterval ↦ coordGauge j t := by
    dsimp only [coordGauge]
    split_ifs with hj
    · cases hJi : J ⟨j.1, hj⟩ with
      | left b _ _ => exact (continuous_const.sub continuous_subtype_val).div_const b
      | right a _ _ => exact (continuous_subtype_val.sub continuous_const).div_const (1 - a)
      | mid _ _ _ _ _ => exact continuous_const
    · exact continuous_const.mul (continuous_subtype_val.sub continuous_const).abs
  have hcg_le_one (x : V) (j : Fin (n + 1)) : coordGauge j (x.1 j) ≤ 1 := by
    dsimp only [coordGauge]
    split_ifs with hj
    · have hxmem : x.1 j ∈ (J ⟨j.1, hj⟩).set := x.2 ⟨j.1, hj⟩
      cases hJi : J ⟨j.1, hj⟩ with
      | left b hb0 hb1 =>
        rw [div_le_one hb0]; linarith [(x.1 j).2.1]
      | right a ha0 ha1 =>
        rw [div_le_one (by linarith)]; linarith [(x.1 j).2.2]
      | mid _ _ _ _ _ => norm_num
    · exact two_abs_sub_half_le_one (x.1 j)
  -- Radial scaling factor `m(x, y) ∈ (0, 1]`.
  let rad (p : V × (Fin k → unitInterval)) : ℝ :=
    max (finMax (n + 1) fun j ↦ coordGauge j (p.1.1 j))
      (finMax k fun l ↦ 2 * |(p.2 l : ℝ) - 1 / 2|)
  have hrad_cont : Continuous rad :=
    (continuous_finMax fun j ↦ (hcg_cont j).comp
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))).max
      (continuous_finMax fun l ↦ continuous_const.mul
        ((continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd)).sub
          continuous_const).abs)
  have hrad_pos (p : V × (Fin k → unitInterval)) : 0 < rad p := by
    obtain ⟨i₀, hi₀⟩ := hedge
    have hxmem : p.1.1 (Fin.castLE hM i₀) ∈ (J i₀).set := p.1.2 i₀
    have hcg_pos : 0 < coordGauge (Fin.castLE hM i₀) (p.1.1 (Fin.castLE hM i₀)) := by
      dsimp only [coordGauge]
      simp only [Fin.val_castLE, i₀.2, ↓reduceDIte]
      change 0 < match J i₀ with
        | .left b _ _ => (b - (p.1.1 (Fin.castLE hM i₀) : ℝ)) / b
        | .right a _ _ => ((p.1.1 (Fin.castLE hM i₀) : ℝ) - a) / (1 - a)
        | .mid _ _ _ _ _ => 0
      cases hJi : J i₀ with
      | left b hb0 _ =>
        rw [hJi] at hxmem
        exact div_pos (sub_pos.mpr hxmem) hb0
      | right a _ ha1 =>
        rw [hJi] at hxmem
        exact div_pos (sub_pos.mpr hxmem) (by linarith)
      | mid _ _ _ _ _ =>
        rw [hJi] at hi₀; exact hi₀.elim
    exact lt_of_lt_of_le hcg_pos
      ((le_finMax (fun j ↦ coordGauge j (p.1.1 j)) (Fin.castLE hM i₀)).trans (le_max_left _ _))
  have hrad_le_one (p : V × (Fin k → unitInterval)) : rad p ≤ 1 :=
    max_le (finMax_le zero_le_one fun j ↦ hcg_le_one p.1 j)
      (finMax_le zero_le_one fun l ↦ two_abs_sub_half_le_one (p.2 l))
  have hrad_eq_one_of_x (p : V × (Fin k → unitInterval)) (hx : p.1.1 ∈ unitCubeBoundary (n + 1)) :
      rad p = 1 := by
    apply le_antisymm (hrad_le_one p)
    obtain ⟨j, hj01⟩ := hx
    refine le_trans ?_ ((le_finMax _ j).trans (le_max_left _ _))
    dsimp only [coordGauge]
    split_ifs with hj
    · have hxmem : p.1.1 j ∈ (J ⟨j.1, hj⟩).set := p.1.2 ⟨j.1, hj⟩
      cases hJi : J ⟨j.1, hj⟩ with
      | left b hb0 hb1 =>
        rw [hJi] at hxmem
        rcases hj01 with h0 | h1
        · rw [h0]; change 1 ≤ (b - 0) / b; rw [sub_zero, div_self (ne_of_gt hb0)]
        · rw [h1] at hxmem; change (1 : ℝ) < b at hxmem; linarith
      | right a ha0 ha1 =>
        rw [hJi] at hxmem
        rcases hj01 with h0 | h1
        · rw [h0] at hxmem; change a < (0 : ℝ) at hxmem; linarith
        · rw [h1]; change 1 ≤ (1 - a) / (1 - a); rw [div_self (by linarith)]
      | mid a b ha0 _ hb1 =>
        rw [hJi] at hxmem
        rcases hj01 with h0 | h1
        · rw [h0] at hxmem; change a < (0 : ℝ) ∧ _ at hxmem; linarith
        · rw [h1] at hxmem; change _ ∧ (1 : ℝ) < b at hxmem; linarith
    · rw [(two_abs_sub_half_eq_one_iff (p.1.1 j)).2 hj01]
  have hrad_eq_one_of_y (p : V × (Fin k → unitInterval)) (hy : p.2 ∈ unitCubeBoundary k) :
      rad p = 1 := by
    apply le_antisymm (hrad_le_one p)
    obtain ⟨l, hl01⟩ := hy
    refine le_trans ?_ ((le_finMax (fun l' ↦ 2 * |(p.2 l' : ℝ) - 1 / 2|) l).trans (le_max_right _
      _))
    rw [(two_abs_sub_half_eq_one_iff (p.2 l)).2 hl01]
  -- Explicit continuous retraction `R(p) = (Rx p, Ry p) : V × [0, 1]^k → V × [0, 1]^k`.
  let Rx_coord (p : V × (Fin k → unitInterval)) (j : Fin (n + 1)) : ℝ :=
    if hj : j.1 < M then
      match J ⟨j.1, hj⟩ with
      | .left b _ _ => b - (b - (p.1.1 j : ℝ)) / rad p
      | .right a _ _ => a + ((p.1.1 j : ℝ) - a) / rad p
      | .mid _ _ _ _ _ => (p.1.1 j : ℝ)
    else
      1 / 2 + ((p.1.1 j : ℝ) - 1 / 2) / rad p
  have hRx_mem_I (p : V × (Fin k → unitInterval)) (j : Fin (n + 1)) :
      Rx_coord p j ∈ Set.Icc (0 : ℝ) 1 := by
    have hm_pos : 0 < rad p := hrad_pos p
    have hm_le : rad p ≤ 1 := hrad_le_one p
    have hcg_le : coordGauge j (p.1.1 j) ≤ rad p :=
      (le_finMax (fun j' ↦ coordGauge j' (p.1.1 j')) j).trans (le_max_left _ _)
    dsimp only [Rx_coord, coordGauge] at hcg_le ⊢
    split_ifs with hj
    · have hxmem : p.1.1 j ∈ (J ⟨j.1, hj⟩).set := p.1.2 ⟨j.1, hj⟩
      simp only [hj, ↓reduceDIte] at hcg_le
      cases hJi : J ⟨j.1, hj⟩ with
      | left b hb0 hb1 =>
        rw [hJi] at hxmem hcg_le
        have hlt : (p.1.1 j : ℝ) < b := hxmem
        have h1 : (b - (p.1.1 j : ℝ)) / rad p ≤ b := by
          rw [div_le_iff₀ hm_pos]
          have := (div_le_iff₀ hb0).1 hcg_le
          linarith
        have h2 : 0 ≤ (b - (p.1.1 j : ℝ)) / rad p := div_nonneg (by linarith) (le_of_lt hm_pos)
        exact ⟨by linarith, by linarith⟩
      | right a ha0 ha1 =>
        rw [hJi] at hxmem hcg_le
        have hlt : a < (p.1.1 j : ℝ) := hxmem
        have h1 : ((p.1.1 j : ℝ) - a) / rad p ≤ 1 - a := by
          rw [div_le_iff₀ hm_pos]
          have := (div_le_iff₀ (show 0 < 1 - a by linarith)).1 hcg_le
          linarith
        have h2 : 0 ≤ ((p.1.1 j : ℝ) - a) / rad p := div_nonneg (by linarith) (le_of_lt hm_pos)
        exact ⟨by linarith, by linarith⟩
      | mid _ _ _ _ _ => exact (p.1.1 j).2
    · simp only [hj, ↓reduceDIte] at hcg_le
      have habs : |((p.1.1 j : ℝ) - 1 / 2) / rad p| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]; linarith
      rw [abs_le] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  let Rx_raw (p : V × (Fin k → unitInterval)) : Fin (n + 1) → unitInterval :=
    fun j ↦ ⟨Rx_coord p j, hRx_mem_I p j⟩
  have hRx_mem_V (p : V × (Fin k → unitInterval)) : Rx_raw p ∈ V := by
    intro i
    have hm_pos : 0 < rad p := hrad_pos p
    have hxmem : p.1.1 (Fin.castLE hM i) ∈ (J i).set := p.1.2 i
    have hval : (Rx_raw p (Fin.castLE hM i) : ℝ) =
        match J i with
        | .left b _ _ => b - (b - (p.1.1 (Fin.castLE hM i) : ℝ)) / rad p
        | .right a _ _ => a + ((p.1.1 (Fin.castLE hM i) : ℝ) - a) / rad p
        | .mid _ _ _ _ _ => (p.1.1 (Fin.castLE hM i) : ℝ) := by
      change Rx_coord p (Fin.castLE hM i) = _
      dsimp only [Rx_coord]
      simp only [Fin.val_castLE, i.2, ↓reduceDIte]
    cases hJi : J i with
    | left b hb0 hb1 =>
      rw [hJi] at hxmem hval
      change (Rx_raw p (Fin.castLE hM i) : ℝ) < b
      rw [hval]
      have hpos : 0 < (b - (p.1.1 (Fin.castLE hM i) : ℝ)) / rad p :=
        div_pos (sub_pos.mpr hxmem) hm_pos
      linarith
    | right a ha0 ha1 =>
      rw [hJi] at hxmem hval
      change a < (Rx_raw p (Fin.castLE hM i) : ℝ)
      rw [hval]
      have hpos : 0 < ((p.1.1 (Fin.castLE hM i) : ℝ) - a) / rad p :=
        div_pos (sub_pos.mpr hxmem) hm_pos
      linarith
    | mid a b _ _ _ =>
      rw [hJi] at hxmem hval
      change a < (Rx_raw p (Fin.castLE hM i) : ℝ) ∧ (Rx_raw p (Fin.castLE hM i) : ℝ) < b
      rw [hval]
      exact hxmem
  have hRx_cont : Continuous fun p ↦ (⟨Rx_raw p, hRx_mem_V p⟩ : V) := by
    refine (continuous_pi fun j ↦ ?_).subtype_mk _
    refine Continuous.subtype_mk ?_ _
    dsimp only [Rx_coord]
    split_ifs with hj
    · cases hJi : J ⟨j.1, hj⟩ with
      | left b _ _ =>
        exact continuous_const.sub
          ((continuous_const.sub (continuous_subtype_val.comp
            ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))).div
            hrad_cont (fun p ↦ ne_of_gt (hrad_pos p)))
      | right a _ _ =>
        exact continuous_const.add
          (((continuous_subtype_val.comp
            ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))).sub
            continuous_const).div hrad_cont (fun p ↦ ne_of_gt (hrad_pos p)))
      | mid _ _ _ _ _ =>
        exact continuous_subtype_val.comp
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const.add
        (((continuous_subtype_val.comp
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))).sub
          continuous_const).div hrad_cont (fun p ↦ ne_of_gt (hrad_pos p)))
  let Ry_coord (p : V × (Fin k → unitInterval)) (l : Fin k) : ℝ :=
    1 / 2 + ((p.2 l : ℝ) - 1 / 2) / rad p
  have hRy_mem_I (p : V × (Fin k → unitInterval)) (l : Fin k) :
      Ry_coord p l ∈ Set.Icc (0 : ℝ) 1 := by
    have hm_pos : 0 < rad p := hrad_pos p
    have hle : 2 * |(p.2 l : ℝ) - 1 / 2| ≤ rad p :=
      (le_finMax (fun l' ↦ 2 * |(p.2 l' : ℝ) - 1 / 2|) l).trans (le_max_right _ _)
    have habs : |((p.2 l : ℝ) - 1 / 2) / rad p| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]; linarith
    rw [abs_le] at habs
    dsimp only [Ry_coord]
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  let Ry (p : V × (Fin k → unitInterval)) : Fin k → unitInterval :=
    fun l ↦ ⟨Ry_coord p l, hRy_mem_I p l⟩
  have hRy_cont : Continuous Ry :=
    continuous_pi fun l ↦ (continuous_const.add
      (((continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd)).sub
        continuous_const).div hrad_cont (fun p ↦ ne_of_gt (hrad_pos p)))).subtype_mk _
  let R : V × (Fin k → unitInterval) → V × (Fin k → unitInterval) :=
    fun p ↦ (⟨Rx_raw p, hRx_mem_V p⟩, Ry p)
  have hR_cont : Continuous R := hRx_cont.prodMk hRy_cont
  -- `R` fixes points where `rad p = 1`.
  have hR_fix (p : V × (Fin k → unitInterval)) (hm : rad p = 1) : R p = p := by
    apply Prod.ext
    · apply Subtype.ext; funext j; apply Subtype.ext
      change Rx_coord p j = (p.1.1 j : ℝ)
      dsimp only [Rx_coord]; rw [hm, div_one]
      split_ifs with hj
      · cases J ⟨j.1, hj⟩ <;> simp
      · ring
    · funext l; apply Subtype.ext
      change Ry_coord p l = (p.2 l : ℝ)
      dsimp only [Ry_coord]; rw [hm, div_one]; ring
  -- `R p` always lands in the closed boundary union `B₁ ∪ B₂`.
  have hR_mem (p : V × (Fin k → unitInterval)) :
      (R p).1.1 ∈ unitCubeBoundary (n + 1) ∨ (R p).2 ∈ unitCubeBoundary k := by
    have hm_pos : 0 < rad p := hrad_pos p
    rcases le_total (finMax (n + 1) fun j ↦ coordGauge j (p.1.1 j))
        (finMax k fun l ↦ 2 * |(p.2 l : ℝ) - 1 / 2|) with hle | hle
    · right
      have hmax : rad p = finMax k fun l ↦ 2 * |(p.2 l : ℝ) - 1 / 2| := max_eq_right hle
      obtain ⟨l, hl⟩ := exists_eq_finMax (hmax ▸ hm_pos)
      refine ⟨l, (two_abs_sub_half_eq_one_iff (Ry p l)).1 ?_⟩
      change 2 * |(1 / 2 + ((p.2 l : ℝ) - 1 / 2) / rad p) - 1 / 2| = 1
      rw [add_sub_cancel_left, abs_div, abs_of_pos hm_pos, hmax, ← hl, ← mul_div_assoc]
      exact div_self (by rw [hl, ← hmax]; exact ne_of_gt hm_pos)
    · left
      have hmax : rad p = finMax (n + 1) fun j ↦ coordGauge j (p.1.1 j) := max_eq_left hle
      obtain ⟨j, hj_eq⟩ := exists_eq_finMax (hmax ▸ hm_pos)
      have hcg_eq : coordGauge j (p.1.1 j) = rad p := hj_eq.trans hmax.symm
      refine ⟨j, ?_⟩
      dsimp only [coordGauge] at hcg_eq
      split_ifs at hcg_eq with hj
      · cases hJi : J ⟨j.1, hj⟩ with
        | left b hb0 hb1 =>
          rw [hJi] at hcg_eq
          left; apply Subtype.ext
          change Rx_coord p j = 0
          dsimp only [Rx_coord]; simp only [hj, ↓reduceDIte, hJi]; rw [← hcg_eq]
          have hne : b - (p.1.1 j : ℝ) ≠ 0 := by
            have := (div_pos_iff_of_pos_right hb0).1 (hcg_eq.symm ▸ hm_pos)
            linarith
          field_simp [hne, ne_of_gt hb0]
          ring
        | right a ha0 ha1 =>
          rw [hJi] at hcg_eq
          right; apply Subtype.ext
          change Rx_coord p j = 1
          dsimp only [Rx_coord]; simp only [hj, ↓reduceDIte, hJi]; rw [← hcg_eq]
          have hne : (p.1.1 j : ℝ) - a ≠ 0 := by
            have := (div_pos_iff_of_pos_right (show 0 < 1 - a by linarith)).1 (hcg_eq.symm ▸ hm_pos)
            linarith
          field_simp [hne, show (1 - a) ≠ 0 by linarith]
          ring
        | mid _ _ _ _ _ =>
          rw [hJi] at hcg_eq; linarith
      · refine (two_abs_sub_half_eq_one_iff (Rx_raw p j)).1 ?_
        change 2 * |(Rx_coord p j) - 1 / 2| = 1
        dsimp only [Rx_coord]; simp only [hj, ↓reduceDIte]
        rw [add_sub_cancel_left, abs_div, abs_of_pos hm_pos, ← hcg_eq, ← mul_div_assoc]
        exact div_self (by rw [hcg_eq]; exact ne_of_gt hm_pos)
  -- Glue `stageBoundaryMap n` on `B₁` and `g` on `B₂` along the closed union `B := B₁ ∪ B₂`.
  let B : Set (V × (Fin k → unitInterval)) :=
    {p | p.1.1 ∈ unitCubeBoundary (n + 1) ∨ p.2 ∈ unitCubeBoundary k}
  let H_fun : B → stageTarget n := fun p ↦
    if hx : p.1.1.1 ∈ unitCubeBoundary (n + 1) then
      stageBoundaryMap n ⟨p.1.1.1, hx⟩
    else
      g (p.1.1, ⟨p.1.2, p.2.resolve_left hx⟩)
  have hH_cont : Continuous H_fun := by
    let A₁ : Set B := {p | p.1.1.1 ∈ unitCubeBoundary (n + 1)}
    let A₂ : Set B := {p | p.1.2 ∈ unitCubeBoundary k}
    have hA₁ : IsClosed A₁ :=
      (isClosed_unitCubeBoundary (n + 1)).preimage
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hA₂ : IsClosed A₂ :=
      (isClosed_unitCubeBoundary k).preimage (continuous_snd.comp continuous_subtype_val)
    refine continuous_of_closed_cover hA₁ hA₂ (fun p ↦ p.2) H_fun ?_ ?_
    · have heq : (fun p : A₁ ↦ H_fun p.1) =
          fun p : A₁ ↦ stageBoundaryMap n ⟨p.1.1.1.1, p.2⟩ := by
        funext p; dsimp only [H_fun]
        have hp2 : p.1.1.1.1 ∈ unitCubeBoundary (n + 1) := p.2
        simp only [hp2, ↓reduceDIte]
      rw [heq]
      exact (stageBoundaryMap n).continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
    · have heq : (fun p : A₂ ↦ H_fun p.1) =
          fun p : A₂ ↦ g (p.1.1.1, ⟨p.1.1.2, p.2⟩) := by
        funext p; dsimp only [H_fun]
        split_ifs with hx
        · exact (hg p.1.1.1 ⟨p.1.1.2, p.2⟩ hx).symm
        · rfl
      rw [heq]
      exact g.continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  refine ⟨⟨fun p ↦ H_fun ⟨R p, hR_mem p⟩, hH_cont.comp (hR_cont.subtype_mk hR_mem)⟩, ?_, ?_⟩
  · intro x y
    have hfix : R (x, y.1) = (x, y.1) := hR_fix (x, y.1) (hrad_eq_one_of_y (x, y.1) y.2)
    have hsub : (⟨R (x, y.1), hR_mem (x, y.1)⟩ : B) = ⟨(x, y.1), Or.inr y.2⟩ := Subtype.ext hfix
    change H_fun ⟨R (x, y.1), hR_mem (x, y.1)⟩ = g (x, y)
    rw [hsub]
    dsimp only [H_fun]
    split_ifs with hx
    · exact (hg x y hx).symm
    · rfl
  · intro x y hx
    have hfix : R (x, y) = (x, y) := hR_fix (x, y) (hrad_eq_one_of_x (x, y) hx)
    have hsub : (⟨R (x, y), hR_mem (x, y)⟩ : B) = ⟨(x, y), Or.inl hx⟩ := Subtype.ext hfix
    change H_fun ⟨R (x, y), hR_mem (x, y)⟩ = stageBoundaryMap n ⟨x.1, hx⟩
    rw [hsub]
    dsimp only [H_fun]
    simp only [hx, ↓reduceDIte]

/-- **Case 3 uniform box filler**: if every coordinate `i < M` has `J i` equal to an interior
interval `(a_i, b_i) ⊂ (0, 1)` and `k + 1 ≤ M ≤ n + 1`, then `r + k = (n + 1 - M) + k ≤ n`,
so the central slice extends by `(n - 1)`-connectedness of `stageTarget n`, and the whole box
`V × [0, 1]^k` retracts explicitly onto the central slice union the boundary. -/
private theorem exists_cube_box_filler_interior {n M k : ℕ} (hM : M ≤ n + 1) (hkM : k + 1 ≤ M)
    (J : Fin M → BasicUnitInterval)
    (hint : ∀ i : Fin M, ∃ a b ha0 hab hb1, J i = .mid a b ha0 hab hb1)
    (g : C(cubeOpenBox hM J × unitCubeBoundary k, stageTarget n))
    (hg : ∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
      g (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) :
    ∃ h : C(cubeOpenBox hM J × (Fin k → unitInterval), stageTarget n),
      (∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k), h (x, y.1) = g (x, y)) ∧
      (∀ (x : cubeOpenBox hM J) (y : Fin k → unitInterval) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
        h (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) := by
  classical
  let V := cubeOpenBox hM J
  let r : ℕ := n + 1 - M
  have hrk : r + k ≤ n := by omega
  have hMr : M + r = n + 1 := by omega
  -- Extract lower and upper endpoints `a i < b i` in `(0, 1)` for each `i < M`.
  let a (i : Fin M) : ℝ := (hint i).choose
  let b (i : Fin M) : ℝ := (hint i).choose_spec.choose
  have ha0 (i : Fin M) : 0 < a i := (hint i).choose_spec.choose_spec.choose
  have hab (i : Fin M) : a i < b i := (hint i).choose_spec.choose_spec.choose_spec.choose
  have hb1 (i : Fin M) : b i < 1 := (hint i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hJeq (i : Fin M) : J i = .mid (a i) (b i) (ha0 i) (hab i) (hb1 i) :=
    (hint i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let q0 (i : Fin M) : ℝ := (a i + b i) / 2
  let radI (i : Fin M) : ℝ := (b i - a i) / 2
  have hradI_pos (i : Fin M) : 0 < radI i := by dsimp [radI]; linarith [hab i]
  have hq0_mem (i : Fin M) : q0 i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [q0]; linarith [ha0 i, hab i], by dsimp [q0]; linarith [hab i, hb1 i]⟩
  -- Open box `A'` in the first `M` coordinates, with canonical center `qCenter ∈ A'`.
  let A' : Set (Fin M → unitInterval) := {u | ∀ i : Fin M, u i ∈ (J i).set}
  have hA'_iff (u : Fin M → unitInterval) :
      u ∈ A' ↔ ∀ i : Fin M, a i < (u i : ℝ) ∧ (u i : ℝ) < b i := by
    refine forall_congr' fun i ↦ ?_
    rw [hJeq i]; rfl
  let qCenter : A' := ⟨fun i ↦ ⟨q0 i, hq0_mem i⟩, (hA'_iff _).2 fun i ↦
    ⟨by dsimp [q0]; linarith [hab i], by dsimp [q0]; linarith [hab i]⟩⟩
  -- Homeomorphism `splitHomeo : V × [0, 1]^k ≃ₜ A' × [0, 1]^{r + k}`.
  let toA' (x : V) : A' := ⟨fun i ↦ x.1 (Fin.castLE hM i), fun i ↦ x.2 i⟩
  let toZ (p : V × (Fin k → unitInterval)) : Fin (r + k) → unitInterval :=
    fun l ↦ if hl : l.1 < r then p.1.1 ⟨M + l.1, by omega⟩ else p.2 ⟨l.1 - r, by omega⟩
  let fromAZ_x (u : A') (z : Fin (r + k) → unitInterval) : V :=
    ⟨fun j ↦ if hj : j.1 < M then u.1 ⟨j.1, hj⟩ else z ⟨j.1 - M, by omega⟩, fun i ↦ by
      change (if hj : (Fin.castLE hM i).1 < M then u.1 ⟨(Fin.castLE hM i).1, hj⟩ else _) ∈ (J i).set
      simp only [Fin.val_castLE, i.2, ↓reduceDIte]
      exact u.2 i⟩
  let fromAZ_y (z : Fin (r + k) → unitInterval) : Fin k → unitInterval :=
    fun l ↦ z ⟨r + l.1, by omega⟩
  let splitHomeo : V × (Fin k → unitInterval) ≃ₜ A' × (Fin (r + k) → unitInterval) :=
    { toFun := fun p ↦ (toA' p.1, toZ p)
      invFun := fun q ↦ (fromAZ_x q.1 q.2, fromAZ_y q.2)
      left_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext j
          dsimp only [fromAZ_x, toA', toZ]
          split_ifs with hj hl
          · rfl
          · exact congrArg p.1.1 (Fin.ext (by dsimp; omega))
          · omega
        · funext l
          dsimp only [fromAZ_y, toZ]
          have hnot : ¬ r + l.1 < r := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp; omega))
      right_inv := fun q ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext i
          dsimp only [toA', fromAZ_x]
          simp only [Fin.val_castLE, i.2, ↓reduceDIte]
        · funext l
          dsimp only [toZ, fromAZ_x, fromAZ_y]
          split_ifs with hl hj
          · omega
          · exact congrArg q.2 (Fin.ext (by dsimp; omega))
          · exact congrArg q.2 (Fin.ext (by dsimp; omega))
      continuous_toFun :=
        (((continuous_pi fun i ↦ (continuous_apply (Fin.castLE hM i)).comp
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          (continuous_pi fun l : Fin (r + k) ↦ by
            by_cases hl : l.1 < r
            · have heq : (fun p : V × (Fin k → unitInterval) ↦ toZ p l) =
                  fun p ↦ p.1.1 ⟨M + l.1, by omega⟩ := by
                funext p; dsimp only [toZ]; simp only [hl, ↓reduceDIte]
              rw [heq]
              exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
            · have heq : (fun p : V × (Fin k → unitInterval) ↦ toZ p l) =
                  fun p ↦ p.2 ⟨l.1 - r, by omega⟩ := by
                funext p; dsimp only [toZ]; simp only [hl, ↓reduceDIte]
              rw [heq]
              exact (continuous_apply _).comp continuous_snd))
      continuous_invFun :=
        (((continuous_pi fun j : Fin (n + 1) ↦ by
          by_cases hj : j.1 < M
          · have heq : (fun q : A' × (Fin (r + k) → unitInterval) ↦ (fromAZ_x q.1 q.2).1 j) =
                fun q ↦ q.1.1 ⟨j.1, hj⟩ := by
              funext q; dsimp only [fromAZ_x]; simp only [hj, ↓reduceDIte]
            rw [heq]
            exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
          · have heq : (fun q : A' × (Fin (r + k) → unitInterval) ↦ (fromAZ_x q.1 q.2).1 j) =
                fun q ↦ q.2 ⟨j.1 - M, by omega⟩ := by
              funext q; dsimp only [fromAZ_x]; simp only [hj, ↓reduceDIte]
            rw [heq]
            exact (continuous_apply _).comp continuous_snd).subtype_mk _).prodMk
          (continuous_pi fun l : Fin k ↦
            (continuous_apply (⟨r + l.1, by omega⟩ : Fin (r + k))).comp continuous_snd)) }
  -- Under `splitHomeo`, `x ∈ ∂([0, 1]^{n + 1}) ∨ y ∈ ∂([0, 1]^k)` iff `z ∈ ∂([0, 1]^{r + k})`.
  have hbdry_iff (u : A') (z : Fin (r + k) → unitInterval) :
      (fromAZ_x u z).1 ∈ unitCubeBoundary (n + 1) ∨ fromAZ_y z ∈ unitCubeBoundary k ↔
        z ∈ unitCubeBoundary (r + k) := by
    constructor
    · rintro (⟨j, hj01⟩ | ⟨l, hl01⟩)
      · dsimp only [fromAZ_x] at hj01
        by_cases hj : j.1 < M
        · simp only [hj, ↓reduceDIte] at hj01
          have hmem := (hA'_iff u.1).1 u.2 ⟨j.1, hj⟩
          rcases hj01 with h0 | h1
          · rw [h0] at hmem; change a _ < (0 : ℝ) ∧ _ at hmem; linarith [ha0 ⟨j.1, hj⟩]
          · rw [h1] at hmem; change _ ∧ (1 : ℝ) < b _ at hmem; linarith [hb1 ⟨j.1, hj⟩]
        · simp only [hj, ↓reduceDIte] at hj01
          exact ⟨⟨j.1 - M, by omega⟩, hj01⟩
      · exact ⟨⟨r + l.1, by omega⟩, hl01⟩
    · rintro ⟨l, hl01⟩
      by_cases hl : l.1 < r
      · left
        refine ⟨⟨M + l.1, by omega⟩, ?_⟩
        dsimp only [fromAZ_x]
        have hnot : ¬ M + l.1 < M := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : z ⟨M + l.1 - M, by omega⟩ = z l :=
          congrArg z (Fin.ext (by dsimp; omega))
        simpa only [heq] using hl01
      · right
        refine ⟨⟨l.1 - r, by omega⟩, ?_⟩
        dsimp only [fromAZ_y]
        have heq : z ⟨r + (l.1 - r), by omega⟩ = z l :=
          congrArg z (Fin.ext (by dsimp; omega))
        simpa only [heq] using hl01
  -- Glued continuous map `H_bdry : C(A' × ∂([0, 1]^{r + k}), stageTarget n)`.
  let H_bdry_fun (q : A' × unitCubeBoundary (r + k)) : stageTarget n :=
    if hx : (fromAZ_x q.1 q.2.1).1 ∈ unitCubeBoundary (n + 1) then
      stageBoundaryMap n ⟨(fromAZ_x q.1 q.2.1).1, hx⟩
    else
      g (fromAZ_x q.1 q.2.1, ⟨fromAZ_y q.2.1, ((hbdry_iff q.1 q.2.1).2 q.2.2).resolve_left hx⟩)
  have hH_bdry_cont : Continuous H_bdry_fun := by
    let C₁ : Set (A' × unitCubeBoundary (r + k)) :=
      {q | (fromAZ_x q.1 q.2.1).1 ∈ unitCubeBoundary (n + 1)}
    let C₂ : Set (A' × unitCubeBoundary (r + k)) :=
      {q | fromAZ_y q.2.1 ∈ unitCubeBoundary k}
    have hfrom_x_cont : Continuous fun q : A' × unitCubeBoundary (r + k) ↦
        fromAZ_x q.1 q.2.1 :=
      (continuous_fst.comp splitHomeo.symm.continuous).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hfrom_y_cont : Continuous fun q : A' × unitCubeBoundary (r + k) ↦
        fromAZ_y q.2.1 :=
      (continuous_snd.comp splitHomeo.symm.continuous).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hC₁ : IsClosed C₁ :=
      (isClosed_unitCubeBoundary (n + 1)).preimage (continuous_subtype_val.comp hfrom_x_cont)
    have hC₂ : IsClosed C₂ := (isClosed_unitCubeBoundary k).preimage hfrom_y_cont
    refine continuous_of_closed_cover hC₁ hC₂ (fun q ↦ (hbdry_iff q.1 q.2.1).2 q.2.2)
      H_bdry_fun ?_ ?_
    · have heq : (fun q : C₁ ↦ H_bdry_fun q.1) =
          fun q : C₁ ↦ stageBoundaryMap n ⟨(fromAZ_x q.1.1 q.1.2.1).1, q.2⟩ := by
        funext q; dsimp only [H_bdry_fun]
        have hq2 : (fromAZ_x q.1.1 q.1.2.1).1 ∈ unitCubeBoundary (n + 1) := q.2
        simp only [hq2, ↓reduceDIte]
      rw [heq]
      exact (stageBoundaryMap n).continuous.comp
        ((continuous_subtype_val.comp (hfrom_x_cont.comp continuous_subtype_val)).subtype_mk _)
    · have heq : (fun q : C₂ ↦ H_bdry_fun q.1) =
          fun q : C₂ ↦ g (fromAZ_x q.1.1 q.1.2.1, ⟨fromAZ_y q.1.2.1, q.2⟩) := by
        funext q; dsimp only [H_bdry_fun]
        split_ifs with hx
        · exact (hg _ ⟨_, q.2⟩ hx).symm
        · rfl
      rw [heq]
      exact g.continuous.comp
        ((hfrom_x_cont.comp continuous_subtype_val).prodMk
          ((hfrom_y_cont.comp continuous_subtype_val).subtype_mk _))
  -- Step 1: Extend on the central slice `{qCenter} × ∂([0, 1]^{r + k})` using `r + k ≤ n`.
  obtain ⟨h₀, hh₀⟩ := exists_continuous_extension_cube_stageTarget n hrk
    ⟨fun z ↦ H_bdry_fun (qCenter, z), hH_bdry_cont.comp (continuous_const.prodMk continuous_id)⟩
  -- Step 2: Explicit continuous retraction of `A' × [0, 1]^{r + k}` onto
  -- `({qCenter} × [0, 1]^{r + k}) ∪ (A' × ∂([0, 1]^{r + k}))`.
  let tGauge (u : A') : ℝ := finMax M fun i ↦ |(u.1 i : ℝ) - q0 i| / radI i
  have ht_cont : Continuous tGauge :=
    continuous_finMax fun i ↦
      (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub
        continuous_const).abs).div_const (radI i)
  have ht_nonneg (u : A') : 0 ≤ tGauge u := finMax_nonneg M _
  have ht_lt_one (u : A') : tGauge u < 1 := by
    -- Either `M = 0` (`tGauge u = 0 < 1`) or `tGauge u` is a finite max of values `< 1`.
    by_cases hpos : 0 < tGauge u
    · obtain ⟨i, hi⟩ := exists_eq_finMax hpos
      change finMax M (fun i' ↦ |(u.1 i' : ℝ) - q0 i'| / radI i') < 1
      rw [← hi, div_lt_one (hradI_pos i), abs_lt]
      have hmem := (hA'_iff u.1).1 u.2 i
      exact ⟨by dsimp [q0, radI]; linarith [hmem.1], by dsimp [q0, radI]; linarith [hmem.2]⟩
    · linarith
  have ht_eq_zero_iff (u : A') : tGauge u = 0 ↔ u = qCenter := by
    constructor
    · intro h0
      apply Subtype.ext; funext i; apply Subtype.ext
      have hle : |(u.1 i : ℝ) - q0 i| / radI i ≤ 0 :=
        h0 ▸ le_finMax (fun i' ↦ |(u.1 i' : ℝ) - q0 i'| / radI i') i
      have hnonneg : 0 ≤ |(u.1 i : ℝ) - q0 i| / radI i :=
        div_nonneg (abs_nonneg _) (le_of_lt (hradI_pos i))
      have hdiv0 : |(u.1 i : ℝ) - q0 i| / radI i = 0 := le_antisymm hle hnonneg
      have habs0 : |(u.1 i : ℝ) - q0 i| = 0 := by
        rcases div_eq_zero_iff.1 hdiv0 with h1 | h2
        · exact h1
        · exact absurd h2 (ne_of_gt (hradI_pos i))
      exact sub_eq_zero.1 (abs_eq_zero.1 habs0)
    · rintro rfl
      apply le_antisymm _ (ht_nonneg _)
      exact finMax_le le_rfl fun i ↦ by
        change |q0 i - q0 i| / radI i ≤ 0
        simp
  let mFac (q : A' × (Fin (r + k) → unitInterval)) : ℝ :=
    max ((2 - tGauge q.1) / 2) (finMax (r + k) fun l ↦ 2 * |(q.2 l : ℝ) - 1 / 2|)
  have hm_cont : Continuous mFac :=
    ((continuous_const.sub (ht_cont.comp continuous_fst)).div_const 2).max
      (continuous_finMax fun l ↦ continuous_const.mul
        ((continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd)).sub
          continuous_const).abs)
  have hm_gt_half (q : A' × (Fin (r + k) → unitInterval)) : (1 / 2 : ℝ) < mFac q := by
    have h1 : (1 / 2 : ℝ) < (2 - tGauge q.1) / 2 := by linarith [ht_lt_one q.1]
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hm_pos (q : A' × (Fin (r + k) → unitInterval)) : 0 < mFac q := by linarith [hm_gt_half q]
  have hm_le_one (q : A' × (Fin (r + k) → unitInterval)) : mFac q ≤ 1 :=
    max_le (by linarith [ht_nonneg q.1])
      (finMax_le zero_le_one fun l ↦ two_abs_sub_half_le_one (q.2 l))
  let tNew (q : A' × (Fin (r + k) → unitInterval)) : ℝ := 2 - (2 - tGauge q.1) / mFac q
  have htNew_nonneg (q : A' × (Fin (r + k) → unitInterval)) : 0 ≤ tNew q := by
    have hle : (2 - tGauge q.1) / 2 ≤ mFac q := le_max_left _ _
    have hdiv : (2 - tGauge q.1) / mFac q ≤ 2 := by
      rw [div_le_iff₀ (hm_pos q)]; linarith
    dsimp only [tNew]; linarith
  have htNew_le_t (q : A' × (Fin (r + k) → unitInterval)) : tNew q ≤ tGauge q.1 := by
    have hpos : 0 < 2 - tGauge q.1 := by linarith [ht_lt_one q.1]
    have hdiv : 2 - tGauge q.1 ≤ (2 - tGauge q.1) / mFac q := by
      rw [le_div_iff₀ (hm_pos q)]; nlinarith [hm_le_one q]
    dsimp only [tNew]; linarith
  let lam (q : A' × (Fin (r + k) → unitInterval)) : ℝ :=
    if tGauge q.1 = 0 then 1 else tNew q / tGauge q.1
  have hlam_nonneg (q : A' × (Fin (r + k) → unitInterval)) : 0 ≤ lam q := by
    dsimp only [lam]
    split_ifs with ht0
    · norm_num
    · exact div_nonneg (htNew_nonneg q) (ht_nonneg q.1)
  have hlam_le_one (q : A' × (Fin (r + k) → unitInterval)) : lam q ≤ 1 := by
    dsimp only [lam]
    split_ifs with ht0
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne (ht_nonneg q.1) (Ne.symm ht0))).2 (htNew_le_t q)
  let Ru_coord (q : A' × (Fin (r + k) → unitInterval)) (i : Fin M) : ℝ :=
    q0 i + lam q * ((q.1.1 i : ℝ) - q0 i)
  have hRu_mem_ab (q : A' × (Fin (r + k) → unitInterval)) (i : Fin M) :
      a i < Ru_coord q i ∧ Ru_coord q i < b i := by
    have hmem := (hA'_iff q.1.1).1 q.1.2 i
    have hlam0 := hlam_nonneg q
    have hlam1 := hlam_le_one q
    have habs : |Ru_coord q i - q0 i| ≤ |(q.1.1 i : ℝ) - q0 i| := by
      dsimp only [Ru_coord]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hlam0]
      exact mul_le_of_le_one_left (abs_nonneg _) hlam1
    have habs_lt : |(q.1.1 i : ℝ) - q0 i| < radI i := by
      rw [abs_lt]; exact ⟨by dsimp [q0, radI]; linarith [hmem.1], by dsimp [q0, radI]; linarith
        [hmem.2]⟩
    have hlt := lt_of_le_of_lt habs habs_lt
    rw [abs_lt] at hlt
    exact ⟨by dsimp [q0, radI] at hlt; linarith [hlt.1], by dsimp [q0, radI] at hlt; linarith
      [hlt.2]⟩
  have hRu_mem_I (q : A' × (Fin (r + k) → unitInterval)) (i : Fin M) :
      Ru_coord q i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hRu_mem_ab q i).1, ha0 i], by linarith [(hRu_mem_ab q i).2, hb1 i]⟩
  let Ru (q : A' × (Fin (r + k) → unitInterval)) : A' :=
    ⟨fun i ↦ ⟨Ru_coord q i, hRu_mem_I q i⟩, (hA'_iff _).2 fun i ↦ hRu_mem_ab q i⟩
  have hRu_cont : Continuous Ru := by
    refine (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _).subtype_mk _
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases ht0 : tGauge q₀.1 = 0
    · -- At `tGauge q₀.1 = 0`, we have `q₀.1 = qCenter`, so `Ru_coord q₀ i = q0 i`, and
      -- `|Ru_coord q i - q0 i| ≤ |(q.1.1 i : ℝ) - q0 i| → 0`.
      have hq0_eq : q₀.1 = qCenter := (ht_eq_zero_iff q₀.1).1 ht0
      have hval0 : Ru_coord q₀ i = q0 i := by
        dsimp only [Ru_coord]; rw [hq0_eq]; change q0 i + lam _ * (q0 i - q0 i) = q0 i; ring
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcoord_cont : Continuous fun q : A' × (Fin (r + k) → unitInterval) ↦ (q.1.1 i : ℝ) :=
        continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_fst))
      have htend := Metric.tendsto_nhds.1 ((hcoord_cont.continuousAt (x := q₀)).tendsto) ε hε
      filter_upwards [htend] with q hq
      rw [hval0, Real.dist_eq]
      rw [Real.dist_eq, hq0_eq] at hq
      change |q0 i + lam q * ((q.1.1 i : ℝ) - q0 i) - q0 i| < ε
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hlam_nonneg q)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hlam_le_one q)) hq
    · -- Away from `tGauge = 0`, `Ru_coord q i` coincides on a neighborhood with the smooth
      -- quotient.
      have hopen : IsOpen {q : A' × (Fin (r + k) → unitInterval) | tGauge q.1 ≠ 0} :=
        isOpen_ne.preimage (ht_cont.comp continuous_fst)
      let f_smooth (q : A' × (Fin (r + k) → unitInterval)) : ℝ :=
        q0 i + (tNew q / tGauge q.1) * ((q.1.1 i : ℝ) - q0 i)
      have hf_cont : ContinuousAt f_smooth q₀ := by
        have htNew_cont : Continuous tNew :=
          continuous_const.sub ((continuous_const.sub (ht_cont.comp continuous_fst)).div
            hm_cont (fun q ↦ ne_of_gt (hm_pos q)))
        exact continuousAt_const.add
          ((htNew_cont.continuousAt.div (ht_cont.comp continuous_fst).continuousAt ht0).mul
            ((continuous_subtype_val.comp ((continuous_apply i).comp
              (continuous_subtype_val.comp continuous_fst))).continuousAt.sub continuousAt_const))
      refine hf_cont.congr ?_
      filter_upwards [hopen.mem_nhds ht0] with q hq
      dsimp only [f_smooth, Ru_coord, lam]
      simp only [hq, ↓reduceIte]
  let Rz_coord (q : A' × (Fin (r + k) → unitInterval)) (l : Fin (r + k)) : ℝ :=
    1 / 2 + ((q.2 l : ℝ) - 1 / 2) / mFac q
  have hRz_mem_I (q : A' × (Fin (r + k) → unitInterval)) (l : Fin (r + k)) :
      Rz_coord q l ∈ Set.Icc (0 : ℝ) 1 := by
    have hle : 2 * |(q.2 l : ℝ) - 1 / 2| ≤ mFac q :=
      (le_finMax (fun l' ↦ 2 * |(q.2 l' : ℝ) - 1 / 2|) l).trans (le_max_right _ _)
    have habs : |((q.2 l : ℝ) - 1 / 2) / mFac q| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (hm_pos q), div_le_iff₀ (hm_pos q)]; linarith
    rw [abs_le] at habs
    dsimp only [Rz_coord]
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  let Rz (q : A' × (Fin (r + k) → unitInterval)) : Fin (r + k) → unitInterval :=
    fun l ↦ ⟨Rz_coord q l, hRz_mem_I q l⟩
  have hRz_cont : Continuous Rz :=
    continuous_pi fun l ↦ (continuous_const.add
      (((continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd)).sub
        continuous_const).div hm_cont (fun q ↦ ne_of_gt (hm_pos q)))).subtype_mk _
  let R₃ : A' × (Fin (r + k) → unitInterval) → A' × (Fin (r + k) → unitInterval) :=
    fun q ↦ (Ru q, Rz q)
  have hR₃_cont : Continuous R₃ := hRu_cont.prodMk hRz_cont
  -- `R₃` fixes every point with `mFac q = 1` (in particular, `q.1 = qCenter` or `q.2 ∈ ∂`).
  have hR₃_fix (q : A' × (Fin (r + k) → unitInterval)) (hm1 : mFac q = 1) : R₃ q = q := by
    apply Prod.ext
    · apply Subtype.ext; funext i; apply Subtype.ext
      change q0 i + lam q * ((q.1.1 i : ℝ) - q0 i) = (q.1.1 i : ℝ)
      have hlam1 : lam q = 1 := by
        dsimp only [lam, tNew]; rw [hm1, div_one]
        split_ifs with ht0
        · rfl
        · ring_nf; exact div_self ht0
      rw [hlam1]; ring
    · funext l; apply Subtype.ext
      change 1 / 2 + ((q.2 l : ℝ) - 1 / 2) / mFac q = (q.2 l : ℝ)
      rw [hm1, div_one]; ring
  -- `R₃ q` always lands in `({qCenter} × [0, 1]^{r + k}) ∪ (A' × ∂([0, 1]^{r + k}))`.
  have hR₃_mem (q : A' × (Fin (r + k) → unitInterval)) :
      (R₃ q).1 = qCenter ∨ (R₃ q).2 ∈ unitCubeBoundary (r + k) := by
    rcases le_total ((2 - tGauge q.1) / 2) (finMax (r + k) fun l ↦ 2 * |(q.2 l : ℝ) - 1 / 2|)
      with hle | hle
    · right
      have hmax : mFac q = finMax (r + k) fun l ↦ 2 * |(q.2 l : ℝ) - 1 / 2| := max_eq_right hle
      obtain ⟨l, hl⟩ := exists_eq_finMax (hmax ▸ hm_pos q)
      refine ⟨l, (two_abs_sub_half_eq_one_iff (Rz q l)).1 ?_⟩
      change 2 * |(1 / 2 + ((q.2 l : ℝ) - 1 / 2) / mFac q) - 1 / 2| = 1
      rw [add_sub_cancel_left, abs_div, abs_of_pos (hm_pos q), hmax, ← hl, ← mul_div_assoc]
      exact div_self (by rw [hl, ← hmax]; exact ne_of_gt (hm_pos q))
    · left
      have hmax : mFac q = (2 - tGauge q.1) / 2 := max_eq_left hle
      apply Subtype.ext; funext i; apply Subtype.ext
      change q0 i + lam q * ((q.1.1 i : ℝ) - q0 i) = q0 i
      by_cases ht0 : tGauge q.1 = 0
      · have hq0 : q.1 = qCenter := (ht_eq_zero_iff q.1).1 ht0
        rw [hq0]; change q0 i + lam _ * (q0 i - q0 i) = q0 i; ring
      · have htNew0 : tNew q = 0 := by
          dsimp only [tNew]; rw [hmax]
          have hne : 2 - tGauge q.1 ≠ 0 := by linarith [ht_lt_one q.1]
          field_simp [hne]; ring
        have hlam0 : lam q = 0 := by dsimp only [lam]; simp only [ht0, ↓reduceIte, htNew0, zero_div]
        rw [hlam0]; ring
  -- Glue `h₀` on `{qCenter} × [0, 1]^{r + k}` and `H_bdry` on `A' × ∂([0, 1]^{r + k})`.
  let T : Set (A' × (Fin (r + k) → unitInterval)) :=
    {q | q.1 = qCenter ∨ q.2 ∈ unitCubeBoundary (r + k)}
  let K_fun : T → stageTarget n := fun q ↦
    if hq : q.1.1 = qCenter then
      h₀ q.1.2
    else
      H_bdry_fun (q.1.1, ⟨q.1.2, q.2.resolve_left hq⟩)
  have hK_cont : Continuous K_fun := by
    let D₁ : Set T := {q | q.1.1 = qCenter}
    let D₂ : Set T := {q | q.1.2 ∈ unitCubeBoundary (r + k)}
    have hD₁ : IsClosed D₁ :=
      isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    have hD₂ : IsClosed D₂ :=
      (isClosed_unitCubeBoundary (r + k)).preimage (continuous_snd.comp continuous_subtype_val)
    refine continuous_of_closed_cover hD₁ hD₂ (fun q ↦ q.2) K_fun ?_ ?_
    · have heq : (fun q : D₁ ↦ K_fun q.1) = fun q : D₁ ↦ h₀ q.1.1.2 := by
        funext q; dsimp only [K_fun]
        have hq2 : q.1.1.1 = qCenter := q.2
        simp only [hq2, ↓reduceDIte]
      rw [heq]
      exact h₀.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    · have heq : (fun q : D₂ ↦ K_fun q.1) =
          fun q : D₂ ↦ H_bdry_fun (q.1.1.1, ⟨q.1.1.2, q.2⟩) := by
        funext q; dsimp only [K_fun]
        split_ifs with hq
        · rw [hq]; exact hh₀ ⟨q.1.1.2, q.2⟩
        · rfl
      rw [heq]
      exact hH_bdry_cont.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  let hMap : C(V × (Fin k → unitInterval), stageTarget n) :=
    ⟨fun p ↦ K_fun ⟨R₃ (splitHomeo p), hR₃_mem (splitHomeo p)⟩,
      hK_cont.comp ((hR₃_cont.comp splitHomeo.continuous).subtype_mk _)⟩
  -- Helper: on any `(x, y)` with `x ∈ ∂` or `y ∈ ∂`, `hMap (x, y) = H_bdry_fun (splitHomeo (x,
  -- y))`.
  have hhMap_bdry (x : V) (y : Fin k → unitInterval)
      (hxy : x.1 ∈ unitCubeBoundary (n + 1) ∨ y ∈ unitCubeBoundary k) :
      let q := splitHomeo (x, y)
      ∃ hz : q.2 ∈ unitCubeBoundary (r + k), hMap (x, y) = H_bdry_fun (q.1, ⟨q.2, hz⟩) := by
    intro q
    have hp : (fromAZ_x q.1 q.2, fromAZ_y q.2) = (x, y) := splitHomeo.left_inv (x, y)
    have hxy' : (fromAZ_x q.1 q.2).1 ∈ unitCubeBoundary (n + 1) ∨
        fromAZ_y q.2 ∈ unitCubeBoundary k := by
      have hx' : fromAZ_x q.1 q.2 = x := congrArg Prod.fst hp
      have hy' : fromAZ_y q.2 = y := congrArg Prod.snd hp
      rw [hx', hy']; exact hxy
    have hz : q.2 ∈ unitCubeBoundary (r + k) := (hbdry_iff q.1 q.2).1 hxy'
    refine ⟨hz, ?_⟩
    have hm1 : mFac q = 1 := by
      apply le_antisymm (hm_le_one q)
      obtain ⟨l, hl⟩ := hz
      exact le_trans (by rw [(two_abs_sub_half_eq_one_iff (q.2 l)).2 hl])
        ((le_finMax (fun l' ↦ 2 * |(q.2 l' : ℝ) - 1 / 2|) l).trans (le_max_right _ _))
    have hfix : R₃ q = q := hR₃_fix q hm1
    have hsub : (⟨R₃ q, hR₃_mem q⟩ : T) = ⟨q, Or.inr hz⟩ := Subtype.ext hfix
    change K_fun ⟨R₃ q, hR₃_mem q⟩ = H_bdry_fun (q.1, ⟨q.2, hz⟩)
    rw [hsub]
    dsimp only [K_fun]
    split_ifs with hq
    · rw [hq]; exact hh₀ ⟨q.2, hz⟩
    · rfl
  refine ⟨hMap, ?_, ?_⟩
  · intro x y
    obtain ⟨hz, heq⟩ := hhMap_bdry x y.1 (Or.inr y.2)
    rw [heq]
    have hp : (fromAZ_x (splitHomeo (x, y.1)).1 (splitHomeo (x, y.1)).2,
        fromAZ_y (splitHomeo (x, y.1)).2) = (x, y.1) := splitHomeo.left_inv (x, y.1)
    have hx_eq : fromAZ_x (splitHomeo (x, y.1)).1 (splitHomeo (x, y.1)).2 = x :=
      congrArg Prod.fst hp
    have hy_eq : fromAZ_y (splitHomeo (x, y.1)).2 = y.1 := congrArg Prod.snd hp
    dsimp only [H_bdry_fun]
    split_ifs with hx
    · have hx' : x.1 ∈ unitCubeBoundary (n + 1) := hx_eq ▸ hx
      rw [hg x y hx']
      exact congrArg (stageBoundaryMap n) (Subtype.ext (congrArg (fun u : V ↦ u.1) hx_eq))
    · exact congrArg g (Prod.ext hx_eq (Subtype.ext hy_eq))
  · intro x y hx
    obtain ⟨hz, heq⟩ := hhMap_bdry x y (Or.inl hx)
    rw [heq]
    have hp : (fromAZ_x (splitHomeo (x, y)).1 (splitHomeo (x, y)).2,
        fromAZ_y (splitHomeo (x, y)).2) = (x, y) := splitHomeo.left_inv (x, y)
    have hx_eq : fromAZ_x (splitHomeo (x, y)).1 (splitHomeo (x, y)).2 = x :=
      congrArg Prod.fst hp
    have hx' : (fromAZ_x (splitHomeo (x, y)).1 (splitHomeo (x, y)).2).1 ∈
        unitCubeBoundary (n + 1) := hx_eq.symm ▸ hx
    dsimp only [H_bdry_fun]
    simp only [hx', ↓reduceDIte]
    exact congrArg (stageBoundaryMap n) (Subtype.ext (congrArg (fun u : V ↦ u.1) hx_eq))

/-- **Unified cube-box filler**: for any `n`, `k`, `M` with `k + 1 ≤ M ≤ n + 1` and any
`J : Fin M → BasicUnitInterval`, every boundary map on `cubeOpenBox hM J × ∂([0, 1]^k)` agreeing
with `stageBoundaryMap n` over `∂([0, 1]^{n + 1})` extends to `cubeOpenBox hM J × [0, 1]^k`. -/
private theorem exists_cube_box_filler {n M k : ℕ} (hM : M ≤ n + 1) (hkM : k + 1 ≤ M)
    (J : Fin M → BasicUnitInterval)
    (g : C(cubeOpenBox hM J × unitCubeBoundary k, stageTarget n))
    (hg : ∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
      g (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) :
    ∃ h : C(cubeOpenBox hM J × (Fin k → unitInterval), stageTarget n),
      (∀ (x : cubeOpenBox hM J) (y : unitCubeBoundary k), h (x, y.1) = g (x, y)) ∧
      (∀ (x : cubeOpenBox hM J) (y : Fin k → unitInterval) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
        h (x, y) = stageBoundaryMap n ⟨x.1, hx⟩) := by
  by_cases hedge : ∃ i₀ : Fin M, match J i₀ with | .mid _ _ _ _ _ => False | _ => True
  · exact exists_cube_box_filler_edge hM J hedge g hg
  · refine exists_cube_box_filler_interior hM hkM J ?_ g hg
    intro i
    cases hJi : J i with
    | left b hb0 hb1 => exact (hedge ⟨i, by rw [hJi]; trivial⟩).elim
    | right a ha0 ha1 => exact (hedge ⟨i, by rw [hJi]; trivial⟩).elim
    | mid a b ha0 hab hb1 => exact ⟨a, b, ha0, hab, hb1, rfl⟩

section StageSheafBoxFiller

open scoped Simplicial

/-- Naturality of `(relativeSingularHomEquiv p _ U).symm` in the finite simplicial set `K`. -/
private theorem precomp_relativeSingularHomEquiv_symm {X : TopCat.{u}} (p : Over X)
    {K₁ K₂ : SSet.{u}} [K₁.Finite] [K₂.Finite] (ι : K₁ ⟶ K₂) (U : Opens X)
    (h : { g : C(U × toTop.obj K₂, p.left) // ∀ z, p.hom (g z) = (z.1 : X) }) :
    ι ≫ (relativeSingularHomEquiv p K₂ U).symm h =
      (relativeSingularHomEquiv p K₁ U).symm
        ⟨h.1.comp ((ContinuousMap.id _).prodMap (toTop.map ι).hom), fun _ ↦ h.2 _⟩ := by
  ext m b
  apply Subtype.ext
  ext z
  change h.1 (z.1, realizationPoint (d := m.unop.len) (ι.app m b) z.2) =
    h.1 (z.1, toTop.map ι (realizationPoint (d := m.unop.len) b z.2))
  exact congrArg (fun t ↦ h.1 (z.1, t)) (realizationPoint_naturality ι b z.2).symm

/-- **Uniform box fillers for `stageSheaf n`**: for every `n`, `k`, `M` with `k + 1 ≤ M ≤ n + 1`
and every basic open box `V = liftedCubeOpenBox hM J`, EVERY boundary map
`g : ∂Δ[k] ⟶ (stageSheaf n)(V)` admits a filler `h : Δ[k] ⟶ (stageSheaf n)(V)` on the
*same* open box `V` (without shrinking `V`). -/
theorem exists_stageSheaf_box_filler {n M k : ℕ} (hM : M ≤ n + 1) (hkM : k + 1 ≤ M)
    (J : Fin M → BasicUnitInterval)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (stageSheaf.{u} n) (liftedCubeOpenBox.{u} hM J)) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections (stageSheaf.{u} n) (liftedCubeOpenBox.{u} hM J),
      (SSet.boundary k).ι ≫ h = g := by
  let V := liftedCubeOpenBox.{u} hM J
  let hV := mem_liftedParacompactOpens_liftedCubeOpenBox.{u} hM J
  let XU : TopCat.{u} := TopCat.of (ULift.{u, 0} (Fin (n + 1) → unitInterval))
  let VU : Opens XU := Homeomorph.ulift.opensCongr V
  let V0 : Opens (Fin (n + 1) → unitInterval) := cubeOpenBox hM J
  let eV : V0 ≃ₜ VU :=
    { toFun := fun x ↦ ⟨ULift.up x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1.down, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _ }
  let A_n : Set XU := Homeomorph.ulift ⁻¹' unitCubeBoundary (n + 1)
  let f₀_n : C(A_n, stageTarget n) := (stageBoundaryMap n).comp
    ⟨fun x ↦ ⟨x.1.down, x.2⟩,
      (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _⟩
  let gSec := extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
    (toTop.obj (∂Δ[k] : SSet.{u}))
    (relativeSingularSheafHomEquiv (stageExtensionOver.{u} n) (∂Δ[k] : SSet.{u}) hV g)
  let gCube : C(V0 × unitCubeBoundary k, stageTarget n) :=
    gSec.1.comp ((eV : C(V0, VU)).prodMap (unitCubeBoundarySimplexHomeo.{u} k : C(_, _)))
  have hgCube : ∀ (x : V0) (y : unitCubeBoundary k) (hx : x.1 ∈ unitCubeBoundary (n + 1)),
      gCube (x, y) = stageBoundaryMap n ⟨x.1, hx⟩ := by
    intro x y hx
    exact gSec.2 (eV x, unitCubeBoundarySimplexHomeo.{u} k y) hx
  obtain ⟨hCube, hh_bdry, hh_edge⟩ := exists_cube_box_filler hM hkM J gCube hgCube
  let hSec : { f : C(VU × toTop.obj (Δ[k] : SSet.{u}), stageTarget n) //
      ∀ z (h : (z.1 : XU) ∈ A_n), f z = f₀_n ⟨z.1, h⟩ } :=
    ⟨hCube.comp ((eV.symm : C(VU, V0)).prodMap ((unitCubeSimplexHomeo.{u} k).symm : C(_, _))),
      fun z hz ↦ hh_edge (eV.symm z.1) ((unitCubeSimplexHomeo.{u} k).symm z.2) hz⟩
  let hOver := (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
    (toTop.obj (Δ[k] : SSet.{u}))).symm hSec
  let h : (Δ[k] : SSet.{u}) ⟶ sheafSections (stageSheaf.{u} n) V :=
    (relativeSingularSheafHomEquiv (stageExtensionOver.{u} n) (Δ[k] : SSet.{u}) hV).symm hOver
  refine ⟨h, ?_⟩
  apply (relativeSingularSheafHomEquiv (stageExtensionOver.{u} n) (∂Δ[k] : SSet.{u}) hV).injective
  have hcomp : ((SSet.boundary k).ι ≫ h) ≫
      eqToHom (sheafSections_relativeSingularSheaf (stageExtensionOver.{u} n) hV) =
      (SSet.boundary k).ι ≫ (relativeSingularHomEquiv (stageExtensionOver.{u} n) (Δ[k] : SSet.{u})
        VU).symm
        hOver := by
    rw [Category.assoc]
    change (SSet.boundary k).ι ≫
        ((relativeSingularHomEquiv _ _ VU).symm hOver ≫
          eqToHom (sheafSections_relativeSingularSheaf _ hV).symm) ≫
        eqToHom (sheafSections_relativeSingularSheaf _ hV) = _
    simp
    rfl
  change relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[k] : SSet.{u}) VU
      (((SSet.boundary k).ι ≫ h) ≫
        eqToHom (sheafSections_relativeSingularSheaf (stageExtensionOver.{u} n) hV)) = _
  rw [hcomp, precomp_relativeSingularHomEquiv_symm, Equiv.apply_symm_apply]
  apply (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
    (toTop.obj (∂Δ[k] : SSet.{u}))).injective
  apply Subtype.ext
  ext ⟨u, t⟩
  obtain ⟨y, rfl⟩ := (unitCubeBoundarySimplexHomeo.{u} k).surjective t
  change hCube (eV.symm u, (unitCubeSimplexHomeo.{u} k).symm
      (toTop.map (SSet.boundary k).ι (unitCubeBoundarySimplexHomeo.{u} k y))) =
    gSec.1 (u, unitCubeBoundarySimplexHomeo.{u} k y)
  rw [← unitCubeSimplexHomeo_boundary k y, Homeomorph.symm_apply_apply, hh_bdry]
  rfl

end StageSheafBoxFiller

end

end ProperBaseChangeCounterexample
end HigherToposTheory
