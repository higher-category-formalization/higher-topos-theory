module

public import HigherToposTheory.Chapter2.LeftMappingSpaces
public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.CompleteLattice.Basic

import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Foundations.SimplicialHomotopyGroupRecognition
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Complete-lattice collapse obstruction for legacy `hasUniversalColimits_tfae` (Hub #3185)

The legacy global wrappers `HigherToposTheory.hasUniversalColimits_tfae` and
`HigherToposTheory.hasUniversalColimits_iff_cartesianTransformation`
(`HigherToposTheory/Chapter6/UniversalColimits.lean`) assume that a quasicategory
`X : SSet.{u}` admits colimits of every shape in its own universe:
```lean
∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c
```
Following the proof strategy posted by Keima Akasaka (`@Yonoha`) on
[Hub #3185](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3185#issuecomment-8044853033),
this module formalizes the full `∞`-categorical collapse obstruction and its exact sharpness:

1. **Uniform cardinal bound in universe `u`** (`SimplexIndex`,
   `leftMappingSpaceSimplexInj`, `rightMappingSpaceSimplexInj`,
   `not_injective_boolFun_piZero_leftMappingSpace`,
   `not_injective_boolFun_homotopyGroup_leftMappingSpace`):
   With `I := Σ n : ℕ, X _⦋n⦌ : Type u`, every degree `n` of `leftMappingSpace x y` and
   `rightMappingSpace x y` injects into `X _⦋n + 1⦌` and hence into `I`, so neither `π₀` nor any
   higher simplicial homotopy group `π_{n+1}` admits an injection from `I → Bool`.
2. **Cantor obstruction in every homotopy degree**
   (`subsingleton_piZero_leftMappingSpace_of_coproducts`,
   `subsingleton_homotopyGroup_leftMappingSpace_of_coproducts`,
   `isHomotopyTruncated_neg_one_leftMappingSpace_of_coproducts`,
   `isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts`,
   `subsingleton_homotopyCategory_hom_of_coproducts`):
   Assuming merely `I`-indexed coproducts (a fortiori the legacy hypothesis `hColim`), the
   mapping-space product decomposition for a coproduct forces every mapping space of `X` to have
   subsingleton `π₀` and subsingleton `π_{n+1}` for all `n : ℕ`, hence to be `(-1)`-truncated
   (empty or weakly contractible).
3. **Exact complete-lattice collapse and sharpness**
   (`CollapsePoset`, `toCollapsePosetNerve`,
   `isCategoricalEquivalence_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one`,
   `completeLatticeCollapsePoset`, `exists_isInfinityColimit_nerve_completeLattice`,
   `isCartesianFibration_arrowTarget_nerve_completeLattice`,
   `exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence`,
   `hasUniversalColimits_tfae_hypotheses_iff_exists_completeLattice_equivalence`):
   A quasicategory `X : SSet.{u}` satisfies `∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c`
   if and only if `X` is categorically equivalent to `nerve P` for a `u`-small `CompleteLattice P`
   (constructed directly on the quotient poset `CollapsePoset X` of vertex equivalence classes).
   The pullback fibration premise `hp` of `hasUniversalColimits_tfae` is automatic for any such `X`.
4. **Separation from thin homotopy categories** (`kZMod2Two`, `kZMod2TwoBase`,
   `subsingleton_homotopyCategory_hom_kZMod2Two`,
   `not_subsingleton_piOne_rightMappingSpace_kZMod2Two`,
   `not_isHomotopyTruncated_neg_one_rightMappingSpace_kZMod2Two`,
   `not_exists_coproducts_kZMod2Two`, `not_exists_isInfinityColimit_forall_kZMod2Two`):
   The small Kan model `K(ℤ/2, 2) = SimplicialEilenbergMacLane.cocycles (ZMod 2) 2 : SSet.{0}` has
   a thin (in fact trivial) homotopy category, yet its endomorphism right mapping space has
   nontrivial `π₁` (witnessed directly by a `2`-cocycle whose coboundary obstruction is `1 ≠ 0`
   in `ZMod 2`), so it cannot admit even `SimplexIndex`-indexed coproducts.

## Scope & relation to HTT Lemma 6.1.3.3

This obstruction applies strictly to the legacy same-universe global wrappers
`hasUniversalColimits_tfae` and `hasUniversalColimits_iff_cartesianTransformation`. It does **not**
apply to the corrected small-universe theorem `hasSmallUniversalColimits_tfae.{u, w}`
(`HigherToposTheory/Chapter6/SmallUniversalColimits.lean`) at `w < u` (e.g. `spaces.{w} : SSet.{w + 1}`),
and does not alter HTT 6.1.3.3 ledger coverage.

## Attribution

The uniform `Σ n : ℕ, X _⦋n⦌` cardinal bound, higher-homotopy-group Cantor argument, complete-lattice
collapse equivalence and sharpness characterization, and the `K(ℤ/2, 2)` separation from thin
homotopy categories follow the mathematical analysis by Keima Akasaka (`@Yonoha`) in
[Hub #3185](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3185#issuecomment-8044853033).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse arrowEndpoint
    exists_edge_of_homotopyCategory_hom isIso_toKanHomotopyCategory_map_iff_of_kan
    kanComplex_standardPoint leftMappingSpace leftMappingSpace_kanComplex toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.UniversalColimitsCollapseObstruction

noncomputable section

/-! ## Section 1: Uniform cardinal bound and Cantor obstruction lemma -/

section UniformBound

/-- The uniform `u`-small index type `Σ n : ℕ, X _⦋n⦌` collecting all simplices of `X : SSet.{u}`
across all dimensions. -/
abbrev SimplexIndex (X : SSet.{u}) : Type u :=
  Σ n : ℕ, X _⦋n⦌

/-- Pure Cantor obstruction: if `β` injects into `α` and surjects onto `γ`, then `α → Bool`
cannot inject into `γ`. -/
theorem not_injective_boolFun_of_surjective_of_injective {α β γ : Type u}
    (ι : β → α) (hι : Function.Injective ι)
    (q : β → γ) (hq : Function.Surjective q)
    (f : (α → Bool) → γ) : ¬ Function.Injective f := by
  classical
  intro hf
  let g : α → Bool := fun a ↦
    if h : ∃ b : β, ι b = a then
      if h' : ∃ k : α → Bool, f k = q h.choose then !(h'.choose a) else false
    else false
  obtain ⟨b, hb⟩ := hq (f g)
  have h1 : ∃ b' : β, ι b' = ι b := ⟨b, rfl⟩
  have hb_eq : h1.choose = b := hι h1.choose_spec
  have h2 : ∃ k : α → Bool, f k = q h1.choose := ⟨g, by rw [hb_eq, hb]⟩
  have hk_eq : h2.choose = g := hf (by rw [h2.choose_spec, hb_eq, hb])
  have hga : g (ι b) = !(g (ι b)) := by
    change (if h : ∃ b' : β, ι b' = ι b then
      if h' : ∃ k : α → Bool, f k = q h.choose then !(h'.choose (ι b)) else false
    else false) = !(g (ι b))
    rw [dite_eq_left h1, dite_eq_left h2, hk_eq]
  cases hval : g (ι b) <;> simp [hval] at hga

/-- Every `n`-simplex of `leftMappingSpace x y` injects into `X _⦋0 + n + 1⦌` via
`Δ[0] ⋆ Δ[n] ≅ Δ[0 + n + 1]`. -/
def leftMappingSpaceSimplexToAmbient {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (leftMappingSpace x y) _⦋n⦌ → X _⦋0 + n + 1⦌ :=
  fun σ ↦ SSet.yonedaEquiv
    ((simplicialJoinStdIso.{u} 0 n).inv ≫
      (simplicialUndercategoryFiberHomEquiv (SSet.const x) (SSet.const y) (Δ[n] : SSet.{u})
        (SSet.yonedaEquiv.symm σ ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv)).val)

theorem injective_leftMappingSpaceSimplexToAmbient {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    Function.Injective (leftMappingSpaceSimplexToAmbient x y n) := by
  intro σ₁ σ₂ h
  have h1 := SSet.yonedaEquiv.injective h
  have h2 := (cancel_epi (simplicialJoinStdIso.{u} 0 n).inv).1 h1
  have h3 := (simplicialUndercategoryFiberHomEquiv (SSet.const x) (SSet.const y) (Δ[n] : SSet.{u})).injective
    (Subtype.ext h2)
  have h4 := (cancel_mono (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv).1 h3
  exact SSet.yonedaEquiv.symm.injective h4

/-- Uniform injection of `(leftMappingSpace x y) _⦋n⦌` into `SimplexIndex X`. -/
def leftMappingSpaceSimplexInj {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (leftMappingSpace x y) _⦋n⦌ → SimplexIndex X :=
  fun σ ↦ ⟨0 + n + 1, leftMappingSpaceSimplexToAmbient x y n σ⟩

theorem injective_leftMappingSpaceSimplexInj {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    Function.Injective (leftMappingSpaceSimplexInj x y n) := by
  intro σ₁ σ₂ h
  have h' : leftMappingSpaceSimplexToAmbient x y n σ₁ = leftMappingSpaceSimplexToAmbient x y n σ₂ := by
    simpa [leftMappingSpaceSimplexInj] using h
  exact injective_leftMappingSpaceSimplexToAmbient x y n h'

/-- Every `n`-simplex of `HigherToposTheory.rightMappingSpace x y` injects into `X _⦋n + 1⦌`. -/
def rightMappingSpaceSimplexToAmbient {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (HigherToposTheory.rightMappingSpace x y) _⦋n⦌ → X _⦋n + 1⦌ :=
  fun σ ↦ SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x y n (SSet.yonedaEquiv.symm σ)).val

theorem injective_rightMappingSpaceSimplexToAmbient {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    Function.Injective (rightMappingSpaceSimplexToAmbient x y n) := by
  intro σ₁ σ₂ h
  exact SSet.yonedaEquiv.symm.injective
    ((rightMappingSpaceStdSimplexEquiv x y n).injective (Subtype.ext (SSet.yonedaEquiv.injective h)))

/-- Uniform injection of `(HigherToposTheory.rightMappingSpace x y) _⦋n⦌` into `SimplexIndex X`. -/
def rightMappingSpaceSimplexInj {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (HigherToposTheory.rightMappingSpace x y) _⦋n⦌ → SimplexIndex X :=
  fun σ ↦ ⟨n + 1, rightMappingSpaceSimplexToAmbient x y n σ⟩

theorem injective_rightMappingSpaceSimplexInj {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    Function.Injective (rightMappingSpaceSimplexInj x y n) := by
  intro σ₁ σ₂ h
  have h' : rightMappingSpaceSimplexToAmbient x y n σ₁ =
      rightMappingSpaceSimplexToAmbient x y n σ₂ := by
    simpa [rightMappingSpaceSimplexInj] using h
  exact injective_rightMappingSpaceSimplexToAmbient x y n h'

/-- No map `(SimplexIndex X → Bool) → π₀ (leftMappingSpace x y)` can be injective. -/
theorem not_injective_boolFun_piZero_leftMappingSpace {X : SSet.{u}} (x y : X _⦋0⦌)
    (f : (SimplexIndex X → Bool) → π₀ (leftMappingSpace x y)) : ¬ Function.Injective f :=
  not_injective_boolFun_of_surjective_of_injective
    (leftMappingSpaceSimplexInj x y 0)
    (injective_leftMappingSpaceSimplexInj x y 0)
    π₀.mk π₀.mk_surjective f

/-- No map `(SimplexIndex X → Bool) → SimplicialHomotopyGroup (leftMappingSpace x y) n b` can be
injective. -/
theorem not_injective_boolFun_homotopyGroup_leftMappingSpace {X : SSet.{u}} (x y : X _⦋0⦌)
    (n : ℕ) (b : (leftMappingSpace x y) _⦋0⦌)
    (f : (SimplexIndex X → Bool) → SimplicialHomotopyGroup (leftMappingSpace x y) n b) :
    ¬ Function.Injective f :=
  not_injective_boolFun_of_surjective_of_injective
    (fun p : (leftMappingSpace x y).PtSimplex n b ↦
      leftMappingSpaceSimplexInj x y n (SSet.yonedaEquiv p.map))
    (fun p₁ p₂ h ↦ by
      have h1 := SSet.yonedaEquiv.injective (injective_leftMappingSpaceSimplexInj x y n h)
      ext : 1
      exact h1)
    SimplicialHomotopyGroup.mk SimplicialHomotopyGroup.mk_surjective f

end UniformBound

/-! ## Section 2: Coproduct mapping-space fibers and Cantor in every homotopy degree -/

section CoproductCantor

/-- Strict fiber projection from `simplicialUndercategoryFiber (Sigma.desc (fun i ↦ const (f i))) (const y)`
to the `i`-th factor `leftMappingSpace (f i) y`. -/
private def coproductFiberProj {I : Type u} {X : SSet.{u}} (f : I → X _⦋0⦌) (y : X _⦋0⦌) (i : I) :
    simplicialUndercategoryFiber (Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X)))
        (SSet.const y) ⟶
      leftMappingSpace (f i) y :=
  simplicialUndercategoryFiberRestrictTo
      (Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X)))
      (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i)
      (Sigma.ι_comp_desc _ i) (SSet.const y) ≫
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace (f i) y).hom

/-- Universal tupling into the strict undercategory fiber over a coproduct of points. -/
private def coproductFiberTuple {I : Type u} {X T : SSet.{u}} (f : I → X _⦋0⦌) (y : X _⦋0⦌)
    (g : ∀ i : I, T ⟶ leftMappingSpace (f i) y) :
    T ⟶ simplicialUndercategoryFiber
      (Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X))) (SSet.const y) :=
  let q : ∀ j : I, (Δ[0] : SSet.{u}) ⟶ X := fun j ↦ SSet.const (f j)
  let h : ∀ j : I, T ⟶ simplicialUndercategory (q j) := fun j ↦
    g j ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (f j) y).inv ≫
      pullback.fst (simplicialUndercategoryProjection (q j)) (SSet.const y)
  have hh (j : I) : h j ≫ simplicialUndercategoryProjection (q j) = SSet.const y := by
    dsimp only [h]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
      SSet.comp_const]
  let u : T ⟶ simplicialUndercategory (Sigma.desc q) :=
    (simplicialUndercategoryCoproductHomEquiv q T).symm ⟨(SSet.const y, h), hh⟩
  have hu : u ≫ simplicialUndercategoryProjection (Sigma.desc q) =
      stdSimplex.isTerminalObj₀.from T ≫ SSet.const y := by
    rw [← simplicialUndercategoryCoproductHomEquiv_apply_fst q u]
    change ((simplicialUndercategoryCoproductHomEquiv q T)
      ((simplicialUndercategoryCoproductHomEquiv q T).symm ⟨(SSet.const y, h), hh⟩)).val.1 = _
    rw [Equiv.apply_symm_apply, SSet.comp_const]
  pullback.lift u (stdSimplex.isTerminalObj₀.from T) hu

private theorem coproductFiberTuple_proj {I : Type u} {X T : SSet.{u}} (f : I → X _⦋0⦌) (y : X _⦋0⦌)
    (g : ∀ i : I, T ⟶ leftMappingSpace (f i) y) (i : I) :
    coproductFiberTuple f y g ≫ coproductFiberProj f y i = g i := by
  let q : ∀ j : I, (Δ[0] : SSet.{u}) ⟶ X := fun j ↦ SSet.const (f j)
  rw [coproductFiberProj, ← Category.assoc, ← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [Category.assoc, simplicialUndercategoryFiberRestrictTo,
      simplicialUndercategoryFiberChange_fst, ← Category.assoc, coproductFiberTuple,
      pullback.lift_fst]
    let u := (simplicialUndercategoryCoproductHomEquiv q T).symm ⟨(SSet.const y, fun j ↦
      g j ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (f j) y).inv ≫
        pullback.fst (simplicialUndercategoryProjection (q j)) (SSet.const y)),
      fun j ↦ by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
          SSet.comp_const]⟩
    have hsnd := simplicialUndercategoryCoproductHomEquiv_apply_snd q u i
    have heq : (simplicialUndercategoryCoproductHomEquiv q T u).val.2 i =
        g i ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (f i) y).inv ≫
          pullback.fst (simplicialUndercategoryProjection (q i)) (SSet.const y) := by
      dsimp only [u]
      rw [Equiv.apply_symm_apply]
    have hfin := hsnd.symm.trans heq
    simpa only [Category.assoc] using hfin
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem coproductFiber_hom_ext {I : Type u} {X T : SSet.{u}} (f : I → X _⦋0⦌) (y : X _⦋0⦌)
    {u v : T ⟶ simplicialUndercategoryFiber
      (Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X))) (SSet.const y)}
    (h : ∀ i : I, u ≫ coproductFiberProj f y i = v ≫ coproductFiberProj f y i) : u = v := by
  let q : ∀ j : I, (Δ[0] : SSet.{u}) ⟶ X := fun j ↦ SSet.const (f j)
  apply pullback.hom_ext
  · apply (simplicialUndercategoryCoproductHomEquiv q T).injective
    apply Subtype.ext
    apply Prod.ext
    · rw [simplicialUndercategoryCoproductHomEquiv_apply_fst q,
        simplicialUndercategoryCoproductHomEquiv_apply_fst q,
        Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const]
    · funext i
      rw [simplicialUndercategoryCoproductHomEquiv_apply_snd q,
        simplicialUndercategoryCoproductHomEquiv_apply_snd q]
      have hi := congrArg (· ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (f i) y).inv ≫
        pullback.fst (simplicialUndercategoryProjection (q i)) (SSet.const y)) (h i)
      dsimp only [coproductFiberProj, simplicialUndercategoryFiberRestrictTo] at hi
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hi
      rw [simplicialUndercategoryFiberChange_fst] at hi
      simpa only [Category.assoc] using hi
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A coproduct `c` of a family `f : I → X _⦋0⦌` produces a colimit cone `q` on `∐ Δ[0]` whose
apex `z` has a simplicial homotopy equivalence `leftMappingSpace z y ⟶ coproductFiber f y`
for every target vertex `y : X _⦋0⦌`. -/
private theorem exists_coproduct_mappingSpace_equiv {I : Type u} {X : SSet.{u}} [X.Quasicategory]
    (f : I → X _⦋0⦌) (c : (simplicialUndercategory (discreteDiagram f)) _⦋0⦌)
    (hc : IsCoproduct f c) :
    ∃ (z : X _⦋0⦌)
      (Φ : ∀ y : X _⦋0⦌,
        leftMappingSpace z y ⟶
          simplicialUndercategoryFiber
            (Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X))) (SSet.const y)),
      (∀ y : X _⦋0⦌, HasSimplicialHomotopyInverse (Φ y)) ∧
      (∀ i : I, Nonempty (Edge (f i) z)) := by
  let p : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X :=
    Sigma.desc (fun j : I ↦ (SSet.const (f j) : (Δ[0] : SSet.{u}) ⟶ X))
  let eIso := discreteNerveIsoCoproduct I
  have hdiag : discreteDiagram f = eIso.hom ≫ p := by
    dsimp only [discreteDiagram, p, eIso]
    congr 1
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, SSet.yonedaEquiv_symm_zero]
  let q₀ : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X :=
    (simplicialUndercategoryVertexEquiv (discreteDiagram f) c).val
  have hq₀_inl : simplicialJoinInl (nerve (Discrete I)) Δ[0] ≫ q₀ = discreteDiagram f :=
    (simplicialUndercategoryVertexEquiv (discreteDiagram f) c).property
  let jIso : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ≅
      simplicialJoin (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) :=
    { hom := simplicialJoinBifunctor.map (eIso.hom ×ₘ 𝟙 Δ[0])
      inv := simplicialJoinBifunctor.map (eIso.inv ×ₘ 𝟙 Δ[0])
      hom_inv_id := by
        rw [← Functor.map_comp]
        change simplicialJoinBifunctor.map ((eIso.hom ≫ eIso.inv) ×ₘ (𝟙 Δ[0] ≫ 𝟙 Δ[0])) = _
        rw [eIso.hom_inv_id, Category.id_comp]
        exact simplicialJoinBifunctor.map_id _
      inv_hom_id := by
        rw [← Functor.map_comp]
        change simplicialJoinBifunctor.map ((eIso.inv ≫ eIso.hom) ×ₘ (𝟙 Δ[0] ≫ 𝟙 Δ[0])) = _
        rw [eIso.inv_hom_id, Category.id_comp]
        exact simplicialJoinBifunctor.map_id _ }
  let q : simplicialJoin (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ X :=
    jIso.inv ≫ q₀
  have hq_inl : colimitConeDiagram q = p := by
    dsimp only [colimitConeDiagram, q, jIso]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hq₀_inl, hdiag,
      ← Category.assoc, eIso.inv_hom_id, Category.id_comp]
  have hq_colim : IsColimitDiagram q := by
    let uChange := simplicialUndercategoryChange (r := discreteDiagram f) p eIso.hom (𝟙 X)
      (by rw [Category.comp_id, hdiag])
    let uChangeInv := simplicialUndercategoryChange (r := p) (discreteDiagram f) eIso.inv (𝟙 X)
      (by rw [Category.comp_id, hdiag, ← Category.assoc, eIso.inv_hom_id, Category.id_comp])
    let uIso : simplicialUndercategory p ≅ simplicialUndercategory (discreteDiagram f) :=
      { hom := uChange
        inv := uChangeInv
        hom_inv_id := by
          apply (simplicialUndercategoryHomEquiv p _).injective
          apply Subtype.ext
          rw [← Category.id_comp (uChange ≫ uChangeInv), ← Category.assoc,
            simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
          simp only [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
          change simplicialJoinBifunctor.map ((eIso.inv ≫ eIso.hom) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [eIso.inv_hom_id, Category.id_comp, show (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ from rfl,
            simplicialJoinBifunctor.map_id, Category.id_comp]
        inv_hom_id := by
          apply (simplicialUndercategoryHomEquiv (discreteDiagram f) _).injective
          apply Subtype.ext
          rw [← Category.id_comp (uChangeInv ≫ uChange), ← Category.assoc,
            simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
          simp only [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
          change simplicialJoinBifunctor.map ((eIso.hom ≫ eIso.inv) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [eIso.hom_inv_id, Category.id_comp, show (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ from rfl,
            simplicialJoinBifunctor.map_id, Category.id_comp] }
    have hv : uIso.inv.app (op ⦋0⦌) c =
        (simplicialUndercategoryVertexEquiv p).symm ⟨q, hq_inl⟩ := by
      apply (simplicialUndercategoryVertexEquiv p).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      have h1 : SSet.yonedaEquiv.symm (uIso.inv.app (op ⦋0⦌) c) =
          SSet.yonedaEquiv.symm c ≫ uChangeInv :=
        (SSet.yonedaEquiv_symm_comp c uChangeInv).symm
      rw [simplicialUndercategoryVertexEquiv_apply_val, h1,
        simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← simplicialUndercategoryVertexEquiv_apply_val]
    have hinit : IsInfinityColimit p ((simplicialUndercategoryVertexEquiv p).symm ⟨q, hq_inl⟩) := by
      rw [← hv]
      exact (isInitial_iff_of_iso uIso.symm c).1 hc
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] at hinit
    exact hinit
  have hcomp := (isColimitDiagram_iff_hasSimplicialHomotopyInverse_coneFiberComposition q).1 hq_colim
  let z := colimitConeApex q
  let Φ (y : X _⦋0⦌) :
      leftMappingSpace z y ⟶ simplicialUndercategoryFiber p (SSet.const y) :=
    (colimitConeApexFiberIso q y).inv ≫ colimitConeFiberComposition q y ≫
      (eqToIso (congrArg (fun d ↦ simplicialUndercategoryFiber d (SSet.const y)) hq_inl)).hom
  refine ⟨z, Φ, fun y ↦ ?_, fun i ↦ ?_⟩
  · let : (leftMappingSpace z y).KanComplex := leftMappingSpace_kanComplex z y
    let : (simplicialUndercategoryFiber (simplicialJoinInr _ Δ[0] ≫ q) (SSet.const y)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    let : (simplicialUndercategoryFiber (colimitConeDiagram q) (SSet.const y)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    let : (simplicialUndercategoryFiber p (SSet.const y)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    have h1 : HasSimplicialHomotopyInverse (colimitConeApexFiberIso q y).inv :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (MorphismProperty.of_isIso _ _)
    have h2 : HasSimplicialHomotopyInverse (colimitConeFiberComposition q y) := hcomp y
    have h3 : HasSimplicialHomotopyInverse
        (eqToIso (congrArg (fun d ↦ simplicialUndercategoryFiber d (SSet.const y)) hq_inl)).hom :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (MorphismProperty.of_isIso _ _)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (Φ y)).1 (by
      dsimp only [Φ]
      rw [Functor.map_comp, Functor.map_comp]
      have : IsIso (toKanHomotopyCategory.map (colimitConeApexFiberIso q y).inv) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
      have : IsIso (toKanHomotopyCategory.map (colimitConeFiberComposition q y)) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
      have : IsIso (toKanHomotopyCategory.map
        (eqToIso (congrArg (fun d ↦ simplicialUndercategoryFiber d (SSet.const y)) hq_inl)).hom) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h3
      infer_instance)
  · let leg : (Δ[1] : SSet.{u}) ⟶ X :=
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ×ₘ 𝟙 Δ[0]) ≫ q
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ leg = SSet.const (f i) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply congrArg stdSimplex.map
        ext j
        fin_cases j
        rfl
      change stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ×ₘ 𝟙 Δ[0]) ≫ q = _
      rw [← Category.assoc, ← Category.assoc, h1, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc]
      change Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ colimitConeDiagram q = _
      rw [hq_inl, Sigma.ι_comp_desc]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ leg = SSet.const z := by
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply congrArg stdSimplex.map
        ext j
        fin_cases j
        rfl
      change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ×ₘ 𝟙 Δ[0]) ≫ q = _
      rw [← Category.assoc, ← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, Category.assoc]
      exact (colimitConeApex_const q).symm
    exact ⟨Edge.mk (SSet.yonedaEquiv leg)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ1, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ0, SSet.yonedaEquiv_const])⟩

/-- If `X : SSet.{u}` admits constant `SimplexIndex X`-indexed coproducts at `x`, then
`π₀ (leftMappingSpace x y)` is subsingleton for every `y`. -/
theorem subsingleton_piZero_leftMappingSpace_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌}
    (hCop : ∃ c, IsCoproduct (fun _ : SimplexIndex X ↦ x) c) :
    Subsingleton (π₀ (leftMappingSpace x y)) := by
  classical
  obtain ⟨c, hc⟩ := hCop
  obtain ⟨z, Φ, hΦ, -⟩ := exists_coproduct_mappingSpace_equiv (fun _ : SimplexIndex X ↦ x) c hc
  constructor
  intro a b
  by_contra hab
  obtain ⟨va, rfl⟩ := π₀.mk_surjective a
  obtain ⟨vb, rfl⟩ := π₀.mk_surjective b
  let F := simplicialUndercategoryFiber
    (Sigma.desc (fun _ : SimplexIndex X ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))) (SSet.const y)
  let : (leftMappingSpace z y).KanComplex := leftMappingSpace_kanComplex z y
  let : F.KanComplex := kanComplex_simplicialUndercategoryFiber _ _
  let v : (SimplexIndex X → Bool) → F _⦋0⦌ := fun ε ↦
    SSet.yonedaEquiv (coproductFiberTuple (T := (Δ[0] : SSet.{u})) (fun _ : SimplexIndex X ↦ x) y
      (fun i ↦ SSet.const (if ε i then va else vb)))
  have hv_proj (ε : SimplexIndex X → Bool) (i : SimplexIndex X) :
      (coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i).app (op ⦋0⦌) (v ε) =
        if ε i then va else vb := by
    have h1 := congrArg (SSet.yonedaEquiv (X := leftMappingSpace x y) (n := ⦋0⦌))
      (coproductFiberTuple_proj (T := (Δ[0] : SSet.{u})) (fun _ : SimplexIndex X ↦ x) y
        (fun j ↦ (SSet.const (if ε j then va else vb) : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y)) i)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  have hinjF : Function.Injective (fun ε : SimplexIndex X → Bool ↦ π₀.mk (X := F) (v ε)) := by
    intro ε₁ ε₂ h
    funext i
    have hi := congrArg (mapπ₀ (coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i)) h
    rw [mapπ₀_mk, mapπ₀_mk, hv_proj, hv_proj] at hi
    cases h1 : ε₁ i <;> cases h2 : ε₂ i
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact (hab hi.symm).elim
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact (hab hi).elim
    · rfl
  obtain ⟨Ψ, ⟨H₁⟩, ⟨H₂⟩⟩ := hΦ y
  have hΨ : HasSimplicialHomotopyInverse Ψ := ⟨Φ y, ⟨H₂⟩, ⟨H₁⟩⟩
  have hΨ_inj : Function.Injective (mapπ₀ Ψ) :=
    (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory Ψ
      ((isIso_toKanHomotopyCategory_map_iff_of_kan Ψ).2 hΨ)).1
  exact not_injective_boolFun_piZero_leftMappingSpace z y
    (fun ε ↦ mapπ₀ Ψ (π₀.mk (X := F) (v ε))) (hΨ_inj.comp hinjF)

/-- If `X : SSet.{u}` admits constant `SimplexIndex X`-indexed coproducts at `x`, then every
positive simplicial homotopy group `SimplicialHomotopyGroup (leftMappingSpace x y) (n + 1) b`
is subsingleton. -/
theorem subsingleton_homotopyGroup_leftMappingSpace_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (n : ℕ) (b : (leftMappingSpace x y) _⦋0⦌)
    (hCop : ∃ c, IsCoproduct (fun _ : SimplexIndex X ↦ x) c) :
    Subsingleton (SimplicialHomotopyGroup (leftMappingSpace x y) (n + 1) b) := by
  classical
  obtain ⟨c, hc⟩ := hCop
  obtain ⟨z, Φ, hΦ, -⟩ := exists_coproduct_mappingSpace_equiv (fun _ : SimplexIndex X ↦ x) c hc
  constructor
  intro a₁ a₂
  by_contra hne
  obtain ⟨p₁, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₁
  obtain ⟨p₂, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₂
  let F := simplicialUndercategoryFiber
    (Sigma.desc (fun _ : SimplexIndex X ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))) (SSet.const y)
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (leftMappingSpace z y).KanComplex := leftMappingSpace_kanComplex z y
  let : F.KanComplex := kanComplex_simplicialUndercategoryFiber _ _
  let bF : F _⦋0⦌ :=
    SSet.yonedaEquiv (coproductFiberTuple (T := (Δ[0] : SSet.{u})) (fun _ : SimplexIndex X ↦ x) y
      (fun _ ↦ SSet.const b))
  have hbF_proj (i : SimplexIndex X) :
      (coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i).app (op ⦋0⦌) bF = b := by
    have h1 := congrArg (SSet.yonedaEquiv (X := leftMappingSpace x y) (n := ⦋0⦌))
      (coproductFiberTuple_proj (T := (Δ[0] : SSet.{u})) (fun _ : SimplexIndex X ↦ x) y
        (fun _ ↦ (SSet.const b : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y)) i)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  let P : (SimplexIndex X → Bool) → F.PtSimplex (n + 1) bF := fun ε ↦
    { map := coproductFiberTuple (fun _ : SimplexIndex X ↦ x) y
        (fun i ↦ if ε i then p₁.map else p₂.map)
      comm := by
        apply coproductFiber_hom_ext
        intro i
        rw [Category.assoc, coproductFiberTuple_proj]
        change (∂Δ[n + 1].ι ≫ if ε i = true then p₁.map else p₂.map) =
          SSet.const bF ≫ coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i
        rw [SSet.const_comp, hbF_proj i]
        split_ifs
        · exact p₁.comm
        · exact p₂.comm }
  have hP_proj (ε : SimplexIndex X → Bool) (i : SimplexIndex X) :
      (P ε).pushforward' (coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i) b (hbF_proj i) =
        if ε i then p₁ else p₂ := by
    ext : 1
    change coproductFiberTuple (fun _ : SimplexIndex X ↦ x) y
        (fun j ↦ if ε j then p₁.map else p₂.map) ≫
      coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i = _
    rw [coproductFiberTuple_proj]
    split_ifs <;> rfl
  have hinjF : Function.Injective (fun ε : SimplexIndex X → Bool ↦
      SimplicialHomotopyGroup.mk (P ε)) := by
    intro ε₁ ε₂ h
    funext i
    have hi := congrArg
      (SimplicialHomotopyGroup.map (coproductFiberProj (fun _ : SimplexIndex X ↦ x) y i) b
        (hbF_proj i)) h
    rw [SimplicialHomotopyGroup.map_mk, SimplicialHomotopyGroup.map_mk, hP_proj, hP_proj] at hi
    cases h1 : ε₁ i <;> cases h2 : ε₂ i
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact (hne hi.symm).elim
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact (hne hi).elim
    · rfl
  obtain ⟨Ψ, ⟨H₁⟩, ⟨H₂⟩⟩ := hΦ y
  have hΨ : HasSimplicialHomotopyInverse Ψ := ⟨Φ y, ⟨H₂⟩, ⟨H₁⟩⟩
  have hΨ_inj : Function.Injective
      (SimplicialHomotopyGroup.map (n := n + 1) (x := bF) Ψ (Ψ.app (op ⦋0⦌) bF) rfl) :=
    (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse hΨ _ rfl).1
  exact not_injective_boolFun_homotopyGroup_leftMappingSpace z y (n + 1) (Ψ.app (op ⦋0⦌) bF)
    (fun ε ↦ SimplicialHomotopyGroup.map Ψ _ rfl (SimplicialHomotopyGroup.mk (P ε)))
    (hΨ_inj.comp hinjF)

/-- A Kan complex with subsingleton `π₀` and subsingleton positive simplicial homotopy groups is
`(-1)`-truncated (empty or contractible). -/
theorem isHomotopyTruncated_neg_one_of_subsingleton_groups {K : SSet.{u}} [K.KanComplex]
    (h₀ : Subsingleton (π₀ K))
    (hπ : ∀ (n : ℕ) (b : K _⦋0⦌), Subsingleton (SimplicialHomotopyGroup K (n + 1) b)) :
    IsHomotopyTruncated (-1) K := by
  classical
  rw [isHomotopyTruncated_neg_one_iff]
  by_cases hE : IsEmpty (K _⦋0⦌)
  · exact Or.inl (nonempty_isInitial_iff_isEmpty.2 hE)
  · right
    obtain ⟨b₀⟩ := not_isEmpty_iff.1 hE
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let f : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from K
    have hf₀ : Function.Bijective (mapπ₀ f) := by
      have : Nonempty (π₀ K) := ⟨π₀.mk b₀⟩
      have : Subsingleton (π₀ (Δ[0] : SSet.{u})) :=
        ⟨fun a b ↦ by
          obtain ⟨x, rfl⟩ := π₀.mk_surjective a
          obtain ⟨y, rfl⟩ := π₀.mk_surjective b
          congr 1
          exact stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
      exact Function.bijective_of_subsingleton' (mapπ₀ f)
    have hfπ (b : K _⦋0⦌) (n : ℕ) :
        Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := b) f _ rfl) := by
      have : Subsingleton (SimplicialHomotopyGroup K (n + 1) b) := hπ n b
      have : Subsingleton (SimplicialHomotopyGroup (Δ[0] : SSet.{u}) (n + 1) (f.app (op ⦋0⦌) b)) := by
        refine ⟨fun a₁ a₂ ↦ ?_⟩
        obtain ⟨p₁, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₁
        obtain ⟨p₂, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₂
        congr 1
        ext : 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      exact Function.bijective_of_subsingleton' _
    have hweq : simplicialGeometricWeakEquivalences f :=
      simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups f hf₀ hfπ
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hweq)

/-- If `X : SSet.{u}` admits constant `SimplexIndex X`-indexed coproducts at `x`, then
`leftMappingSpace x y` is `(-1)`-truncated (empty or contractible). -/
theorem isHomotopyTruncated_neg_one_leftMappingSpace_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (hCop : ∃ c, IsCoproduct (fun _ : SimplexIndex X ↦ x) c) :
    IsHomotopyTruncated (-1) (leftMappingSpace x y) := by
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  exact isHomotopyTruncated_neg_one_of_subsingleton_groups
    (subsingleton_piZero_leftMappingSpace_of_coproducts hCop)
    (fun n b ↦ subsingleton_homotopyGroup_leftMappingSpace_of_coproducts n b hCop)

/-- If `X : SSet.{u}` admits constant `SimplexIndex X`-indexed coproducts at `x`, then the Book's
`rightMappingSpace x y` is `(-1)`-truncated (empty or contractible). -/
theorem isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (hCop : ∃ c, IsCoproduct (fun _ : SimplexIndex X ↦ x) c) :
    IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y) := by
  let : (HigherToposTheory.rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  obtain ⟨g, hg⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x y
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hg (-1)).2
    (isHomotopyTruncated_neg_one_leftMappingSpace_of_coproducts hCop)

/-- In particular, the homotopy category `X.HomotopyCategory` is thin whenever `X` admits
`SimplexIndex X`-indexed coproducts. -/
theorem subsingleton_homotopyCategory_hom_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (hCop : ∃ c, IsCoproduct (fun _ : SimplexIndex X ↦ x) c) :
    Subsingleton (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  have hTr : IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y) :=
    isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts hCop
  let : (HigherToposTheory.rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have h1 := forall_simplicialGeometricWeakEquivalences_rightMappingComparison X x y
  have h2 := coherentRightMappingProjection_geometricWeakEquivalence
    (HigherToposTheory.rightMappingSpace x y)
  have hsubR : Subsingleton (π₀ (HigherToposTheory.rightMappingSpace x y)) := by
    rcases isHomotopyTruncated_neg_one_iff.1 hTr with hInit | hContr
    · refine ⟨fun a _ ↦ ?_⟩
      obtain ⟨v, _⟩ := π₀.mk_surjective a
      exact ((nonempty_isInitial_iff_isEmpty.1 hInit).false v).elim
    · let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      have hbij := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y))
        ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hContr)
      have hSubPt : Subsingleton (π₀ (Δ[0] : SSet.{u})) :=
        ⟨fun a b ↦ by
          obtain ⟨u, rfl⟩ := π₀.mk_surjective a
          obtain ⟨v, rfl⟩ := π₀.mk_surjective b
          congr 1
          exact stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
      exact hbij.1.subsingleton
  have hbij1 := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory (rightMappingComparison x y)
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h1)
  have hbij2 := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory
    (coherentRightMappingProjection.app (HigherToposTheory.rightMappingSpace x y))
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h2)
  let : Subsingleton (π₀ ((𝟭 SSet.{u}).obj (HigherToposTheory.rightMappingSpace x y))) := hsubR
  have hsubReal : Subsingleton (π₀ (rightMappingRealization.obj (HigherToposTheory.rightMappingSpace x y))) :=
    hbij2.1.subsingleton
  have hsubCoh : Subsingleton (π₀ (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
      coherentRealization coherentRealizationObjectsIso x y)) :=
    (Equiv.ofBijective _ hbij1).symm.subsingleton
  exact (coherentHomEquiv x y).symm.subsingleton

end CoproductCantor

/-! ## Section 3: Exact complete-lattice collapse and sharpness -/

section CollapsePoset

/-- Mutual reachability equivalence relation on the vertices of a quasicategory `X`. -/
@[expose] def vertexEquivSetoid (X : SSet.{u}) : Setoid (X _⦋0⦌) where
  r x y := Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ∧
    Nonempty (HomotopyCategory.mk y ⟶ HomotopyCategory.mk x)
  iseqv :=
    { refl := fun _ ↦ ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨⟨h₁.1.some ≫ h₂.1.some⟩, ⟨h₂.2.some ≫ h₁.2.some⟩⟩ }

/-- The `u`-small quotient poset of vertex equivalence classes of `X : SSet.{u}`, ordered by
existence of a morphism in `X.HomotopyCategory`. -/
@[expose] def CollapsePoset (X : SSet.{u}) : Type u :=
  Quotient (vertexEquivSetoid X)

instance instPartialOrderCollapsePoset (X : SSet.{u}) : PartialOrder (CollapsePoset X) where
  le := Quotient.lift₂ (fun x y ↦ Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y))
    (fun _ _ _ _ hx hy ↦ propext ⟨fun h ↦ ⟨hx.2.some ≫ h.some ≫ hy.1.some⟩,
      fun h ↦ ⟨hx.1.some ≫ h.some ≫ hy.2.some⟩⟩)
  le_refl := Quotient.ind fun _ ↦ ⟨𝟙 _⟩
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    ⟨h₁.some ≫ h₂.some⟩
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

/-- Quotient class of a vertex `x : X _⦋0⦌` in `CollapsePoset X`. -/
@[expose] def collapseClass {X : SSet.{u}} (x : X _⦋0⦌) : CollapsePoset X :=
  Quotient.mk (vertexEquivSetoid X) x

@[simp]
theorem collapseClass_le_iff {X : SSet.{u}} (x y : X _⦋0⦌) :
    collapseClass x ≤ collapseClass y ↔ Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  Iff.rfl

private theorem sset_map_comp_apply {X : SSet.{u}} {a b c : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (σ : X.obj a) :
    X.map g (X.map f σ) = X.map (f ≫ g) σ := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
    (d : m ⟶ n) (a : (Δ[n.len] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map d ≫ a) = X.map d.op (SSet.yonedaEquiv a) := by
  have h1 := ConcreteCategory.congr_hom (a.naturality d.op) (stdSimplex.objEquiv.symm (𝟙 n))
  have h2 : (Δ[n.len] : SSet.{u}).map d.op (stdSimplex.objEquiv.symm (𝟙 n)) =
      (stdSimplex.map d).app (op m) (stdSimplex.objEquiv.symm (𝟙 m)) := by
    apply stdSimplex.ext; intro i; rfl
  change a.app (op m) ((stdSimplex.map d).app (op m) (stdSimplex.objEquiv.symm (𝟙 m))) =
    X.map d.op (a.app (op n) (stdSimplex.objEquiv.symm (𝟙 n)))
  rw [← h2]
  exact h1

/-- The canonical simplicial map `X ⟶ nerve (CollapsePoset X)` sending each `n`-simplex to the
monotone chain of its vertex equivalence classes. -/
@[expose] def toCollapsePosetNerve (X : SSet.{u}) : X ⟶ nerve (CollapsePoset X) where
  app d := TypeCat.ofHom fun σ ↦
    { obj := fun i ↦ collapseClass (X.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
      map := fun {i j} hij ↦ homOfLE (by
        rw [collapseClass_le_iff]
        let α : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe i j (leOfHom hij)
        have hδ1 : SimplexCategory.δ (1 : Fin 2) ≫ α = SimplexCategory.const ⦋0⦌ d.unop i := by
          ext k; fin_cases k; rfl
        have hδ0 : SimplexCategory.δ (0 : Fin 2) ≫ α = SimplexCategory.const ⦋0⦌ d.unop j := by
          ext k; fin_cases k; rfl
        let e : Edge (X.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
            (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ) :=
          Edge.mk (X.map α.op σ)
            (by
              change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map α.op σ) = _
              rw [sset_map_comp_apply, ← op_comp, hδ1])
            (by
              change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map α.op σ) = _
              rw [sset_map_comp_apply, ← op_comp, hδ0])
        exact ⟨homMk e⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality {d₁ d₂} θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change collapseClass (X.map (SimplexCategory.const ⦋0⦌ d₂.unop i).op (X.map θ σ)) =
      collapseClass (X.map (SimplexCategory.const ⦋0⦌ d₁.unop (θ.unop.toOrderHom i)).op σ)
    have hθ : θ ≫ (SimplexCategory.const ⦋0⦌ d₂.unop i).op =
        (SimplexCategory.const ⦋0⦌ d₁.unop (θ.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext k; fin_cases k; rfl)
    rw [sset_map_comp_apply, hθ]

@[simp]
theorem toCollapsePosetNerve_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    nerveEquiv ((toCollapsePosetNerve X).app (op ⦋0⦌) x) = collapseClass x := by
  change collapseClass (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = collapseClass x
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i
    fin_cases i
    rfl
  rw [h, op_id]
  simp

/-- For a partial order `P`, every `rightMappingSpace` in `nerve P` has at most one simplex in
every degree. -/
private theorem subsingleton_nerve_poset_rightMappingSpace {P : Type u} [PartialOrder P]
    (x y : (nerve P) _⦋0⦌) (n : ℕ) :
    Subsingleton ((HigherToposTheory.rightMappingSpace x y) _⦋n⦌) := by
  refine ⟨fun σ₁ σ₂ ↦ ?_⟩
  apply injective_rightMappingSpaceSimplexToAmbient x y n
  let a₁ := rightMappingSpaceStdSimplexEquiv x y n (SSet.yonedaEquiv.symm σ₁)
  let a₂ := rightMappingSpaceStdSimplexEquiv x y n (SSet.yonedaEquiv.symm σ₂)
  change SSet.yonedaEquiv a₁.val = SSet.yonedaEquiv a₂.val
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have h1 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ nerve P ↦
      nerveEquiv (SSet.yonedaEquiv g)) a₁.property.2
    have h2 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ nerve P ↦
      nerveEquiv (SSet.yonedaEquiv g)) a₂.property.2
    have eval_inr (a : (Δ[n + 1] : SSet.{u}) ⟶ nerve P) :
        nerveEquiv (SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a)) =
          (SSet.yonedaEquiv a).obj (Fin.last (n + 1)) := by
      rw [yonedaEquiv_stdSimplex_map_comp]
      exact congrArg (SSet.yonedaEquiv a).obj (Fin.ext rfl)
    rw [eval_inr, SSet.yonedaEquiv_const] at h1 h2
    exact h1.trans h2.symm
  · let j : Fin (n + 1) := i.castPred hi
    have hj : (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom j = i := by
      exact Fin.castSucc_castPred i hi
    have eval_inl (a : (Δ[n + 1] : SSet.{u}) ⟶ nerve P) :
        (SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a)).obj j =
          (SSet.yonedaEquiv a).obj i := by
      rw [yonedaEquiv_stdSimplex_map_comp]
      change (SSet.yonedaEquiv a).obj ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom j) = _
      rw [hj]
    have h1 := congrArg (fun g : (Δ[n] : SSet.{u}) ⟶ nerve P ↦ (SSet.yonedaEquiv g).obj j)
      a₁.property.1
    have h2 := congrArg (fun g : (Δ[n] : SSet.{u}) ⟶ nerve P ↦ (SSet.yonedaEquiv g).obj j)
      a₂.property.1
    rw [eval_inl] at h1 h2
    exact h1.trans h2.symm

/-- Any map between two Kan complexes that are both contractible has a simplicial homotopy
inverse. -/
private theorem hasSimplicialHomotopyInverse_of_contractible {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hA : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A))
    (hB : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from B)) :
    HasSimplicialHomotopyInverse f := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
  have h1 : f ≫ stdSimplex.isTerminalObj₀.from B = stdSimplex.isTerminalObj₀.from A :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hA' : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hA
  have hB' : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hB
  have hcomp : IsIso (toKanHomotopyCategory.map f ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) := by
    rw [← Functor.map_comp, h1]
    exact hA'
  exact (isIso_comp_right_iff (toKanHomotopyCategory.map f)
    (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B))).1 hcomp

/-- Any map between two simplicial sets with empty `0`-simplices is an isomorphism, hence has a
simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_of_isEmpty {A B : SSet.{u}} (f : A ⟶ B)
    (hA : IsEmpty (A _⦋0⦌)) (hB : IsEmpty (B _⦋0⦌)) :
    HasSimplicialHomotopyInverse f := by
  obtain ⟨iA⟩ := nonempty_isInitial_iff_isEmpty.2 hA
  obtain ⟨iB⟩ := nonempty_isInitial_iff_isEmpty.2 hB
  have : IsIso f := isIso_of_isInitial iA iB f
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms f
    (MorphismProperty.of_isIso _ _)

/-- **Full faithfulness of `toCollapsePosetNerve`** whenever every right mapping space of `X` is
`(-1)`-truncated. -/
theorem isFullyFaithful_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one
    {X : SSet.{u}} [X.Quasicategory]
    (hTr : ∀ x y : X _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y)) :
    SimplicialMap.IsFullyFaithful (toCollapsePosetNerve X) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
  intro x y
  let f := toCollapsePosetNerve X
  let fx : (nerve (CollapsePoset X)) _⦋0⦌ := f.app (op ⦋0⦌) x
  let fy : (nerve (CollapsePoset X)) _⦋0⦌ := f.app (op ⦋0⦌) y
  let : (HigherToposTheory.rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (HigherToposTheory.rightMappingSpace fx fy).KanComplex := rightMappingSpace_kanComplex fx fy
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  by_cases hHom : Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
  · obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom hHom.some
    have hneX : Nonempty ((HigherToposTheory.rightMappingSpace x y) _⦋0⦌) :=
      ⟨(rightMappingSpaceIso x y).inv.app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e)⟩
    have hX : HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) := by
      rcases (isHomotopyTruncated_neg_one_iff.1 (hTr x y)) with hInit | hContr
      · exact ((nonempty_isInitial_iff_isEmpty.1 hInit).false hneX.some).elim
      · exact hContr
    have hY_iso : IsIso (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace fx fy)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      rintro ⟨⟨n⟩⟩
      rw [isIso_iff_bijective]
      have hSub := subsingleton_nerve_poset_rightMappingSpace fx fy n
      have hSubPt : Subsingleton ((Δ[0] : SSet.{u}) _⦋n⦌) :=
        ⟨fun a b ↦ stdSimplex.ext _ _ fun _ ↦ Fin.ext (by omega)⟩
      let x₀ : CollapsePoset X := nerveEquiv fx
      let y₀ : CollapsePoset X := nerveEquiv fy
      have hle : x₀ ≤ y₀ := by
        change nerveEquiv fx ≤ nerveEquiv fy
        rw [toCollapsePosetNerve_app_zero, toCollapsePosetNerve_app_zero, collapseClass_le_iff]
        exact hHom
      let c : (nerve (CollapsePoset X)) _⦋n + 1⦌ :=
        { obj := fun i ↦ if i = Fin.last (n + 1) then y₀ else x₀
          map := fun {i j} hij ↦ homOfLE (by
            split_ifs with hi hj
            · exact le_rfl
            · exfalso
              have hlt : i.val < j.val := lt_of_le_of_ne (leOfHom hij)
                (fun h ↦ hj (Fin.ext (h.symm.trans (congrArg Fin.val hi))))
              have hleJ : j.val ≤ n + 1 := Nat.lt_succ_iff.1 j.isLt
              rw [hi] at hlt
              simp only [Fin.val_last] at hlt
              omega
            · exact hle
            · exact le_rfl)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      have hneY : Nonempty ((HigherToposTheory.rightMappingSpace fx fy) _⦋n⦌) :=
        ⟨SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv fx fy n).symm
          ⟨SSet.yonedaEquiv.symm c,
            by
              apply SSet.yonedaEquiv.injective
              refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              have hi : (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i ≠ Fin.last (n + 1) :=
                Fin.castSucc_ne_last i
              rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv.apply_symm_apply c]
              change (if (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 1)
                then y₀ else x₀) = x₀
              simp [hi],
            by
              apply SSet.yonedaEquiv.injective
              refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              fin_cases i
              rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv.apply_symm_apply c]
              have hlast : (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 = Fin.last (n + 1) :=
                Fin.ext rfl
              change (if (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 = Fin.last (n + 1)
                then y₀ else x₀) = y₀
              simp [hlast]⟩)⟩
      exact Function.bijective_of_subsingleton' _
    have hY : HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace fx fy)) :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (MorphismProperty.of_isIso _ _)
    exact hasSimplicialHomotopyInverse_of_contractible _ hX hY
  · have hEmptyX : IsEmpty ((HigherToposTheory.rightMappingSpace x y) _⦋0⦌) :=
      ⟨fun v ↦ hHom ⟨homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
        ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌) v))⟩⟩
    have hEmptyY : IsEmpty ((HigherToposTheory.rightMappingSpace fx fy) _⦋0⦌) :=
      ⟨fun v ↦ by
        let e := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv fx fy
          ((rightMappingSpaceIso fx fy).hom.app (op ⦋0⦌) v)
        have hle : nerveEquiv fx ≤ nerveEquiv fy := leOfHom (CategoryTheory.nerve.homEquiv e)
        rw [toCollapsePosetNerve_app_zero, toCollapsePosetNerve_app_zero, collapseClass_le_iff] at hle
        exact hHom hle⟩
    exact hasSimplicialHomotopyInverse_of_isEmpty _ hEmptyX hEmptyY

/-- `toCollapsePosetNerve X` is always essentially surjective (in fact surjective on vertices). -/
theorem isEssentiallySurjective_toCollapsePosetNerve (X : SSet.{u}) :
    SimplicialMap.IsEssentiallySurjective (toCollapsePosetNerve X) := by
  constructor
  intro y
  let y' : CollapsePoset X := nerveEquiv (HomotopyCategory.objEquiv y)
  obtain ⟨x, hx⟩ := Quotient.exists_rep y'
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk ((toCollapsePosetNerve X).app (op ⦋0⦌) x) = y
  rw [← HomotopyCategory.objEquiv.symm_apply_apply y]
  congr 1
  apply nerveEquiv.injective
  rw [toCollapsePosetNerve_app_zero]
  exact hx

/-- **Categorical equivalence `X ≃ N(CollapsePoset X)`** for any quasicategory `X : SSet.{u}`
whose right mapping spaces are `(-1)`-truncated (in particular whenever `X` admits same-universe
`SimplexIndex X`-indexed coproducts). -/
theorem isCategoricalEquivalence_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one
    {X : SSet.{u}} [X.Quasicategory]
    (hTr : ∀ x y : X _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y)) :
    SimplicialMap.IsCategoricalEquivalence (toCollapsePosetNerve X) :=
  (SimplicialMap.isGeometricEquivalence_iff (toCollapsePosetNerve X)).2
    ⟨isFullyFaithful_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one hTr,
      isEssentiallySurjective_toCollapsePosetNerve X⟩

/-- Every subset `S : Set (CollapsePoset X)` has a least upper bound when `X : SSet.{u}` admits
all `u`-small coproducts. -/
theorem exists_isLUB_collapsePoset_of_coproducts {X : SSet.{u}} [X.Quasicategory]
    (hCop : ∀ (A : Type u) (f : A → X _⦋0⦌), ∃ c, IsCoproduct f c)
    (S : Set (CollapsePoset X)) :
    ∃ u : CollapsePoset X, IsLUB S u := by
  let rep : S → X _⦋0⦌ := fun s ↦ Quotient.out s.1
  have hrep (s : S) : collapseClass (rep s) = s.1 := Quotient.out_eq s.1
  obtain ⟨c, hc⟩ := hCop S rep
  obtain ⟨z, Φ, hΦ, hLegs⟩ := exists_coproduct_mappingSpace_equiv rep c hc
  refine ⟨collapseClass z, ?_, ?_⟩
  · intro s hs
    change (⟨s, hs⟩ : S).1 ≤ collapseClass z
    rw [← hrep ⟨s, hs⟩, collapseClass_le_iff]
    exact ⟨homMk (hLegs ⟨s, hs⟩).some⟩
  · intro w hw
    let y : X _⦋0⦌ := Quotient.out w
    have hy : collapseClass y = w := Quotient.out_eq w
    rw [← hy, collapseClass_le_iff]
    have hFam : ∀ s : S, Nonempty ((leftMappingSpace (rep s) y) _⦋0⦌) := fun s ↦ by
      have hle : collapseClass (rep s) ≤ collapseClass y := by
        rw [hrep s, hy]
        exact hw s.2
      rw [collapseClass_le_iff] at hle
      obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom hle.some
      obtain ⟨g, -⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace (rep s) y
      exact ⟨g.app (op ⦋0⦌) ((rightMappingSpaceIso (rep s) y).inv.app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (rep s) y).symm e))⟩
    let pt : (Δ[0] : SSet.{u}) ⟶
        simplicialUndercategoryFiber
          (Sigma.desc (fun j : S ↦ (SSet.const (rep j) : (Δ[0] : SSet.{u}) ⟶ X)))
          (SSet.const y) :=
      coproductFiberTuple rep y fun s ↦ SSet.const (hFam s).some
    obtain ⟨Ψ, -, -⟩ := hΦ y
    let vL : (leftMappingSpace z y) _⦋0⦌ := SSet.yonedaEquiv (pt ≫ Ψ)
    obtain ⟨g, ⟨gInv, -, -⟩⟩ :=
      exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace z y
    let vR : (LeanFormalizations.Quasicategories.rightMappingSpace z y) _⦋0⦌ :=
      (rightMappingSpaceIso z y).hom.app (op ⦋0⦌) (gInv.app (op ⦋0⦌) vL)
    exact ⟨homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv z y vR)⟩

/-- Construct a `CompleteLattice (CollapsePoset X)` whose underlying `PartialOrder` is
`instPartialOrderCollapsePoset X`, from `u`-small coproducts in `X`. -/
@[expose, instance_reducible]
def completeLatticeCollapsePoset {X : SSet.{u}} [X.Quasicategory]
    (hCop : ∀ (A : Type u) (f : A → X _⦋0⦌), ∃ c, IsCoproduct f c) :
    CompleteLattice (CollapsePoset X) :=
  letI : SupSet (CollapsePoset X) :=
    ⟨fun s ↦ (exists_isLUB_collapsePoset_of_coproducts hCop s).choose⟩
  completeLatticeOfSup (CollapsePoset X)
    (fun s ↦ (exists_isLUB_collapsePoset_of_coproducts hCop s).choose_spec)

theorem completeLatticeCollapsePoset_toPartialOrder {X : SSet.{u}} [X.Quasicategory]
    (hCop : ∀ (A : Type u) (f : A → X _⦋0⦌), ∃ c, IsCoproduct f c) :
    (completeLatticeCollapsePoset hCop).toPartialOrder = instPartialOrderCollapsePoset X :=
  rfl

/-- **Sharpness (converse)**: the nerve of any `u`-small complete lattice admits colimits of EVERY
shape `K : SSet.{u}` in the same universe `u`. -/
theorem exists_isInfinityColimit_nerve_completeLattice {P : Type u} [CompleteLattice P]
    (K : SSet.{u}) (d : K ⟶ nerve P) :
    ∃ c, IsInfinityColimit d c := by
  let u : P := sSup (Set.range (posetNerveEval d))
  let q : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.const (ComposableArrows.mk₀ u)
  let cDiag : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K Δ[0] P).symm ⟨(d, q), fun k _ ↦ le_sSup ⟨k, rfl⟩⟩
  have hcL : simplicialRightConeDiagram.app K ≫ cDiag = d := nervePosetJoinHomEquiv_symm_inl _
  have hcR : simplicialRightConePoint.app K ≫ cDiag = q := nervePosetJoinHomEquiv_symm_inr _
  have hCol : IsColimitDiagram cDiag := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ cDiag)))
      (rightConeApex cDiag)
    rw [hcL]
    have hApex : rightConeApex cDiag = u := by
      dsimp only [rightConeApex]
      change nerveEquiv ((simplicialRightConePoint.app K ≫ cDiag).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = u
      rw [hcR]
      rfl
    rw [hApex]
    exact isLUB_sSup _
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨cDiag, hcL⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hCol

/-- Every `u`-small complete lattice nerve also admits all pullbacks (so it satisfies the `hp`
hypothesis of `hasUniversalColimits_tfae` automatically). -/
theorem isCartesianFibration_arrowTarget_nerve_completeLattice (P : Type u) [CompleteLattice P] :
    IsCartesianFibration (arrowEndpoint (nerve P) 1) := by
  rw [isCartesianFibration_arrowTarget_iff_cospanLimits]
  intro d
  let m : P := sInf (Set.range (posetNerveEval d))
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.const (ComposableArrows.mk₀ m)
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ nerve P :=
    (nervePosetJoinHomEquiv (Δ[0] : SSet.{u}) Λ[2, 2] P).symm ⟨(pt, d), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hBase : simplicialJoinInr Δ[0] Λ[2, 2] ≫ q = d := nervePosetJoinHomEquiv_symm_inr _
  have hPt : simplicialJoinInl Δ[0] Λ[2, 2] ≫ q = pt := nervePosetJoinHomEquiv_symm_inl _
  have hLim : IsLimitDiagram q := by
    rw [isLimitDiagram_nerve_iff]
    change IsGLB (Set.range (posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2].toSSet ≫ q)))
      (leftConeApex q)
    rw [hBase]
    have hApex : leftConeApex q = m := by
      dsimp only [leftConeApex]
      change nerveEquiv ((simplicialJoinInl Δ[0] Λ[2, 2] ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = m
      rw [hPt]
      rfl
    rw [hApex]
    exact isGLB_sInf _
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hBase⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hLim

/-- **Main Characterization (Complete-Lattice Collapse & Sharpness, Hub #3185)**:
A quasicategory `X : SSet.{u}` satisfies the legacy same-universe colimit hypothesis of
`HigherToposTheory.hasUniversalColimits_tfae` and `hasUniversalColimits_iff_cartesianTransformation`
if and only if `X` is categorically equivalent to the nerve of a `u`-small complete lattice `P`. -/
theorem exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence
    (X : SSet.{u}) [X.Quasicategory] :
    (∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c) ↔
      ∃ (P : Type u) (_ : CompleteLattice P) (F : X ⟶ nerve P),
        SimplicialMap.IsCategoricalEquivalence F := by
  constructor
  · intro hColim
    have hCop : ∀ (A : Type u) (f : A → X _⦋0⦌), ∃ c, IsCoproduct f c :=
      fun A f ↦ hColim (nerve (Discrete A)) (discreteDiagram f)
    have hTr : ∀ x y : X _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y) :=
      fun x y ↦ isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts
        (hCop (SimplexIndex X) (fun _ ↦ x))
    exact ⟨CollapsePoset X, completeLatticeCollapsePoset hCop, toCollapsePosetNerve X,
      isCategoricalEquivalence_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one hTr⟩
  · rintro ⟨P, _, F, hF⟩ K d
    have hF' : SSet.categoricalEquivalences F :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).1 hF
    obtain ⟨G, hFG, hGF⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF'
    have hG' : SSet.categoricalEquivalences G :=
      (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨F, hGF, hFG⟩
    obtain ⟨q, hq, hCol⟩ := exists_colimitDiagram_of_categoricalEquivalences hG'
      (fun d' ↦ by
        obtain ⟨c, hc⟩ := exists_isInfinityColimit_nerve_completeLattice K d'
        exact ⟨(simplicialUndercategoryVertexEquiv d' c).val,
          (simplicialUndercategoryVertexEquiv d' c).property,
          (isInfinityColimit_iff_isColimitDiagram d' c).1 hc⟩) d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hCol

/-- Transfer of cospan limits (and hence `IsCartesianFibration (arrowEndpoint _ 1)`) along a
categorical equivalence. -/
private theorem isCartesianFibration_arrowTarget_of_categoricalEquivalences
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : SSet.categoricalEquivalences F)
    (hY : IsCartesianFibration (arrowEndpoint Y 1)) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  rw [isCartesianFibration_arrowTarget_iff_cospanLimits] at hY ⊢
  intro d
  obtain ⟨G, hFG, hGF⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF
  have hG : SSet.categoricalEquivalences G :=
    (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨F, hGF, hFG⟩
  have hGop : SSet.categoricalEquivalences (SSet.opFunctor.map G) :=
    (categoricalEquivalences_op_iff G).2 hG
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  have hconj {A B : SSet.{u}} (f : A.op ⟶ B.op) :
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app A ≫
        SSet.opFunctor.map f ≫ SSet.opFunctorCompOpFunctorIso.hom.app B) = f := by
    have h1 : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app A) =
        SSet.opFunctorCompOpFunctorIso.inv.app A.op := rfl
    have h2 : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app B) =
        SSet.opFunctorCompOpFunctorIso.hom.app B.op := rfl
    rw [Functor.map_comp, Functor.map_comp, h1, h2]
    change SSet.opFunctorCompOpFunctorIso.inv.app A.op ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map f ≫
      SSet.opFunctorCompOpFunctorIso.hom.app B.op = f
    rw [SSet.opFunctorCompOpFunctorIso.hom.naturality f]
    simp
  have hopInj {A B : SSet.{u}} {f g : A ⟶ B}
      (h : SSet.opFunctor.map f = SSet.opFunctor.map g) : f = g := by
    have h2 := congrArg (fun m ↦ SSet.opFunctorCompOpFunctorIso.inv.app A ≫
      SSet.opFunctor.map m ≫ SSet.opFunctorCompOpFunctorIso.hom.app B) h
    change SSet.opFunctorCompOpFunctorIso.inv.app A ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map f ≫
      SSet.opFunctorCompOpFunctorIso.hom.app B =
      SSet.opFunctorCompOpFunctorIso.inv.app A ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map g ≫
      SSet.opFunctorCompOpFunctorIso.hom.app B at h2
    rw [SSet.opFunctorCompOpFunctorIso.hom.naturality f,
      SSet.opFunctorCompOpFunctorIso.hom.naturality g] at h2
    simpa using h2
  have hColY : ∀ dOp : (Λ[2, 2] : SSet.{u}).op ⟶ Y.op,
      ∃ qOp : simplicialRightCone (Λ[2, 2] : SSet.{u}).op ⟶ Y.op,
        simplicialRightConeDiagram.app (Λ[2, 2] : SSet.{u}).op ≫ qOp = dOp ∧
          IsColimitDiagram qOp := fun dOp ↦ by
    let d' : (Λ[2, 2] : SSet.{u}) ⟶ Y :=
      SSet.opFunctorCompOpFunctorIso.inv.app (Λ[2, 2] : SSet.{u}) ≫
        SSet.opFunctor.map dOp ≫ SSet.opFunctorCompOpFunctorIso.hom.app Y
    obtain ⟨c, hc⟩ := hY d'
    let q₀ : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Y :=
      (simplicialOvercategoryVertexEquiv d' c).val
    have hq₀ : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q₀ = d' :=
      (simplicialOvercategoryVertexEquiv d' c).property
    have hLim₀ : IsLimitDiagram q₀ := (isInfinityLimit_iff_isLimitDiagram d' c).1 hc
    refine ⟨oppositeLimitConeDiagram q₀, ?_,
      (isLimitDiagram_iff_isColimitDiagram_opposite q₀).1 hLim₀⟩
    unfold oppositeLimitConeDiagram
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hq₀]
    exact hconj dOp
  obtain ⟨qOp, hqOpBase, hqOpCol⟩ :=
    exists_colimitDiagram_of_categoricalEquivalences hGop hColY (SSet.opFunctor.map d)
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X :=
    SSet.opFunctorCompOpFunctorIso.inv.app (simplicialLeftCone (Λ[2, 2] : SSet.{u})) ≫
      SSet.opFunctor.map ((simplicialLeftConeOpIso (Λ[2, 2] : SSet.{u})).hom ≫ qOp) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app X
  have hopq : SSet.opFunctor.map q = (simplicialLeftConeOpIso (Λ[2, 2] : SSet.{u})).hom ≫ qOp :=
    hconj ((simplicialLeftConeOpIso (Λ[2, 2] : SSet.{u})).hom ≫ qOp)
  have hqBase : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q = d := by
    apply hopInj
    rw [Functor.map_comp, hopq, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc,
      Iso.inv_hom_id_assoc, hqOpBase]
  have hLim : IsLimitDiagram q := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, oppositeLimitConeDiagram, hopq,
      Iso.inv_hom_id_assoc]
    exact hqOpCol
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hLim

/-- **Full-hypothesis collapse for `hasUniversalColimits_tfae`**: even including the pullback
fibration premise `hp`, the pair of hypotheses `(hp, hColim)` of `hasUniversalColimits_tfae` holds
for a quasicategory `X : SSet.{u}` if and only if `X` is categorically equivalent to `nerve P`
for a `u`-small complete lattice `P`. -/
theorem hasUniversalColimits_tfae_hypotheses_iff_exists_completeLattice_equivalence
    (X : SSet.{u}) [X.Quasicategory] :
    (IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c) ↔
      ∃ (P : Type u) (_ : CompleteLattice P) (F : X ⟶ nerve P),
        SimplicialMap.IsCategoricalEquivalence F := by
  constructor
  · intro ⟨_, hColim⟩
    exact (exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence X).1 hColim
  · rintro ⟨P, instCL, F, hF⟩
    exact ⟨isCartesianFibration_arrowTarget_of_categoricalEquivalences
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).1 hF)
        (isCartesianFibration_arrowTarget_nerve_completeLattice P),
      (exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence X).2
        ⟨P, instCL, F, hF⟩⟩

end CollapsePoset

/-! ## Section 4: Separating thin homotopy categories from `(-1)`-truncated mapping spaces (`K(ℤ/2, 2)`) -/

section KZMod2Two

open SimplicialEilenbergMacLane

/-- The small Kan model of `K(ℤ/2, 2)` in `SSet.{0}` from normalized cochains. -/
abbrev kZMod2Two : SSet.{0} :=
  (cocycles (ZMod 2) 2 : SSet.{0})

/-- The unique vertex of `K(ℤ/2, 2)`. -/
abbrev kZMod2TwoBase : kZMod2Two _⦋0⦌ :=
  zeroVertex (ZMod 2) 2

/-- `K(ℤ/2, 2)` has a thin (in fact trivial) homotopy category: any two morphisms between any two
objects are equal, because `K(ℤ/2, 2)` has a unique `0`-simplex and a unique `1`-simplex. -/
theorem subsingleton_homotopyCategory_hom_kZMod2Two
    (a b : kZMod2Two.HomotopyCategory) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  have h1 : Subsingleton (kZMod2Two _⦋1⦌) := subsingleton_cocycles_obj (A := ZMod 2) (by decide)
  exact congrArg homMk (Edge.ext (Subsingleton.elim _ _))

/-- The non-trivial normalized `2`-cocycle on `Δ[2]` with value `1 : ZMod 2` on `𝟙 ⦋2⦌`. -/
private def nontrivialTwoCocycle : kZMod2Two _⦋2⦌ := by
  classical
  refine ⟨⟨fun α ↦ if Mono α then (1 : ZMod 2) else 0, fun α hα ↦ by simp [hα]⟩, ?_⟩
  funext β
  have hβ : ¬ Mono β := fun hm ↦ by
    have := SimplexCategory.len_le_of_mono β
    simp only at this
    omega
  exact isNormalized_cobdry (A := ZMod 2) (fun α hα ↦ by simp [hα]) β hβ

/-- The unique vertex of `rightMappingSpace kZMod2TwoBase kZMod2TwoBase`. -/
@[expose] def kZMod2TwoMapBase :
    (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase) _⦋0⦌ :=
  SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 0).symm
    ⟨SSet.const kZMod2TwoBase, by rw [SSet.comp_const], by rw [SSet.comp_const]⟩)

/-- The non-trivial loop in `rightMappingSpace kZMod2TwoBase kZMod2TwoBase` corresponding to
`nontrivialTwoCocycle`. -/
private def kZMod2TwoLoop :
    (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase).PtSimplex 1 kZMod2TwoMapBase where
  map := (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 1).symm
    ⟨SSet.yonedaEquiv.symm nontrivialTwoCocycle,
      SSet.yonedaEquiv.injective
        (@Subsingleton.elim _ (subsingleton_cocycles_obj (A := ZMod 2) (by decide)) _ _),
      SSet.yonedaEquiv.injective
        (@Subsingleton.elim _ (subsingleton_cocycles_obj (A := ZMod 2) (by decide)) _ _)⟩
  comm := by
    refine boundary.hom_ext fun i ↦ ?_
    apply SSet.yonedaEquiv.injective
    apply injective_rightMappingSpaceSimplexToAmbient kZMod2TwoBase kZMod2TwoBase 0
    have : Subsingleton (kZMod2Two _⦋1⦌) := subsingleton_cocycles_obj (A := ZMod 2) (by decide)
    exact Subsingleton.elim _ _

/-- The loop `kZMod2TwoLoop` is non-trivial in `π₁(rightMappingSpace 0 0)` of `K(ℤ/2, 2)`:
a `RelStruct` witnessing `const ~ loop` produces a `3`-simplex of `K(ℤ/2, 2)` whose coboundary on
`𝟙 ⦋3⦌` evaluates to `0 - 0 + 1 - 0 = 1 ≠ 0` in `ZMod 2`. -/
theorem not_subsingleton_piOne_rightMappingSpace_kZMod2Two :
    ¬ Subsingleton (SimplicialHomotopyGroup
      (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase) 1 kZMod2TwoMapBase) := by
  intro hSub
  have heq : SimplicialHomotopyGroup.mk
      (.const : (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase).PtSimplex 1
        kZMod2TwoMapBase) = SimplicialHomotopyGroup.mk kZMod2TwoLoop :=
    hSub.elim _ _
  let : (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨r⟩ := (SimplicialHomotopyGroup.nonempty_relStruct_last_iff _ _).2
    ((SimplicialHomotopyGroup.mk_eq_mk_iff _ _).1 heq)
  let σ : (Δ[3] : SSet.{0}) ⟶ kZMod2Two :=
    (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 2 r.map).val
  have hσ_face (j : Fin 3) :
      stdSimplex.δ j.castSucc ≫ σ =
        (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 1
          (stdSimplex.δ j ≫ r.map)).val := by
    have hnat := rightMappingSpaceStdSimplexEquiv_naturality kZMod2TwoBase kZMod2TwoBase
      (SimplexCategory.δ j) r.map
    have hten : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ j) (𝟙 ⦋0⦌) =
        SimplexCategory.δ j.castSucc := by
      ext i
      fin_cases j <;> fin_cases i <;> rfl
    rw [hten] at hnat
    exact hnat.symm
  have hconst_val : (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 1
      (SSet.const kZMod2TwoMapBase)).val = SSet.const kZMod2TwoBase := by
    have h1 : (SSet.const kZMod2TwoMapBase : (Δ[1] : SSet.{0}) ⟶ _) =
        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.const kZMod2TwoMapBase := by
      rw [SSet.comp_const]
    rw [h1, rightMappingSpaceStdSimplexEquiv_naturality]
    have h0 : (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 0
        (SSet.const kZMod2TwoMapBase)).val = SSet.const kZMod2TwoBase := by
      have hconst0 : (SSet.const kZMod2TwoMapBase : (Δ[0] : SSet.{0}) ⟶ _) =
          SSet.yonedaEquiv.symm kZMod2TwoMapBase :=
        (SSet.yonedaEquiv_symm_zero kZMod2TwoMapBase).symm
      rw [hconst0]
      dsimp only [kZMod2TwoMapBase]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [h0, SSet.comp_const]
  have hσ0 : stdSimplex.δ (0 : Fin 4) ≫ σ = SSet.const kZMod2TwoBase := by
    have h0 := hσ_face 0
    have hr0 : stdSimplex.δ (0 : Fin 3) ≫ r.map = SSet.const kZMod2TwoMapBase :=
      r.δ_map_of_lt 0 (by decide)
    rw [hr0, hconst_val] at h0
    exact h0
  have hσ1 : stdSimplex.δ (1 : Fin 4) ≫ σ = SSet.const kZMod2TwoBase := by
    have h1 := hσ_face 1
    have hr1 : stdSimplex.δ (1 : Fin 3) ≫ r.map = SSet.const kZMod2TwoMapBase :=
      r.δ_castSucc_map
    rw [hr1, hconst_val] at h1
    exact h1
  have hσ2 : stdSimplex.δ (2 : Fin 4) ≫ σ = SSet.yonedaEquiv.symm nontrivialTwoCocycle := by
    have h2 := hσ_face 2
    have hr2 : stdSimplex.δ (2 : Fin 3) ≫ r.map = kZMod2TwoLoop.map := r.δ_succ_map
    rw [hr2] at h2
    dsimp only [kZMod2TwoLoop] at h2
    rw [Equiv.apply_symm_apply] at h2
    exact h2
  have hσ3 : stdSimplex.δ (3 : Fin 4) ≫ σ = SSet.const kZMod2TwoBase := by
    have h3 := (rightMappingSpaceStdSimplexEquiv kZMod2TwoBase kZMod2TwoBase 2 r.map).property.1
    have hδ3 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋2⦌ ⦋0⦌) =
        stdSimplex.δ (3 : Fin 4) := by
      apply congrArg stdSimplex.map
      ext i
      fin_cases i <;> rfl
    rw [← hδ3]
    exact h3
  have heval (i : Fin 4) :
      (SSet.yonedaEquiv σ).1.1 (SimplexCategory.δ i) =
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ σ)).1.1 (𝟙 ⦋2⦌) := by
    change (SSet.yonedaEquiv σ).1.1 (SimplexCategory.δ i) =
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫ σ)).1.1 (𝟙 ⦋2⦌)
    rw [yonedaEquiv_stdSimplex_map_comp]
    change (SSet.yonedaEquiv σ).1.1 (SimplexCategory.δ i) =
      (SSet.yonedaEquiv σ).1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ i)
    rw [Category.id_comp]
  have hcocycle := congrFun (SSet.yonedaEquiv σ).2 (𝟙 ⦋3⦌)
  change ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • (SSet.yonedaEquiv σ).1.1 (SimplexCategory.δ i ≫ 𝟙 ⦋3⦌) =
    (0 : ZMod 2) at hcocycle
  simp only [Category.comp_id, heval, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, hσ0, hσ1, hσ2, hσ3, Equiv.apply_symm_apply] at hcocycle
  have h00 : (SSet.yonedaEquiv (SSet.const kZMod2TwoBase : (Δ[2] : SSet.{0}) ⟶ kZMod2Two)).1.1
      (𝟙 ⦋2⦌) = (0 : ZMod 2) := rfl
  have hnt : nontrivialTwoCocycle.1.1 (𝟙 ⦋2⦌) = (1 : ZMod 2) := by
    classical
    change (if Mono (𝟙 ⦋2⦌) then (1 : ZMod 2) else 0) = 1
    exact ite_eq_left (inferInstance : Mono (𝟙 ⦋2⦌))
  rw [h00, hnt] at hcocycle
  norm_num at hcocycle

/-- Consequently, the endomorphism right mapping space of `K(ℤ/2, 2)` is NOT `(-1)`-truncated,
even though `K(ℤ/2, 2).HomotopyCategory` is thin. -/
theorem not_isHomotopyTruncated_neg_one_rightMappingSpace_kZMod2Two :
    ¬ IsHomotopyTruncated (-1)
      (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase) := by
  intro hTr
  let K := HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase
  let : K.KanComplex := rightMappingSpace_kanComplex _ _
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  rcases isHomotopyTruncated_neg_one_iff.1 hTr with hInit | hContr
  · exact (nonempty_isInitial_iff_isEmpty.1 hInit).false kZMod2TwoMapBase
  · have hbij := SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse
      (n := 0) (x := kZMod2TwoMapBase) hContr _ rfl
    have hSubPt : Subsingleton (SimplicialHomotopyGroup (Δ[0] : SSet.{0}) 1
        ((stdSimplex.isTerminalObj₀.from K).app (op ⦋0⦌) kZMod2TwoMapBase)) := by
      refine ⟨fun a₁ a₂ ↦ ?_⟩
      obtain ⟨p₁, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₁
      obtain ⟨p₂, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a₂
      congr 1
      ext : 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact not_subsingleton_piOne_rightMappingSpace_kZMod2Two hbij.1.subsingleton

/-- `K(ℤ/2, 2)` cannot admit even the `SimplexIndex`-indexed coproduct of its basepoint. -/
theorem not_exists_coproducts_kZMod2Two :
    ¬ ∃ c, IsCoproduct (fun _ : SimplexIndex kZMod2Two ↦ kZMod2TwoBase) c :=
  fun hCop ↦ not_isHomotopyTruncated_neg_one_rightMappingSpace_kZMod2Two
    (isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts hCop)

/-- In particular, `K(ℤ/2, 2)` cannot satisfy the legacy same-universe colimit hypothesis of
`hasUniversalColimits_tfae`, even though its homotopy category is thin. -/
theorem not_exists_isInfinityColimit_forall_kZMod2Two :
    ¬ ∀ (K : SSet.{0}) (d : K ⟶ kZMod2Two), ∃ c, IsInfinityColimit d c :=
  fun hColim ↦ not_exists_coproducts_kZMod2Two
    (hColim (nerve (Discrete (SimplexIndex kZMod2Two)))
      (discreteDiagram (fun _ : SimplexIndex kZMod2Two ↦ kZMod2TwoBase)))

end KZMod2Two

end

end HigherToposTheory.UniversalColimitsCollapseObstruction
