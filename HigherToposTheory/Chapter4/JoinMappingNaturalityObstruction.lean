module

public import HigherToposTheory.Chapter4.JoinMappingFourArrowChain
import all HigherToposTheory.Chapter4.JoinMappingFourArrowChain
import all HigherToposTheory.Chapter4.NaturalJoinMappingComparison
public import HigherToposTheory.Chapter4.JoinMappingBridgeCylinder
public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
import HigherToposTheory.Chapter1.SimplicialJoin
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# Stronger naturality obstruction for HTT Remark 4.1.1.6 on quasicategory triples

For a quasicategory `C` and diagrams `p : K ⟶ C`, `q : L ⟶ C`,
[HTT Remark 4.1.1.6, April 9, 2017, printed p. 225 / PDF p. 243](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243)
displays a functorial four-arrow chain of weak homotopy equivalences
$$M \leftarrow |M|_{Q^\bullet} \to \operatorname{Hom}_{\mathfrak{C}[D]}(x, y)
  \leftarrow |N|_{Q^\bullet} \to N,$$
using the same cosimplicial weight `Q•` (`rightMappingCoherentWeight`) on both arms.
`HigherToposTheory/Chapter4/JoinMappingFourArrowChain.lean` already proves the combinatorial
cosimplicial weight obstruction `no_cosimplicial_rightMappingWeight_to_rev` (no cosimplicial map
`Q• ⟶ rev^* Q•`) and formalizes the corrected barycentric-subdivision zig-zag
$$M \leftarrow |M|_{Q^\bullet} \to \operatorname{Hom}_{\mathfrak{C}[D]}(x, y)
  \leftarrow \operatorname{Sd}(N) \to N.$$

This module formalizes the **stronger naturality obstruction on the actual quasicategory triples**
proved by **Yonoha (Keima Akasaka)** in
[Hub #4115#issuecomment-8042343875](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4115#issuecomment-8042343875)
(refining the source-erratum record
[Hub #4115](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4115),
compatible with the already-verified subdivision repair from
[Book PR #1678](https://github.com/higher-category-formalization/higher-topos-theory/pull/1678) /
[Hub #3756](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3756)):

There is **no** strictly natural family of simplicial maps
$$\eta_{(\mathcal{C}, p, q)} : |N(\mathcal{C}, p, q)|_{Q^\bullet} \longrightarrow
  \operatorname{Hom}_{\mathfrak{C}[D(\mathcal{C}, p, q)]}(x, y)$$
on the actual quasicategory triples `(C, p, q)` of HTT Lemma 4.1.1.5 / Remark 4.1.1.6 — even
without assuming that `η` arises from a cosimplicial weight map, without assuming `η` is a weak
homotopy equivalence, and without any normalization hypothesis on `0`-simplices.

## Proof structure (following Yonoha, `#4115#issuecomment-8042343875`)

1. **Rigid `C₂`-Kan complex `V = rigidIntervalKan`**: starting from `V₀ = Δ[1]` with trivial
   involution, inductively attach two copies `(h, false)` and `(h, true)` of `Δ[n+1]` for every
   horn `h : Λ[n+1, i] ⟶ Vₘ`, glued along `h` and `h ≫ τₘ`, with the involution swapping copies.
   The sequential union `V` is a Kan complex (`rigidIntervalKan_kanComplex`) whose strict
   fixed-point subcomplex is `Δ[1]` (`rigidIntervalKan_fixed_iff`), so `V` admits non-fixed
   reverse edges `1 ⟶ 0` (`rigidIntervalKan_exists_reverse_edge`) but no `C₂`-fixed reverse edge
   (`rigidIntervalKan_no_fixed_reverse_edge`).
2. **Two-object Kan-enriched category `A_W = twoObjSimplicialCat W`**: for any Kan complex `W`,
   `A_W` has objects `source, target` with `Hom(source, source) = Hom(target, target) = Δ[0]`,
   `Hom(target, source) = ∅`, and `Hom(source, target) = W`. Its coherent nerve
   `C_W = twoObjCoherentNerve W` is a quasicategory by HTT Proposition 1.1.5.10
   (`quasicategory_twoObjCoherentNerve`). Evaluating the bridge `D_W = joinMappingBridge p_W q_W`
   into `C_W` (`joinMappingBridgePointEval`) and composing with the coherent realization counit
   gives a strictly natural map `twoObjMiddleToHom W : Hom_{C[D_W]}(x, y) ⟶ W`.
3. **Orientation contradiction**: any strictly natural `η` induces strictly natural maps
   `θ_W : |N_W|_{Q•} ⟶ W` which are automatically normalized on vertices by naturality from
   `W = Δ[0]`. On `W = V`, the `C₂`-fixed left-mapping `1`-simplex `σ = twoObjLeftMappingEdge V ι`
   (an enriched functor `C[Δ²] ⟶ A_V` with vertices `(0, 1, 1)` sending `{0, 2} ⊂ {0, 1, 2}` by `ι`)
   has `d₁ σ = ι(1)` (short edge) and `d₀ σ = ι(0)` (long edge). Evaluating `θ_V` on the canonical
   edge `{0} ⊂ {0, 1}` of `Q¹` produces a `C₂`-fixed edge `1 ⟶ 0` in `V`, contradiction
   (`no_natural_leftMappingRealization_to_coherentHom`).

## Attribution

* **Yonoha (Keima Akasaka)**: mathematical proof of the stronger naturality obstruction
  ([Hub #4115#issuecomment-8042343875](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4115#issuecomment-8042343875))
  and source erratum record
  ([Hub #4115](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4115)).
* **Existing Book modules reused (unmodified)**:
  `HigherToposTheory.Chapter4.JoinMappingFourArrowChain` (cosimplicial weight obstruction and
  subdivision repair, [Book PR #1678](https://github.com/higher-category-formalization/higher-topos-theory/pull/1678)),
  `HigherToposTheory.Chapter4.JoinMappingBridgeCylinder` (`cutDiagSimplex`),
  `HigherToposTheory.Chapter1.FibrantSimplicialCategories` (`simplicialNerve_quasicategory_of_isFibrant`),
  `HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators` (`walkingArrow`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory MonoidalCategory Opposite
  PartialOrder SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex realizedHom realizedHomMap)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. A rigid `C₂`-Kan complex `V` with strict fixed subcomplex `V^{C₂} = Δ[1]` -/

section RigidIntervalKan

/-- Horn data on a simplicial set `X`: a positive-dimensional horn `Λ[n+1, i] ⟶ X`. -/
private structure HornData (X : SSet.{u}) : Type u where
  n : ℕ
  i : Fin (n + 2)
  map : (Λ[n + 1, i] : SSet.{u}) ⟶ X

/-- Simplices of `Δ[n+1]` lying outside the horn `Λ[n+1, i]`. -/
private abbrev HornComplement (n : ℕ) (i : Fin (n + 2)) (k : SimplexCategoryᵒᵖ) : Type u :=
  { α : (Δ[n + 1] : SSet.{u}).obj k // α ∉ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj k }

/-- One equivariant horn-attachment stage: a simplicial set with an involution `τ`. -/
private structure InvStage : Type (u + 1) where
  sset : SSet.{u}
  inv : sset ⟶ sset
  inv_comp_self : inv ≫ inv = 𝟙 sset

/-- The attaching map for copy `(h, b)` at stage `S`: `h.map` for `b = false`,
and `h.map ≫ S.inv` for `b = true`. -/
private def stageAttach (S : InvStage.{u}) (h : HornData S.sset) (b : Bool) :
    (Λ[h.n + 1, h.i] : SSet.{u}) ⟶ S.sset :=
  if b then h.map ≫ S.inv else h.map

private theorem stageAttach_comp_inv (S : InvStage.{u}) (h : HornData S.sset) (b : Bool) :
    stageAttach S h b ≫ S.inv = stageAttach S h (!b) := by
  cases b
  · rfl
  · simp [stageAttach, Category.assoc, S.inv_comp_self]

/-- Newly attached complement simplices at stage `S` in degree `k`. -/
private abbrev StageNew (S : InvStage.{u}) (k : SimplexCategoryᵒᵖ) : Type u :=
  Σ (h : HornData S.sset) (_ : Bool), HornComplement.{u} h.n h.i k

/-- Underlying simplicial restriction function for one-step equivariant horn attachment. -/
private def stageStepMap (S : InvStage.{u}) {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l)
    (x : S.sset.obj k ⊕ StageNew.{u} S k) : S.sset.obj l ⊕ StageNew.{u} S l :=
  match x with
  | Sum.inl y => Sum.inl (S.sset.map f y)
  | Sum.inr ⟨h, b, ⟨α, _⟩⟩ =>
    let β := (Δ[h.n + 1] : SSet.{u}).map f α
    open scoped Classical in
    if hβ : β ∈ (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj l then
      Sum.inl ((stageAttach S h b).app l ⟨β, hβ⟩)
    else
      Sum.inr ⟨h, b, ⟨β, hβ⟩⟩

/-- One-step equivariant horn attachment: `S.sset ⊕ StageNew S`, gluing each complement simplex
along `stageAttach S h b` when a simplicial operator lands inside the horn. -/
private def stageStepSSet (S : InvStage.{u}) : SSet.{u} where
  obj k := S.sset.obj k ⊕ StageNew.{u} S k
  map f := ↾stageStepMap S f
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro x
    change stageStepMap S (𝟙 k) x = x
    cases x with
    | inl y =>
      exact congrArg Sum.inl (ConcreteCategory.congr_hom (S.sset.map_id k) y)
    | inr z =>
      rcases z with ⟨h, b, ⟨α, hα⟩⟩
      dsimp only [stageStepMap]
      have hβ : (Δ[h.n + 1] : SSet.{u}).map (𝟙 k) α = α :=
        ConcreteCategory.congr_hom ((Δ[h.n + 1] : SSet.{u}).map_id k) α
      have hnot : (Δ[h.n + 1] : SSet.{u}).map (𝟙 k) α ∉
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj k := by
        rwa [hβ]
      simp only [hnot, ↓reduceDIte]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hβ))))
  map_comp {k l m} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change stageStepMap S (f ≫ g) x = stageStepMap S g (stageStepMap S f x)
    cases x with
    | inl y =>
      exact congrArg Sum.inl (ConcreteCategory.congr_hom (S.sset.map_comp f g) y)
    | inr z =>
      rcases z with ⟨h, b, ⟨α, hα⟩⟩
      dsimp only [stageStepMap]
      have hfg : (Δ[h.n + 1] : SSet.{u}).map (f ≫ g) α =
          (Δ[h.n + 1] : SSet.{u}).map g ((Δ[h.n + 1] : SSet.{u}).map f α) :=
        ConcreteCategory.congr_hom ((Δ[h.n + 1] : SSet.{u}).map_comp f g) α
      by_cases h1 : (Δ[h.n + 1] : SSet.{u}).map f α ∈
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj l
      · have h2 : (Δ[h.n + 1] : SSet.{u}).map g ((Δ[h.n + 1] : SSet.{u}).map f α) ∈
            (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj m :=
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).map g h1
        have h2' : (Δ[h.n + 1] : SSet.{u}).map (f ≫ g) α ∈
            (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj m := by
          rwa [hfg]
        simp only [h1, h2', ↓reduceDIte]
        rw [← (stageAttach S h b).naturality_apply g ⟨(Δ[h.n + 1] : SSet.{u}).map f α, h1⟩]
        exact congrArg (fun u ↦ Sum.inl ((stageAttach S h b).app m u)) (Subtype.ext hfg)
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : (Δ[h.n + 1] : SSet.{u}).map g ((Δ[h.n + 1] : SSet.{u}).map f α) ∈
            (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj m
        · have h2' : (Δ[h.n + 1] : SSet.{u}).map (f ≫ g) α ∈
              (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj m := by
            rwa [hfg]
          simp only [h2, h2', ↓reduceDIte]
          exact congrArg (fun u ↦ Sum.inl ((stageAttach S h b).app m u)) (Subtype.ext hfg)
        · have h2' : (Δ[h.n + 1] : SSet.{u}).map (f ≫ g) α ∉
              (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj m := by
            rwa [hfg]
          simp only [h2, h2', ↓reduceDIte]
          congr 1

/-- Underlying involution function on `stageStepSSet S`. -/
private def stageStepInvFun (S : InvStage.{u}) (k : SimplexCategoryᵒᵖ)
    (x : S.sset.obj k ⊕ StageNew.{u} S k) : S.sset.obj k ⊕ StageNew.{u} S k :=
  match x with
  | Sum.inl y => Sum.inl (S.inv.app k y)
  | Sum.inr ⟨h, b, α⟩ => Sum.inr ⟨h, !b, α⟩

/-- The involution on `stageStepSSet S`, acting by `S.inv` on old simplices and swapping the
copy bit `b ↦ !b` on newly attached complement simplices. -/
private def stageStepInv (S : InvStage.{u}) : stageStepSSet S ⟶ stageStepSSet S where
  app k := ↾stageStepInvFun S k
  naturality {k l} f := by
    apply ConcreteCategory.hom_ext
    intro x
    change stageStepInvFun S l (stageStepMap S f x) = stageStepMap S f (stageStepInvFun S k x)
    cases x with
    | inl y =>
      exact congrArg Sum.inl (S.inv.naturality_apply f y)
    | inr z =>
      rcases z with ⟨h, b, ⟨α, hα⟩⟩
      dsimp only [stageStepMap, stageStepInvFun]
      by_cases hβ : (Δ[h.n + 1] : SSet.{u}).map f α ∈
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj l
      · simp only [hβ, ↓reduceDIte]
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (stageAttach_comp_inv S h b) l) ⟨_, hβ⟩
        exact congrArg Sum.inl hnat
      · simp only [hβ, ↓reduceDIte]

private def stageStep (S : InvStage.{u}) : InvStage.{u} where
  sset := stageStepSSet S
  inv := stageStepInv S
  inv_comp_self := by
    ext k x
    change stageStepInvFun S k (stageStepInvFun S k x) = x
    cases x with
    | inl y =>
      exact congrArg Sum.inl (ConcreteCategory.congr_hom (NatTrans.congr_app S.inv_comp_self k) y)
    | inr z =>
      rcases z with ⟨h, b, α⟩
      change Sum.inr (⟨h, !!b, α⟩ : StageNew.{u} S k) = Sum.inr ⟨h, b, α⟩
      simp

/-- Stage `0` is `Δ[1]` with the trivial involution. -/
private def rigidStage0 : InvStage.{u} where
  sset := (Δ[1] : SSet.{u})
  inv := 𝟙 (Δ[1] : SSet.{u})
  inv_comp_self := Category.id_comp _

/-- The `m`-th equivariant horn-attachment stage `Vₘ`. -/
private def rigidStage (m : ℕ) : InvStage.{u} :=
  match m with
  | 0 => rigidStage0.{u}
  | m + 1 => stageStep (rigidStage m)

/-- Underlying function for the horn filler `Δ[h.n + 1] ⟶ Vₘ₊₁`. -/
private def stageHornFillerFun (S : InvStage.{u}) (h : HornData S.sset) (k : SimplexCategoryᵒᵖ)
    (α : (Δ[h.n + 1] : SSet.{u}).obj k) : S.sset.obj k ⊕ StageNew.{u} S k :=
  open scoped Classical in
  if hα : α ∈ (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj k then
    Sum.inl (h.map.app k ⟨α, hα⟩)
  else
    Sum.inr ⟨h, false, ⟨α, hα⟩⟩

/-- Horn filler `Δ[h.n + 1] ⟶ Vₘ₊₁` for any horn `h` in `Vₘ` (choosing the `false` copy). -/
private def stageHornFiller (S : InvStage.{u}) (h : HornData S.sset) :
    (Δ[h.n + 1] : SSet.{u}) ⟶ stageStepSSet S where
  app k := ↾stageHornFillerFun S h k
  naturality {k l} f := by
    apply ConcreteCategory.hom_ext
    intro α
    change stageHornFillerFun S h l ((Δ[h.n + 1] : SSet.{u}).map f α) =
      stageStepMap S f (stageHornFillerFun S h k α)
    dsimp only [stageHornFillerFun]
    by_cases hα : α ∈ (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj k
    · have hβ : (Δ[h.n + 1] : SSet.{u}).map f α ∈
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj l :=
        (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).map f hα
      simp only [hα, hβ, ↓reduceDIte, stageStepMap]
      exact congrArg Sum.inl (h.map.naturality_apply f ⟨α, hα⟩)
    · simp only [hα, ↓reduceDIte, stageStepMap]
      by_cases hβ : (Δ[h.n + 1] : SSet.{u}).map f α ∈
          (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).obj l
      · simp only [hβ, ↓reduceDIte]; rfl
      · simp only [hβ, ↓reduceDIte]

private def stageStepIncl (S : InvStage.{u}) : S.sset ⟶ stageStepSSet S where
  app _ := ↾Sum.inl
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro y
    rfl

private theorem stageHornFiller_fac (S : InvStage.{u}) (h : HornData S.sset) :
    (Λ[h.n + 1, h.i] : (Δ[h.n + 1] : SSet.{u}).Subcomplex).ι ≫ stageHornFiller S h =
      h.map ≫ stageStepIncl S := by
  ext k ⟨α, hα⟩
  change stageHornFillerFun S h k α = Sum.inl (h.map.app k ⟨α, hα⟩)
  simp only [stageHornFillerFun, hα, ↓reduceDIte]

/-- Birth-stage normal form for simplices of the sequential union `V = ⋃ₘ Vₘ`:
either a simplex of stage `0` (`Δ[1]`), or a complement simplex newly attached at stage `m + 1`. -/
private abbrev RigidKanObj (k : SimplexCategoryᵒᵖ) : Type u :=
  (Δ[1] : SSet.{u}).obj k ⊕ Σ m : ℕ, StageNew.{u} (rigidStage.{u} m) k

/-- Embed a simplex of stage `m` into its unique birth-stage normal form. -/
private def rigidEmbed (m : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) : RigidKanObj.{u} k :=
  match m, x with
  | 0, x => Sum.inl x
  | m + 1, Sum.inl y => rigidEmbed m y
  | m + 1, Sum.inr z => Sum.inr ⟨m, z⟩

/-- The birth stage of a simplex in `RigidKanObj`: `0` for `Δ[1]`, and `m + 1` for a simplex
born at step `m + 1`. -/
private def rigidBirthStage {k : SimplexCategoryᵒᵖ} (y : RigidKanObj.{u} k) : ℕ :=
  match y with
  | Sum.inl _ => 0
  | Sum.inr ⟨m, _⟩ => m + 1

private theorem rigidBirthStage_embed (m : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) :
    rigidBirthStage (rigidEmbed m x) ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    cases x with
    | inl y => exact Nat.le_succ_of_le (ih y)
    | inr z => exact le_rfl

/-- Lift a simplex from stage `m` to stage `m'` whenever `m ≤ m'`. -/
private def rigidStageLift {m m' : ℕ} (h : m ≤ m') {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) : (rigidStage.{u} m').sset.obj k :=
  match m', h with
  | 0, h => by
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact x
  | m' + 1, h =>
    if hm : m = m' + 1 then
      hm ▸ x
    else
      Sum.inl (rigidStageLift (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hm)) x)

private theorem rigidStageLift_refl (m : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) :
    rigidStageLift (le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ m => simp [rigidStageLift]

private theorem rigidStageLift_succ {m m' : ℕ} (h : m ≤ m') {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) :
    rigidStageLift (Nat.le_succ_of_le h) x = Sum.inl (rigidStageLift h x) := by
  have hne : m ≠ m' + 1 := by omega
  simp only [rigidStageLift, hne, ↓reduceDIte]
  rfl

private theorem rigidEmbed_lift {m m' : ℕ} (h : m ≤ m') {k : SimplexCategoryᵒᵖ}
    (x : (rigidStage.{u} m).sset.obj k) :
    rigidEmbed m' (rigidStageLift h x) = rigidEmbed m x := by
  induction m' with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rfl
  | succ m' ih =>
    by_cases hm : m = m' + 1
    · subst hm
      rw [rigidStageLift_refl]
    · have hlt : m ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hm)
      rw [rigidStageLift_succ hlt]
      exact ih hlt

private theorem rigidEmbed_injective (m : ℕ) {k : SimplexCategoryᵒᵖ} :
    Function.Injective (rigidEmbed.{u} m (k := k)) := by
  induction m with
  | zero =>
    intro x y h
    exact Sum.inl.inj h
  | succ m ih =>
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (ih h)
      | inr z =>
        have hle := rigidBirthStage_embed m x
        have heq := congrArg rigidBirthStage h
        change rigidBirthStage (rigidEmbed m x) = m + 1 at heq
        omega
    | inr z =>
      cases y with
      | inl y =>
        have hle := rigidBirthStage_embed m y
        have heq := congrArg rigidBirthStage h
        change m + 1 = rigidBirthStage (rigidEmbed m y) at heq
        omega
      | inr z' =>
        have h' := Sum.inr.inj h
        have hz : z = z' := eq_of_heq (Sigma.mk.inj h').2
        rw [hz]

/-- Recover the representative of `y : RigidKanObj k` inside stage `M` whenever
`rigidBirthStage y ≤ M`. -/
private def rigidUnembed {k : SimplexCategoryᵒᵖ} (y : RigidKanObj.{u} k)
    {M : ℕ} (hM : rigidBirthStage y ≤ M) : (rigidStage.{u} M).sset.obj k :=
  match y, hM with
  | Sum.inl x, hM => rigidStageLift (m := 0) hM x
  | Sum.inr ⟨m, z⟩, hM => rigidStageLift (m := m + 1) hM (Sum.inr z)

private theorem rigidEmbed_unembed {k : SimplexCategoryᵒᵖ} (y : RigidKanObj.{u} k)
    {M : ℕ} (hM : rigidBirthStage y ≤ M) :
    rigidEmbed M (rigidUnembed y hM) = y := by
  cases y with
  | inl x =>
    exact rigidEmbed_lift (m := 0) hM x
  | inr mz =>
    rcases mz with ⟨m, z⟩
    exact rigidEmbed_lift (m := m + 1) hM (Sum.inr z)

/-- Simplicial restriction on `RigidKanObj`. -/
private def rigidMap {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l) (y : RigidKanObj.{u} k) :
    RigidKanObj.{u} l :=
  match y with
  | Sum.inl x => Sum.inl ((Δ[1] : SSet.{u}).map f x)
  | Sum.inr ⟨m, z⟩ => rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map f (Sum.inr z))

private theorem rigidEmbed_map (m : ℕ) {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l)
    (x : (rigidStage.{u} m).sset.obj k) :
    rigidMap f (rigidEmbed m x) = rigidEmbed m ((rigidStage.{u} m).sset.map f x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases x with
    | inl y =>
      change rigidMap f (rigidEmbed m y) =
        rigidEmbed (m + 1) (Sum.inl ((rigidStage.{u} m).sset.map f y))
      exact ih y
    | inr z => rfl

private theorem rigidBirthStage_map_le {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l)
    (y : RigidKanObj.{u} k) :
    rigidBirthStage (rigidMap f y) ≤ rigidBirthStage y := by
  cases y with
  | inl _ => exact le_rfl
  | inr mz =>
    rcases mz with ⟨m, z⟩
    exact rigidBirthStage_embed (m + 1) ((rigidStage.{u} (m + 1)).sset.map f (Sum.inr z))

/-- The rigid `C₂`-Kan complex `V` of Yonoha (`#4115#issuecomment-8042343875`, Step 1):
the sequential union of equivariant horn attachments starting from `Δ[1]`. -/
def rigidIntervalKan : SSet.{u} where
  obj k := RigidKanObj.{u} k
  map f := ↾rigidMap.{u} f
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro y
    change rigidMap (𝟙 k) y = y
    cases y with
    | inl x =>
      exact congrArg Sum.inl (ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id k) x)
    | inr mz =>
      rcases mz with ⟨m, z⟩
      let x : (rigidStage.{u} (m + 1)).sset.obj k := Sum.inr z
      change rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map (𝟙 k) x) = rigidEmbed (m + 1) x
      rw [ConcreteCategory.congr_hom ((rigidStage.{u} (m + 1)).sset.map_id k) x]
      rfl
  map_comp {k l r} f g := by
    apply ConcreteCategory.hom_ext
    intro y
    change rigidMap (f ≫ g) y = rigidMap g (rigidMap f y)
    cases y with
    | inl x =>
      exact congrArg Sum.inl (ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_comp f g) x)
    | inr mz =>
      rcases mz with ⟨m, z⟩
      let x : (rigidStage.{u} (m + 1)).sset.obj k := Sum.inr z
      change rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map (f ≫ g) x) =
        rigidMap g (rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map f x))
      rw [rigidEmbed_map (m + 1) g,
        ConcreteCategory.congr_hom ((rigidStage.{u} (m + 1)).sset.map_comp f g) x]
      rfl

/-- Stage inclusion morphism `Vₘ ⟶ rigidIntervalKan`. -/
private def rigidEmbedHom (m : ℕ) : (rigidStage.{u} m).sset ⟶ rigidIntervalKan.{u} where
  app _ := ↾rigidEmbed.{u} m
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (rigidEmbed_map m f x).symm

/-- The canonical inclusion `ι : Δ[1] ⟶ rigidIntervalKan` (stage `0`). -/
def rigidIntervalKanIncl : (Δ[1] : SSet.{u}) ⟶ rigidIntervalKan.{u} :=
  rigidEmbedHom.{u} 0

/-- Underlying involution function on `rigidIntervalKan`. -/
private def rigidInvFun {k : SimplexCategoryᵒᵖ} (y : RigidKanObj.{u} k) : RigidKanObj.{u} k :=
  match y with
  | Sum.inl x => Sum.inl x
  | Sum.inr ⟨m, ⟨h, b, α⟩⟩ => Sum.inr ⟨m, ⟨h, !b, α⟩⟩

/-- The `C₂`-involution `τ : rigidIntervalKan ⟶ rigidIntervalKan`, fixing `Δ[1]` pointwise and
exchanging the two attached copies `(h, false)` and `(h, true)` at every positive stage. -/
def rigidIntervalKanInvolution : rigidIntervalKan.{u} ⟶ rigidIntervalKan.{u} where
  app _ := ↾rigidInvFun.{u}
  naturality {k l} f := by
    have hcomm : ∀ (m : ℕ) {d : SimplexCategoryᵒᵖ} (x : (rigidStage.{u} m).sset.obj d),
        rigidInvFun.{u} (rigidEmbed.{u} m x) =
          rigidEmbed.{u} m ((rigidStage.{u} m).inv.app d x) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro d x
        cases x with
        | inl y =>
          change rigidInvFun.{u} (rigidEmbed.{u} m y) =
            rigidEmbed.{u} m ((rigidStage.{u} m).inv.app d y)
          exact ih y
        | inr z =>
          rcases z with ⟨h, b, α⟩
          rfl
    apply ConcreteCategory.hom_ext
    intro y
    change rigidInvFun.{u} (rigidMap f y) = rigidMap f (rigidInvFun.{u} y)
    cases y with
    | inl x => rfl
    | inr mz =>
      rcases mz with ⟨m, ⟨h, b, α⟩⟩
      let x : (rigidStage.{u} (m + 1)).sset.obj k := Sum.inr ⟨h, b, α⟩
      change rigidInvFun.{u} (rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map f x)) =
        rigidEmbed (m + 1) ((rigidStage.{u} (m + 1)).sset.map f ((rigidStage.{u} (m + 1)).inv.app k x))
      rw [hcomm (m + 1)]
      exact congrArg (rigidEmbed (m + 1)) ((rigidStage.{u} (m + 1)).inv.naturality_apply f x)

/-- `rigidIntervalKanInvolution` is an involution (`τ ≫ τ = 𝟙 V`). -/
theorem rigidIntervalKanInvolution_comp_self :
    rigidIntervalKanInvolution.{u} ≫ rigidIntervalKanInvolution.{u} = 𝟙 rigidIntervalKan.{u} := by
  ext k y
  change rigidInvFun.{u} (rigidInvFun.{u} y) = y
  cases y with
  | inl _ => rfl
  | inr mz =>
    rcases mz with ⟨m, ⟨h, b, α⟩⟩
    change Sum.inr (⟨m, ⟨h, !!b, α⟩⟩ : Σ r : ℕ, StageNew.{u} (rigidStage.{u} r) k) =
      Sum.inr ⟨m, ⟨h, b, α⟩⟩
    simp

/-- The included interval `ι : Δ[1] ⟶ V` is fixed pointwise by `τ`. -/
theorem rigidIntervalKanIncl_fixed :
    rigidIntervalKanIncl.{u} ≫ rigidIntervalKanInvolution.{u} = rigidIntervalKanIncl.{u} := by
  ext k x
  change rigidInvFun.{u} (Sum.inl x) = Sum.inl x
  rfl

/-- `rigidIntervalKanIncl` is injective in every simplicial degree. -/
theorem rigidIntervalKanIncl_injective (k : SimplexCategoryᵒᵖ) :
    Function.Injective (rigidIntervalKanIncl.{u}.app k) :=
  rigidEmbed_injective.{u} 0

/-- The strict fixed-point subcomplex of `rigidIntervalKan` under `rigidIntervalKanInvolution`
is precisely the image of `rigidIntervalKanIncl : Δ[1] ⟶ rigidIntervalKan` (`V^{C₂} = Δ[1]`). -/
theorem rigidIntervalKan_fixed_iff {k : SimplexCategoryᵒᵖ} (y : rigidIntervalKan.{u}.obj k) :
    rigidIntervalKanInvolution.{u}.app k y = y ↔
      ∃ α : (Δ[1] : SSet.{u}).obj k, rigidIntervalKanIncl.{u}.app k α = y := by
  cases y with
  | inl x =>
    exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  | inr mz =>
    rcases mz with ⟨m, ⟨h, b, α⟩⟩
    constructor
    · intro hfix
      have h1 := Sum.inr.inj hfix
      have h2 : (⟨h, !b, α⟩ : StageNew.{u} (rigidStage.{u} m) k) = ⟨h, b, α⟩ :=
        eq_of_heq (Sigma.mk.inj h1).2
      have h3 : (⟨!b, α⟩ : Σ _ : Bool, HornComplement.{u} h.n h.i k) = ⟨b, α⟩ :=
        eq_of_heq (Sigma.mk.inj h2).2
      have hb : (!b) = b := (Sigma.mk.inj h3).1
      cases b <;> cases hb
    · rintro ⟨a, ha⟩
      cases ha

/-- Every simplex of `Λ[n+1, i]` factors through one of the `n + 1` faces `δ j` (`j ≠ i`). -/
private theorem horn_simplex_factors_through_face {n : ℕ} (i : Fin (n + 2))
    {k : SimplexCategoryᵒᵖ}
    (x : (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj k) :
    ∃ (j : Fin (n + 2)) (hj : j ≠ i) (g : k.unop ⟶ ⦋n⦌),
      (Λ[n + 1, i] : SSet.{u}).map g.op (SSet.horn.face i j hj) = x := by
  obtain ⟨j, hjne, hjnot⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
  have hmem : ∀ r : Fin (k.unop.len + 1), (SSet.stdSimplex.objEquiv x.1).toOrderHom r ≠ j := by
    intro r hr
    exact hjnot ⟨r, hr⟩
  let fval : Fin (k.unop.len + 1) → Fin (n + 2) := (SSet.stdSimplex.objEquiv x.1).toOrderHom
  let gFun : Fin (k.unop.len + 1) → Fin (n + 1) := fun r ↦
    if hlt : (fval r).val < j.val then
      ⟨(fval r).val, by have := j.isLt; omega⟩
    else
      ⟨(fval r).val - 1, by
        have h1 := (fval r).isLt
        have hne : (fval r).val ≠ j.val := fun heq ↦ hmem r (Fin.ext heq)
        omega⟩
  have hgMono : Monotone gFun := fun a b hab ↦ by
    have hle : (fval a).val ≤ (fval b).val := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab
    have hnea : (fval a).val ≠ j.val := fun heq ↦ hmem a (Fin.ext heq)
    have hneb : (fval b).val ≠ j.val := fun heq ↦ hmem b (Fin.ext heq)
    dsimp only [gFun]
    split_ifs with ha hb hb
    · exact hle
    · change (fval a).val ≤ (fval b).val - 1; omega
    · omega
    · change (fval a).val - 1 ≤ (fval b).val - 1; omega
  let g : k.unop ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨gFun, hgMono⟩
  refine ⟨j, hjne, g, ?_⟩
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext r
  change (j.succAbove (gFun r)).val = (fval r).val
  have hne : (fval r).val ≠ j.val := fun heq ↦ hmem r (Fin.ext heq)
  dsimp only [gFun]
  split_ifs with hlt
  · have hcast : (⟨(fval r).val, by have := j.isLt; omega⟩ : Fin (n + 1)).castSucc < j := hlt
    rw [Fin.succAbove_of_castSucc_lt j _ hcast]
    rfl
  · have hcast : j ≤ (⟨(fval r).val - 1, by have := (fval r).isLt; omega⟩ : Fin (n + 1)).castSucc := by
      change j.val ≤ (fval r).val - 1; omega
    rw [Fin.succAbove_of_le_castSucc j _ hcast]
    change (fval r).val - 1 + 1 = (fval r).val
    omega

/-- `rigidIntervalKan` is a Kan complex: every positive-dimensional horn factors through some
finite stage `V_M` and is filled at stage `V_{M+1}`. -/
instance rigidIntervalKan_kanComplex : rigidIntervalKan.{u}.KanComplex := by
  rw [kanComplex_iff_hornFilling]
  intro n i hmap
  let M : ℕ :=
    (Finset.univ.attach).sup fun j ↦
      if hj : j.1 ≠ i then
        rigidBirthStage (hmap.app (op ⦋n⦌) (SSet.horn.face i j.1 hj))
      else 0
  have hbound : ∀ {k : SimplexCategoryᵒᵖ}
      (x : (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj k),
      rigidBirthStage (hmap.app k x) ≤ M := by
    intro k x
    obtain ⟨j, hj, g, rfl⟩ := horn_simplex_factors_through_face i x
    rw [hmap.naturality_apply g.op (SSet.horn.face i j hj)]
    refine le_trans (rigidBirthStage_map_le g.op _) ?_
    have hjM :
        (if hj' : j ≠ i then rigidBirthStage (hmap.app (op ⦋n⦌) (SSet.horn.face i j hj')) else 0) ≤
          M :=
      Finset.le_sup (f := fun j : {a : Fin (n + 2) // a ∈ (Finset.univ : Finset (Fin (n + 2)))} ↦
        if hj' : j.1 ≠ i then
          rigidBirthStage (hmap.app (op ⦋n⦌) (SSet.horn.face i j.1 hj'))
        else 0) (Finset.mem_attach _ ⟨j, Finset.mem_univ j⟩)
    rw [dite_eq_left_of_eq_true (eq_true hj)] at hjM
    exact hjM
  let hmapM : (Λ[n + 1, i] : SSet.{u}) ⟶ (rigidStage.{u} M).sset :=
    { app := fun k ↦ ↾fun x ↦ rigidUnembed (hmap.app k x) (hbound x)
      naturality := fun {k l} f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        change rigidUnembed (hmap.app l ((Λ[n + 1, i] : SSet.{u}).map f x)) _ =
          (rigidStage.{u} M).sset.map f (rigidUnembed (hmap.app k x) _)
        apply rigidEmbed_injective M
        rw [← rigidEmbed_map M f]
        have hL := rigidEmbed_unembed (M := M) (hmap.app l ((Λ[n + 1, i] : SSet.{u}).map f x))
          (hbound ((Λ[n + 1, i] : SSet.{u}).map f x))
        have hR := rigidEmbed_unembed (M := M) (hmap.app k x) (hbound x)
        rw [hL, hR]
        exact hmap.naturality_apply f x }
  let hdata : HornData (rigidStage.{u} M).sset := ⟨n, i, hmapM⟩
  refine ⟨stageHornFiller (rigidStage.{u} M) hdata ≫ rigidEmbedHom.{u} (M + 1), ?_⟩
  have hfac := stageHornFiller_fac (rigidStage.{u} M) hdata
  calc
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
        (stageHornFiller (rigidStage.{u} M) hdata ≫ rigidEmbedHom.{u} (M + 1))
      = ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
          stageHornFiller (rigidStage.{u} M) hdata) ≫ rigidEmbedHom.{u} (M + 1) :=
        (Category.assoc _ _ _).symm
    _ = (hmapM ≫ stageStepIncl (rigidStage.{u} M)) ≫ rigidEmbedHom.{u} (M + 1) := by
        rw [hfac]
    _ = hmap := by
        ext k x
        change rigidEmbed (M + 1) (Sum.inl (hmapM.app k x)) = hmap.app k x
        exact rigidEmbed_unembed (hmap.app k x) (hbound x)

/-- No `C₂`-fixed `1`-simplex in `rigidIntervalKan` goes from `ι(1)` to `ι(0)`. -/
theorem rigidIntervalKan_no_fixed_reverse_edge :
    ¬ ∃ e : rigidIntervalKan.{u} _⦋1⦌,
      rigidIntervalKanInvolution.{u}.app (op ⦋1⦌) e = e ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  rintro ⟨e, hfix, hd1, hd0⟩
  obtain ⟨α, rfl⟩ := (rigidIntervalKan_fixed_iff e).1 hfix
  have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op α =
      SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    apply rigidIntervalKanIncl_injective (op ⦋0⦌)
    exact (rigidIntervalKanIncl.{u}.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op α).trans hd1
  have h0 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op α =
      SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
    apply rigidIntervalKanIncl_injective (op ⦋0⦌)
    exact (rigidIntervalKanIncl.{u}.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op α).trans hd0
  have ha0 : (SSet.stdSimplex.objEquiv α).toOrderHom 0 = 1 :=
    congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) h1
  have ha1 : (SSet.stdSimplex.objEquiv α).toOrderHom 1 = 0 :=
    congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) h0
  have hmono : (SSet.stdSimplex.objEquiv α).toOrderHom 0 ≤
      (SSet.stdSimplex.objEquiv α).toOrderHom 1 :=
    (SSet.stdSimplex.objEquiv α).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [ha0, ha1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

/-- Positive non-vacuity contrast: because `rigidIntervalKan` is a Kan complex, it DOES possess a
(necessarily non-fixed) reverse edge from `ι(1)` to `ι(0)`. -/
theorem rigidIntervalKan_exists_reverse_edge :
    ∃ e : rigidIntervalKan.{u} _⦋1⦌,
      rigidIntervalKan.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ∧
      rigidIntervalKanInvolution.{u}.app (op ⦋1⦌) e ≠ e := by
  let ι0 : (Δ[0] : SSet.{u}) ⟶ rigidIntervalKan.{u} :=
    SSet.stdSimplex.δ (1 : Fin 2) ≫ rigidIntervalKanIncl.{u}
  let id0Edge : (Δ[1] : SSet.{u}) ⟶ rigidIntervalKan.{u} :=
    SSet.stdSimplex.σ (0 : Fin 1) ≫ ι0
  let faces : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ rigidIntervalKan.{u}) := fun j _ ↦
    if j = 1 then id0Edge else rigidIntervalKanIncl.{u}
  have hcompat : SSet.horn.IsCompatible (i := (0 : Fin 3)) faces := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    · exact (hj rfl).elim
    · exact (hj rfl).elim
    · exact (hj rfl).elim
    · exact (hk rfl).elim
    · exact (lt_irrefl _ hjk).elim
    · change SSet.stdSimplex.δ (1 : Fin 2) ≫ id0Edge =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ rigidIntervalKanIncl.{u}
      dsimp only [id0Edge, ι0]
      rw [← Category.assoc]
      have hδσ : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 Δ[0] := by
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 Δ[0]
        rw [← SSet.stdSimplex.map_comp]
        have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext r; fin_cases r; rfl
        rw [h, CategoryTheory.Functor.map_id]
      rw [hδσ, Category.id_comp]
    · exact (hk rfl).elim
    · exact absurd hjk (by decide)
    · exact (lt_irrefl _ hjk).elim
  obtain ⟨g, hg⟩ := SSet.KanComplex.iff.1 rigidIntervalKan_kanComplex.{u} (i := (0 : Fin 3)) faces hcompat
  let revEdgeMap : (Δ[1] : SSet.{u}) ⟶ rigidIntervalKan.{u} := SSet.stdSimplex.δ (0 : Fin 3) ≫ g
  let e : rigidIntervalKan.{u} _⦋1⦌ := SSet.yonedaEquiv revEdgeMap
  have hd1 : rigidIntervalKan.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e =
      rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    dsimp only [e]
    rw [SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) ≫ g) = _
    have hsim : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.stdSimplex.δ (0 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
        SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1; ext r; fin_cases r; rfl
    rw [← Category.assoc, hsim, Category.assoc, hg 2 (by decide)]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ rigidIntervalKanIncl.{u}) = _
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext r; fin_cases r; rfl
  have hd0 : rigidIntervalKan.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e =
      rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    dsimp only [e]
    rw [SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) ≫ g) = _
    have hsim : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.stdSimplex.δ (0 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
        SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
    rw [← Category.assoc, hsim, Category.assoc, hg 1 (by decide)]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ id0Edge) = _
    dsimp only [id0Edge, ι0]
    rw [← Category.assoc, ← Category.assoc]
    have hδσ : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 Δ[0] := by
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 Δ[0]
      rw [← SSet.stdSimplex.map_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext r; fin_cases r; rfl
      rw [h, CategoryTheory.Functor.map_id]
    rw [hδσ, Category.id_comp, SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext r; fin_cases r; rfl
  refine ⟨e, hd1, hd0, fun hfix ↦ rigidIntervalKan_no_fixed_reverse_edge ⟨e, hfix, hd1, hd0⟩⟩

end RigidIntervalKan

/-! ### 2. Two-object Kan-enriched category `A_W`, coherent nerve `C_W`, and bridge evaluation -/

section TwoObjectKanNerve

/-- The two-object simplicial category `A_W` with objects `source, target`, point endomorphisms,
empty `Hom(target, source)`, and `Hom(source, target) = W` (Yonoha, `#4115#issuecomment-8042343875`,
Step 2). -/
abbrev twoObjSimplicialCat (W : SSet.{u}) : SmallSimplicialCategory.{u} :=
  letI : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    fun X ↦ preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight X)
  EnrichedModel.walkingArrow.{u, u, u + 1} W

/-- Functoriality of `twoObjSimplicialCat` in simplicial maps `f : W ⟶ W'`. -/
def twoObjSimplicialCatMap {W W' : SSet.{u}} (f : W ⟶ W') :
    twoObjSimplicialCat W ⟶ twoObjSimplicialCat W' :=
  letI : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    fun X ↦ preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight X)
  EnrichedModel.walkingArrowMap.{u, u, u + 1} f

private theorem kanComplex_initial_sset : (⊥_ SSet.{u}).KanComplex := by
  rw [kanComplex_iff_hornFilling]
  intro n i f
  obtain ⟨j, hj⟩ := exists_ne i
  have hempty : IsEmpty ((⊥_ SSet.{u}).obj (op ⦋n⦌)) :=
    (Types.initial_iff_empty _).mp
      ⟨initialIsInitial.isInitialObj ((evaluation _ _).obj (op ⦋n⦌)) _⟩
  exact (hempty.false (f.app (op ⦋n⦌) (SSet.horn.face i j hj))).elim

private theorem kanComplex_unit_sset : (𝟙_ SSet.{u}).KanComplex := by
  rw [kanComplex_iff_hornFilling]
  intro n i f
  refine ⟨{ app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }, ?_⟩
  ext k x
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- When `W` is a Kan complex, `twoObjSimplicialCat W` is a fibrant simplicial category. -/
theorem isFibrantSimplicialCategory_twoObjSimplicialCat (W : SSet.{u}) [W.KanComplex] :
    IsFibrantSimplicialCategory.{u, u} (twoObjSimplicialCat W) := by
  rintro (_ | _) (_ | _)
  · exact kanComplex_unit_sset.{u}
  · exact ‹W.KanComplex›
  · exact kanComplex_initial_sset.{u}
  · exact kanComplex_unit_sset.{u}

/-- The coherent nerve `C_W := N(A_W)` of the two-object simplicial category `A_W`. -/
abbrev twoObjCoherentNerve (W : SSet.{u}) : SSet.{u} :=
  simplicialNerveFunctor.{u}.obj (twoObjSimplicialCat W)

/-- Functoriality of `twoObjCoherentNerve` in simplicial maps `f : W ⟶ W'`. -/
abbrev twoObjCoherentNerveMap {W W' : SSet.{u}} (f : W ⟶ W') :
    twoObjCoherentNerve W ⟶ twoObjCoherentNerve W' :=
  simplicialNerveFunctor.{u}.map (twoObjSimplicialCatMap f)

/-- For every Kan complex `W`, `twoObjCoherentNerve W` is a quasicategory by HTT Proposition
1.1.5.10. -/
instance quasicategory_twoObjCoherentNerve (W : SSet.{u}) [W.KanComplex] :
    (twoObjCoherentNerve W).Quasicategory :=
  simplicialNerve_quasicategory_of_isFibrant (twoObjSimplicialCat W)
    (isFibrantSimplicialCategory_twoObjSimplicialCat W)

/-- The `0`-simplex of `twoObjCoherentNerve W` selecting an object `o` of `twoObjSimplicialCat W`. -/
private def twoObjPointFunctor (W : SSet.{u}) (o : twoObjSimplicialCat W) :
    cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ twoObjSimplicialCat W where
  obj _ := o
  map _ _ :=
    { app := fun _ ↦ ↾fun _ ↦ (eId SSet.{u} o).app _ PUnit.unit
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro _
        cases o <;> exact Subsingleton.elim (α := PUnit.{u + 1}) _ _ }
  map_id _ := by
    ext k a
    cases o <;> exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  map_comp _ _ _ := by
    ext k a
    cases o <;> exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Helper: an enriched functor `C[Δⁿ] ⟶ A_W` viewed as a simplex `Δ[n] ⟶ C_W`. -/
private def twoObjSimplex {W : SSet.{u}} {n : SimplexCategory}
    (F : cosimplicialThickening.{u}.obj n ⟶ twoObjSimplicialCat W) :
    SSet.stdSimplex.{u}.obj n ⟶ twoObjCoherentNerve W :=
  (SSet.yonedaEquiv (X := twoObjCoherentNerve W) (n := n)).symm F

private theorem yonedaEquiv_twoObjSimplex {W : SSet.{u}} {n : SimplexCategory}
    (F : cosimplicialThickening.{u}.obj n ⟶ twoObjSimplicialCat W) :
    SSet.yonedaEquiv (twoObjSimplex F) = F :=
  (SSet.yonedaEquiv (X := twoObjCoherentNerve W) (n := n)).apply_symm_apply F

/-- The vertex `p_W : Δ[0] ⟶ C_W` selecting object `0` (`source`). -/
def twoObjLeftPoint (W : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ twoObjCoherentNerve W :=
  twoObjSimplex (twoObjPointFunctor W EnrichedModel.WalkingArrow.Obj.source)

/-- The vertex `q_W : Δ[0] ⟶ C_W` selecting object `1` (`target`). -/
def twoObjRightPoint (W : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ twoObjCoherentNerve W :=
  twoObjSimplex (twoObjPointFunctor W EnrichedModel.WalkingArrow.Obj.target)

theorem twoObjLeftPoint_naturality {W W' : SSet.{u}} (f : W ⟶ W') :
    𝟙 (Δ[0] : SSet.{u}) ≫ twoObjLeftPoint W ≫ twoObjCoherentNerveMap f = twoObjLeftPoint W' := by
  rw [Category.id_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, twoObjLeftPoint, twoObjLeftPoint,
    yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  ext k a
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

theorem twoObjRightPoint_naturality {W W' : SSet.{u}} (f : W ⟶ W') :
    𝟙 (Δ[0] : SSet.{u}) ≫ twoObjRightPoint W ≫ twoObjCoherentNerveMap f = twoObjRightPoint W' := by
  rw [Category.id_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, twoObjRightPoint, twoObjRightPoint,
    yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  ext k a
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Canonical diagonal simplex `Δ[n] ⟶ cutJoinDomain Δ[0] Δ[0] cut`. -/
private def cutPointDomainMap {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    SSet.stdSimplex.{u}.obj n ⟶ cutJoinDomain (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) cut :=
  cutDiagSimplex.{u} cut ≫
    simplicialJoinBifunctor.map
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ×ₘ
       lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _))

private theorem cutPointDomainMap_natural {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    SSet.stdSimplex.map f ≫ cutPointDomainMap.{u} cut =
      cutPointDomainMap.{u} (f ≫ cut) ≫ cutJoinDomainMap (Δ[0] : SSet.{u}) Δ[0] f cut := by
  unfold cutPointDomainMap cutJoinDomainMap
  rw [← Category.assoc, cutDiagSimplex_natural, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (cutDiagSimplex.{u} (f ≫ cut) ≫ ·)
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

/-- Natural evaluation map `joinMappingBridge p q ⟶ C` for any point-shaped diagrams
`p, q : Δ[0] ⟶ C`, restricting each bridge simplex along `cutPointDomainMap`. -/
def joinMappingBridgePointEval {C : SSet.{u}} (p q : (Δ[0] : SSet.{u}) ⟶ C) :
    joinMappingBridge p q ⟶ C where
  app n := ↾fun s ↦ SSet.yonedaEquiv (cutPointDomainMap.{u} s.cut ≫ s.ext)
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro (s : JoinMappingBridgeSimplex p q n.unop)
    change SSet.yonedaEquiv (cutPointDomainMap.{u} (f.unop ≫ s.cut) ≫
        (JoinMappingBridgeSimplex.restrict p q f.unop s).ext) =
      C.map f.unop.op (SSet.yonedaEquiv (cutPointDomainMap.{u} s.cut ≫ s.ext))
    rw [SSet.yonedaEquiv_naturality, JoinMappingBridgeSimplex.restrict_ext,
      ← Category.assoc, ← Category.assoc, cutPointDomainMap_natural]

theorem joinMappingBridgePointEval_leftVertex {C : SSet.{u}} (p q : (Δ[0] : SSet.{u}) ⟶ C) :
    (joinMappingBridgePointEval p q).app (op ⦋0⦌) (joinMappingBridgeLeftVertex p q) =
      SSet.yonedaEquiv p := by
  change SSet.yonedaEquiv (cutPointDomainMap.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
    (joinMappingBridgeLeftVertex p q).ext) = SSet.yonedaEquiv p
  congr 1
  let cut0 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have h0 : ∀ i : Fin 1, cut0.toOrderHom i = 0 := fun _ ↦ rfl
  have : IsIso (simplicialJoinInl
      ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut0 : SSet.{u}))
      ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut0 : SSet.{u}))) :=
    isIso_simplicialJoinInl_of_cut_zero cut0 h0
  let s0 : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut0 : SSet.{u}) :=
    lift (𝟙 (Δ[0] : SSet.{u}))
      ({ app := fun _ ↦ ↾fun α ↦ ⟨α, fun _ ↦ rfl⟩, naturality := fun _ _ _ ↦ rfl })
  have huniq : cutPointDomainMap.{u} cut0 = s0 ≫ simplicialJoinInl _ _ := by
    apply (cancel_mono (inv (simplicialJoinInl
        ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut0 : SSet.{u}))
        ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut0 : SSet.{u}))))).1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · ext k x
      apply Subtype.ext
      exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hgoal : (s0 ≫ simplicialJoinInl
      ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut0 : SSet.{u}))
      ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut0 : SSet.{u}))) ≫
      (joinMappingBridgeLeftVertex p q).ext = p := by
    have hleft : simplicialJoinInl
        ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut0 : SSet.{u}))
        ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut0 : SSet.{u})) ≫
        (joinMappingBridgeLeftVertex p q).ext = fst Δ[0] _ ≫ p :=
      (joinMappingBridgeLeftVertex p q).left_eq
    calc
      (s0 ≫ simplicialJoinInl _ _) ≫ (joinMappingBridgeLeftVertex p q).ext
        = s0 ≫ (simplicialJoinInl _ _ ≫ (joinMappingBridgeLeftVertex p q).ext) :=
          Category.assoc _ _ _
      _ = s0 ≫ (fst Δ[0] _ ≫ p) := congrArg (s0 ≫ ·) (joinMappingBridgeLeftVertex p q).left_eq
      _ = (s0 ≫ fst Δ[0] _) ≫ p := (Category.assoc _ _ _).symm
      _ = 𝟙 Δ[0] ≫ p := by rw [stdSimplex.isTerminalObj₀.hom_ext (s0 ≫ fst Δ[0] _) (𝟙 Δ[0])]
      _ = p := Category.id_comp p
  exact (congrArg (· ≫ (joinMappingBridgeLeftVertex p q).ext) huniq).trans hgoal

theorem joinMappingBridgePointEval_rightVertex {C : SSet.{u}} (p q : (Δ[0] : SSet.{u}) ⟶ C) :
    (joinMappingBridgePointEval p q).app (op ⦋0⦌) (joinMappingBridgeRightVertex p q) =
      SSet.yonedaEquiv q := by
  change SSet.yonedaEquiv (cutPointDomainMap.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
    (joinMappingBridgeRightVertex p q).ext) = SSet.yonedaEquiv q
  congr 1
  let cut1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  have h1 : ∀ i : Fin 1, cut1.toOrderHom i = 1 := fun _ ↦ rfl
  have : IsIso (simplicialJoinInr
      ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut1 : SSet.{u}))
      ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut1 : SSet.{u}))) :=
    isIso_simplicialJoinInr_of_cut_one cut1 h1
  let s1 : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut1 : SSet.{u}) :=
    lift (𝟙 (Δ[0] : SSet.{u}))
      ({ app := fun _ ↦ ↾fun α ↦ ⟨α, fun _ ↦ rfl⟩, naturality := fun _ _ _ ↦ rfl })
  have huniq : cutPointDomainMap.{u} cut1 = s1 ≫ simplicialJoinInr _ _ := by
    apply (cancel_mono (inv (simplicialJoinInr
        ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut1 : SSet.{u}))
        ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut1 : SSet.{u}))))).1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · ext k x
      apply Subtype.ext
      exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hgoal : (s1 ≫ simplicialJoinInr
      ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut1 : SSet.{u}))
      ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut1 : SSet.{u}))) ≫
      (joinMappingBridgeRightVertex p q).ext = q := by
    have hright : simplicialJoinInr
        ((Δ[0] : SSet.{u}) ⊗ (cutLeftFiber.{u} cut1 : SSet.{u}))
        ((Δ[0] : SSet.{u}) ⊗ (cutRightFiber.{u} cut1 : SSet.{u})) ≫
        (joinMappingBridgeRightVertex p q).ext = fst Δ[0] _ ≫ q :=
      (joinMappingBridgeRightVertex p q).right_eq
    calc
      (s1 ≫ simplicialJoinInr _ _) ≫ (joinMappingBridgeRightVertex p q).ext
        = s1 ≫ (simplicialJoinInr _ _ ≫ (joinMappingBridgeRightVertex p q).ext) :=
          Category.assoc _ _ _
      _ = s1 ≫ (fst Δ[0] _ ≫ q) := congrArg (s1 ≫ ·) (joinMappingBridgeRightVertex p q).right_eq
      _ = (s1 ≫ fst Δ[0] _) ≫ q := (Category.assoc _ _ _).symm
      _ = 𝟙 Δ[0] ≫ q := by rw [stdSimplex.isTerminalObj₀.hom_ext (s1 ≫ fst Δ[0] _) (𝟙 Δ[0])]
      _ = q := Category.id_comp q
  exact (congrArg (· ≫ (joinMappingBridgeRightVertex p q).ext) huniq).trans hgoal

theorem joinMappingBridgePointEval_naturality {C C' : SSet.{u}}
    {p q : (Δ[0] : SSet.{u}) ⟶ C} {p' q' : (Δ[0] : SSet.{u}) ⟶ C'} (c : C ⟶ C')
    (hp : 𝟙 (Δ[0] : SSet.{u}) ≫ p ≫ c = p') (hq : 𝟙 (Δ[0] : SSet.{u}) ≫ q ≫ c = q') :
    joinMappingBridgeMap p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq ≫ joinMappingBridgePointEval p' q' =
      joinMappingBridgePointEval p q ≫ c := by
  ext n s
  change SSet.yonedaEquiv (cutPointDomainMap.{u}
      (joinMappingBridgeMapSimplex p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq s).cut ≫
      (joinMappingBridgeMapSimplex p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq s).ext) =
    c.app n (SSet.yonedaEquiv (cutPointDomainMap.{u} s.cut ≫ s.ext))
  have hext := joinMappingBridgeMapSimplex_ext p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq s
  change SSet.yonedaEquiv (cutPointDomainMap.{u} s.cut ≫
      (joinMappingBridgeMapSimplex p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq s).ext) = _
  rw [hext, ← SSet.yonedaEquiv_comp]
  congr 1
  simp only [Category.assoc]
  have hid : simplicialJoinBifunctor.map
      (((𝟙 (Δ[0] : SSet.{u})) ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
       ((𝟙 (Δ[0] : SSet.{u})) ▷ (cutRightFiber.{u} s.cut : SSet.{u}))) =
      𝟙 (cutJoinDomain (Δ[0] : SSet.{u}) Δ[0] s.cut) := by
    rw [id_whiskerRight, id_whiskerRight]
    exact simplicialJoinBifunctor.map_id _
  rw [← Category.assoc _ s.ext c, hid, Category.id_comp]

private theorem counit_obj_vertex {B : SmallSimplicialCategory.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.{u}.obj B) :
    (coherentRealizationAdjunction.counit.app B).obj
      (vertex coherentRealization.{u} coherentRealizationObjectsIso.{u} (SSet.yonedaEquiv a)) =
      (SSet.yonedaEquiv a).obj ⟨⟨0⟩⟩ := by
  have hgen := coherentRealizationAdjunction_generator (coherentRealizationAdjunction.counit.app B) a
  have hε : coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.{u}.obj B) B
      (coherentRealizationAdjunction.counit.app B) = 𝟙 (simplicialNerveFunctor.{u}.obj B) := by
    rw [Adjunction.homEquiv_unit]
    exact coherentRealizationAdjunction.right_triangle_components B
  change (coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.{u}.obj B) B
      (coherentRealizationAdjunction.counit.app B)).app (op ⦋0⦌) (SSet.yonedaEquiv a) = _ at hgen
  rw [hε] at hgen
  have hobj := congrArg (fun (F : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ B) ↦ F.obj ⟨⟨0⟩⟩) hgen
  have hv0 : (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩ =
      vertex coherentRealization.{u} coherentRealizationObjectsIso.{u}
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
    have hlab := coherentRealizationObjectsIso_stdSimplex.{u} ⦋0⦌
      ((coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩)
    have hinv := congrArg
      (fun g : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ cosimplicialThickening.{u}.obj ⦋0⦌ ↦
        g.obj ⟨⟨0⟩⟩)
      (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv_hom_id
    change (coherentRealizationStdSimplexIso.{u}.hom.app ⦋0⦌).obj
      ((coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩) = ⟨⟨0⟩⟩ at hinv
    rw [hinv] at hlab
    have hpt : SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.stdSimplex.objEquiv.injective
      ext r; fin_cases r; rfl
    rw [hpt] at hlab
    have hback := congrArg (coherentRealizationObjectsIso.{u}.inv.app (Δ[0] : SSet.{u})) hlab
    have hcancel := ConcreteCategory.congr_hom
      (coherentRealizationObjectsIso.{u}.hom_inv_id_app (Δ[0] : SSet.{u}))
      ((coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩)
    exact hcancel.symm.trans hback
  have hmapv : (coherentRealization.{u}.map a).obj
      ((coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩) =
      vertex coherentRealization.{u} coherentRealizationObjectsIso.{u} (SSet.yonedaEquiv a) := by
    rw [hv0, RightMappingComparison.vertex_map coherentRealization.{u} coherentRealizationObjectsIso.{u} a]
    congr 1
  change (SSet.yonedaEquiv a).obj ⟨⟨0⟩⟩ =
    (coherentRealizationAdjunction.counit.app B).obj
      ((coherentRealization.{u}.map a).obj
        ((coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).inv.obj ⟨⟨0⟩⟩)) at hobj
  rw [hmapv] at hobj
  exact hobj.symm

private theorem twoObjMiddleToHom_leftObj (W : SSet.{u}) :
    (coherentRealization.{u}.map
        (joinMappingBridgePointEval (twoObjLeftPoint W) (twoObjRightPoint W)) ≫
        coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W)).obj
      (vertex coherentRealization.{u} coherentRealizationObjectsIso.{u}
        (joinMappingBridgeLeftVertex (twoObjLeftPoint W) (twoObjRightPoint W))) =
      EnrichedModel.WalkingArrow.Obj.source := by
  change (coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W)).obj
    ((coherentRealization.{u}.map _).obj _) = _
  rw [RightMappingComparison.vertex_map coherentRealization.{u} coherentRealizationObjectsIso.{u},
    joinMappingBridgePointEval_leftVertex, counit_obj_vertex, twoObjLeftPoint,
    yonedaEquiv_twoObjSimplex]
  rfl

private theorem twoObjMiddleToHom_rightObj (W : SSet.{u}) :
    (coherentRealization.{u}.map
        (joinMappingBridgePointEval (twoObjLeftPoint W) (twoObjRightPoint W)) ≫
        coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W)).obj
      (vertex coherentRealization.{u} coherentRealizationObjectsIso.{u}
        (joinMappingBridgeRightVertex (twoObjLeftPoint W) (twoObjRightPoint W))) =
      EnrichedModel.WalkingArrow.Obj.target := by
  change (coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W)).obj
    ((coherentRealization.{u}.map _).obj _) = _
  rw [RightMappingComparison.vertex_map coherentRealization.{u} coherentRealizationObjectsIso.{u},
    joinMappingBridgePointEval_rightVertex, counit_obj_vertex, twoObjRightPoint,
    yonedaEquiv_twoObjSimplex]
  rfl

/-- The natural comparison `Hom_{C[D_W]}(x, y) ⟶ W` obtained by evaluating the bridge `D_W`
into `C_W` and applying the coherent realization counit `C[C_W] ⟶ A_W`. -/
def twoObjMiddleToHom (W : SSet.{u}) :
    joinMappingChainMiddle (twoObjLeftPoint W) (twoObjRightPoint W) ⟶ W :=
  homMap
    (coherentRealization.{u}.map
        (joinMappingBridgePointEval (twoObjLeftPoint W) (twoObjRightPoint W)) ≫
      coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W))
    (twoObjMiddleToHom_leftObj W) (twoObjMiddleToHom_rightObj W)

/-- `twoObjMiddleToHom` is strictly natural in every simplicial map `f : W ⟶ W'`. -/
theorem twoObjMiddleToHom_naturality {W W' : SSet.{u}} (f : W ⟶ W') :
    joinMappingChainMiddleChange (twoObjLeftPoint W) (twoObjRightPoint W)
        (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
        (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f) ≫
      twoObjMiddleToHom W' =
    twoObjMiddleToHom W ≫ f := by
  let F₁ : coherentRealization.{u}.obj
      (joinMappingBridge (twoObjLeftPoint W) (twoObjRightPoint W)) ⟶
      coherentRealization.{u}.obj
        (joinMappingBridge (twoObjLeftPoint W') (twoObjRightPoint W')) :=
    coherentRealization.{u}.map
      (joinMappingBridgeMap (twoObjLeftPoint W) (twoObjRightPoint W)
        (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
        (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f))
  let F₂ : coherentRealization.{u}.obj
      (joinMappingBridge (twoObjLeftPoint W') (twoObjRightPoint W')) ⟶
      twoObjSimplicialCat W' :=
    coherentRealization.{u}.map
      (joinMappingBridgePointEval (twoObjLeftPoint W') (twoObjRightPoint W')) ≫
      coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W')
  let G₁ : coherentRealization.{u}.obj
      (joinMappingBridge (twoObjLeftPoint W) (twoObjRightPoint W)) ⟶
      twoObjSimplicialCat W :=
    coherentRealization.{u}.map
      (joinMappingBridgePointEval (twoObjLeftPoint W) (twoObjRightPoint W)) ≫
      coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W)
  let G₂ : twoObjSimplicialCat W ⟶ twoObjSimplicialCat W' := twoObjSimplicialCatMap f
  have hFG : F₁ ≫ F₂ = G₁ ≫ G₂ := by
    dsimp only [F₁, F₂, G₁, G₂]
    rw [← Category.assoc, ← coherentRealization.{u}.map_comp,
      joinMappingBridgePointEval_naturality (twoObjCoherentNerveMap f)
        (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f),
      coherentRealization.{u}.map_comp, Category.assoc]
    have hcounit := coherentRealizationAdjunction.counit.naturality (twoObjSimplicialCatMap f)
    change coherentRealization.{u}.map (twoObjCoherentNerveMap f) ≫
        coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W') =
      coherentRealizationAdjunction.counit.app (twoObjSimplicialCat W) ≫
        twoObjSimplicialCatMap f at hcounit
    rw [hcounit, ← Category.assoc]
  have hG12_left : (G₁ ≫ G₂).obj
      (vertex coherentRealization.{u} coherentRealizationObjectsIso.{u}
        (joinMappingBridgeLeftVertex (twoObjLeftPoint W) (twoObjRightPoint W))) =
      EnrichedModel.WalkingArrow.Obj.source := by
    change G₂.obj (G₁.obj _) = _
    rw [twoObjMiddleToHom_leftObj W]
    rfl
  have hG12_right : (G₁ ≫ G₂).obj
      (vertex coherentRealization.{u} coherentRealizationObjectsIso.{u}
        (joinMappingBridgeRightVertex (twoObjLeftPoint W) (twoObjRightPoint W))) =
      EnrichedModel.WalkingArrow.Obj.target := by
    change G₂.obj (G₁.obj _) = _
    rw [twoObjMiddleToHom_rightObj W]
    rfl
  have hLHS := RightMappingComparison.homMap_comp (F := F₁) (G := F₂) (H := G₁ ≫ G₂) hFG
    ((RightMappingComparison.vertex_map coherentRealization.{u} coherentRealizationObjectsIso.{u} _ _).trans
      (congrArg _ (joinMappingBridgeMap_leftVertex _ _ _ _ _ _ _)))
    ((RightMappingComparison.vertex_map coherentRealization.{u} coherentRealizationObjectsIso.{u} _ _).trans
      (congrArg _ (joinMappingBridgeMap_rightVertex _ _ _ _ _ _ _)))
    (twoObjMiddleToHom_leftObj W') (twoObjMiddleToHom_rightObj W')
    hG12_left hG12_right
  have hRHS := RightMappingComparison.homMap_comp (F := G₁) (G := G₂) (H := G₁ ≫ G₂) rfl
    (twoObjMiddleToHom_leftObj W) (twoObjMiddleToHom_rightObj W)
    (rfl : G₂.obj EnrichedModel.WalkingArrow.Obj.source = EnrichedModel.WalkingArrow.Obj.source)
    (rfl : G₂.obj EnrichedModel.WalkingArrow.Obj.target = EnrichedModel.WalkingArrow.Obj.target)
    hG12_left hG12_right
  have hf : homMap G₂
      (rfl : G₂.obj EnrichedModel.WalkingArrow.Obj.source = EnrichedModel.WalkingArrow.Obj.source)
      (rfl : G₂.obj EnrichedModel.WalkingArrow.Obj.target = EnrichedModel.WalkingArrow.Obj.target) =
      f := by
    change f ≫ 𝟙 W' = f
    exact Category.comp_id f
  exact hLHS.trans (hRHS.symm.trans (congrArg (homMap G₁ (twoObjMiddleToHom_leftObj W)
    (twoObjMiddleToHom_rightObj W) ≫ ·) hf))

end TwoObjectKanNerve

/-! ### 3. Explicit left-mapping vertices and the `C₂`-fixed left-mapping `1`-simplex `σ` -/

section LeftMappingTriangle

/-- Helper: map from `X` to `𝟙_ SSet` (unique map to terminal). -/
private def toUnitSSet (X : SSet.{u}) : X ⟶ 𝟙_ SSet.{u} where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- Helper: map from `nerve (Path i j)` to `Y` when `j < i` (empty domain). -/
private def ofPathGt {J : Type u} [LinearOrder J] {i j : SimplicialThickening J} (h : j.as < i.as)
    (Y : SSet.{u}) : (i ⟶[SSet.{u}] j) ⟶ Y where
  app _ := ↾fun c ↦
    let p : SimplicialThickening.Path i.as j.as := c.obj 0
    (not_le_of_gt h (p.left_le j.as p.right)).elim
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro c
    let p : SimplicialThickening.Path i.as j.as := c.obj 0
    exact (not_le_of_gt h (p.left_le j.as p.right)).elim

/-- Helper: constant simplicial map `X ⟶ W` factoring through a vertex `w : Δ[0] ⟶ W`. -/
private def constViaVertex {X W : SSet.{u}} (w : (Δ[0] : SSet.{u}) ⟶ W) : X ⟶ W :=
  stdSimplex.isTerminalObj₀.from X ≫ w

/-- Enriched functor `C[Δ¹] ⟶ A_W` with vertices `(0, 1)` sending `Hom(0, 1)` to `w : Δ[0] ⟶ W`. -/
private def twoObjEdgeFunctor (W : SSet.{u}) (w : (Δ[0] : SSet.{u}) ⟶ W) :
    cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ twoObjSimplicialCat W where
  obj x := if x.as.down = 0 then .source else .target
  map x y :=
    match x, y with
    | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨0, _⟩⟩⟩ => toUnitSSet _
    | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨1, _⟩⟩⟩ => constViaVertex w
    | ⟨⟨⟨1, _⟩⟩⟩, ⟨⟨⟨0, _⟩⟩⟩ => ofPathGt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩) _
    | ⟨⟨⟨1, _⟩⟩⟩, ⟨⟨⟨1, _⟩⟩⟩ => toUnitSSet _
  map_id x := by
    rcases x with ⟨⟨i⟩⟩
    fin_cases i <;> (ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  map_comp x y z := by
    rcases x with ⟨⟨ix⟩⟩
    rcases y with ⟨⟨iy⟩⟩
    rcases z with ⟨⟨iz⟩⟩
    fin_cases ix <;> fin_cases iy <;> fin_cases iz
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k ⟨a, b⟩
      change w.app k ((stdSimplex.isTerminalObj₀.from _).app k _) =
        w.app k ((stdSimplex.isTerminalObj₀.from _).app k _)
      congr 1
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨a, b⟩
      change w.app k ((stdSimplex.isTerminalObj₀.from _).app k _) =
        w.app k ((stdSimplex.isTerminalObj₀.from _).app k _)
      congr 1
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Indicator map `nerve (Path ⟨0⟩ ⟨2⟩) ⟶ Δ[1]` sending `{0, 2} ↦ 0` and `{0, 1, 2} ↦ 1`. -/
private def triangleLongHomToInterval :
    ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶[SSet.{u}] ⟨⟨2⟩⟩) ⟶ (Δ[1] : SSet.{u}) where
  app k := ↾fun c ↦
    open scoped Classical in
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun r ↦ if ULift.up (1 : Fin 3) ∈ (c.obj r).I then (1 : Fin 2) else 0,
         fun a b hab ↦ by
           dsimp only
           split_ifs with h1 h2
           · exact le_rfl
           · exact absurd (SimplicialThickening.monotone_chain c hab h1) h2
           · decide
           · exact le_rfl⟩)
  naturality {k l} f := by
    apply ConcreteCategory.hom_ext
    intro c
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    rfl

open scoped Classical in
private theorem triangleLongHomToInterval_apply (k : SimplexCategoryᵒᵖ)
    (c : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶[SSet.{u}] ⟨⟨2⟩⟩).obj k)
    (r : Fin (k.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (triangleLongHomToInterval.{u}.app k c)).toOrderHom r =
      if ULift.up (1 : Fin 3) ∈ (c.obj r).I then (1 : Fin 2) else 0 :=
  rfl

open scoped Classical in
/-- Enriched functor `C[Δ²] ⟶ A_W` with vertices `(0, 1, 1)` sending `Hom(0, 1) ↦ α(1)`,
`Hom(1, 2) ↦ id_1`, and `Hom(0, 2) ≅ Δ[1] ⟶ W` via `α` (Yonoha, `#4115#issuecomment-8042343875`,
Step 3). -/
private def twoObjTriangleFunctor (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ twoObjSimplicialCat W where
  obj x := if x.as.down = 0 then .source else .target
  map x y :=
    match x, y with
    | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨0, _⟩⟩⟩ => toUnitSSet _
    | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨1, _⟩⟩⟩ => constViaVertex (SSet.stdSimplex.δ (0 : Fin 2) ≫ α)
    | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨2, _⟩⟩⟩ => triangleLongHomToInterval.{u} ≫ α
    | ⟨⟨⟨1, _⟩⟩⟩, ⟨⟨⟨0, _⟩⟩⟩ => ofPathGt (by decide : (⟨0⟩ : ULift.{u} (Fin 3)) < ⟨1⟩) _
    | ⟨⟨⟨1, _⟩⟩⟩, ⟨⟨⟨1, _⟩⟩⟩ => toUnitSSet _
    | ⟨⟨⟨1, _⟩⟩⟩, ⟨⟨⟨2, _⟩⟩⟩ => toUnitSSet _
    | ⟨⟨⟨2, _⟩⟩⟩, ⟨⟨⟨0, _⟩⟩⟩ => ofPathGt (by decide : (⟨0⟩ : ULift.{u} (Fin 3)) < ⟨2⟩) _
    | ⟨⟨⟨2, _⟩⟩⟩, ⟨⟨⟨1, _⟩⟩⟩ => ofPathGt (by decide : (⟨1⟩ : ULift.{u} (Fin 3)) < ⟨2⟩) _
    | ⟨⟨⟨2, _⟩⟩⟩, ⟨⟨⟨2, _⟩⟩⟩ => toUnitSSet _
  map_id x := by
    rcases x with ⟨⟨i⟩⟩
    fin_cases i <;> (ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  map_comp x y z := by
    rcases x with ⟨⟨ix⟩⟩
    rcases y with ⟨⟨iy⟩⟩
    rcases z with ⟨⟨iz⟩⟩
    fin_cases ix <;> fin_cases iy <;> fin_cases iz
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k ⟨a, b⟩
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _ =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _
      congr 1
    · ext k ⟨a, b⟩
      change α.app k (triangleLongHomToInterval.{u}.app k _) =
        α.app k (triangleLongHomToInterval.{u}.app k b)
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      ext r
      have hsub : (a.obj r).I = {ULift.up (0 : Fin 3)} := by
        ext t; constructor
        · intro ht
          exact Set.mem_singleton_iff.mpr
            (le_antisymm ((a.obj r).le_right t ht) ((a.obj r).left_le t ht))
        · intro ht; rw [Set.mem_singleton_iff.mp ht]; exact (a.obj r).left
      have hmem : (ULift.up (1 : Fin 3) ∈ (a.obj r).I ∪ (b.obj r).I) ↔
          (ULift.up (1 : Fin 3) ∈ (b.obj r).I) := by
        rw [hsub]; simp
      apply congrArg Fin.val
      erw [triangleLongHomToInterval_apply, triangleLongHomToInterval_apply]
      split_ifs with hL hR hR
      · rfl
      · exact (hR (hmem.mp hL)).elim
      · exact (hL (hmem.mpr hR)).elim
      · rfl
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨a, b⟩
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _ =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _
      congr 1
    · -- Key HTT Definition 1.1.5.1 composition check at `(0, 1, 2)`:
      -- `Hom(0, 1) ⊗ Hom(1, 2) ⟶ Hom(0, 2)` lands at `{0, 1, 2}` (vertex `1`), hence maps to `α(1)`.
      ext k ⟨a, b⟩
      change α.app k (triangleLongHomToInterval.{u}.app k _) =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _
      change α.app k _ = α.app k ((SSet.stdSimplex.δ (0 : Fin 2)).app k _)
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      ext r
      have h1 : ULift.up (1 : Fin 3) ∈ (a.obj r).I ∪ (b.obj r).I := Or.inl (a.obj r).right
      apply congrArg Fin.val
      erw [triangleLongHomToInterval_apply]
      split_ifs with hL
      · rfl
      · exact (hL h1).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨a, b⟩
      change α.app k (triangleLongHomToInterval.{u}.app k _) =
        α.app k (triangleLongHomToInterval.{u}.app k a)
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      ext r
      have hsub : (b.obj r).I = {ULift.up (2 : Fin 3)} := by
        ext t; constructor
        · intro ht
          exact Set.mem_singleton_iff.mpr
            (le_antisymm ((b.obj r).le_right t ht) ((b.obj r).left_le t ht))
        · intro ht; rw [Set.mem_singleton_iff.mp ht]; exact (b.obj r).left
      have hmem : (ULift.up (1 : Fin 3) ∈ (a.obj r).I ∪ (b.obj r).I) ↔
          (ULift.up (1 : Fin 3) ∈ (a.obj r).I) := by
        rw [hsub]; simp
      apply congrArg Fin.val
      erw [triangleLongHomToInterval_apply, triangleLongHomToInterval_apply]
      split_ifs with hL hR hR
      · rfl
      · exact (hR (hmem.mp hL)).elim
      · exact (hL (hmem.mpr hR)).elim
      · rfl
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨a, _⟩
      exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k ⟨_, b⟩
      exact (not_le_of_gt (by decide) ((b.obj 0).left_le _ (b.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Restrict `twoObjTriangleFunctor W α` along `δ 2 : ⦋1⦌ ⟶ ⦋2⦌` (vertices `0, 1`),
giving the short edge `α(1)`. -/
private theorem twoObjTriangleFunctor_face2 (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ twoObjSimplex (twoObjTriangleFunctor W α) =
      twoObjSimplex (twoObjEdgeFunctor W (SSet.stdSimplex.δ (0 : Fin 2) ≫ α)) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_twoObjSimplex]
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      twoObjSimplex (twoObjTriangleFunctor W α)) = _
  rw [← SSet.yonedaEquiv_naturality, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with ⟨⟨i⟩⟩; fin_cases i <;> rfl
  · rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩
    fin_cases ix <;> fin_cases iy
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k a
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _ =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ α).app k _
      congr 1
    · ext k a
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

open scoped Classical in
/-- Restrict `twoObjTriangleFunctor W α` along `δ 1 : ⦋1⦌ ⟶ ⦋2⦌` (vertices `0, 2`),
giving the long edge `α(0)`. -/
private theorem twoObjTriangleFunctor_face1 (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ twoObjSimplex (twoObjTriangleFunctor W α) =
      twoObjSimplex (twoObjEdgeFunctor W (SSet.stdSimplex.δ (1 : Fin 2) ≫ α)) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_twoObjSimplex]
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      twoObjSimplex (twoObjTriangleFunctor W α)) = _
  rw [← SSet.yonedaEquiv_naturality, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with ⟨⟨i⟩⟩; fin_cases i <;> rfl
  · rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩
    fin_cases ix <;> fin_cases iy
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k a
      change α.app k (triangleLongHomToInterval.{u}.app k _) =
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ α).app k _
      change α.app k _ = α.app k ((SSet.stdSimplex.δ (1 : Fin 2)).app k _)
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      ext r
      have hnot1 : ULift.up (1 : Fin 3) ∉
          ((SimplicialThickening.functorMap (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap
            ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj (a.obj r)).I := by
        intro hmem
        rcases hmem with ⟨t, _, ht⟩
        have hval := congrArg (fun u : ULift.{u} (Fin 3) ↦ u.down) ht
        rcases t with ⟨t⟩
        fin_cases t <;> cases hval
      apply congrArg Fin.val
      erw [triangleLongHomToInterval_apply]
      change (if ULift.up (1 : Fin 3) ∈
          ((SimplicialThickening.functorMap (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap
            ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj (a.obj r)).I then (1 : Fin 2) else 0) =
        ((SSet.stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from _).app k a)) ≫
          SimplexCategory.δ (1 : Fin 2)).toOrderHom r
      simp only [hnot1, ↓reduceIte]
      rfl
    · ext k a
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Restrict `twoObjTriangleFunctor W α` along `δ 0 : ⦋1⦌ ⟶ ⦋2⦌` (vertices `1, 2`),
giving the constant edge at `target`. -/
private theorem twoObjTriangleFunctor_face0 (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ twoObjSimplex (twoObjTriangleFunctor W α) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ twoObjRightPoint W := by
  have hterm : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hterm]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      twoObjSimplex (twoObjTriangleFunctor W α)) = _
  rw [← SSet.yonedaEquiv_naturality, twoObjRightPoint, ← SSet.yonedaEquiv_naturality,
    yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with ⟨⟨i⟩⟩; fin_cases i <;> rfl
  · rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩
    fin_cases ix <;> fin_cases iy
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · ext k a
      exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
        ((a.obj 0).left_le _ (a.obj 0).right)).elim
    · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- The left-mapping vertex `Δ[0] ⟶ joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)`
associated to a vertex `w : Δ[0] ⟶ W`. -/
def twoObjLeftMappingVertex (W : SSet.{u}) (w : (Δ[0] : SSet.{u}) ⟶ W) :
    (Δ[0] : SSet.{u}) ⟶ joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W) :=
  (joinRightMappingHomEquiv (twoObjLeftPoint W) (twoObjRightPoint W) Δ[0]).symm
    ⟨simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ snd Δ[0] Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom ≫ twoObjSimplex (twoObjEdgeFunctor W w),
      by
        rw [reassoc_of% (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (snd Δ[0] Δ[0])),
          reassoc_of% (simplicialJoinStdIso_inl 0 0)]
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, twoObjLeftPoint,
          yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
        refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
        · rcases x with ⟨⟨i⟩⟩; fin_cases i; rfl
        · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _,
      by
        rw [reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (snd Δ[0] Δ[0])),
          reassoc_of% (simplicialJoinStdIso_inr 0 0)]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, twoObjRightPoint,
          yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
        refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
        · rcases x with ⟨⟨i⟩⟩; fin_cases i; rfl
        · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩

theorem twoObjLeftMappingVertex_naturality {W W' : SSet.{u}} (f : W ⟶ W')
    (w : (Δ[0] : SSet.{u}) ⟶ W) :
    twoObjLeftMappingVertex W w ≫
        joinRightMappingChange (twoObjLeftPoint W) (twoObjRightPoint W)
          (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
          (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f) =
      twoObjLeftMappingVertex W' (w ≫ f) := by
  apply (joinRightMappingHomEquiv (twoObjLeftPoint W') (twoObjRightPoint W') Δ[0]).injective
  apply Subtype.ext
  rw [joinRightMappingChange_probe]
  have hid : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ 𝟙 (Δ[0] : SSet.{u}))) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] ⊗ Δ[0])) := by
    rw [MonoidalCategory.id_tensorHom_id]
    exact simplicialJoinBifunctor.map_id _
  rw [hid, Category.id_comp, twoObjLeftMappingVertex, twoObjLeftMappingVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Category.assoc]
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun x ↦ by rcases x with ⟨⟨i⟩⟩; fin_cases i <;> rfl)
    (fun x y ↦ ?_)
  rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩
  fin_cases ix <;> fin_cases iy
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · change constViaVertex w ≫ f = constViaVertex (w ≫ f)
    simp [constViaVertex, Category.assoc]
  · ext k a
    exact (not_le_of_gt (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩)
      ((a.obj 0).left_le _ (a.obj 0).right)).elim
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- The left-mapping `1`-simplex `Δ[1] ⟶ joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)`
associated to an edge `α : Δ[1] ⟶ W`, using `twoObjTriangleFunctor W α`. -/
def twoObjLeftMappingEdge (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    (Δ[1] : SSet.{u}) ⟶ joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W) :=
  (joinRightMappingHomEquiv (twoObjLeftPoint W) (twoObjRightPoint W) Δ[1]).symm
    ⟨simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ fst Δ[1] Δ[0]) ≫
        (simplicialJoinStdIso 0 1).hom ≫ twoObjSimplex (twoObjTriangleFunctor W α),
      by
        rw [reassoc_of% (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (fst Δ[1] Δ[0])),
          reassoc_of% (simplicialJoinStdIso_inl 0 1)]
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, twoObjLeftPoint,
          yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
        refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
        · rcases x with ⟨⟨i⟩⟩; fin_cases i; rfl
        · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _,
      by
        rw [reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (fst Δ[1] Δ[0])),
          reassoc_of% (simplicialJoinStdIso_inr 0 1)]
        have hinr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
          ext r; fin_cases r <;> rfl
        rw [hinr]
        change fst Δ[1] Δ[0] ≫ (SSet.stdSimplex.δ (0 : Fin 3) ≫
            twoObjSimplex (twoObjTriangleFunctor W α)) = _
        rw [twoObjTriangleFunctor_face0, ← Category.assoc]
        congr 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩

theorem twoObjLeftMappingEdge_naturality {W W' : SSet.{u}} (f : W ⟶ W')
    (α : (Δ[1] : SSet.{u}) ⟶ W) :
    twoObjLeftMappingEdge W α ≫
        joinRightMappingChange (twoObjLeftPoint W) (twoObjRightPoint W)
          (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
          (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f) =
      twoObjLeftMappingEdge W' (α ≫ f) := by
  apply (joinRightMappingHomEquiv (twoObjLeftPoint W') (twoObjRightPoint W') Δ[1]).injective
  apply Subtype.ext
  rw [joinRightMappingChange_probe]
  have hid : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[0] : SSet.{u}))) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] ⊗ Δ[0])) := by
    rw [MonoidalCategory.id_tensorHom_id]
    exact simplicialJoinBifunctor.map_id _
  rw [hid, Category.id_comp, twoObjLeftMappingEdge, twoObjLeftMappingEdge,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Category.assoc]
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_twoObjSimplex, yonedaEquiv_twoObjSimplex]
  refine EnrichedFunctor.ext _ (fun x ↦ by rcases x with ⟨⟨i⟩⟩; fin_cases i <;> rfl)
    (fun x y ↦ ?_)
  rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩
  fin_cases ix <;> fin_cases iy
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · change constViaVertex (SSet.stdSimplex.δ (0 : Fin 2) ≫ α) ≫ f =
      constViaVertex (SSet.stdSimplex.δ (0 : Fin 2) ≫ α ≫ f)
    simp [constViaVertex, Category.assoc]
  · change (triangleLongHomToInterval.{u} ≫ α) ≫ f = triangleLongHomToInterval.{u} ≫ α ≫ f
    exact Category.assoc _ _ _
  · ext k a
    exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · ext k a
    exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
  · ext k a
    exact (not_le_of_gt (by decide) ((a.obj 0).left_le _ (a.obj 0).right)).elim
  · ext k a; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Left-mapping face `d₁` of `twoObjLeftMappingEdge W α` is the short edge labeled `α(1)`. -/
theorem twoObjLeftMappingEdge_d1 (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ twoObjLeftMappingEdge W α =
      twoObjLeftMappingVertex W (SSet.stdSimplex.δ (0 : Fin 2) ≫ α) := by
  apply (joinRightMappingHomEquiv (twoObjLeftPoint W) (twoObjRightPoint W) Δ[0]).injective
  apply Subtype.ext
  rw [joinRightMappingHomEquiv_naturality, twoObjLeftMappingEdge, twoObjLeftMappingVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Functor.map_comp]
  have hf : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.δ (1 : Fin 2) ▷ Δ[0])) ≫
      (𝟙 Δ[0] ×ₘ fst Δ[1] Δ[0]) =
      (𝟙 Δ[0] ×ₘ snd Δ[0] Δ[0]) ≫
        (SSet.stdSimplex.map (𝟙 ⦋0⦌) ×ₘ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) := by
    apply Prod.hom_ext
    · simp
    · change (SSet.stdSimplex.δ (1 : Fin 2) ▷ Δ[0]) ≫ fst Δ[1] Δ[0] =
        snd Δ[0] Δ[0] ≫ SSet.stdSimplex.δ (1 : Fin 2)
      rw [CartesianMonoidalCategory.whiskerRight_fst]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf, Functor.map_comp, Category.assoc,
    reassoc_of% (simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)))]
  have hδ2 : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (2 : Fin 3) := by
    ext r; fin_cases r <;> rfl
  rw [hδ2]
  exact congrArg (simplicialJoinBifunctor.map _ ≫ (simplicialJoinStdIso 0 0).hom ≫ ·)
    (twoObjTriangleFunctor_face2 W α)

/-- Left-mapping face `d₀` of `twoObjLeftMappingEdge W α` is the long edge labeled `α(0)`. -/
theorem twoObjLeftMappingEdge_d0 (W : SSet.{u}) (α : (Δ[1] : SSet.{u}) ⟶ W) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ twoObjLeftMappingEdge W α =
      twoObjLeftMappingVertex W (SSet.stdSimplex.δ (1 : Fin 2) ≫ α) := by
  apply (joinRightMappingHomEquiv (twoObjLeftPoint W) (twoObjRightPoint W) Δ[0]).injective
  apply Subtype.ext
  rw [joinRightMappingHomEquiv_naturality, twoObjLeftMappingEdge, twoObjLeftMappingVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Functor.map_comp]
  have hf : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.δ (0 : Fin 2) ▷ Δ[0])) ≫
      (𝟙 Δ[0] ×ₘ fst Δ[1] Δ[0]) =
      (𝟙 Δ[0] ×ₘ snd Δ[0] Δ[0]) ≫
        (SSet.stdSimplex.map (𝟙 ⦋0⦌) ×ₘ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) := by
    apply Prod.hom_ext
    · simp
    · change (SSet.stdSimplex.δ (0 : Fin 2) ▷ Δ[0]) ≫ fst Δ[1] Δ[0] =
        snd Δ[0] Δ[0] ≫ SSet.stdSimplex.δ (0 : Fin 2)
      rw [CartesianMonoidalCategory.whiskerRight_fst]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf, Functor.map_comp, Category.assoc,
    reassoc_of% (simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))]
  have hδ1 : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 3) := by
    ext r; fin_cases r <;> rfl
  rw [hδ1]
  exact congrArg (simplicialJoinBifunctor.map _ ≫ (simplicialJoinStdIso 0 0).hom ≫ ·)
    (twoObjTriangleFunctor_face1 W α)

end LeftMappingTriangle

/-! ### 4. The canonical `Q¹` edge and the main naturality obstruction theorems -/

section NaturalityObstruction

private def qChainZero : NonemptyFiniteChains (ULift.{u} (Fin 2)) where
  finset := {ULift.up (0 : Fin 2)}
  nonempty := Finset.singleton_nonempty _
  comparable := fun _ _ ↦ le_total _ _

private def qChainBoth : NonemptyFiniteChains (ULift.{u} (Fin 2)) where
  finset := {ULift.up (0 : Fin 2), ULift.up (1 : Fin 2)}
  nonempty := ⟨ULift.up 0, by simp⟩
  comparable := fun _ _ ↦ le_total _ _

private def qChainZeroOneEdge : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show qChainZero.{u} ≤ qChainBoth.{u} by
    change ({ULift.up (0 : Fin 2)} : Finset _) ⊆ {ULift.up 0, ULift.up 1}
    intro x hx; simp only [Finset.mem_singleton] at hx; simp [hx]))

private def qChainPtVal : NonemptyFiniteChains (ULift.{u} (Fin 1)) where
  finset := {ULift.up (0 : Fin 1)}
  nonempty := Finset.singleton_nonempty _
  comparable := fun _ _ ↦ le_total _ _

private def qChainPt : (SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ qChainPtVal.{u}

/-- Canonical `0`-simplex of `|Δ[0]|_{Q•}` coming from `{0}` in `Sd(Δ[0])`. -/
private def realizedPoint0 : (rightMappingRealization.{u}.obj (Δ[0] : SSet.{u})) _⦋0⦌ :=
  ((coherentRightMappingWeightIso.{u}.inv.app ⦋0⦌ ≫
    (rightMappingRealizationStdSimplexIso coherentRealization.{u}
      coherentRealizationObjectsIso.{u}).inv.app ⦋0⦌).app (op ⦋0⦌))
    ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u})

/-- Canonical `1`-simplex of `|Δ[1]|_{Q•}` coming from `{0} ⊂ {0, 1}` in `Sd(Δ[1])`. -/
private def realizedEdge1 : (rightMappingRealization.{u}.obj (Δ[1] : SSet.{u})) _⦋1⦌ :=
  ((coherentRightMappingWeightIso.{u}.inv.app ⦋1⦌ ≫
    (rightMappingRealizationStdSimplexIso coherentRealization.{u}
      coherentRealizationObjectsIso.{u}).inv.app ⦋1⦌).app (op ⦋1⦌))
    ((subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋1⦌) qChainZeroOneEdge.{u})

private theorem realizedEdge1_d1 :
    (rightMappingRealization.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 2)).op
        realizedEdge1.{u} =
      (rightMappingRealization.{u}.map (SSet.stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌)
        realizedPoint0.{u} := by
  let ψ : subdivisionCollapseQuotient.{u} ⟶ SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u} :=
    coherentRightMappingWeightIso.{u}.inv ≫
      (rightMappingRealizationStdSimplexIso coherentRealization.{u}
        coherentRealizationObjectsIso.{u}).inv
  have hsd : (SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op
      qChainZeroOneEdge.{u} =
      (SimplexCategory.sd.{u}.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌) qChainPt.{u} := by
    apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    apply NonemptyFiniteChains.ext
    apply Finset.ext
    intro (x : ULift.{u} (Fin 2))
    change x ∈ qChainZero.{u}.finset ↔
      x ∈ (qChainPtVal.{u}.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom.uliftMap).finset
    rw [NonemptyFiniteChains.mem_map_iff]
    simp only [qChainZero, qChainPtVal, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨ULift.up 0, rfl, congrArg ULift.up (by decide)⟩
    · rintro ⟨⟨j⟩, hj, rfl⟩
      have hj0 : j = 0 := congrArg ULift.down hj
      subst hj0; exact congrArg ULift.up (by decide)
  change ((SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u}).obj ⦋1⦌).map
      (SimplexCategory.δ (1 : Fin 2)).op
      ((ψ.app ⦋1⦌).app (op ⦋1⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋1⦌) qChainZeroOneEdge.{u})) =
    ((SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u}).map (SimplexCategory.δ (1 : Fin 2))).app
      (op ⦋0⦌)
      ((ψ.app ⦋0⦌).app (op ⦋0⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u}))
  rw [← (ψ.app ⦋1⦌).naturality_apply, ← (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).naturality_apply,
    hsd]
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (subdivisionCollapseQuotientMap.{u}.naturality (SimplexCategory.δ (1 : Fin 2)))
      (op ⦋0⦌)) qChainPt.{u}
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ψ.naturality (SimplexCategory.δ (1 : Fin 2))) (op ⦋0⦌))
    ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u})
  exact (congrArg ((ψ.app ⦋1⦌).app (op ⦋0⦌)) h1).trans h2

private theorem realizedEdge1_d0 :
    (rightMappingRealization.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (0 : Fin 2)).op
        realizedEdge1.{u} =
      (rightMappingRealization.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))).app (op ⦋0⦌)
        realizedPoint0.{u} := by
  let ψ : subdivisionCollapseQuotient.{u} ⟶ SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u} :=
    coherentRightMappingWeightIso.{u}.inv ≫
      (rightMappingRealizationStdSimplexIso coherentRealization.{u}
        coherentRealizationObjectsIso.{u}).inv
  have hq : (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋0⦌)
      ((SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (0 : Fin 2)).op
        qChainZeroOneEdge.{u}) =
      (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋0⦌)
        ((SimplexCategory.sd.{u}.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌) qChainPt.{u}) := by
    apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
    refine ⟨(1 : Fin 2), fun j ↦ ?_⟩
    fin_cases j
    refine ⟨?_, ?_, fun k hk ↦ ?_⟩
    · change ULift.up (1 : Fin 2) ∈ qChainBoth.{u}.finset; simp [qChainBoth]
    · change ULift.up (1 : Fin 2) ∈
        (qChainPtVal.{u}.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom.uliftMap).finset
      rw [NonemptyFiniteChains.mem_map_iff]
      exact ⟨ULift.up 0, by simp [qChainPtVal], congrArg ULift.up (by decide)⟩
    · exfalso; have hklt : k.val < 2 := k.isLt; have h1k : 1 < k.val := hk; omega
  change ((SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u}).obj ⦋1⦌).map
      (SimplexCategory.δ (0 : Fin 2)).op
      ((ψ.app ⦋1⦌).app (op ⦋1⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋1⦌) qChainZeroOneEdge.{u})) =
    ((SSet.stdSimplex.{u} ⋙ rightMappingRealization.{u}).map (SimplexCategory.δ (0 : Fin 2))).app
      (op ⦋0⦌)
      ((ψ.app ⦋0⦌).app (op ⦋0⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u}))
  rw [← (ψ.app ⦋1⦌).naturality_apply, ← (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).naturality_apply,
    hq]
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (subdivisionCollapseQuotientMap.{u}.naturality (SimplexCategory.δ (0 : Fin 2)))
      (op ⦋0⦌)) qChainPt.{u}
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ψ.naturality (SimplexCategory.δ (0 : Fin 2))) (op ⦋0⦌))
    ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u})
  exact (congrArg ((ψ.app ⦋1⦌).app (op ⦋0⦌)) h1).trans h2

/-- **Core naturality obstruction on Kan-enriched two-object nerves**
(Yonoha, `#4115#issuecomment-8042343875`):
There is NO family of simplicial maps
`θ W : |joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)|_{Q•} ⟶ W`
defined for all Kan complexes `W : SSet.{u}` and strictly natural in all simplicial maps
`f : W ⟶ W'` between Kan complexes — even without weak-equivalence or normalization assumptions. -/
theorem no_natural_twoObj_leftMappingRealization_to_hom :
    ¬ ∃ θ : ∀ (W : SSet.{u}) [W.KanComplex],
        rightMappingRealization.{u}.obj
          (joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)) ⟶ W,
      ∀ {W W' : SSet.{u}} [W.KanComplex] [W'.KanComplex] (f : W ⟶ W'),
        rightMappingRealization.{u}.map
            (joinRightMappingChange (twoObjLeftPoint W) (twoObjRightPoint W)
              (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
              (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f)) ≫
          θ W' =
        θ W ≫ f := by
  rintro ⟨θ, hnat⟩
  have hKan0 : (Δ[0] : SSet.{u}).KanComplex := by
    rw [kanComplex_iff_hornFilling]
    intro n i f
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hnorm : ∀ (W : SSet.{u}) [W.KanComplex] (w : (Δ[0] : SSet.{u}) ⟶ W),
      (rightMappingRealization.{u}.map (twoObjLeftMappingVertex W w) ≫ θ W).app (op ⦋0⦌)
        realizedPoint0.{u} = SSet.yonedaEquiv w := by
    intro W _ w
    have hw := congrArg (fun g ↦ (rightMappingRealization.{u}.map
        (twoObjLeftMappingVertex (Δ[0] : SSet.{u}) (𝟙 Δ[0])) ≫ g).app (op ⦋0⦌) realizedPoint0.{u})
      (hnat (W := (Δ[0] : SSet.{u})) (W' := W) w)
    dsimp only at hw
    rw [← Category.assoc, ← Functor.map_comp, twoObjLeftMappingVertex_naturality w (𝟙 Δ[0]),
      Category.id_comp] at hw
    rw [hw]
    change w.app (op ⦋0⦌) _ = w.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    congr 1
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  let V := rigidIntervalKan.{u}
  let ι := rigidIntervalKanIncl.{u}
  let τ := rigidIntervalKanInvolution.{u}
  let Φ : rightMappingRealization.{u}.obj (Δ[1] : SSet.{u}) ⟶ V :=
    rightMappingRealization.{u}.map (twoObjLeftMappingEdge V ι) ≫ θ V
  let e : V _⦋1⦌ := Φ.app (op ⦋1⦌) realizedEdge1.{u}
  have hΦfix : Φ ≫ τ = Φ := by
    dsimp only [Φ]
    rw [Category.assoc, ← hnat (W := V) (W' := V) τ, ← Category.assoc, ← Functor.map_comp,
      twoObjLeftMappingEdge_naturality τ ι, rigidIntervalKanIncl_fixed]
  have hfix : τ.app (op ⦋1⦌) e = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦfix (op ⦋1⦌)) realizedEdge1.{u}
  have hd1 : V.map (SimplexCategory.δ (1 : Fin 2)).op e =
      ι.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    dsimp only [e]
    rw [← Φ.naturality_apply, realizedEdge1_d1]
    change (rightMappingRealization.{u}.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ).app (op ⦋0⦌)
      realizedPoint0.{u} = _
    dsimp only [Φ]
    rw [← Category.assoc, ← Functor.map_comp, twoObjLeftMappingEdge_d1 V ι, hnorm V _]
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext r; fin_cases r; rfl
  have hd0 : V.map (SimplexCategory.δ (0 : Fin 2)).op e =
      ι.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    dsimp only [e]
    rw [← Φ.naturality_apply, realizedEdge1_d0]
    change (rightMappingRealization.{u}.map (SSet.stdSimplex.δ (0 : Fin 2)) ≫ Φ).app (op ⦋0⦌)
      realizedPoint0.{u} = _
    dsimp only [Φ]
    rw [← Category.assoc, ← Functor.map_comp, twoObjLeftMappingEdge_d0 V ι, hnorm V _]
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext r; fin_cases r; rfl
  exact rigidIntervalKan_no_fixed_reverse_edge ⟨e, hfix, hd1, hd0⟩

/-- **Naturality obstruction into the coherent Hom on the Kan-enriched subfamily**:
There is NO family of simplicial maps
`η W : |joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)|_{Q•} ⟶ Hom_{C[D_W]}(x, y)`
strictly natural in all simplicial maps `f : W ⟶ W'` between Kan complexes `W, W' : SSet.{u}`. -/
theorem no_natural_twoObj_leftMappingRealization_to_coherentHom :
    ¬ ∃ η : ∀ (W : SSet.{u}) [W.KanComplex],
        rightMappingRealization.{u}.obj
          (joinRightMapping (twoObjLeftPoint W) (twoObjRightPoint W)) ⟶
        joinMappingChainMiddle (twoObjLeftPoint W) (twoObjRightPoint W),
      ∀ {W W' : SSet.{u}} [W.KanComplex] [W'.KanComplex] (f : W ⟶ W'),
        rightMappingRealization.{u}.map
            (joinRightMappingChange (twoObjLeftPoint W) (twoObjRightPoint W)
              (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
              (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f)) ≫
          η W' =
        η W ≫
          joinMappingChainMiddleChange (twoObjLeftPoint W) (twoObjRightPoint W)
            (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap f)
            (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f) := by
  rintro ⟨η, hnat⟩
  refine no_natural_twoObj_leftMappingRealization_to_hom.{u}
    ⟨fun W _ ↦ η W ≫ twoObjMiddleToHom W, fun {W W'} _ _ f ↦ ?_⟩
  rw [← Category.assoc, hnat f, Category.assoc, twoObjMiddleToHom_naturality f, ← Category.assoc]

/-- **Main HTT Remark 4.1.1.6 naturality obstruction (fixed diagram shape `K = L = Δ[0]`)**:
Even restricting to fixed point-shaped diagrams `p, q : Δ[0] ⟶ C` in quasicategories `C : SSet.{u}`,
there is NO family of simplicial maps
`η p q : |joinRightMapping p q|_{Q•} ⟶ Hom_{C[D]}(x, y)`
strictly natural in maps of quasicategories `c : C ⟶ C'`. -/
theorem no_natural_leftMappingRealization_to_coherentHom_fixedShape :
    ¬ ∃ η : ∀ {C : SSet.{u}} [C.Quasicategory] (p q : (Δ[0] : SSet.{u}) ⟶ C),
        rightMappingRealization.{u}.obj (joinRightMapping p q) ⟶ joinMappingChainMiddle p q,
      ∀ {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
        {p q : (Δ[0] : SSet.{u}) ⟶ C} {p' q' : (Δ[0] : SSet.{u}) ⟶ C'} (c : C ⟶ C')
        (hp : 𝟙 Δ[0] ≫ p ≫ c = p') (hq : 𝟙 Δ[0] ≫ q ≫ c = q'),
        rightMappingRealization.{u}.map
            (joinRightMappingChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq) ≫
          η p' q' =
        η p q ≫ joinMappingChainMiddleChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq := by
  rintro ⟨η, hnat⟩
  exact no_natural_twoObj_leftMappingRealization_to_coherentHom.{u}
    ⟨fun W _ ↦ η (twoObjLeftPoint W) (twoObjRightPoint W),
     fun {W W'} _ _ f ↦ hnat (twoObjCoherentNerveMap f)
       (twoObjLeftPoint_naturality f) (twoObjRightPoint_naturality f)⟩

/-- **Main HTT Remark 4.1.1.6 stronger naturality obstruction on all quasicategory triples**
(Yonoha, `#4115#issuecomment-8042343875`):
There is NO family of simplicial maps
`η p q : |N|_{Q•} ⟶ Hom_{C[D]}(x, y)`
defined on all quasicategory triples `(C, p : K ⟶ C, q : L ⟶ C)` in `SSet.{u}` and strictly
natural in simultaneous changes `(a, b, c, hp, hq)` — even without assuming weak equivalence,
normalization, or derivation from a cosimplicial weight map.

By contrast, replacing `|N|_{Q•}` by barycentric subdivision `Sd(N)` (`joinMappingChainArrow3`)
yields a strictly natural weak equivalence (`joinMappingChainArrow3_naturality`,
`joinMappingChainArrow3_geometricWeakEquivalence`). -/
theorem no_natural_leftMappingRealization_to_coherentHom :
    ¬ ∃ η : ∀ {K L C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (q : L ⟶ C),
        rightMappingRealization.{u}.obj (joinRightMapping p q) ⟶ joinMappingChainMiddle p q,
      ∀ {K L C K' L' C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
        {p : K ⟶ C} {q : L ⟶ C} {p' : K' ⟶ C'} {q' : L' ⟶ C'}
        (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C') (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q'),
        rightMappingRealization.{u}.map (joinRightMappingChange p q a b c hp hq) ≫ η p' q' =
        η p q ≫ joinMappingChainMiddleChange p q a b c hp hq := by
  rintro ⟨η, hnat⟩
  exact no_natural_leftMappingRealization_to_coherentHom_fixedShape.{u}
    ⟨fun p q ↦ η p q, fun c hp hq ↦ hnat (𝟙 Δ[0]) (𝟙 Δ[0]) c hp hq⟩

/-- Positive non-vacuity contrast: for `W = Δ[0]`, a simplicial map
`|N_{Δ[0]}|_{Q•} ⟶ Hom_{C[D_{Δ[0]}]}(x, y)` DOES exist (and in fact factors through a single
vertex in `Hom_{C[D_{Δ[0]}]}(x, y)`), confirming that `no_natural_leftMappingRealization_to_coherentHom`
is genuinely an orientation/naturality obstruction rather than emptiness of the target. -/
theorem exists_leftMappingRealization_to_coherentHom_point :
    Nonempty
      (rightMappingRealization.{u}.obj
          (joinRightMapping (twoObjLeftPoint (Δ[0] : SSet.{u}))
            (twoObjRightPoint (Δ[0] : SSet.{u}))) ⟶
        joinMappingChainMiddle (twoObjLeftPoint (Δ[0] : SSet.{u}))
          (twoObjRightPoint (Δ[0] : SSet.{u}))) := by
  let v : (Δ[0] : SSet.{u}) ⟶
      joinMappingChainMiddle (twoObjLeftPoint (Δ[0] : SSet.{u}))
        (twoObjRightPoint (Δ[0] : SSet.{u})) :=
    SSet.yonedaEquiv.symm
      ((joinMappingChainArrow3 (twoObjLeftPoint (Δ[0] : SSet.{u}))
          (twoObjRightPoint (Δ[0] : SSet.{u}))).app (op ⦋0⦌)
        ((SSet.sd.{u}.map (twoObjLeftMappingVertex (Δ[0] : SSet.{u}) (𝟙 Δ[0]))).app (op ⦋0⦌)
          ((SSet.stdSimplex.sdIso.{u}.inv.app ⦋0⦌).app (op ⦋0⦌) qChainPt.{u})))
  exact ⟨stdSimplex.isTerminalObj₀.from _ ≫ v⟩

end NaturalityObstruction

end

end HigherToposTheory
