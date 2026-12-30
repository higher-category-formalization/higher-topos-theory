module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [SmallCategory C]

/-- The simplex supplied by an original chain and an arbitrary
operator. Its chart uses old arrows while the operator can degenerate it. -/
def chart {n : ℕ} (a : ComposableArrows C n) :
    Δ[n] ⟶ nerve (FreshIdentity C) :=
  SSet.yonedaEquiv.symm (oldChain a)

/-- Restrict the original chain by the exact face operator. -/
theorem chart_face {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k] (a : ComposableArrows C n) :
    stdSimplex.map k ≫ chart a =
      chart ((SimplexCategory.toCat.map k).toFunctor ⋙ a) := by
  rw [chart, SSet.yonedaEquiv_symm_naturality_left, chart]
  exact congrArg (fun x : (nerve (FreshIdentity C)).obj (op ⦋m⦌) ↦ SSet.yonedaEquiv.symm x)
    (oldChain_map_injective a k ((SimplexCategory.mono_iff_injective (f := k)).1 inferInstance)).symm

private structure ChartFactorization {n : ℕ} (a : (nerve (FreshIdentity C)).obj (op ⦋n⦌)) where
  degree : ℕ
  opMap : ⦋n⦌ ⟶ ⦋degree⦌
  epi : Epi opMap
  chain : ComposableArrows C degree
  fac : a = (nerve (FreshIdentity C)).map opMap.op (oldChain chain)

private instance {n : ℕ} (a : (nerve (FreshIdentity C)).obj (op ⦋n⦌)) :
    Subsingleton (ChartFactorization a) := by
  constructor
  rintro ⟨m, f, hf, b, hb⟩ ⟨l, g, hg, c, hc⟩
  let N := nerve (FreshIdentity C)
  let b' := oldChainNonDegenerateEquiv C m b
  let c' := oldChainNonDegenerateEquiv C l c
  obtain rfl : m = l := N.unique_nonDegenerate_dim a f b' hb g c' hc
  obtain hbc : b' = c' := N.unique_nonDegenerate_simplex a f b' hb g c' hc
  obtain rfl : b = c := (oldChainNonDegenerateEquiv C m).injective hbc
  obtain rfl : f = g := N.unique_nonDegenerate_map a f b' hb g c' hc
  rfl

private def chartFactorization {n : ℕ} (a : (nerve (FreshIdentity C)).obj (op ⦋n⦌)) :
    ChartFactorization a := by
  classical
  let N := nerve (FreshIdentity C)
  have ex : Nonempty (ChartFactorization a) := by
    obtain ⟨m, f, hf, b, hb⟩ := N.exists_nonDegenerate a
    let e := oldChainNonDegenerateEquiv C m
    refine ⟨⟨m, f, hf, e.symm b, ?_⟩⟩
    have he : oldChain (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
    rw [he]
    exact hb
  exact Classical.choice ex

variable {Y : SSet.{u}}
  (cell : ∀ {n : ℕ}, ComposableArrows C n → ((Δ[n] : SSet.{u}) ⟶ Y))
  (face : ∀ {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k] (a : ComposableArrows C n),
    stdSimplex.map k ≫ cell a = cell ((SimplexCategory.toCat.map k).toFunctor ⋙ a))

private def descAt {n : ℕ} (a : (nerve (FreshIdentity C)).obj (op ⦋n⦌)) : Y.obj (op ⦋n⦌) :=
  let F := chartFactorization a
  Y.map F.opMap.op (SSet.yonedaEquiv (cell F.chain))

private theorem descAt_of_epi {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) [Epi k] (a : ComposableArrows C n) :
    descAt cell ((nerve (FreshIdentity C)).map k.op (oldChain a)) =
      Y.map k.op (SSet.yonedaEquiv (cell a)) := by
  let b := (nerve (FreshIdentity C)).map k.op (oldChain a)
  have h : chartFactorization b = ⟨n, k, inferInstance, a, rfl⟩ := Subsingleton.elim _ _
  dsimp only [descAt]
  rw [h]

include face in
private theorem descAt_of_fac {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows C n)
    {P : SimplexCategory} (s : ⦋m⦌ ⟶ P) (i : P ⟶ ⦋n⦌) [Epi s] [Mono i] (h : s ≫ i = k) :
    descAt cell ((nerve (FreshIdentity C)).map k.op (oldChain a)) =
      Y.map k.op (SSet.yonedaEquiv (cell a)) := by
  let N := nerve (FreshIdentity C)
  obtain ⟨p⟩ := P
  let b := (SimplexCategory.toCat.map i).toFunctor ⋙ a
  have hi : N.map i.op (oldChain a) = oldChain b :=
    (oldChain_map_injective a i ((SimplexCategory.mono_iff_injective (f := i)).1 inferInstance)).symm
  have hb : Y.map i.op (SSet.yonedaEquiv (cell a)) = SSet.yonedaEquiv (cell b) := by
    rw [SSet.yonedaEquiv_naturality, face i a]
  rw [← h, op_comp, N.map_comp, Y.map_comp]
  change descAt cell (N.map s.op (N.map i.op (oldChain a))) =
    Y.map s.op (Y.map i.op (SSet.yonedaEquiv (cell a)))
  rw [hi, hb, descAt_of_epi]

include face in
private theorem descAt_of_map {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows C n) :
    descAt cell ((nerve (FreshIdentity C)).map k.op (oldChain a)) =
      Y.map k.op (SSet.yonedaEquiv (cell a)) :=
  descAt_of_fac cell face k a (factorThruImage k) (image.ι k) (image.fac k)

/-- A compatible family of maps on the original chains induces the
unique map defined on the entire nerve with fresh identities. -/
def desc : nerve (FreshIdentity C) ⟶ Y where
  app d := ↾fun a ↦ descAt cell (n := d.unop.len) a
  naturality d e k := by
    obtain ⟨n, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    obtain ⟨m, rfl⟩ : ∃ n, e = op ⦋n⦌ := ⟨e.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    apply ConcreteCategory.hom_ext
    intro a
    let F := chartFactorization a
    let : Epi F.opMap := F.epi
    have h := F.fac
    change descAt cell ((nerve (FreshIdentity C)).map k a) = Y.map k (descAt cell a)
    rw [h, descAt_of_epi]
    let N := nerve (FreshIdentity C)
    have hn : N.map k (N.map F.opMap.op (oldChain F.chain)) =
        N.map (k.unop ≫ F.opMap).op (oldChain F.chain) := by rw [op_comp, N.map_comp]; rfl
    have hy : Y.map k (Y.map F.opMap.op (SSet.yonedaEquiv (cell F.chain))) =
        Y.map (k.unop ≫ F.opMap).op (SSet.yonedaEquiv (cell F.chain)) := by rw [op_comp, Y.map_comp]; rfl
    rw [hn, hy, descAt_of_map cell face]

/-- The induced map has exactly the prescribed restriction on each
original chain chart. -/
theorem chart_desc {n : ℕ} (a : ComposableArrows C n) :
    chart a ≫ desc cell face = cell a := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change descAt cell (SSet.yonedaEquiv (chart a)) = SSet.yonedaEquiv (cell a)
  rw [chart, Equiv.apply_symm_apply]
  let N := nerve (FreshIdentity C)
  have h := descAt_of_epi cell (𝟙 ⦋n⦌) a
  rw [op_id, N.map_id, Y.map_id] at h
  exact h

/-- Maps out of the fresh nerve are determined by the original chain
charts. -/
theorem hom_ext {f g : nerve (FreshIdentity C) ⟶ Y}
    (h : ∀ {n : ℕ} (a : ComposableArrows C n), chart a ≫ f = chart a ≫ g) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let N := nerve (FreshIdentity C)
  obtain ⟨n, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
  let F := chartFactorization a
  have hf := congrArg (fun z ↦ z (oldChain F.chain)) (f.naturality F.opMap.op)
  have hg := congrArg (fun z ↦ z (oldChain F.chain)) (g.naturality F.opMap.op)
  have hb := congrArg SSet.yonedaEquiv (h F.chain)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, chart, Equiv.apply_symm_apply] at hb
  change f.app _ a = g.app _ a
  rw [F.fac]
  exact hf.trans ((congrArg (fun z ↦ Y.map F.opMap.op z) hb).trans hg.symm)

end

end HigherToposTheory.FreshIdentity
