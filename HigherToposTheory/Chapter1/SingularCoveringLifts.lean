module

public import HigherToposTheory.Chapter1.SingularKanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Unique singular simplex lifts through covering maps

A continuous map from a standard simplex lifts uniquely through a covering
map after specifying a lift of one point. This supplies the discrete lifting
property for the native singular simplicial set functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet Topology Convexity
open scoped Simplicial
open HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- The realization of the weights of the standard simplex is a convex subset of real coordinate space. -/
theorem convex_standardSimplex_weight_range (n : ℕ) :
    Convex ℝ (Set.range (fun t : StdSimplex ℝ (Fin (n + 1)) =>
      (t.weights : Fin (n + 1) → ℝ))) := by
  rw [StdSimplex.range_toFun_comp_weights]
  refine fun x hx y hy a b ha hb hab => ?_
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
  refine ⟨fun i => ?_, ?_⟩
  · change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab

/-- The native standard simplex is simply connected. -/
theorem standardSimplex_simplyConnected (n : ℕ) :
    SimplyConnectedSpace (StdSimplex ℝ (Fin (n + 1))) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  let : ContractibleSpace (Set.range (fun t : StdSimplex ℝ (Fin (n + 1)) =>
      (t.weights : Fin (n + 1) → ℝ))) :=
    (convex_standardSimplex_weight_range n).contractibleSpace ⟨_, ⟨StdSimplex.single 0, rfl⟩⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The native standard simplex is locally path-connected. -/
theorem standardSimplex_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (StdSimplex ℝ (Fin (n + 1))) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  let : LocallyPathConnectedSpace (Set.range (fun t : StdSimplex ℝ (Fin (n + 1)) =>
      (t.weights : Fin (n + 1) → ℝ))) :=
    (convex_standardSimplex_weight_range n).locallyPathConnectedSpace
  exact e.symm.locallyPathConnectedSpace

/-- A singular simplex, viewed as a continuous map, has a unique lift through
any covering once a single point in its fiber has been chosen. -/
theorem existsUnique_standardSimplex_lift {E X : TopCat.{u}} (q : E ⟶ X)
    (hq : IsCoveringMap q) {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), X))
    (t : StdSimplex ℝ (Fin (n + 1))) (e : E) (he : q e = f t) :
    ∃! g : C(StdSimplex ℝ (Fin (n + 1)), E), g t = e ∧ q ∘ g = f := by
  let : SimplyConnectedSpace (StdSimplex ℝ (Fin (n + 1))) := standardSimplex_simplyConnected n
  let : LocallyPathConnectedSpace (StdSimplex ℝ (Fin (n + 1))) := standardSimplex_locallyPathConnected n
  exact hq.existsUnique_continuousMap_lifts f t e he

/-- The genuine `n`-simplices of the singular simplicial set lift uniquely with
specified value at any point of the standard simplex. -/
theorem existsUnique_singularSimplex_lift {E X : TopCat.{u}} (q : E ⟶ X)
    (hq : IsCoveringMap q) {n : ℕ} (f : (TopCat.toSSet.obj X) _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) (e : E)
    (he : q e = X.toSSetObjEquiv _ f t) :
    ∃! g : (TopCat.toSSet.obj E) _⦋n⦌,
      E.toSSetObjEquiv _ g t = e ∧ (TopCat.toSSet.map q).app _ g = f := by
  obtain ⟨g, hg, hu⟩ := existsUnique_standardSimplex_lift q hq (X.toSSetObjEquiv _ f) t e he
  refine ⟨(E.toSSetObjEquiv _).symm g, ⟨by simpa using hg.1, ?_⟩, ?_⟩
  · apply (X.toSSetObjEquiv _).injective
    ext s
    change q (E.toSSetObjEquiv _ ((E.toSSetObjEquiv _).symm g) s) = _
    rw [Equiv.apply_symm_apply]
    exact congr_fun hg.2 s
  · intro g' hg'
    apply (E.toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply hu
    refine ⟨hg'.1, ?_⟩
    funext s
    change q (E.toSSetObjEquiv _ g' s) = X.toSSetObjEquiv _ f s
    rw [← hg'.2]
    rfl

/-- A surjective covering induces a degreewise surjection on the actual singular sets. -/
theorem singularMap_surjective_of_covering {E X : TopCat.{u}} (q : E ⟶ X)
    (hq : IsCoveringMap q) (hs : Function.Surjective q) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((TopCat.toSSet.map q).app n) := by
  rcases n with ⟨⟨n⟩⟩
  intro f
  let t : StdSimplex ℝ (Fin (n + 1)) := StdSimplex.single 0
  obtain ⟨e, he⟩ := hs (X.toSSetObjEquiv _ f t)
  obtain ⟨g, hg, -⟩ := existsUnique_singularSimplex_lift q hq f t e he
  exact ⟨g, hg.2⟩

/-- The singular functor maps every covering map to a Kan fibration. The
omitted face's opposite vertex lies in every retained face, so a lift of the
bottom simplex through that vertex must agree with the given lift on each face. -/
theorem singularMap_fibration_of_covering {E T : TopCat.{u}} (q : E ⟶ T)
    (hq : IsCoveringMap q) : Fibration (TopCat.toSSet.map q) := by
  rw [fibration_iff]
  intro A B k hk
  simp only [J, MorphismProperty.iSup_iff] at hk
  obtain ⟨n, ⟨i⟩⟩ := hk
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨g₀, hg₀⟩ := (SSet.KanComplex.iff.1 (singularSet_kanComplex E)) (n := n) (i := i)
    (fun j hj => horn.ι i j hj ≫ t) (horn.IsCompatible.of_hom t)
  let a := SSet.yonedaEquiv g₀
  let c := SSet.yonedaEquiv b
  let v : StdSimplex ℝ (Fin (n + 2)) := StdSimplex.single i
  have hface (j : Fin (n + 2)) (hj : j ≠ i) :
      (TopCat.toSSet.map q).app _ ((TopCat.toSSet.obj E).δ j a) =
        (TopCat.toSSet.obj T).δ j c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, hg₀ j hj,
      Category.assoc, sq.w, ← Category.assoc, horn.ι_ι,
      stdSimplex.yonedaEquiv_δ_comp]
  have he : q (E.toSSetObjEquiv _ a v) = T.toSSetObjEquiv _ c v := by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj.symm
    let z : StdSimplex ℝ (Fin (n + 1)) := StdSimplex.single r
    have hz : z.map j.succAbove = v := by rw [StdSimplex.map_single, hr]
    have hh := congrArg (fun w => T.toSSetObjEquiv _ w z) (hface j hj)
    change q (E.toSSetObjEquiv _ ((TopCat.toSSet.obj E).δ j a) z) =
      T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ j c) z at hh
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply, hz] at hh
    exact hh
  obtain ⟨g, hg, -⟩ := existsUnique_singularSimplex_lift q hq c v
    (E.toSSetObjEquiv _ a v) he
  have hfaces (j : Fin (n + 2)) (hj : j ≠ i) :
      (TopCat.toSSet.obj E).δ j g = (TopCat.toSSet.obj E).δ j a := by
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj.symm
    let z : StdSimplex ℝ (Fin (n + 1)) := StdSimplex.single r
    have hz : z.map j.succAbove = v := by rw [StdSimplex.map_single, hr]
    let G := E.toSSetObjEquiv _ ((TopCat.toSSet.obj E).δ j g)
    let F := E.toSSetObjEquiv _ ((TopCat.toSSet.obj E).δ j a)
    have hG : (TopCat.toSSet.map q).app _ ((TopCat.toSSet.obj E).δ j g) =
        (TopCat.toSSet.obj T).δ j c := by
      rw [← hg.2]
      exact ConcreteCategory.congr_hom ((TopCat.toSSet.map q).naturality _) g
    have hcomp : q ∘ G = q ∘ F := by
      funext s
      change T.toSSetObjEquiv _ ((TopCat.toSSet.map q).app _
        ((TopCat.toSSet.obj E).δ j g)) s = T.toSSetObjEquiv _
        ((TopCat.toSSet.map q).app _ ((TopCat.toSSet.obj E).δ j a)) s
      rw [hG, hface j hj]
    have hz' : G z = F z := by
      dsimp only [G, F]
      rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply, hz]
      exact hg.1
    apply (E.toSSetObjEquiv _).injective
    exact DFunLike.ext' (hq.eq_of_comp_eq G.continuous F.continuous hcomp z hz')
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm g, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hfaces j hj,
      ← stdSimplex.yonedaEquiv_δ_comp, hg₀ j hj]
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hg.2]

end HigherToposTheory
