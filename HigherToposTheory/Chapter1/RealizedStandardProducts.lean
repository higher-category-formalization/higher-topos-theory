/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Source for the standard-simplex coordinate computation:
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/Realization/Basic.lean#L64-L72
Changes: use the representing leg directly, add the finite compactness proof,
the ordered support presentation and the general two-factor comparison.
-/
module

public import HigherToposTheory.Chapter1.MonotoneCoupling
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Realizing products of two standard simplices

For the geometric enrichment in [HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
we need to tensor the weak equivalences detected by realization (p. 19).
We prove the standard-simplex case of the product comparison. Its two
coordinates are exactly the marginals of a distribution with chain support.
Enumerating this support gives a common face of all nondegenerate
representatives of a point, including representatives with zero weights.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial Convexity Opposite
open Limits (isColimitOfPreserves)
open CartesianMonoidalCategory (prodComparison fst snd)

universe u

namespace HigherToposTheory
noncomputable section

variable {X Y : SSet.{u}} {p q d r : ℕ}

/-- The image of a barycentric vector under the realization of a simplex. -/
def realizationPoint (x : X _⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))) : |X| :=
  toTop.map (SSet.yonedaEquiv.symm x) (⦋d⦌.toTopHomeo.symm w)

theorem realizationPoint_naturality (f : X ⟶ Y) (x : X _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) :
    toTop.map f (realizationPoint x w) = realizationPoint (f.app _ x) w := by
  rw [realizationPoint, ← toTop.map_comp_apply, SSet.yonedaEquiv_symm_comp]
  rfl

theorem realizationPoint_map (θ : ⦋r⦌ ⟶ ⦋d⦌) (x : X _⦋d⦌)
    (w : StdSimplex ℝ (Fin (r + 1))) :
    realizationPoint (X.map θ.op x) w = realizationPoint x (w.map θ.toOrderHom) := by
  rw [realizationPoint, ← SSet.yonedaEquiv_symm_naturality_left, toTop.map_comp_apply,
    ← SimplexCategory.toTopHomeo_symm_naturality_apply]
  rfl

theorem realizationPoint_stdSimplex (x : (Δ[p] : SSet.{u}) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) :
    ⦋p⦌.toTopHomeo (realizationPoint x w) = w.map (stdSimplex.objEquiv x).toOrderHom := by
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply, realizationPoint, ← SSet.yonedaEquiv_map θ,
    Equiv.symm_apply_apply, SimplexCategory.toTopHomeo_naturality_apply,
    Homeomorph.apply_symm_apply]
  rfl

theorem exists_realizationPoint (z : |X|) :
    ∃ (d : ℕ) (x : X _⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))), realizationPoint x w = z := by
  obtain ⟨j, y, h⟩ := Limits.Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat) (denseAtUliftYoneda X)) z
  dsimp at y h
  rw [Category.id_comp] at h
  refine ⟨j.left.len, SSet.yonedaEquiv j.hom, j.left.toTopHomeo y, ?_⟩
  suffices ∀ (m : ℕ) (f : Δ[m] ⟶ X) (a : |(Δ[m] : SSet.{u})|),
      realizationPoint (SSet.yonedaEquiv f) (⦋m⦌.toTopHomeo a) = toTop.map f a from
    (this j.left.len j.hom y).trans h
  intro m f a
  rw [realizationPoint, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply]

theorem exists_nonDegenerate_realizationPoint (z : |X|) :
    ∃ (s : X.N) (w : StdSimplex ℝ (Fin (s.dim + 1))), realizationPoint s.simplex w = z := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  obtain ⟨m, θ, _, ⟨y, hy⟩, rfl⟩ := X.exists_nonDegenerate x
  exact ⟨SSet.N.mk y hy, w.map θ.toOrderHom, (realizationPoint_map θ y w).symm⟩

/-- A finite simplicial set has a compact geometric realization. -/
theorem compactSpace_realization (X : SSet.{u}) [X.Finite] : CompactSpace |X| := by
  let f : (Σ s : X.N, StdSimplex ℝ (Fin (s.dim + 1))) → |X| :=
    fun a ↦ realizationPoint a.1.simplex a.2
  have hf : Continuous f := continuous_sigma fun s ↦
    (toTop.map (SSet.yonedaEquiv.symm s.simplex)).hom.continuous.comp
      ⦋s.dim⦌.toTopHomeo.symm.continuous
  apply Function.Surjective.compactSpace hf
  intro z
  obtain ⟨s, w, h⟩ := exists_nonDegenerate_realizationPoint z
  exact ⟨⟨s, w⟩, h⟩

open MonotoneCoupling

/-- Coordinates of the actual comparison, before and after standard-simplex charts. -/
theorem prodComparison_realizationPoint (x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) :
    let y := prodComparison toTop Δ[p] Δ[q] (realizationPoint x w)
    (⦋p⦌.toTopHomeo y.1, ⦋q⦌.toTopHomeo y.2) =
      (w.map (stdSimplex.objEquiv x.1).toOrderHom, w.map (stdSimplex.objEquiv x.2).toOrderHom) := by
  change (⦋p⦌.toTopHomeo (toTop.map (fst _ _) (realizationPoint x w)),
    ⦋q⦌.toTopHomeo (toTop.map (snd _ _) (realizationPoint x w))) = _
  rw [realizationPoint_naturality, realizationPoint_naturality,
    realizationPoint_stdSimplex, realizationPoint_stdSimplex]
  rfl

private theorem supportPresentation (z : StdSimplex ℝ (Fin (p + 1) × Fin (q + 1)))
    (hz : IsChain (· < ·) (z.weights.support : Set (Fin (p + 1) × Fin (q + 1)))) :
    ∃ (r : ℕ) (c : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌) (w : StdSimplex ℝ (Fin (r + 1))),
      w.map (prodStdSimplex.objEquiv c) = z ∧
      ∀ i, prodStdSimplex.objEquiv c i ∈ z.weights.support := by
  let A := (z.weights.support : Set (Fin (p + 1) × Fin (q + 1)))
  let : LinearOrder A := hz.linearOrder
  let : Fintype A := Fintype.ofFinite _
  have hA : Nonempty A := z.support_weights_nonempty.to_subtype
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A))
  let e := Fintype.orderIsoFinOfCardEq A hr
  let a : Fin (r + 1) →o Fin (p + 1) × Fin (q + 1) :=
    ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.monotone h⟩
  have ha : z ∈ Set.range (StdSimplex.map a) := by
    refine (StdSimplex.mem_range_map_iff a z).2 fun x hx ↦ ?_
    by_contra h
    exact hx ⟨e.symm ⟨x, Finsupp.mem_support_iff.mpr h⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨w, hw⟩ := ha
  exact ⟨r, prodStdSimplex.objEquiv.symm a, w, hw, fun i ↦ (e i).property⟩

/-- A presentation on the support is a face of every nondegenerate presentation
with the same joint distribution. -/
private theorem supportPresentation_eq
    (c : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌) (v : StdSimplex ℝ (Fin (r + 1)))
    (s : (Δ[p] ⊗ Δ[q] : SSet.{u}).N) (w : StdSimplex ℝ (Fin (s.dim + 1)))
    (h : v.map (prodStdSimplex.objEquiv c) = w.map (prodStdSimplex.objEquiv s.simplex))
    (hc : ∀ i, prodStdSimplex.objEquiv c i ∈
      (w.map (prodStdSimplex.objEquiv s.simplex)).weights.support) :
    realizationPoint c v = realizationPoint s.simplex w := by
  let f := prodStdSimplex.objEquiv s.simplex
  have hf : StrictMono f := f.monotone.strictMono_of_injective
    ((prodStdSimplex.nonDegenerate_iff_injective_objEquiv _).1 s.nonDegenerate)
  have lift : ∀ i, ∃ j, f j = prodStdSimplex.objEquiv c i := by
    intro i
    by_contra h'
    exact (Finsupp.mem_support_iff.mp (hc i))
      ((StdSimplex.mem_range_map_iff f (w.map f)).1 ⟨w, rfl⟩ _ h')
  choose k hk using lift
  let θ : ⦋r⦌ ⟶ ⦋s.dim⦌ := SimplexCategory.Hom.mk ⟨k, fun i j hij ↦ by
    apply hf.le_iff_le.mp
    rw [hk, hk]
    exact (prodStdSimplex.objEquiv c).monotone hij⟩
  have he : c = (Δ[p] ⊗ Δ[q]).map θ.op s.simplex := by
    apply prodStdSimplex.objEquiv.injective
    exact OrderHom.ext _ _ (funext fun i ↦ (hk i).symm)
  have hw : v.map θ.toOrderHom = w := by
    have hmap : (v.map θ.toOrderHom).map f = w.map f := by
      rw [StdSimplex.map_map, show (fun i ↦ f (θ.toOrderHom i)) = prodStdSimplex.objEquiv c from
        funext hk]
      exact h
    exact StdSimplex.ext
      (Finsupp.mapDomain_injective hf.injective (congrArg StdSimplex.weights hmap))
  rw [he, realizationPoint_map, hw]

private theorem uniquePreimage (y : |(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|) :
    ∃! z, prodComparison toTop (Δ[p] : SSet.{u}) Δ[q] z = y := by
  let a := ⦋p⦌.toTopHomeo y.1
  let b := ⦋q⦌.toTopHomeo y.2
  obtain ⟨r, c, v, he, hc⟩ := supportPresentation.{u} _ (coupling_chain a b)
  refine ⟨realizationPoint c v, ?_, ?_⟩
  · have h₁ := congrArg (StdSimplex.map Prod.fst) he
    have h₂ := congrArg (StdSimplex.map Prod.snd) he
    rw [StdSimplex.map_map, coupling_fst] at h₁
    rw [StdSimplex.map_map, coupling_snd] at h₂
    have e := prodComparison_realizationPoint c v
    exact Prod.ext (⦋p⦌.toTopHomeo.injective ((Prod.mk.inj e).1.trans h₁))
      (⦋q⦌.toTopHomeo.injective ((Prod.mk.inj e).2.trans h₂))
  · intro z hz
    obtain ⟨s, w, rfl⟩ := exists_nonDegenerate_realizationPoint z
    have e := prodComparison_realizationPoint s.simplex w
    dsimp only at e
    rw [hz] at e
    have h : w.map (prodStdSimplex.objEquiv s.simplex) = coupling a b := by
      rw [map_eq_coupling]
      exact congrArg₂ coupling (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm
    exact (supportPresentation_eq c v s w (he.trans h.symm) (h.symm ▸ hc)).symm

/-- Realization preserves the product of any two standard simplices. -/
theorem isIso_prodComparison_stdSimplex (p q : ℕ) :
    IsIso (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  have : CompactSpace |(Δ[p] ⊗ Δ[q] : SSet.{u})| := compactSpace_realization _
  have ht (n : ℕ) : T2Space |(Δ[n] : SSet.{u})| := by
    have : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    exact ⦋n⦌.toTopHomeo.symm.t2Space
  have : T2Space ↥(toTop.obj (Δ[p] : SSet.{u}) ⊗ toTop.obj Δ[q] : TopCat.{u}) :=
    inferInstanceAs (T2Space (|(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|))
  refine TopCat.isIso_of_bijective_of_isClosedMap _ ?_ (TopCat.Hom.hom _).continuous.isClosedMap
  exact ⟨fun x y h ↦ (uniquePreimage _).unique rfl h.symm,
    fun y ↦ (uniquePreimage y).exists⟩

/-- The product homeomorphism, with the usual product topology on the target. -/
def realizedStandardProductHomeo (p q : ℕ) :
    |(Δ[p] ⊗ Δ[q] : SSet.{u})| ≃ₜ (|(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|) :=
  haveI := isIso_prodComparison_stdSimplex.{u} p q
  TopCat.homeoOfIso (asIso (prodComparison toTop Δ[p] Δ[q]))

theorem realizedStandardProductHomeo_apply (z : |(Δ[p] ⊗ Δ[q] : SSet.{u})|) :
    realizedStandardProductHomeo p q z = (toTop.map (fst _ _) z, toTop.map (snd _ _) z) :=
  by rfl

end
end HigherToposTheory
