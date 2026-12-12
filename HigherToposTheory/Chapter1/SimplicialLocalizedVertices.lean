/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: Joël Riou, The Tau Ceti contributors

Sources for the weight calculation:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean#L21-L39
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Geometry/Convex/ConvexSpace/ContractibleSpaceStdSimplex.lean#L37-L60
Changes: use both moving endpoints on a finite simplex, transport through the
realization homeomorphism and contract cubes relative to their common boundary.
-/
module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Maps from standard simplices in the geometric localization

For the ordinary action underlying [HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
compute maps from the image of the point in the simplicial presentation of H
([HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)).
The same calculation works with any standard simplex. The point formula
uses the actual Yoneda map of each vertex.

Compare [TauCeti's weakEquivalence_of_stdSimplex](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/WeakEquivalence.lean#L93-L99).
Here the straight-line homotopy fixes the chosen basepoint on every face of the cube.
-/

public section

open CategoryTheory SSet Simplicial Convexity
open scoped Topology unitInterval

universe u v w

namespace HigherToposTheory
noncomputable section

private def segment {M : Type} (t : I) (x y : StdSimplex ℝ M) : StdSimplex ℝ M :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) x y

private theorem segment_continuous {M : Type} [Finite M] :
    Continuous (fun p : I × StdSimplex ℝ M × StdSimplex ℝ M ↦ segment p.1 p.2.1 p.2.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  simp only [Function.comp_apply, segment, StdSimplex.weights_convexCombPair, unitInterval.coe_symm_eq,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

private theorem groups_of_contraction {X : Type u} [TopologicalSpace X]
    (h : C(I × X × X, X)) (h₀ : ∀ a b, h (0, a, b) = a) (h₁ : ∀ a b, h (1, a, b) = b)
    (fixed : ∀ t a, h (t, a, a) = a) (x : X) (n : ℕ) :
    Subsingleton (π_ (n + 1) X x) := by
  constructor
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  apply Quotient.sound
  exact ⟨{
    toFun := fun t ↦ h (t.1, a t.2, b t.2)
    continuous_toFun := h.continuous.comp
      (continuous_fst.prodMk ((a.val.continuous.comp continuous_snd).prodMk
        (b.val.continuous.comp continuous_snd)))
    map_zero_left := fun t ↦ h₀ (a t) (b t)
    map_one_left := fun t ↦ h₁ (a t) (b t)
    prop' := by
      intro t s hs
      change h (t, a s, b s) = a s
      rw [GenLoop.boundary a s hs, GenLoop.boundary b s hs, fixed] }⟩

private theorem realizedSimplexGroups {X : Type u} [TopologicalSpace X] {M : Type} [Finite M]
    (e : X ≃ₜ StdSimplex ℝ M) (x : X) (n : ℕ) :
    Subsingleton (π_ (n + 1) X x) := by
  have c : Continuous (fun t : I × X × X ↦ (t.1, e t.2.1, e t.2.2)) := by fun_prop
  have c' := (segment_continuous (M := M)).comp c
  let h : C(I × X × X, X) :=
    ⟨fun t ↦ e.symm (segment t.1 (e t.2.1) (e t.2.2)), e.symm.continuous.comp c'⟩
  apply groups_of_contraction h _ _ _ x n <;> intros <;> simp [h, segment]

/-- Every simplicial map between standard simplices realizes to a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_stdSimplex {m n : SimplexCategory}
    (f : stdSimplex.{u}.obj m ⟶ stdSimplex.obj n) : simplicialGeometricWeakEquivalences f := by
  constructor
  · have : PathConnectedSpace |stdSimplex.{u}.obj m| := m.toTopHomeo.symm.pathConnectedSpace
    have : PathConnectedSpace |stdSimplex.{u}.obj n| := n.toTopHomeo.symm.pathConnectedSpace
    exact Function.bijective_of_subsingleton' (zerothHomotopyMap (toTop.map f).hom)
  · intro x k
    have := realizedSimplexGroups m.toTopHomeo x k
    have := realizedSimplexGroups n.toTopHomeo ((toTop.map f) x) k
    exact Function.bijective_of_subsingleton' (homotopyGroupMap (toTop.map f).hom x k)

variable {D : Type v} [Category.{w} D] (L : SSet.{u} ⥤ D)
  [L.IsLocalization simplicialGeometricWeakEquivalences]
  {X Y : SSet.{u}} (m : SimplexCategory)

private def firstVertex (m : SimplexCategory) : (stdSimplex.{u}.obj m) _⦋0⦌ :=
  ULift.up (SimplexCategory.const _ _ 0)

private theorem localized_into_stdSimplex {n : SimplexCategory}
    (f g : X ⟶ stdSimplex.obj n) : L.map f = L.map g := by
  let r : stdSimplex.{u}.obj n ⟶ stdSimplex.obj n := SSet.const (firstVertex n)
  have : IsIso (L.map r) := Localization.inverts L simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_stdSimplex r)
  rw [← cancel_mono (L.map r), ← L.map_comp, ← L.map_comp]
  simp only [r, SSet.comp_const]

private theorem localized_edge {x y : X _⦋0⦌} (e : X.Edge x y) :
    L.map (SSet.const (X := stdSimplex.obj m) x) =
      L.map (SSet.const (X := stdSimplex.obj m) y) := by
  let p : stdSimplex.{u}.obj m ⟶ Δ[0] := SSet.const (firstVertex ⦋0⦌)
  have h := localized_into_stdSimplex L (p ≫ stdSimplex.δ 1) (p ≫ stdSimplex.δ 0)
  have a := congrArg (· ≫ L.map (SSet.yonedaEquiv.symm e.edge)) h
  rwa [← L.map_comp, ← L.map_comp, Category.assoc, Category.assoc,
    Edge.δ_one_yonedaEquiv_symm e, Edge.δ_zero_yonedaEquiv_symm e,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const] at a

private def localizedComponent (X : SSet.{u}) :
    π₀ X → (L.obj (stdSimplex.obj m) ⟶ L.obj X) :=
  π₀.lift (fun x ↦ L.map (SSet.const x)) (fun _ _ e ↦ localized_edge L m e)

private theorem localizedComponent_injective (X : SSet.{u}) :
    Function.Injective (localizedComponent L m X) := by
  intro a b
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  intro h
  change L.map (SSet.const (X := stdSimplex.obj m) x) = L.map (SSet.const y) at h
  have e := AreEqualizedByLocalization.mk simplicialGeometricWeakEquivalences _ _ L h
  have q := e.map_eq_of_isInvertedBy π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
  have r := CategoryTheory.congr_fun q (π₀.mk (firstVertex m))
  change mapπ₀ (SSet.const x) (π₀.mk (firstVertex m)) =
      mapπ₀ (SSet.const y) (π₀.mk (firstVertex m)) at r
  simpa using r

private theorem localizedComponent_naturality (f : X ⟶ Y) (a : π₀ X) :
    localizedComponent L m Y (mapπ₀ f a) = localizedComponent L m X a ≫ L.map f := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  exact (congrArg L.map (SSet.const_comp (X := stdSimplex.obj m) x f).symm).trans
    (L.map_comp _ _)

private theorem localizedComponent_surjective (X : SSet.{u}) :
    Function.Surjective (localizedComponent L m X) := by
  intro g
  let P : StructuredArrow (L.obj (stdSimplex.obj m)) L → Prop :=
    fun a ↦ ∃ c : π₀ a.right, localizedComponent L m a.right c = a.hom
  refine Localization.induction_structuredArrow L simplicialGeometricWeakEquivalences P
    ?_ ?_ ?_ (StructuredArrow.mk g)
  · refine ⟨π₀.mk (firstVertex m), ?_⟩
    exact (localized_into_stdSimplex L (SSet.const (firstVertex m)) (𝟙 _)).trans (L.map_id _)
  · intro A B f h ⟨a, ha⟩
    change localizedComponent L m A a = h at ha
    exact ⟨mapπ₀ f a, (localizedComponent_naturality L m f a).trans
      (congrArg (· ≫ L.map f) ha)⟩
  · intro A B f hf h ⟨b, hb⟩
    change localizedComponent L m B b = h at hb
    have i := simplicialGeometricWeakEquivalences_invertedBy_components _ hf
    obtain ⟨a, ha⟩ := ((isIso_iff_bijective (π₀Functor.map f)).1 i).surjective b
    change mapπ₀ f a = b at ha
    refine ⟨a, ?_⟩
    symm
    apply ((Localization.isoOfHom L simplicialGeometricWeakEquivalences f hf).comp_inv_eq).2
    exact hb.symm.trans ((congrArg (localizedComponent L m B) ha.symm).trans
      (localizedComponent_naturality L m f a))

/-- Maps from any localized standard simplex are the simplicial components of X. -/
def localizedSimplexEquiv (X : SSet.{u}) :
    π₀ X ≃ (L.obj (stdSimplex.obj m) ⟶ L.obj X) :=
  Equiv.ofBijective _ ⟨localizedComponent_injective L m X, localizedComponent_surjective L m X⟩

/-- A represented component gives the localized constant simplex on that vertex. -/
theorem localizedSimplexEquiv_mk (x : X _⦋0⦌) :
    localizedSimplexEquiv L m X (π₀.mk x) = L.map (SSet.const x) := by
  exact π₀.lift_mk (fun v : X _⦋0⦌ ↦ L.map (SSet.const (X := stdSimplex.obj m) v))
    (fun _ _ e ↦ localized_edge L m e) x

/-- The ordinary point formula uses the actual Yoneda map of the vertex. -/
theorem localizedSimplexEquiv_vertex (x : X _⦋0⦌) :
    localizedSimplexEquiv L ⦋0⦌ X (π₀.mk x) = L.map (SSet.yonedaEquiv.symm x) := by
  rw [localizedSimplexEquiv_mk, SSet.yonedaEquiv_symm_zero]

/-- Postcomposition is exactly the given map on components. -/
theorem localizedSimplexEquiv_naturality (f : X ⟶ Y) (a : π₀ X) :
    localizedSimplexEquiv L m Y (mapπ₀ f a) = localizedSimplexEquiv L m X a ≫ L.map f :=
  localizedComponent_naturality L m f a

/-- Precomposition along any simplex operator leaves the represented component unchanged. -/
theorem localizedSimplexEquiv_precomp {n : SimplexCategory}
    (f : stdSimplex.{u}.obj n ⟶ stdSimplex.obj m) (a : π₀ X) :
    L.map f ≫ localizedSimplexEquiv L m X a = localizedSimplexEquiv L n X a := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  rw [localizedSimplexEquiv_mk, localizedSimplexEquiv_mk, ← L.map_comp, SSet.comp_const]

/-- Localization sends a simplex to the component of any one of its vertices. -/
theorem localizedSimplexEquiv_map (f : stdSimplex.obj m ⟶ X) (v : (stdSimplex.obj m) _⦋0⦌) :
    localizedSimplexEquiv L m X (π₀.mk (f.app _ v)) = L.map f := by
  rw [localizedSimplexEquiv_mk, ← SSet.const_comp v f, L.map_comp,
    localized_into_stdSimplex L _ (𝟙 _), L.map_id, Category.id_comp]

end
end HigherToposTheory
