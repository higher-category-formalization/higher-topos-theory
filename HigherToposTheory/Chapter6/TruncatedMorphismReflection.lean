module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.FiberwiseLocalization
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Truncated morphisms form a reflective subcategory of the arrow ∞-category

[HTT Lemma 6.5.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685),
April 9, 2017, printed p. 667.

> Let `𝒳` be a presentable ∞-category and let `−2 ≤ n < ∞`. Let `𝒞` be the full subcategory of
> `Fun(Δ¹, 𝒳)` spanned by the `n`-truncated morphisms. Then `𝒞` is a strongly reflective
> subcategory of `Fun(Δ¹, 𝒳)`.

The printed proof has two halves. The first applies Lemma 6.5.2.4 to the restriction functor
`Fun(Δ¹, 𝒳) ⟶ Fun({1}, 𝒳)` and concludes that `𝒞` is a reflective subcategory. The second
deduces accessibility of `𝒞` from Lemma 6.5.2.5. This file formalizes the first half.

* `truncatedMorphismProperty k X`: the full subcategory of `Fun(Δ¹, X) = (ihom Δ[1]).obj X`
  spanned by the `k`-truncated morphisms of `X`.
* `isTruncatedMorphism_iff_isTruncatedObject_strictFiber`: a vertex of the strict fiber
  `Fun(Δ¹, X) ×_X {d}` of target evaluation is a `k`-truncated object of that fiber exactly when
  its image in `Fun(Δ¹, X)` is a `k`-truncated morphism of `X`. The fiber is the fat
  overcategory `X^{/d}` (`arrowTargetFiberIsoFatOvercategory`), and this is Remark 5.5.6.10.
* `isReflectiveSubcategory_truncatedMorphismProperty`: if target evaluation is a Cartesian
  fibration (that is, `X` has pullbacks, `isCartesianFibration_arrowTarget_iff_cospanLimits`)
  and, for every vertex `d`, the `k`-truncated objects form a reflective subcategory of the
  fiber `X^{/d}`, then the `k`-truncated morphisms form a reflective subcategory of `Fun(Δ¹, X)`.
  This is the printed application of Lemma 6.5.2.4. The closure of `k`-truncated morphisms under
  sources of Cartesian edges is Remark 5.5.6.12: Cartesian edges of target evaluation are
  pullback squares (`isCartesianEdge_arrowTarget_iff_isLimitDiagram`).
* `isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable`: the printed reflectivity
  conclusion for a presentable `X`. Two printed results that the Book has not formalized yet are
  explicit hypotheses with their exact statements: `X` has pullbacks (HTT Corollary 5.5.2.4) and
  the existence of the truncation reflector `τ≤k` on every presentable ∞-category (the left
  adjoint asserted by HTT Proposition 5.5.6.18). The fibers `X^{/d}` are presentable by
  Proposition 5.5.3.10 (`IsPresentableQuasicategory.fixedTargetArrowFiber`).
* `isReflectiveSubcategory_truncatedMorphismProperty_neg_two`: for `k = -2` no fiberwise input is
  needed. The `(-2)`-truncated objects of `X^{/d}` are its final objects, and the identity of `d`
  is one, so the equivalences form a reflective subcategory of `Fun(Δ¹, X)` whenever `X` has
  pullbacks.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- The full subcategory of `Fun(Δ¹, X) = (ihom Δ[1]).obj X` spanned by the `k`-truncated
morphisms of `X` (the subcategory `𝒞` of [HTT Lemma 6.5.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685)). -/
@[expose] def truncatedMorphismProperty (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj X).HomotopyCategory :=
  fun v ↦ IsTruncatedMorphism k (arrowVertexEdge (SSet.HomotopyCategory.objEquiv v))

theorem truncatedMorphismProperty_mk {k : ℤ} {X : SSet.{u}} [X.Quasicategory]
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    truncatedMorphismProperty k X (SSet.HomotopyCategory.mk v) ↔
      IsTruncatedMorphism k (arrowVertexEdge v) :=
  Iff.rfl

/-- A vertex of the strict target fiber is the strict-fiber lift of its image. -/
theorem strictFiberVertex_fst_self {C D : SSet.{u}} (p : C ⟶ D) {d : D _⦋0⦌}
    (x : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hx : p.app (op ⦋0⦌) ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) x) = d) :
    strictFiberVertex p ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) x) hx = x := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [strictFiberVertex, Equiv.symm_apply_apply, pullback.lift_fst, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict fiber of target evaluation at `w`'s target sees `w` as a `k`-truncated object
exactly when `w` is a `k`-truncated morphism (HTT Remark 5.5.6.10, through the isomorphism of the
fiber with the fat overcategory). -/
theorem isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex {X : SSet.{u}}
    [X.Quasicategory] (k : ℤ) {d : X _⦋0⦌} (w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌)
    (hw : (arrowEndpoint X 1).app (op ⦋0⦌) w = d) :
    IsTruncatedMorphism k (arrowVertexEdge w) ↔
      IsTruncatedObject k (strictFiberVertex (arrowEndpoint X 1) w hw) := by
  subst hw
  let p := arrowEndpoint X 1
  let dw := p.app (op ⦋0⦌) w
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory k (arrowVertexEdge w)]
  have : (simplicialOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (fatOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : (pullback p (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory dw)
  have hcmpEq : SSet.categoricalEquivalences
      (fatOvercategoryComparison (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ X)) :=
    categoricalEquivalences_fatOvercategoryComparison _
  have hIsoEq : SSet.categoricalEquivalences (arrowTargetFiberIsoFatOvercategory dw).hom :=
    SSet.categoricalEquivalences.of_isIso _
  have hA := isTruncatedObject_iff_of_categoricalEquivalence (k := k) hcmpEq
    (overcategoryVertex (arrowVertexEdge w))
  have hB := isTruncatedObject_iff_of_categoricalEquivalence (k := k) hIsoEq
    (strictFiberVertex p w rfl)
  have hVtx := fatOvercategoryComparison_overcategoryVertex (v := w) (d := dw) rfl
  have hEqEdge : SSet.Edge.mk (arrowVertexEdge w).edge (arrowVertexEdge w).src_eq
      ((arrowVertexEdge w).tgt_eq.trans rfl) = arrowVertexEdge w := SSet.Edge.ext rfl
  rw [hEqEdge] at hVtx
  rw [hVtx] at hA
  exact hA.symm.trans hB

/-- **HTT Remark 5.5.6.10 on the strict target fiber.** A vertex `x` of the strict fiber
`Fun(Δ¹, X) ×_X {d}` of target evaluation is a `k`-truncated object of the fiber if and only if
its image in `Fun(Δ¹, X)` is a `k`-truncated morphism of `X`. -/
theorem isTruncatedMorphism_iff_isTruncatedObject_strictFiber {X : SSet.{u}} [X.Quasicategory]
    (k : ℤ) {d : X _⦋0⦌}
    (x : (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) :
    IsTruncatedMorphism k
        (arrowVertexEdge ((pullback.fst (arrowEndpoint X 1) (SSet.const d)).app (op ⦋0⦌) x)) ↔
      IsTruncatedObject k x := by
  have hx : (arrowEndpoint X 1).app (op ⦋0⦌)
      ((pullback.fst (arrowEndpoint X 1) (SSet.const d)).app (op ⦋0⦌) x) = d := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := arrowEndpoint X 1)
        (g := (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X))) (op ⦋0⦌)) x
    simpa using h
  have h := isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex k _ hx
  rwa [strictFiberVertex_fst_self] at h

/-- **HTT Lemma 6.5.2.6, reflectivity** (the printed application of Lemma 6.5.2.4 to
`Fun(Δ¹, X) ⟶ Fun({1}, X)`). Let `X` be an ∞-category whose target evaluation
`Fun(Δ¹, X) ⟶ X` is a Cartesian fibration (equivalently, `X` has pullbacks), and suppose that for
every object `d` the `k`-truncated objects of the fiber `X^{/d} = Fun(Δ¹, X) ×_X {d}` form a
reflective subcategory. Then the `k`-truncated morphisms form a reflective subcategory of
`Fun(Δ¹, X)`. -/
theorem isReflectiveSubcategory_truncatedMorphismProperty {X : SSet.{u}} [X.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1)) (k : ℤ)
    (hfib : ∀ d : X _⦋0⦌, IsReflectiveSubcategory
      (truncatedObjectProperty k
        (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)))) :
    IsReflectiveSubcategory (truncatedMorphismProperty k X) := by
  refine hX.isReflectiveSubcategory_of_strictFiber (truncatedMorphismProperty k X) ?_ ?_
  · intro e he h1
    exact IsLimitDiagram.isTruncatedMorphism_of_pullback
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 he) h1
  · intro d
    convert hfib d using 1
    funext x
    induction x using SSet.HomotopyCategory.rec with
    | mk x =>
      exact propext (isTruncatedMorphism_iff_isTruncatedObject_strictFiber k x)

/-- **HTT Corollary 5.5.2.4, pullback part**, as a named input: a presentable ∞-category has
pullbacks, so its target evaluation `Fun(Δ¹, X) ⟶ X` is a Cartesian fibration
(`isCartesianFibration_arrowTarget_iff_cospanLimits`). -/
@[expose] def PresentableHasPullbacks : Prop :=
  ∀ (X : SSet.{v}) [X.Quasicategory], IsPresentableQuasicategory.{u, v} X →
    IsCartesianFibration (arrowEndpoint X 1)

/-- **HTT Proposition 5.5.6.18, existence of the left adjoint**, as a named input: for every
presentable ∞-category `C` and every `k ≥ -2`, the inclusion `τ≤k C ⊆ C` has a left adjoint. -/
@[expose] def PresentableTruncationReflective : Prop :=
  ∀ (C : SSet.{v}) [C.Quasicategory], IsPresentableQuasicategory.{u, v} C →
    ∀ k : ℤ, -2 ≤ k → IsReflectiveSubcategory (truncatedObjectProperty k C)

/-- **HTT Lemma 6.5.2.6, reflectivity, for a presentable ∞-category.** Let `X` be presentable and
`-2 ≤ k`. Granting the pullbacks of HTT Corollary 5.5.2.4 and the truncation reflectors of HTT
Proposition 5.5.6.18, the full subcategory of `Fun(Δ¹, X)` spanned by the `k`-truncated morphisms
is reflective. -/
theorem isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable
    (hPB : PresentableHasPullbacks.{u, v}) (hτ : PresentableTruncationReflective.{u, v})
    {X : SSet.{v}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, v} X)
    {k : ℤ} (hk : -2 ≤ k) :
    IsReflectiveSubcategory (truncatedMorphismProperty k X) := by
  refine isReflectiveSubcategory_truncatedMorphismProperty (hPB X hX) k fun d ↦ ?_
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let : (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (SSet.const d))
  exact hτ _ (hX.fixedTargetArrowFiber (SSet.const d)) k hk

/-! ### The case `k = -2`: equivalences -/

/-- The constant arrow `id_d` at a vertex `d`, as a vertex of `Fun(Δ¹, X)`. -/
@[expose] def constArrowVertex {X : SSet.{u}} (d : X _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry
    (SSet.const d : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ X))

theorem arrowEndpoint_constArrowVertex {X : SSet.{u}} (d : X _⦋0⦌) (i : Fin 2) :
    (arrowEndpoint X i).app (op ⦋0⦌) (constArrowVertex d) = d := by
  rw [constArrowVertex, ← SSet.yonedaEquiv_comp, curry_arrowEndpoint, SSet.comp_const,
    SSet.yonedaEquiv_const]

private theorem isIso_homMk_of_edge_eq_id {X : SSet.{u}} (d : X _⦋0⦌) {a b : X _⦋0⦌}
    (e : SSet.Edge a b) (h : e.edge = (SSet.Edge.id d).edge) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have ha : a = d := by rw [← e.src_eq, h, (SSet.Edge.id d).src_eq]
  have hb : b = d := by rw [← e.tgt_eq, h, (SSet.Edge.id d).tgt_eq]
  subst ha; subst hb
  rw [show e = SSet.Edge.id _ from SSet.Edge.ext h, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- The constant arrow at `d` is an equivalence. -/
theorem isTruncatedMorphism_neg_two_constArrowVertex {X : SSet.{u}} [X.Quasicategory]
    (d : X _⦋0⦌) : IsTruncatedMorphism (-2) (arrowVertexEdge (constArrowVertex d)) := by
  rw [isTruncatedMorphism_neg_two_iff_isIso]
  apply isIso_homMk_of_edge_eq_id d
  have hσ : SSet.yonedaEquiv (SSet.const d : (Δ[1] : SSet.{u}) ⟶ X) = (SSet.Edge.id d).edge := by
    change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op d = X.map (SimplexCategory.σ 0).op d
    have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [hMap]
  refine Eq.trans ?_ hσ
  change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (constArrowVertex d))) = _
  rw [constArrowVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, SSet.comp_const]

/-- **HTT Lemma 6.5.2.6, reflectivity, for `n = -2`.** If `X` has pullbacks (target evaluation
is a Cartesian fibration), the equivalences of `X` form a reflective subcategory of `Fun(Δ¹, X)`.
No fiberwise input is needed: the `(-2)`-truncated objects of `X^{/d}` are its final objects,
and the constant arrow at `d` is one. -/
theorem isReflectiveSubcategory_truncatedMorphismProperty_neg_two {X : SSet.{u}}
    [X.Quasicategory] (hX : IsCartesianFibration (arrowEndpoint X 1)) :
    IsReflectiveSubcategory (truncatedMorphismProperty (-2) X) := by
  refine isReflectiveSubcategory_truncatedMorphismProperty hX (-2) fun d ↦ ?_
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let : (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (SSet.const d))
  have hEq : truncatedObjectProperty (-2)
      (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)) =
      hFinal (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)) := by
    funext x
    exact propext (isTruncatedObject_neg_two_iff_isHFinal _)
  rw [hEq]
  apply isReflectiveSubcategory_hFinal_of_exists_isHFinal
  refine ⟨strictFiberVertex (arrowEndpoint X 1) (constArrowVertex d)
    (arrowEndpoint_constArrowVertex d 1), ?_⟩
  rw [← isTruncatedObject_neg_two_iff_isHFinal,
    ← isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex]
  exact isTruncatedMorphism_neg_two_constArrowVertex d

end

end HigherToposTheory
