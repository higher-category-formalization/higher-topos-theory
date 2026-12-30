module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.CompactSubobjectStability
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Monomorphisms are relatively compact

Let `X` be a presentable ∞-category in which small colimits are universal. This module treats
[HTT Remark 6.4.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660) (April 9, 2017,
printed p. 642): there is a regular cardinal `κ` such that every monomorphism of `X` is relatively
`κ`-compact, and then condition (5) of Theorem 6.4.1.5 for `n = 1` asks for a subobject classifier.

## Main results

- `forall_monomorphism_isRelativelyKappaCompact_iff`: in every ∞-category, all monomorphisms are
  relatively `κ`-compact if and only if the `κ`-compact objects are stable under subobjects.
- `exists_forall_regular_monomorphism_isRelativelyKappaCompact`: there is a regular cardinal `κ₀`
  such that every monomorphism is relatively `κ`-compact for every regular `κ ≥ κ₀`. The remark
  asserts this for one `κ`. Condition (5) concerns all sufficiently large regular cardinals, so it
  needs the version for all large `κ`.
- `forall_monomorphism_isRelativelyKappaCompact_of_le`: if `X` is `κ`-accessible and every
  monomorphism is relatively `κ`-compact, then `κ₀ = κ` has this property.
- `isClassifyingObject_truncatedRelativelyCompactArrows_iff`: if every monomorphism is relatively
  `κ`-compact, an object classifies the relatively `κ`-compact `(-1)`-truncated morphisms if and
  only if it is a subobject classifier.
- `satisfiesTruncatedClassifierCriterion_one_iff`: a presentable `X` satisfies condition (5) of
  Theorem 6.4.1.5 for `n = 1` if and only if small colimits in `X` are universal, `X` is equivalent
  to a `1`-category, and `X` has a subobject classifier.

The last sentence of the remark says that these conditions characterize the topoi among the
presentable categories. It follows from the last item and the equivalence (3) ⇔ (5) of Theorem
6.4.1.5 for `n = 1`, which is not formalized. For ordinary categories the sentence is proved in
`HigherToposTheory.Chapter6.OrdinaryToposClassifier`, directly from Giraud's axioms.

## Proof

Fix a small set of generators of `X`, so that every object is a small colimit of generators. Up to
equivalence the generators have only a small set of subobjects. Let `κ₀` be a regular bound for the
compactness ranks of these subobjects, and let `τ ≥ κ₀` be regular. A `τ`-compact object is a
retract of the colimit of a `τ`-small diagram of generators
(`exists_retract_of_smallSubcomplexColimit`). Since colimits are universal, a subobject of it is a
retract of a `τ`-small colimit of subobjects of generators. Hence the subobject is `τ`-compact.

Lemma 6.4.3.5 (`exists_regularCardinal_accessible_stable_subobjects_finiteLimits`) gives one such
`τ`, chosen sharply above a rank of accessibility. Stability under subobjects alone does not need
this choice.

## Conventions

Presentability is `IsPresentableQuasicategoryAtSuccessor`, as in Lemma 6.4.3.5: all `u`-small
colimits exist, and `X` is accessible in the compact-generation form of Proposition 5.4.2.2(3)
(`IsKappaAccessibleQuasicategory`). It follows from `IsPresentableQuasicategory`
(`IsPresentableQuasicategory.atSuccessor`), which uses the same form of accessibility. Definition
5.4.2.1 is phrased with `Ind_κ` instead, and the comparison of the two is not formalized.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Cardinal Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Relative compactness of monomorphisms and stability under subobjects -/

section Stability

variable {X : SSet.{u}}

private theorem uncurry_horizontalArrowDiagram_eq (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    uncurry (horizontalArrowDiagram P) = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ P := by
  rw [← cancel_epi (β_ (Δ[1] : SSet.{u}) Δ[1]).hom, uncurry_horizontalArrowDiagram,
    SymmetricCategory.symmetry_assoc]

/-- The target of the horizontal diagram of a square is the right side of the square. -/
private theorem arrowVertexEquiv_horizontalArrowDiagram_one
    (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram P)) =
      leftCylinderEndpoint 1 Δ[1] ≫ P := by
  rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq, ← Category.assoc]
  rfl

/-- The source of the horizontal diagram of a square is the left side of the square. -/
private theorem arrowVertexEquiv_horizontalArrowDiagram_zero
    (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horizontalArrowDiagram P)) =
      leftCylinderEndpoint 0 Δ[1] ≫ P := by
  rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq, ← Category.assoc]
  rfl

variable [X.Quasicategory] {κ : Cardinal.{v}}

/-- Being a monomorphism depends only on the underlying edge. -/
private theorem isMonomorphism_mk'_iff {a b : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X) (m : Edge a b)
    (h : SSet.yonedaEquiv f = m.edge) :
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f)) ↔ IsMonomorphism m := by
  obtain ⟨e, rfl, rfl⟩ := m
  subst h
  rfl

/-- The square with two parallel sides equal to `f` and two degenerate sides is a pullback. -/
private theorem isPullbackSquare_snd_comp (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) := by
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry (fst _ _ ≫ f)
  have h : horizontalArrowDiagram (snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) =
      SSet.const (SSet.yonedaEquiv w) := by
    have h₁ : horizontalArrowDiagram (snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ w := by
      apply uncurry_injective
      rw [uncurry_horizontalArrowDiagram_eq, uncurry_natural_left, uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      simp
    rw [h₁, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})),
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← isCartesianEdge_horizontalArrowDiagram_iff, h]
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  exact isPCartesianEdge_const _ _

/-- In a pullback square whose right side is a monomorphism, the left side is one too. -/
private theorem leftSide_mem_monomorphismArrows {P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hP : IsPullbackSquare P) (h : leftCylinderEndpoint 1 Δ[1] ≫ P ∈ monomorphismArrows X) :
    leftCylinderEndpoint 0 Δ[1] ≫ P ∈ monomorphismArrows X := by
  rw [← arrowVertexEquiv_horizontalArrowDiagram_one] at h
  rw [← arrowVertexEquiv_horizontalArrowDiagram_zero]
  refine isPullbackStableArrowClass_monomorphismArrows X _ ?_ h
  rwa [← isCartesianEdge_arrowTarget_iff_isLimitDiagram, isCartesianEdge_horizontalArrowDiagram_iff]

/-- A relatively `κ`-compact morphism with `κ`-compact target has a `κ`-compact source. This is
the test of relative compactness on the identity base change. -/
theorem IsRelativelyKappaCompact.isKappaCompactObject_source {a b : X _⦋0⦌} {f : Edge a b}
    (hf : IsRelativelyKappaCompact.{u, v, w} κ (SSet.yonedaEquiv.symm f.edge))
    (hb : IsKappaCompactObject.{u, v, w} κ b) : IsKappaCompactObject.{u, v, w} κ a := by
  have hvert (i : Fin 2) : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv
        (stdSimplex.δ i.rev ≫ SSet.yonedaEquiv.symm f.edge) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    fin_cases i <;> rfl
  have h₀ : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    rw [hvert]
    exact (congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm).trans (Equiv.apply_symm_apply _ _)
  have h₁ : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
    rw [hvert]
    exact (congrArg SSet.yonedaEquiv f.δ_zero_yonedaEquiv_symm).trans (Equiv.apply_symm_apply _ _)
  have h := hf (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (by rw [← Category.assoc]; exact Category.id_comp _) (isPullbackSquare_snd_comp _)
  exact h₀ ▸ h (h₁.symm ▸ hb)

/-- **All monomorphisms are relatively `κ`-compact if and only if the `κ`-compact objects are
stable under subobjects.** -/
theorem forall_monomorphism_isRelativelyKappaCompact_iff :
    (∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u, v, w} κ f) ↔
      ∀ {a b : X _⦋0⦌} (m : Edge a b), IsMonomorphism m →
        IsKappaCompactObject.{u, v, w} κ b → IsKappaCompactObject.{u, v, w} κ a := by
  constructor
  · intro h a b m hm hb
    refine (h (SSet.yonedaEquiv.symm m.edge) ?_).isKappaCompactObject_source hb
    exact (isMonomorphism_mk'_iff _ m (Equiv.apply_symm_apply _ _)).2 hm
  · intro h f hf P hPf hP hcomp
    have hl := leftSide_mem_monomorphismArrows hP (hPf ▸ hf)
    let g : (Δ[1] : SSet.{u}) ⟶ X := leftCylinderEndpoint 0 Δ[1] ≫ P
    have key (i : Fin 2) : SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ g) =
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ P).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      change P.app _ _ = P.app _ _
      congr 1
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; fin_cases i <;> rfl)
    let m : Edge ((SSet.ι₀ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.ι₁ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
      Edge.mk (SSet.yonedaEquiv g) ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (key 0))
        ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (key 1))
    exact h m ((isMonomorphism_mk'_iff g m rfl).1 hl) hcomp

end Stability

/-! ### Relatively compact truncated morphisms and their classifying objects -/

section Classifiers

variable {X : SSet.{u}} [X.Quasicategory]

/-- The class of `k`-truncated relatively `κ`-compact morphisms of `X`, whose classifying objects
appear in condition (5) of HTT Theorem 6.4.1.5 (with `k = n - 2`). -/
def truncatedRelativelyCompactArrows (X : SSet.{u}) [X.Quasicategory] (k : ℤ)
    (κ : Cardinal.{v}) : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv f)) ∧
    IsRelativelyKappaCompact.{u, v, w} κ f }

/-- If every monomorphism is relatively `κ`-compact, then the class of relatively `κ`-compact
`(-1)`-truncated morphisms is the class of all monomorphisms. -/
theorem truncatedRelativelyCompactArrows_neg_one_eq {κ : Cardinal.{v}}
    (hκ : ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u, v, w} κ f) :
    truncatedRelativelyCompactArrows.{u, v, w} X (-1) κ = monomorphismArrows X :=
  Set.ext fun f ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hκ f h⟩⟩

/-- If every monomorphism is relatively `κ`-compact, then an object classifies the relatively
`κ`-compact `(-1)`-truncated morphisms if and only if it is a subobject classifier. -/
theorem isClassifyingObject_truncatedRelativelyCompactArrows_iff {κ : Cardinal.{v}}
    (hκ : ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u, v, w} κ f) (y : X _⦋0⦌) :
    IsClassifyingObject (truncatedRelativelyCompactArrows.{u, v, w} X (-1) κ) y ↔
      IsSubobjectClassifier y := by
  rw [truncatedRelativelyCompactArrows_neg_one_eq hκ, IsSubobjectClassifier]

end Classifiers

/-- **HTT Theorem 6.4.1.5, condition (5).** Small colimits in `X` are universal, `X` is equivalent
to an `n`-category, and for all sufficiently large regular cardinals `κ` some object of `X`
classifies the `(n - 2)`-truncated relatively `κ`-compact morphisms of `X`. The size bounds refer
to the universe `u` for `X` in `SSet.{u + 1}`. -/
def SatisfiesTruncatedClassifierCriterion (n : ℕ) (X : SSet.{u + 1}) [X.Quasicategory] : Prop :=
  HasSmallUniversalColimits.{u + 1, u} X ∧
    (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
    ∃ κ₀ : Cardinal.{u}, ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject
        (truncatedRelativelyCompactArrows.{u + 1, u, u} X ((n : ℤ) - 2) κ) y

/-! ### Remark 6.4.1.8 -/

section Presentable

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- A presentable quasicategory in the sense of `IsPresentableQuasicategory` is presentable in the
sense used here. The former notion includes that `X` is locally small. -/
theorem IsPresentableQuasicategory.atSuccessor {X : SSet.{u + 1}}
    (h : IsPresentableQuasicategory.{u, u + 1} X) :
    IsPresentableQuasicategoryAtSuccessor.{u} X :=
  ⟨h.2, h.1.2⟩

/-- Suppose that every object of `X` is a small colimit of values of `f : B ⟶ X`, that small
colimits in `X` are universal, and that every subobject of every value of `f` is `τ`-compact. Then
the `τ`-compact objects of `X` are stable under subobjects. In contrast to
`IsKappaCompactObject.of_monomorphism`, the regular cardinal `τ` is not required to be sharply
above a rank of accessibility. -/
theorem IsKappaCompactObject.of_monomorphism_of_smallColimits {B : SSet.{u + 1}}
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) {τ : Cardinal.{u}} (f : B ⟶ X)
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (d : K ⟶ B)
      (c : simplicialRightCone K ⟶ X), simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧
        IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x))
    (hSubGen : ∀ (b : B _⦋0⦌) (w : X _⦋0⦌) (m : Edge w (f.app (op ⦋0⦌) b)),
      IsMonomorphism m → IsKappaCompactObject.{u + 1, u, u} τ w)
    {a b : X _⦋0⦌} (m : Edge a b) (hm : IsMonomorphism m)
    (hb : IsKappaCompactObject.{u + 1, u, u} τ b) : IsKappaCompactObject.{u + 1, u, u} τ a := by
  -- Write `b` as a retract of a `τ`-small colimit of values of `f`.
  obtain ⟨K, _, d, c, hcd, hc, ⟨e⟩⟩ := hGen b
  obtain ⟨A, cA, hA, hAbase, hAcol, ⟨R⟩⟩ :=
    exists_retract_of_smallSubcomplexColimit hColim hb.1.isRegular c hc hb e
  have : FunctorToTypes.Small.{u} (A : SSet.{u + 1}) := fun n ↦
    small_of_injective (β := K.obj n) (f := fun s : A.obj n ↦ s.val) Subtype.val_injective
  refine IsKappaCompactObject.of_monomorphism_of_retract_colimit hColim hUniv
    hb.1 hA cA hAcol (fun l w m' hm' ↦ ?_) m hm R
  have hl : (simplicialRightConeDiagram.app (A : SSet.{u + 1}) ≫ cA).app (op ⦋0⦌) l =
      f.app (op ⦋0⦌) (d.app (op ⦋0⦌) l.val) := by
    rw [hAbase, hcd]
    rfl
  revert m' hm'
  rw [hl]
  exact hSubGen _ w

/-- Let `X` be a presentable ∞-category in which small colimits are universal. There is a regular
cardinal `κ₀` such that for every regular cardinal `κ ≥ κ₀` the `κ`-compact objects of `X` are
stable under subobjects. HTT Lemma 6.4.3.5 states this for one `κ`. -/
theorem exists_forall_regular_isKappaCompactObject_of_monomorphism
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧ ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∀ {a b : X _⦋0⦌} (m : Edge a b), IsMonomorphism m →
        IsKappaCompactObject.{u + 1, u, u} κ b → IsKappaCompactObject.{u + 1, u, u} κ a := by
  obtain ⟨hColim, ρ, hAcc⟩ := hPres
  obtain ⟨-, B, _, hSmallB, f, -, -, hGen⟩ := id hAcc
  have : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
  -- Bound the compactness ranks of the subobjects of the generators.
  choose J rep _ hrep using fun b : B _⦋0⦌ ↦ small_subobjectIsoClasses hAcc (f.app (op ⦋0⦌) b)
  choose r _ _ hr using fun p : Σ b : B _⦋0⦌, J b ↦ hAcc.exists_compact_rank (rep p.1 p.2)
  let μ : Cardinal.{u} := max ℵ₀ (⨆ p : Σ b : B _⦋0⦌, J b, r p)
  refine ⟨Order.succ μ, Cardinal.isRegular_succ (le_max_left _ _), fun κ hκ hμκ a b m hm hb ↦ ?_⟩
  refine IsKappaCompactObject.of_monomorphism_of_smallColimits hColim hUniv f
    (fun x ↦ ?_) (fun b w m hm ↦ ?_) m hm hb
  · obtain ⟨K, hK, -, d, c, h⟩ := hGen x
    exact ⟨K, hK, d, c, h⟩
  · obtain ⟨j, ⟨e⟩⟩ := hrep b w m hm
    have hle : r ⟨b, j⟩ ≤ κ := (le_ciSup Cardinal.bddAbove_of_small _).trans
      ((le_max_right _ _).trans ((Order.le_succ _).trans hμκ))
    exact ((hr ⟨b, j⟩).of_le hκ hle).of_iso e.symm

/-- **HTT Remark 6.4.1.8.** Let `X` be a presentable ∞-category in which small colimits are
universal. There is a regular cardinal `κ₀` such that for every regular cardinal `κ ≥ κ₀` every
monomorphism of `X` is relatively `κ`-compact. -/
theorem exists_forall_regular_monomorphism_isRelativelyKappaCompact
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧ ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u + 1, u, u} κ f := by
  obtain ⟨κ₀, h₀, h⟩ := exists_forall_regular_isKappaCompactObject_of_monomorphism hPres hUniv
  exact ⟨κ₀, h₀, fun κ hκ hle ↦ forall_monomorphism_isRelativelyKappaCompact_iff.2 (h κ hκ hle)⟩

/-- **HTT Remark 6.4.1.8**, with `κ` above a given cardinal `μ`. -/
theorem exists_regularCardinal_gt_monomorphism_isRelativelyKappaCompact
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) (μ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ μ < κ ∧
      ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u + 1, u, u} κ f := by
  obtain ⟨κ₀, h₀, h⟩ := exists_forall_regular_monomorphism_isRelativelyKappaCompact hPres hUniv
  have hreg : (Order.succ (max κ₀ μ)).IsRegular :=
    Cardinal.isRegular_succ (h₀.aleph0_le.trans (le_max_left _ _))
  exact ⟨_, hreg, (le_max_right _ _).trans_lt (Order.lt_succ _),
    h _ hreg ((le_max_left _ _).trans (Order.le_succ _))⟩

/-- Let `X` have universal small colimits and be `κ`-accessible, with every monomorphism relatively
`κ`-compact. Then every monomorphism is relatively `κ'`-compact for every regular `κ' ≥ κ`. So `κ`
itself can serve as the bound `κ₀` of
`exists_forall_regular_monomorphism_isRelativelyKappaCompact`. -/
theorem forall_monomorphism_isRelativelyKappaCompact_of_le
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) {κ κ' : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (h : ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u + 1, u, u} κ f)
    (hκ' : κ'.IsRegular) (hle : κ ≤ κ') :
    ∀ f ∈ monomorphismArrows X, IsRelativelyKappaCompact.{u + 1, u, u} κ' f := by
  obtain ⟨-, B, _, -, f, -, hComp, hGen⟩ := hAcc
  refine forall_monomorphism_isRelativelyKappaCompact_iff.2 fun m hm hb ↦
    IsKappaCompactObject.of_monomorphism_of_smallColimits hColim hUniv f (fun x ↦ ?_)
      (fun b w m hm ↦ ?_) m hm hb
  · obtain ⟨K, hK, -, d, c, h⟩ := hGen x
    exact ⟨K, hK, d, c, h⟩
  · exact (forall_monomorphism_isRelativelyKappaCompact_iff.1 h m hm (hComp b)).of_le hκ' hle

/-- For all sufficiently large regular cardinals `κ`, the objects that classify the relatively
`κ`-compact `(-1)`-truncated morphisms of `X` are exactly the subobject classifiers of `X`. -/
theorem exists_forall_regular_isClassifyingObject_iff_isSubobjectClassifier
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧ ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ → ∀ y : X _⦋0⦌,
      IsClassifyingObject (truncatedRelativelyCompactArrows.{u + 1, u, u} X (-1) κ) y ↔
        IsSubobjectClassifier y := by
  obtain ⟨κ₀, h₀, h⟩ := exists_forall_regular_monomorphism_isRelativelyKappaCompact hPres hUniv
  exact ⟨κ₀, h₀, fun κ hκ hle ↦
    isClassifyingObject_truncatedRelativelyCompactArrows_iff (h κ hκ hle)⟩

/-- **HTT Remark 6.4.1.8 and condition (5) of Theorem 6.4.1.5 for `n = 1`.** A presentable
∞-category `X` satisfies condition (5) for `n = 1` if and only if small colimits in `X` are
universal, `X` is equivalent to a `1`-category, and `X` has a subobject classifier. -/
theorem satisfiesTruncatedClassifierCriterion_one_iff
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X) :
    SatisfiesTruncatedClassifierCriterion 1 X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
          IsNCategory 1 D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
        ∃ y : X _⦋0⦌, IsSubobjectClassifier y := by
  refine and_congr_right fun hUniv ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨κ₀, h₀, h⟩ :=
    exists_forall_regular_isClassifyingObject_iff_isSubobjectClassifier hPres hUniv
  constructor
  · rintro ⟨κ₁, h₁⟩
    have hreg : (Order.succ (max κ₀ κ₁)).IsRegular :=
      Cardinal.isRegular_succ (h₀.aleph0_le.trans (le_max_left _ _))
    obtain ⟨y, hy⟩ := h₁ _ hreg ((le_max_right _ _).trans (Order.le_succ _))
    exact ⟨y, (h _ hreg ((le_max_left _ _).trans (Order.le_succ _)) y).1 hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨κ₀, fun κ hκ hle ↦ ⟨y, (h κ hκ hle y).2 hy⟩⟩

end Presentable

end

end HigherToposTheory
