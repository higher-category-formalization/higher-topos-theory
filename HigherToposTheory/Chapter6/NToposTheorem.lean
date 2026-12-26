module

public import HigherToposTheory.Chapter6.NToposCharacterization
public import HigherToposTheory.Chapter6.NToposGiraudShift
public import HigherToposTheory.Chapter6.NToposRemarks
public import HigherToposTheory.Chapter6.TruncatedClassifierCriterion
public import HigherToposTheory.Chapter6.TruncatedLocalityTransport
public import HigherToposTheory.Chapter6.ZeroToposTheorem

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Characterization of `n`-topoi (HTT Theorem 6.4.1.5)

[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)
(April 9, 2017, printed p. 640). Let `𝒳` be a presentable `∞`-category and let `0 ≤ n < ∞`.
The following six conditions are equivalent:

1. There exist a small `n`-category `C` which admits finite limits, a Grothendieck topology `J`
   on `C`, and a categorical equivalence `𝒳 → Shv≤n−1(C, J)`.
2. There exist an `∞`-topos `𝒴` and a categorical equivalence `𝒳 → τ≤n−1 𝒴`.
3. `𝒳` is an `n`-topos.
4. Small colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and the class of
   `(n − 2)`-truncated morphisms in `𝒳` is local (HTT Definition 6.1.3.8).
5. Small colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and for all
   sufficiently large regular cardinals `κ`, there exists an object of `𝒳` classifying the
   `(n − 2)`-truncated relatively `κ`-compact morphisms in `𝒳`
   (`SatisfiesTruncatedClassifierCriterion`).
6. `𝒳` satisfies the `n`-categorical Giraud axioms (`SatisfiesNToposGiraudAxioms`):
   (i) `𝒳` is equivalent to a presentable `n`-category;
   (ii) small colimits in `𝒳` are universal;
   (iii) if `n > 0`, coproducts in `𝒳` are disjoint;
   (iv) every `n`-efficient groupoid object of `𝒳` is effective.

## Main results

* `SatisfiesNToposGiraudAxioms`: condition (6) of HTT Theorem 6.4.1.5 in its exact printed form
  (in particular, disjointness of coproducts is asked only when `n > 0`).
* `isEffectiveGroupoid_of_equivalent_zeroCategory`: in an `∞`-category admitting small colimits
  and equivalent to a `0`-category, every simplicial object (hence every groupoid object) is
  effective (HTT §6.4.2, p. 642).
* `htt6415_four_imp_six_zero`: **(4) ⇒ (6)** at `n = 0`.
* `htt6415_four_imp_six_all`: **(4) ⇒ (6)** for every `0 ≤ n < ∞`.
* `htt6415_six_imp_one_all`: **(6) ⇒ (1)** for every `0 ≤ n < ∞` (using HTT Theorem 6.4.2.1 at
  `n = 0` and HTT Proposition 6.4.3.6 for `n ≥ 1`).
* `htt6415_tfae`: **HTT Theorem 6.4.1.5**, the full six-way equivalence
  `(1) ⇔ (2) ⇔ (3) ⇔ (4) ⇔ (5) ⇔ (6)` for every presentable `∞`-category `𝒳` and every `n : ℕ`.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **HTT Theorem 6.4.1.5, condition (6)** (the `n`-categorical Giraud axioms). Let `X` be an
`∞`-category and `0 ≤ n < ∞`. Then `X` satisfies the `n`-categorical Giraud axioms if:
* (i) `X` is equivalent to a presentable `n`-category;
* (ii) small colimits in `X` are universal;
* (iii) if `n > 0`, coproducts in `X` are disjoint;
* (iv) every `n`-efficient groupoid object of `X` is effective. -/
def SatisfiesNToposGiraudAxioms (n : ℕ) (X : SSet.{u + 1}) [X.Quasicategory] : Prop :=
  (∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : D ⟶ X),
    IsPresentableQuasicategory.{u, u + 1} D ∧ IsNCategory (n : ℤ) D ∧
      SimplicialMap.IsCategoricalEquivalence f) ∧
    HasSmallUniversalColimits.{u + 1, u} X ∧
    (0 < n → DisjointCoproductPullback.HasDisjointCoproducts X) ∧
    ∀ U : SimplicialObjectIn X, IsNEfficientGroupoid n U → IsEffectiveGroupoid U

/-! ### Invariance helpers for `n = 0` -/

/-- A categorical equivalence preserves and reflects Čech nerves. -/
private theorem isCechNerve_comp_iff_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve (V ≫ e) ↔ IsCechNerve V := by
  rw [isCechNerve_iff, isCechNerve_iff, augmentationPullbackSquare_comp]
  have hforget : AugmentedSimplicialObjectIn.forget (V ≫ e) = V.forget ≫ e := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
      Category.assoc]
  rw [hforget]
  simp only [IsGroupoidObject, SimplicialObjectRestriction.faceSquareDiagram_comp,
    isLimitDiagram_comp_iff_of_categoricalEquivalences he]

/-- Every simplicial object in the nerve of a partial order is constant. -/
private theorem simplicialObjectIn_nerve_eq_const {P : Type u} [PartialOrder P]
    (U : SimplicialObjectIn (nerve P)) :
    let v₀ : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ (op (AsSmall.up.obj ⦋0⦌)))
    U = SSet.const (U.app (op ⦋0⦌) v₀) := by
  intro v₀
  apply nerve_poset_hom_ext
  intro k
  apply nerveEquiv.injective
  change posetNerveEval U k = posetNerveEval U v₀
  let y := (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) k
  let m : SimplexCategory := AsSmall.down.obj (y.obj 0).unop
  let f₁ : y.obj 0 ⟶ op (AsSmall.up.obj ⦋0⦌) :=
    (AsSmall.up.map (SimplexCategory.const ⦋0⦌ m 0)).op
  let f₂ : op (AsSmall.up.obj ⦋0⦌) ⟶ y.obj 0 :=
    (AsSmall.up.map (SimplexCategory.const m ⦋0⦌ 0)).op
  let e₁ : (Δ[1] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₁) ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  let e₂ : (Δ[1] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₂) ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  have hyk : (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌) y = k := by
    change ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom).app (op ⦋0⦌) k = k
    rw [Iso.inv_hom_id]
    rfl
  have hle_of_edge (e : (Δ[1] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op) :
      posetNerveEval U (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
        posetNerveEval U (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have h := leOfHom (CategoryTheory.nerve.homEquiv (Edge.mk (SSet.yonedaEquiv (e ≫ U))
      (edge_δ_one (e ≫ U)) (edge_δ_zero (e ≫ U))))
    exact h
  have h1 := hle_of_edge e₁
  have h2 := hle_of_edge e₂
  have he₁0 : e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = k := by
    change (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      ((SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₁)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = k
    rw [← hyk]
    congr 1
    apply ComposableArrows.ext₀
    rfl
  have he₁1 : e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₀ := by
    change (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      ((SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₁)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) = v₀
    congr 1
  have he₂0 : e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ := by
    change (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      ((SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₂)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = v₀
    congr 1
  have he₂1 : e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = k := by
    change (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      ((SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₂)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) = k
    rw [← hyk]
    congr 1
    apply ComposableArrows.ext₀
    rfl
  rw [he₁0, he₁1] at h1
  rw [he₂0, he₂1] at h2
  exact le_antisymm h1 h2

/-- **HTT §6.4.2 (p. 642): effectiveness of groupoids in a `0`-category.** Let `X` be an
`∞`-category admitting `u`-small colimits and equivalent to a `0`-category. Then every simplicial
object `U` of `X` (in particular every groupoid object) is an effective groupoid. -/
theorem isEffectiveGroupoid_of_equivalent_zeroCategory {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    (h0 : ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory (0 : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (U : SimplicialObjectIn X) : IsEffectiveGroupoid U := by
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op.{u, u + 1}
  obtain ⟨D, f, hD0, hf⟩ := h0
  let : D.Quasicategory := hD0.quasicategory
  obtain ⟨P, _, ⟨eDP⟩⟩ := hD0.exists_iso_nerve_partialOrder
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  let h : X ⟶ nerve P := g ≫ eDP.hom
  have hh : categoricalEquivalences h :=
    categoricalEquivalences.comp_mem _ _ hg (categoricalEquivalences.of_isIso eDP.hom)
  obtain ⟨q, hq, hqCol⟩ := hColim U
  let V := (augmentedSimplicialObjectConeEquiv X).symm q
  have hqV : augmentedSimplicialObjectConeEquiv X V = q := Equiv.apply_symm_apply _ _
  have hV : IsGeometricRealization U V := by
    refine ⟨?_, hqV.symm ▸ hqCol⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hqV]
    exact hq
  refine ⟨V, hV, ?_⟩
  rw [← isCechNerve_comp_iff_of_categoricalEquivalences hh V]
  let W : AugmentedSimplicialObjectIn (nerve P) := V ≫ h
  let v₀ : (simplexCategoryNerve.{u + 1}).op _⦋0⦌ :=
    (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op (AsSmall.up.obj ⦋0⦌)))
  let x₀ : (nerve P) _⦋0⦌ := W.forget.app (op ⦋0⦌) v₀
  have hWforget : W.forget = SSet.const x₀ := simplicialObjectIn_nerve_eq_const W.forget
  let c : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ nerve P :=
    augmentedSimplicialObjectConeEquiv (nerve P) W
  have hcEq : c = q ≫ h := by
    dsimp only [c, W]
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
      ← augmentedSimplicialObjectConeEquiv_apply, hqV]
  have hcCol : IsColimitDiagram c := by
    rw [hcEq]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hh q).2 hqCol
  have hLUB : IsLUB
      (Set.range (posetNerveEval
        (simplicialJoinInl (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫ c)))
      (rightConeApex c) := (isColimitDiagram_nerve_iff c).1 hcCol
  have hcL : simplicialJoinInl (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫ c =
      SSet.const x₀ := by
    rw [augmentedSimplicialObjectConeEquiv_inl, hWforget]
  have hRange : Set.range (posetNerveEval
      (simplicialJoinInl (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫ c)) =
      {nerveEquiv x₀} := by
    rw [hcL]
    ext p
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hp ↦ ⟨v₀, hp.symm⟩⟩
  rw [hRange] at hLUB
  have hApex : rightConeApex c = nerveEquiv x₀ := hLUB.unique isLUB_singleton
  have hcR : simplicialJoinInr (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫ c =
      SSet.const x₀ := by
    apply nerve_poset_hom_ext
    intro z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    exact nerveEquiv.injective hApex
  have hcConst : c = SSet.const x₀ :=
    nerve_poset_join_hom_ext (hcL.trans (SSet.comp_const _ x₀).symm)
      (hcR.trans (SSet.comp_const _ x₀).symm)
  have hWConst : W = SSet.const x₀ := by
    have h1 : simplicialObjectAugmentationIso.hom ≫ W = SSet.const x₀ :=
      (augmentedSimplicialObjectConeEquiv_apply W).symm.trans hcConst
    calc
      W = simplicialObjectAugmentationIso.inv ≫ simplicialObjectAugmentationIso.hom ≫ W := by
        rw [Iso.inv_hom_id_assoc]
      _ = simplicialObjectAugmentationIso.inv ≫ SSet.const x₀ := by rw [h1]
      _ = SSet.const x₀ := SSet.comp_const _ x₀
  rw [show V ≫ h = W from rfl, hWConst]
  exact isCechNerve_const x₀

/-- Universal small colimits transport backward along any categorical equivalence into a
quasicategory admitting small colimits. -/
private theorem hasSmallUniversalColimits_of_categoricalEquivalences
    {D X : SSet.{u + 1}} [D.Quasicategory] [X.Quasicategory] {f : D ⟶ X}
    (hf : categoricalEquivalences f)
    (hColX : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    (hUnivX : HasSmallUniversalColimits.{u + 1, u} X) :
    HasSmallUniversalColimits.{u + 1, u} D := by
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  have hAdj : IsQuasicategoryLeftAdjoint g f :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg)
  have hff : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1
  have hLex : IsLeftExact g := LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences hg
  exact hAdj.hasUniversalColimits_smallShapes_of_leftExact hff hLex
    (hasSmallColimitsOfSize_iff_exists_isInfinityColimit.1
      (hasSmallColimitsOfSize_iff_admitsSmallColimits.2 hColX))
    hUnivX

/-! ### Closing (4) ⇒ (6) and (6) ⇒ (1) at all `0 ≤ n < ∞` -/

/-- **HTT Theorem 6.4.1.5, (4) ⇒ (6) at `n = 0`.** For a presentable `∞`-category `X` equivalent
to a `0`-category with universal small colimits, `X` satisfies the `0`-categorical Giraud axioms:
(i) `X` is equivalent to a presentable `0`-category, (ii) small colimits in `X` are universal,
(iii) vacuous for `n = 0`, and (iv) every `0`-efficient groupoid object is effective. -/
theorem htt6415_four_imp_six_zero {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (h0 : ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory (0 : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) :
    SatisfiesNToposGiraudAxioms 0 X := by
  obtain ⟨D, f, hD0, hf⟩ := h0
  let : D.Quasicategory := hD0.quasicategory
  have hDPres : IsPresentableQuasicategory.{u, u + 1} D :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences hf.categoricalEquivalences).2 hPres
  exact ⟨⟨D, inferInstance, f, hDPres, hD0, hf⟩, hUniv, fun h ↦ absurd h (Nat.lt_irrefl 0),
    fun U _ ↦ isEffectiveGroupoid_of_equivalent_zeroCategory hPres.2 ⟨D, f, hD0, hf⟩ U⟩

/-- **HTT Theorem 6.4.1.5, (4) ⇒ (6)** for every `0 ≤ n < ∞`, including `n = 0`. -/
theorem htt6415_four_imp_six_all {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (h4 : HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) :
    SatisfiesNToposGiraudAxioms n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact htt6415_four_imp_six_zero hPres h4.1 h4.2.1
  · obtain ⟨hUniv, ⟨D, f, hDn, hf⟩, hLoc⟩ := h4
    let : D.Quasicategory := hDn.quasicategory
    have hDPres : IsPresentableQuasicategory.{u, u + 1} D :=
      (isPresentableQuasicategory_iff_of_categoricalEquivalences hf.categoricalEquivalences).2 hPres
    obtain ⟨-, -, hDis, hiv⟩ := htt6415_four_imp_six hn hPres hUniv ⟨D, f, hDn, hf⟩ hLoc
    exact ⟨⟨D, inferInstance, f, hDPres, hDn, hf⟩, hUniv, fun _ ↦ hDis, hiv⟩

/-- **HTT Theorem 6.4.1.5, (6) ⇒ (1)** for every `0 ≤ n < ∞`, including `n = 0` without assuming
disjoint coproducts. For `n = 0` this uses HTT Theorem 6.4.2.1 (`ZeroToposTheorem`) and Remark
6.4.1.7; for `n ≥ 1` it uses HTT Proposition 6.4.3.6 (`htt6415_six_imp_one`). -/
theorem htt6415_six_imp_one_all {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (h6 : SatisfiesNToposGiraudAxioms n X) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : X ⟶ truncatedSiteSheaves n J),
        categoricalEquivalences e := by
  obtain ⟨⟨D, _, f, hDPres, hDn, hf⟩, hUniv, hDis, hiv⟩ := h6
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hUnivD : HasSmallUniversalColimits.{u + 1, u} D :=
      hasSmallUniversalColimits_of_categoricalEquivalences hf.categoricalEquivalences hPres.2 hUniv
    have hLitD : IsLiteralZeroTopos D :=
      (hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat hDn hDPres).1 hUnivD
    have hNTopD : IsNTopos.{u, u + 1} 0 D := isNTopos_zero_iff_isLiteralZeroTopos.2 hLitD
    have hNTopX : IsNTopos.{u, u + 1} 0 X :=
      (isNTopos_iff_of_categoricalEquivalences hf.categoricalEquivalences).1 hNTopD
    exact hNTopX.exists_siteSheafEquivalence_with_finiteLimits
  · exact htt6415_six_imp_one hPres ⟨D, f, hDn, hf⟩ hUniv (hDis hn) hiv

/-! ### Full assembly of HTT Theorem 6.4.1.5 -/

/-- **HTT Theorem 6.4.1.5** (April 9, 2017, PDF p. 658 / printed p. 640). Let `X : SSet.{u + 1}`
be a presentable `∞`-category and let `0 ≤ n < ∞`. The following six conditions are equivalent:
1. There exist a small `n`-category `C` admitting finite limits, a Grothendieck topology `J` on
   `C`, and a categorical equivalence `X ⟶ Shv≤n−1(C, J)`.
2. There exist an `∞`-topos `Y` and a categorical equivalence `X ⟶ τ≤n−1 Y`.
3. `X` is an `n`-topos (`IsNTopos.{u, u + 1} n X`).
4. Small colimits in `X` are universal, `X` is equivalent to an `n`-category, and the class of
   `(n − 2)`-truncated morphisms in `X` is local (`IsLocalMorphismClass`).
5. Small colimits in `X` are universal, `X` is equivalent to an `n`-category, and for all
   sufficiently large regular cardinals `κ`, there is an object classifying `(n − 2)`-truncated
   relatively `κ`-compact morphisms (`SatisfiesTruncatedClassifierCriterion`).
6. `X` satisfies the `n`-categorical Giraud axioms (`SatisfiesNToposGiraudAxioms`):
   (i) `X` is equivalent to a presentable `n`-category, (ii) small colimits are universal,
   (iii) if `n > 0`, coproducts are disjoint, and (iv) every `n`-efficient groupoid object is
   effective. -/
theorem htt6415_tfae {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    List.TFAE
      [ ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧
          AdmitsFiniteColimits C.op ∧
          ∃ (J : InfinityGrothendieckTopology C) (e : X ⟶ truncatedSiteSheaves n J),
            categoricalEquivalences e,
        ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
          ∃ e : X ⟶ (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}),
            categoricalEquivalences e,
        IsNTopos.{u, u + 1} n X,
        HasSmallUniversalColimits.{u + 1, u} X ∧
          (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
            IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
          IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n),
        SatisfiesTruncatedClassifierCriterion n X,
        SatisfiesNToposGiraudAxioms n X ] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, _, -, -, J, e, he⟩
    have hShv : IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :=
      isInfinityTopos_sheavesOnSite J
    exact ⟨(SiteSheaves.sheavesOnSite J : SSet.{u + 1}), hShv.quasicategory_ambient, hShv, e, he⟩
  tfae_have 2 → 3 := by
    rintro ⟨Y, _, hY, e, he⟩
    exact hY.isNTopos_of_equivalence he
  tfae_have 3 → 1 := fun hX ↦ hX.exists_siteSheafEquivalence_with_finiteLimits
  tfae_have 2 → 4 := by
    rintro ⟨Y, _, hY, e, he⟩
    exact htt6415_two_imp_four hY n he
  tfae_have 4 ↔ 5 := htt6415_four_iff_five hPres
  tfae_have 4 → 6 := htt6415_four_imp_six_all hPres
  tfae_have 6 → 1 := htt6415_six_imp_one_all hPres
  tfae_finish

end

end HigherToposTheory
