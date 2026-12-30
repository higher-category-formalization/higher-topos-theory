module

public import HigherToposTheory.Chapter6.LocalicLeftRestriction
public import HigherToposTheory.Chapter6.SheafUniversalProperty
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter5.TruncationLeftAdjoints

import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.IndNCategories
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.TruncationReflection
import HigherToposTheory.Chapter6.GiraudLeftExactness
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Discharging the inputs of HTT Lemma 6.4.5.5

`localicRestrictionEquivalence_of` proves
[HTT Lemma 6.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=673) from three named
inputs. This file discharges all three inputs unconditionally in arbitrary universes `{u, v}`:

* `PresheafYonedaLeftExact` (HTT Proposition 5.1.3.2 for finite limits, ambient form):
  `presheafYonedaLeftExact`, via `PresheafAmbient.isLeftExact_yoneda`.
* `PresheafLeftExactCriterion` (HTT Proposition 6.1.5.2 for ∞-topoi):
  `presheafLeftExactCriterion`, via `isLeftExact_of_yoneda_isInfinityTopos`.
* `LocalicTruncatedYonedaFullyFaithful n` (the printed step "`ψ'` is fully faithful"):
  proved along the printed proof from HTT Corollary 5.5.6.22 (`truncationLeftAdjointPrecomposition`),
  HTT Theorem 5.1.5.6 and HTT Proposition 5.5.6.18 for ∞-topoi
  (`infinityToposTruncationReflective`, obtained for all `{u, v}` from presentability of ∞-topoi
  and `TruncationReflection.exists_accessibleTruncationReflection`).

Together these yield `localicRestrictionEquivalence` and `localicLeftRestrictionEquivalence`:
HTT Lemma 6.4.5.5 unconditionally in all universes `{u, v}`.

## Main results

- `presheafYonedaLeftExact`: `PresheafYonedaLeftExact` holds.
- `presheafLeftExactCriterion`: `PresheafLeftExactCriterion` holds.
- `IsInfinityTopos.hasSmallUniversalColimits_ambient`: small colimits in an ∞-topos are universal.
- `InfinityToposDisjointEffective`, `presheafLeftExactCriterion_of`,
  `localicRestrictionEquivalence_of_disjointEffective`: retained conditional bridges.
- `areHomotopic_comp_pre`: precomposition with homotopic maps gives homotopic maps.
- `isTruncatedObject_yoneda_of_isNCategory`: representables of an `n`-category are
  `(n - 1)`-truncated.
- `isFullyFaithful_funLeft_yonedaRestriction`: HTT Theorem 5.1.5.6 on left adjoints.
- `InfinityToposTruncationReflective`, `infinityToposTruncationReflective`,
  `infinityToposTruncationReflective_succ`.
- `localicTruncatedYonedaFullyFaithful_of`, `localicTruncatedYonedaFullyFaithful`.
- `localicLeftRestrictionEquivalence`, `localicRestrictionEquivalence`: unconditional
  HTT Lemma 6.4.5.5 for finite `n`.
- `topTruncationRestriction`, `categoricalEquivalences_topTruncationRestriction`: the case `n = ∞`,
  where `τ≤∞` consists of all objects and restriction is an isomorphism.
- `ENatLocalicRestrictionEquivalence`, `eNatLocalicRestrictionEquivalence`: HTT Lemma 6.4.5.5 for
  every `0 ≤ n ≤ ∞`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.LocalizationLeftAdjoints
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- **HTT Proposition 5.1.3.2, for finite limits and the ambient Yoneda embedding.** -/
theorem presheafYonedaLeftExact : PresheafYonedaLeftExact.{u, v} :=
  fun _ _ hC ↦ PresheafAmbient.isLeftExact_yoneda hC

/-- **HTT Proposition 6.1.5.2, for ∞-topoi**, unconditionally in all universes `{u, v}`. -/
theorem presheafLeftExactCriterion : PresheafLeftExactCriterion.{u, v} := by
  intro C _ hC Y hY F hF hYon
  let : Y.Quasicategory := hY.quasicategory_ambient
  exact isLeftExact_of_yoneda_isInfinityTopos hC hY hF hYon

/-- **Small colimits in an ∞-topos are universal**, for an ∞-topos in any ambient universe
(HTT Lemma 6.1.3.15 applied to a left exact localization of presheaves). -/
theorem IsInfinityTopos.hasSmallUniversalColimits_ambient {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : HasSmallUniversalColimits.{max (u + 1) v, u} X :=
  hX.hasSmallUniversalColimits_anyUniverse

set_option linter.checkUnivs false in
/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axioms (iii) and (iv).** In an ∞-topos, coproducts are
disjoint and every groupoid object is effective. The other two Giraud axioms, presentability and
universality of small colimits, are `IsInfinityTopos.admitsSmallColimits` and
`IsInfinityTopos.hasSmallUniversalColimits_ambient`. -/
@[expose] def InfinityToposDisjointEffective : Prop :=
  ∀ (Y : SSet.{max (u + 1) v}), IsInfinityTopos.{u, v} Y →
    DisjointCoproductPullback.HasDisjointCoproducts Y ∧
      ∀ U : SimplicialObjectIn Y, IsGroupoidObject U → IsEffectiveGroupoid U

/-- **HTT Proposition 6.1.5.2, for ∞-topoi**, from HTT Theorem 6.1.0.6 (axioms (iii) and (iv)). -/
theorem presheafLeftExactCriterion_of (h : InfinityToposDisjointEffective.{u, v}) :
    PresheafLeftExactCriterion.{u, v} := by
  intro C _ hC Y hY F hF hYon
  have := hY.quasicategory_ambient
  obtain ⟨hDis, hEff⟩ := h Y hY
  exact PresheafAmbient.isLeftExact_of_yoneda_giraud hC hY.admitsSmallColimits
    hY.hasSmallUniversalColimits_ambient hDis hEff F hF hYon

/-- Restriction equivalence (HTT Lemma 6.4.5.5) from HTT Theorem 6.1.0.6 (axioms (iii) and (iv))
and the printed step "`ψ'` is fully faithful". -/
theorem localicRestrictionEquivalence_of_disjointEffective {n : ℕ}
    (h₂ : InfinityToposDisjointEffective.{u, v})
    (h₃ : LocalicTruncatedYonedaFullyFaithful.{u, v} n) :
    LocalicRestrictionEquivalence.{u, v} n :=
  localicRestrictionEquivalence_of presheafYonedaLeftExact (presheafLeftExactCriterion_of h₂) h₃

/-! ### The printed step "`ψ'` is fully faithful" -/

private theorem isFullyFaithful_comp'' {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem isFullyFaithful_of_comp'' {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  have h : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact hfg x y
  exact (isIso_comp_right_iff _ _).1 h

/-- Whiskering a homotopy `a ≃ b : K ⟶ B` with `M` and following it by any `u : B ⊗ M ⟶ D`
gives a homotopy. -/
theorem AreHomotopic.whiskerRight_comp {K B M D : SSet.{v}} [B.Quasicategory] [D.Quasicategory]
    {a b : K ⟶ B} (h : AreHomotopic a b) (u : B ⊗ M ⟶ D) :
    AreHomotopic (a ▷ M ≫ u) (b ▷ M ≫ u) := by
  let : SSet.coherentIso.{v}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ a b).1 h
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H) (fst _ _ ≫ snd _ _) ≫ u, ?_, ?_⟩
  · rw [← h₀, ← Category.assoc]
    congr 1
  · rw [← h₁, ← Category.assoc]
    congr 1

/-- Precomposition with homotopic maps gives homotopic maps of functor ∞-categories. -/
theorem areHomotopic_comp_pre {K B M D : SSet.{v}} [B.Quasicategory] [D.Quasicategory]
    {a b : K ⟶ B} (h : AreHomotopic a b) (φ : M ⟶ (ihom B).obj D) :
    AreHomotopic (φ ≫ (pre a).app D) (φ ≫ (pre b).app D) := by
  rw [← curry_uncurry (φ ≫ (pre a).app D), ← curry_uncurry (φ ≫ (pre b).app D),
    uncurry_pre_app, uncurry_pre_app]
  exact (areHomotopic_curry_iff _ _).2 (h.whiskerRight_comp _)

/-- **Representable presheaves on an `n`-category are `(n - 1)`-truncated.** -/
theorem isTruncatedObject_yoneda_of_isNCategory {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (hC : IsNCategory n C)
    (x : (PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C)) _⦋0⦌) :
    IsTruncatedObject ((n : ℤ) - 1) ((PresheafAmbient.yoneda.{u, v} C).app (op ⦋0⦌) x) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  have hmap : ∀ a b : C _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace a b) :=
    isHomotopyTruncated_rightMappingSpace_of_nCategory (by omega)
      ⟨C, 𝟙 C, hC, SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
  have h1 : IsTruncatedObject ((n : ℤ) - 1) ((printedYonedaEmbedding C).app (op ⦋0⦌) x.down) :=
    isTruncatedObject_presheaf_iff_value.2 fun z ↦
      isTruncatedObject_value_printedYonedaVertex hmap z x.down.down
  exact (isTruncatedObject_uliftFunctor_iff (C := printedPresheaves C) _).2 h1

/-- Left adjoints out of presheaves preserve small colimits. -/
private def funLeftToColimitPreserving (C : SSet.{u}) (D : SSet.{max (u + 1) v}) :
    (FunLeft (PresheafAmbient.presheaves.{u, v} C) D : SSet) ⟶
      (PresheafAmbient.colimitPreservingFunctors.{u, v} C D : SSet) :=
  Subcomplex.lift (FunLeft _ _).ι
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx := (mem_fullSubcategory_obj_zero _ _).1 x.property
      change ∃ g, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv _ _ x.val) g at hx
      obtain ⟨g, hg⟩ := hx
      change PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm x.val)
      rw [← functorSimplicialSetVertexEquiv_eq_symm]
      intro K _ q hq
      exact hg.isColimitDiagram_comp q hq)

/-- **HTT Theorem 5.1.5.6, on left adjoints:** composition with the Yoneda embedding is fully
faithful on left adjoints `𝒫(C) ⟶ D`, for `D` with small colimits. -/
theorem isFullyFaithful_funLeft_yonedaRestriction (C : SSet.{u}) [C.Quasicategory]
    (D : SSet.{max (u + 1) v}) [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    SimplicialMap.IsFullyFaithful
      ((FunLeft (PresheafAmbient.presheaves.{u, v} C) D).ι ≫
        (pre (PresheafAmbient.yoneda.{u, v} C)).app D) := by
  let : (functorSimplicialSet (PresheafAmbient.presheaves.{u, v} C) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hι : funLeftToColimitPreserving C D ≫
      (PresheafAmbient.colimitPreservingFunctors.{u, v} C D).ι =
        (FunLeft (PresheafAmbient.presheaves.{u, v} C) D).ι := Subcomplex.lift_ι _ _
  have e : (FunLeft (PresheafAmbient.presheaves.{u, v} C) D).ι ≫
      (pre (PresheafAmbient.yoneda.{u, v} C)).app D =
      funLeftToColimitPreserving C D ≫ PresheafAmbient.yonedaRestriction C D := by
    unfold PresheafAmbient.yonedaRestriction
    rw [← Category.assoc, hι]
    rfl
  rw [e]
  refine isFullyFaithful_comp'' ?_ ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction C hD))).1
  apply isFullyFaithful_of_comp'' (g := (PresheafAmbient.colimitPreservingFunctors.{u, v} C D).ι)
  · rw [hι]
    exact isFullyFaithful_fullSubcategory_ι _
  · exact isFullyFaithful_fullSubcategory_ι _

set_option linter.checkUnivs false in
/-- **HTT Proposition 5.5.6.18, for ∞-topoi.** For `k ≥ -2`, the `k`-truncated objects of an
∞-topos form a reflective subcategory, in any ambient universe `max (u + 1) v`. -/
@[expose] def InfinityToposTruncationReflective : Prop :=
  ∀ (X : SSet.{max (u + 1) v}), IsInfinityTopos.{u, v} X → ∀ k : ℤ, -2 ≤ k →
    IsReflectiveSubcategory (truncatedObjectProperty k X)

/-- **HTT Proposition 5.5.6.18 for ∞-topoi**, unconditionally in all universes `{u, v}`. -/
theorem infinityToposTruncationReflective : InfinityToposTruncationReflective.{u, v} := by
  intro X hX k hk
  let : X.Quasicategory := hX.quasicategory_ambient
  have hPres : IsIndPresentableQuasicategory.{u, v} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1
      (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hX)
  obtain ⟨-, L, hL, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hk hPres
  exact ⟨L, hL⟩

/-- **The printed step "`ψ'` is fully faithful"** of the proof of HTT Lemma 6.4.5.5, from
HTT Corollary 5.5.6.22, HTT Theorem 5.1.5.6 and HTT Proposition 5.5.6.18 (for ∞-topoi). -/
theorem localicTruncatedYonedaFullyFaithful_of (H : InfinityToposTruncationReflective.{u, v})
    (n : ℕ) : LocalicTruncatedYonedaFullyFaithful.{u, v} n := by
  intro C _ hC hCl Y hY
  let : Y.Quasicategory := hY.quasicategory_ambient
  let P := PresheafAmbient.presheaves.{u, v} C
  have hPtop := isInfinityTopos_presheaves'.{u, v} C
  let : P.Quasicategory := hPtop.quasicategory_ambient
  let k : ℤ := (n : ℤ) - 1
  let T := truncatedObjects k P
  let D := truncatedObjects k Y
  let : (T : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (D : SSet).Quasicategory := fullSubcategory_quasicategory _
  let K := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C)
  let j := PresheafAmbient.yoneda.{u, v} C
  let j' : K ⟶ (T : SSet) := Subcomplex.lift j
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ isTruncatedObject_yoneda_of_isNCategory hC x)
  have hj' : j' ≫ T.ι = j := Subcomplex.lift_ι _ _
  refine ⟨j', hj', ?_⟩
  obtain ⟨LP, hLP⟩ := H P hPtop k (by omega)
  obtain ⟨LY, hLY⟩ := H Y hY k (by omega)
  have hD : PresheafAmbient.AdmitsSmallColimits.{u} (D : SSet) :=
    hLY.admitsSmallColimits (isFullyFaithful_fullSubcategory_ι _) hY.admitsSmallColimits
  let A := funLeftWith (fun f : (T : SSet) ⟶ (D : SSet) ↦ IsLeftExact f)
  let B := FunLeft (T : SSet) (D : SSet)
  have hAB : A ≤ B := fun _ _ hx v ↦ (hx v).1
  let incl : (A : SSet) ⟶ (B : SSet) := Subcomplex.homOfLE hAB
  have hincl : incl ≫ B.ι = A.ι := Subcomplex.homOfLE_ι hAB
  -- `j ≫ LP` is homotopic to `j'`.
  have hε : AreHomotopic (T.ι ≫ LP) (𝟙 (T : SSet)) :=
    hLP.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
  have hjj : AreHomotopic (j ≫ LP) j' := by
    rw [← hj', Category.assoc]
    simpa using hε.comp_left j'
  -- Composition with `j ≫ LP` is fully faithful.
  have hFF : SimplicialMap.IsFullyFaithful (A.ι ≫ (pre (j ≫ LP)).app (D : SSet)) := by
    have e : A.ι ≫ (pre (j ≫ LP)).app (D : SSet) = incl ≫ truncationLeftAdjointPrecomposition hLP ≫
        (FunLeft P (D : SSet)).ι ≫ (pre j).app (D : SSet) := by
      have h1 := truncationLeftAdjointPrecomposition_ι (D := (D : SSet)) hLP
      rw [pre_map, NatTrans.comp_app, ← hincl]
      erw [Category.assoc, reassoc_of% h1]
    rw [e]
    refine isFullyFaithful_comp'' ?_ (isFullyFaithful_comp''
      (truncationLeftAdjointPrecomposition_isFullyFaithful hLP)
      (isFullyFaithful_funLeft_yonedaRestriction C (D : SSet) hD))
    let : (functorSimplicialSet (T : SSet) (D : SSet)).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    apply isFullyFaithful_of_comp'' (g := B.ι)
    · rw [hincl]
      exact isFullyFaithful_fullSubcategory_ι _
    · exact isFullyFaithful_fullSubcategory_ι _
  let : ((ihom K).obj (D : SSet)).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isFullyFaithful_iff_of_areHomotopic (areHomotopic_comp_pre hjj A.ι)).1 hFF

/-- **The printed step "`ψ'` is fully faithful"** of the proof of HTT Lemma 6.4.5.5,
unconditionally in all universes `{u, v}`. -/
theorem localicTruncatedYonedaFullyFaithful (n : ℕ) :
    LocalicTruncatedYonedaFullyFaithful.{u, v} n :=
  localicTruncatedYonedaFullyFaithful_of infinityToposTruncationReflective n

/-- Left-adjoint restriction equivalence (HTT Lemma 6.4.5.5), unconditionally in all universes
`{u, v}`. -/
theorem localicLeftRestrictionEquivalence (n : ℕ) :
    LocalicLeftRestrictionEquivalence.{u, v} n :=
  localicLeftRestrictionEquivalence_of presheafYonedaLeftExact presheafLeftExactCriterion
    (localicTruncatedYonedaFullyFaithful n)

/-- Restriction equivalence for presheaves (HTT Lemma 6.4.5.5), unconditionally in all universes
`{u, v}`: for a small `n`-category `C` admitting finite limits and an ∞-topos `Y`, restriction
`Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤n-1 Y, 𝒫≤n-1(C))` is a categorical equivalence. -/
theorem localicRestrictionEquivalence (n : ℕ) : LocalicRestrictionEquivalence.{u, v} n :=
  localicRestrictionEquivalence_of presheafYonedaLeftExact presheafLeftExactCriterion
    (localicTruncatedYonedaFullyFaithful n)

/-- Restriction equivalence (HTT Lemma 6.4.5.5) from HTT Theorem 6.1.0.6 (axioms (iii) and (iv))
and HTT Proposition 5.5.6.18 for ∞-topoi. -/
theorem localicRestrictionEquivalence_of_disjointEffective_truncationReflective {n : ℕ}
    (h₂ : InfinityToposDisjointEffective.{u, v}) (h₃ : InfinityToposTruncationReflective.{u, v}) :
    LocalicRestrictionEquivalence.{u, v} n :=
  localicRestrictionEquivalence_of_disjointEffective h₂ (localicTruncatedYonedaFullyFaithful_of h₃ n)

/-- **HTT Proposition 5.5.6.18 for ∞-topoi**, in the universes `(u, u + 1)` of
`IsInfinityTopos.isReflectiveSubcategory_truncated`. -/
theorem infinityToposTruncationReflective_succ : InfinityToposTruncationReflective.{u, u + 1} :=
  infinityToposTruncationReflective.{u, u + 1}

/-- Restriction equivalence (HTT Lemma 6.4.5.5) in the universes `(u, u + 1)`, from HTT Theorem
6.1.0.6 (axioms (iii) and (iv)). -/
theorem localicRestrictionEquivalence_succ_of_disjointEffective {n : ℕ}
    (h : InfinityToposDisjointEffective.{u, u + 1}) :
    LocalicRestrictionEquivalence.{u, u + 1} n :=
  localicRestrictionEquivalence_of_disjointEffective_truncationReflective h
    infinityToposTruncationReflective_succ


/-! ### The case `n = ∞` and the statement for every `0 ≤ n ≤ ∞` -/

/-- The full subcategory of an ∞-category `X` on all of its objects is all of `X`: its inclusion
is an isomorphism. -/
theorem isIso_fullSubcategory_top_inclusion (X : SSet.{w}) :
    IsIso (fullSubcategory X (⊤ : ObjectProperty X.HomotopyCategory)).ι := by
  have htop : fullSubcategory X (⊤ : ObjectProperty X.HomotopyCategory) = ⊤ :=
    le_antisymm le_top (fun _ _ _ _ ↦ trivial)
  have key : ∀ S : X.Subcomplex, S = ⊤ → IsIso S.ι := by
    rintro S rfl
    exact (inferInstance : IsIso (Subcomplex.topIso X).hom)
  exact key _ htop

/-- **The restriction map of HTT Lemma 6.4.5.5 for `n = ∞`.** For `n = ∞` the subcategories
`τ≤n-1 Y ⊆ Y` and `𝒫≤n-1(C) ⊆ 𝒫(C)` consist of all objects. This is the restriction
`Fun_*(Y, P) ⟶ Fun_*(τ≤∞ Y, τ≤∞ P)`, for `τ≤∞ Y` and `τ≤∞ P` the full subcategories on all objects:
precomposition with the inclusion `τ≤∞ Y ⟶ Y` followed by corestriction along the isomorphism
`τ≤∞ P ⟶ P` (`topTruncationRestriction_ι_map`). -/
@[expose] def topTruncationRestriction (Y P : SSet.{w}) [Y.Quasicategory] [P.Quasicategory] :
    (geometricMorphisms Y P : SSet.{w}) ⟶
      (geometricMorphisms (fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory) : SSet.{w})
        (fullSubcategory P (⊤ : ObjectProperty P.HomotopyCategory) : SSet.{w}) : SSet.{w}) :=
  letI : (fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory) : SSet.{w}).Quasicategory :=
    fullSubcategory_quasicategory _
  letI : (fullSubcategory P (⊤ : ObjectProperty P.HomotopyCategory) : SSet.{w}).Quasicategory :=
    fullSubcategory_quasicategory _
  haveI := isIso_fullSubcategory_top_inclusion Y
  haveI := isIso_fullSubcategory_top_inclusion P
  geometricPrecomp (fullSubcategory Y ⊤).ι (categoricalEquivalences.of_isIso _) ≫
    geometricPostcomp (inv (fullSubcategory P ⊤).ι) (categoricalEquivalences.of_isIso _)

/-- On ambient function spaces, `topTruncationRestriction` is restriction along `τ≤∞ Y ⊆ Y`
followed by the corestriction to `τ≤∞ P ⊆ P`, exactly as `truncationRestriction_ι_map` for finite
truncation levels. -/
theorem topTruncationRestriction_ι_map (Y P : SSet.{w}) [Y.Quasicategory] [P.Quasicategory] :
    topTruncationRestriction Y P ≫ (geometricMorphisms _ _).ι ≫
        (ihom _).map (fullSubcategory P (⊤ : ObjectProperty P.HomotopyCategory)).ι =
      (geometricMorphisms Y P).ι ≫
        (pre (fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory)).ι).app P := by
  have := isIso_fullSubcategory_top_inclusion P
  unfold topTruncationRestriction
  simp only [Category.assoc, geometricPostcomp_ι_assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, geometricPrecomp_ι]

/-- **HTT Lemma 6.4.5.5 for `n = ∞`**: restriction `Fun_*(Y, P) ⟶ Fun_*(τ≤∞ Y, τ≤∞ P)` is an
isomorphism, hence a categorical equivalence, for any ∞-categories `Y` and `P`. -/
theorem categoricalEquivalences_topTruncationRestriction (Y P : SSet.{w}) [Y.Quasicategory]
    [P.Quasicategory] : categoricalEquivalences (topTruncationRestriction Y P) := by
  let : (fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory) : SSet.{w}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (fullSubcategory P (⊤ : ObjectProperty P.HomotopyCategory) : SSet.{w}).Quasicategory :=
    fullSubcategory_quasicategory _
  have := isIso_fullSubcategory_top_inclusion Y
  have := isIso_fullSubcategory_top_inclusion P
  have := isIso_geometricPrecomp (X := P) (fullSubcategory Y ⊤).ι
    (categoricalEquivalences.of_isIso _)
  have := isIso_geometricPostcomp
    (A := (fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory) : SSet.{w}))
    (inv (fullSubcategory P ⊤).ι) (categoricalEquivalences.of_isIso _)
  unfold topTruncationRestriction
  exact categoricalEquivalences.of_isIso _

set_option linter.checkUnivs false in
/-- **The statement of HTT Lemma 6.4.5.5 for every `0 ≤ n ≤ ∞`** (`n : ENat`). Let `C` be a small
`n`-category which admits finite limits and let `Y` be an ∞-topos. Then restriction
`Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤n-1 Y, 𝒫≤n-1(C))` is an equivalence of ∞-categories.

For finite `n` this is `LocalicRestrictionEquivalence n`. For `n = ∞` a small `∞`-category is any
small ∞-category, `τ≤∞ Y` and `𝒫≤∞(C)` are the full subcategories on all objects, and the
restriction map is `topTruncationRestriction`. -/
@[expose] def ENatLocalicRestrictionEquivalence (n : ENat) : Prop :=
  match n with
  | (m : ℕ) => LocalicRestrictionEquivalence.{u, v} m
  | ⊤ => ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteColimits C.op →
      ∀ (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
        letI : Y.Quasicategory := hY.quasicategory
        categoricalEquivalences (topTruncationRestriction Y (PresheafAmbient.presheaves.{u, v} C))

/-- **HTT Lemma 6.4.5.5**, for every `0 ≤ n ≤ ∞` and arbitrary ambient universe
`max (u + 1) v`: for a small `n`-category `C` which admits finite limits and an ∞-topos `Y`,
restriction `Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤n-1 Y, 𝒫≤n-1(C))` is an equivalence of ∞-categories.
For finite `n` this is `localicRestrictionEquivalence n`; for `n = ∞` the restriction map is an
isomorphism (`categoricalEquivalences_topTruncationRestriction`). -/
theorem eNatLocalicRestrictionEquivalence (n : ENat) :
    ENatLocalicRestrictionEquivalence.{u, v} n := by
  cases n with
  | top =>
    intro C _ _ Y hY
    let : Y.Quasicategory := hY.quasicategory
    exact categoricalEquivalences_topTruncationRestriction _ _
  | coe m => exact localicRestrictionEquivalence.{u, v} m

end

end HigherToposTheory
