module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Truncation preserves finite products

[HTT Lemma 6.5.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), April 2017, printed
pp. 658–659. Let `X` be an ∞-topos and let `n ≥ -2`. The truncation functor `τ≤n : X ⟶ X`
preserves finite products: for every finite family `{xₐ}` with product `x`, the induced map
`τ≤n x ⟶ ∏ τ≤n xₐ` is an equivalence. The family may be empty.

* `IsInfinityTopos.isLocalizationMorphism_of_isProductDiagram`: let `fₐ : xₐ ⟶ tₐ` be
  `n`-truncations. Every morphism `∏ xₐ ⟶ ∏ tₐ` compatible with the projections and the `fₐ` is an
  `n`-truncation of `∏ xₐ`. No truncation functor is needed.
* `IsInfinityTopos.isIso_truncationComparison`: let `τ` be a truncation functor, given by a
  transformation from the identity whose components are `n`-truncations. For a product cone on
  `{xₐ}` and a product cone on `{τ xₐ}`, the canonical comparison map `τ (∏ xₐ) ⟶ ∏ τ xₐ`, the
  map compatible with the projections, is an equivalence.
* `IsInfinityTopos.preservesFiniteProductCones_of_localizationUnit`: so `τ` carries finite product
  cones to product cones.
* `IsInfinityTopos.preservesFiniteProductCones_truncation`: the same for `τ` a left adjoint of the
  inclusion of the `n`-truncated objects, followed by this inclusion.

## Proof

HTT reduces to presheaves and spaces, and uses Proposition 5.5.6.28. We argue intrinsically. The
morphisms `xₐ ⟶ τ xₐ` are `(n + 1)`-connective (HTT Proposition 5.5.6.18, in the form of
`isNConnective_of_isLocalizationMorphism`), so their product `∏ xₐ ⟶ ∏ τ xₐ` is
`(n + 1)`-connective (`ConnectivityAmbient.isNConnective_map_of_isProductDiagram`). Its target is a
limit of `n`-truncated objects, hence `n`-truncated, so it is an `n`-truncation of `∏ xₐ`. Two
`n`-truncations of the same object are equivalent under it.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Localization morphisms and units -/

section Units

variable {X : SSet.{u}} [X.Quasicategory]

/-- Two localizations of the same object are equivalent under this object. -/
private theorem isIso_of_homMk_comp {P : ObjectProperty X.HomotopyCategory} {x t t' : X _⦋0⦌}
    {τ : Edge x t} {τ' : Edge x t'}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ.edge))
    (h' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ'.edge))
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk t'} (hχ : homMk τ ≫ χ = homMk τ') :
    IsIso χ := by
  have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ).1 h).1
  have ht' := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ').1 h').1
  obtain ⟨b, hb⟩ := (h'.bijective_homMk_comp ht).2 (homMk τ)
  dsimp only at hb
  refine ⟨b, (h.bijective_homMk_comp ht).1 ?_, (h'.bijective_homMk_comp ht').1 ?_⟩
  · dsimp only
    rw [← Category.assoc, hχ, hb, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hb, hχ, Category.comp_id]

omit [X.Quasicategory] in
/-- Naturality of a transformation from the identity in the homotopy category. -/
private theorem homMk_comp_app {T : X ⟶ X} (η : LocalizationUnit T) {x y : X _⦋0⦌} (e : Edge x y) :
    homMk e ≫ homMk (η.app y) = homMk (η.app x) ≫ homMk (e.map T) :=
  (HomotopyCategory.homMk_comp_homMk (e₀₁ := e.map (𝟙 X))
    (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)).trans
      (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)).symm

/-- The composite of the inclusion of a reflective subcategory with its left adjoint is a
localization functor. -/
theorem isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory
    {P : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    IsLocalizationEndofunctor (L ≫ (fullSubcategory X P).ι) :=
  ⟨_, inferInstance, L, _, hL, isFullyFaithful_fullSubcategory_ι P, NaturallyEquivalent.refl _⟩

/-- The essential image of the reflection onto a full subcategory which is closed under
equivalences consists of the objects of this subcategory. -/
theorem essentialImageProperty_of_leftAdjoint_fullSubcategory
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    essentialImageProperty (L ≫ (fullSubcategory X P).ι) = P := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  ext x
  induction x using HomotopyCategory.rec with | mk x => ?_
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact P.prop_of_iso i ((mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) y).property)
  · intro hx
    obtain ⟨h⟩ := AdjunctionUnitTransformation.component_invStruct_at_right_image η hη
      (isFullyFaithful_fullSubcategory_ι P) ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
    have : IsIso (homMk (η.component x)) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨h⟩
    exact ⟨HomotopyCategory.mk x, ⟨(asIso (homMk (η.component x))).symm⟩⟩

end Units

instance isClosedUnderIsomorphisms_truncatedObjectProperty {X : SSet.{u}} [X.Quasicategory]
    (n : ℤ) : (truncatedObjectProperty n X).IsClosedUnderIsomorphisms where
  of_iso {x y} i hx := by
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact (isTruncatedObject_iff_of_iso i n).1 hx

/-! ### Truncations and finite products -/

section Products

variable {X : SSet.{u + 1}} {A : Type (u + 1)} [Finite A]

/-- **Products of truncations, HTT Lemma 6.5.1.2.** Let `X` be an ∞-topos, let `n ≥ -2`, and let
`fₐ : xₐ ⟶ tₐ` be `n`-truncations, for a finite family indexed by `A`. Let `q` be a product cone on
`{xₐ}` and `q'` a product cone on `{tₐ}`. Then every morphism `g : ∏ xₐ ⟶ ∏ tₐ` compatible with the
projections and the `fₐ` in the homotopy category is an `n`-truncation of `∏ xₐ`. The family may be
empty. -/
theorem IsInfinityTopos.isLocalizationMorphism_of_isProductDiagram
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n)
    {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ X}
    (hq : IsProductDiagram q) (hq' : IsProductDiagram q')
    (f : ∀ a : A, Edge ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))
      ((simplicialJoinInr _ _ ≫ q').app (op ⦋0⦌) (discreteVertex a)))
    (hf : ∀ a, IsLocalizationMorphism (truncatedObjectProperty n X)
      (SSet.yonedaEquiv.symm (f a).edge))
    {g : Edge (limitConeApex q) (limitConeApex q')}
    (hg : ∀ a, homMk g ≫ homMk (limitConeLeg q' (discreteVertex a)) =
      homMk (limitConeLeg q (discreteVertex a)) ≫ homMk (f a)) :
    IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm g.edge) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have ht : IsTruncatedObject n (limitConeApex q') := by
    refine hq'.isTruncatedObject fun v ↦ ?_
    rw [show v = discreteVertex (v.obj 0).as from ComposableArrows.ext₀ rfl]
    exact ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 (hf (v.obj 0).as)).1
  have hcon : IsNConnective (connectivityDegreeOfInt (n + 1)) g :=
    hC.isNConnective_map_of_isProductDiagram hq hq' f
      (fun a ↦ hX.isNConnective_of_isLocalizationMorphism hn (hf a)) hg
  exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ g).2
    ⟨ht, fun _ hz ↦ hC.isIso_nativePrecomposition g hcon hz⟩

variable [X.Quasicategory]

/-- **Truncation preserves finite products, HTT Lemma 6.5.1.2.** Let `X` be an ∞-topos, let
`n ≥ -2`, and let `T : X ⟶ X` with a transformation `η` from the identity whose components are
`n`-truncations. Let `q` be a product cone on a finite family `{xₐ}`, and let `q'` be a product cone
on `{T xₐ}`. Then the canonical comparison map `T (∏ xₐ) ⟶ ∏ T xₐ`, that is, every morphism
compatible with the projections `T (∏ xₐ) ⟶ T xₐ` in the homotopy category, is an equivalence. The
legs of `q'` are given by their underlying `1`-simplices, since the two diagrams are only
propositionally equal. The family may be empty. -/
theorem IsInfinityTopos.isIso_truncationComparison (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    (hn : -2 ≤ n) {T : X ⟶ X} (η : LocalizationUnit T) (hη : ∀ x, IsLocalizationMorphism
      (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm (η.app x).edge))
    {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ X}
    (hq : IsProductDiagram q) (hq' : IsProductDiagram q')
    (hq'q : simplicialJoinInr _ _ ≫ q' = simplicialJoinInr _ _ ≫ q ≫ T)
    (χ : HomotopyCategory.mk (T.app (op ⦋0⦌) (limitConeApex q)) ⟶
      HomotopyCategory.mk (limitConeApex q'))
    (hχ : ∀ (a : A) (l : Edge (limitConeApex q')
        (T.app (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)))),
      l.edge = (limitConeLeg q' (discreteVertex a)).edge →
        χ ≫ homMk l = (mapHomotopyCategory T).map (homMk (limitConeLeg q (discreteVertex a)))) :
    IsIso χ := by
  let x (a : A) : X _⦋0⦌ := (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)
  have hval (a : A) : T.app (op ⦋0⦌) (x a) =
      (simplicialJoinInr _ _ ≫ q').app (op ⦋0⦌) (discreteVertex a) := by
    rw [hq'q]
    rfl
  let y := limitConeApex q
  obtain ⟨g, hg⟩ : ∃ g : Edge y (limitConeApex q'), homMk g = homMk (η.app y) ≫ χ :=
    exists_edge_of_homotopyCategory_hom (homMk (η.app y) ≫ χ)
  have key (a : A) {z : X _⦋0⦌} (hz : T.app (op ⦋0⦌) (x a) = z) (l : Edge (limitConeApex q') z)
      (hl : l.edge = (limitConeLeg q' (discreteVertex a)).edge) : homMk g ≫ homMk l =
        homMk (limitConeLeg q (discreteVertex a)) ≫ homMk ((η.app (x a)).ofEq rfl hz) := by
    subst hz
    exact (congrArg (· ≫ homMk l) hg).trans ((Category.assoc _ _ _).trans
      ((congrArg (homMk (η.app y) ≫ ·) (hχ a l hl)).trans
        (homMk_comp_app η (limitConeLeg q (discreteVertex a))).symm))
  have hgl := hX.isLocalizationMorphism_of_isProductDiagram hn hq hq'
    (fun a ↦ (η.app (x a)).ofEq rfl (hval a)) (fun a ↦ ?_) (fun a ↦ key a (hval a) _ rfl)
  · exact isIso_of_homMk_comp (hη y) hgl hg.symm
  · exact hη (x a)

/-- **Truncation preserves finite products, HTT Lemma 6.5.1.2.** In an ∞-topos, a functor
`T : X ⟶ X` with a transformation from the identity whose components are `n`-truncations, for
`n ≥ -2`, carries finite product cones to product cones. -/
theorem IsInfinityTopos.preservesFiniteProductCones_of_localizationUnit
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n) {T : X ⟶ X} (η : LocalizationUnit T)
    (hη : ∀ x, IsLocalizationMorphism (truncatedObjectProperty n X)
      (SSet.yonedaEquiv.symm (η.app x).edge)) :
    PreservesFiniteProductCones T := by
  intro A _ q hq
  have hC := hX.connectivityAmbient
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q', hq'q, hq'⟩ := hC.exists_isLimitDiagram _ (simplicialJoinInr _ _ ≫ q ≫ T)
  refine isLimitDiagram_of_isIso_comparison hq' hq'q fun χ hχ ↦
    hX.isIso_truncationComparison hn η hη hq hq' hq'q χ fun a ↦ ?_
  intro l hl
  exact (hχ (discreteVertex a) l hl).trans (homMk_limitConeLeg_comp q T (discreteVertex a))

/-- **Truncation preserves finite products, HTT Lemma 6.5.1.2.** Let `X` be an ∞-topos, let
`n ≥ -2`, and let `τ` be a left adjoint of the inclusion of the `n`-truncated objects of `X`. Then
`τ`, followed by this inclusion, preserves finite products, including the empty product. -/
theorem IsInfinityTopos.preservesFiniteProductCones_truncation (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -2 ≤ n) {τ : X ⟶ (truncatedObjects n X : SSet.{u + 1})}
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n X).ι) :
    PreservesFiniteProductCones (τ ≫ (truncatedObjects n X).ι) := by
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion _).out 1 3).1
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hτ)
  refine hX.preservesFiniteProductCones_of_localizationUnit hn η fun x ↦ ?_
  have h := η.isLocalizationMorphism_app hη x
  rwa [essentialImageProperty_of_leftAdjoint_fullSubcategory hτ] at h

end Products

end

end HigherToposTheory
