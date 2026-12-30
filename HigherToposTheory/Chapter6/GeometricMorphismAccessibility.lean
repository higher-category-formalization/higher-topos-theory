module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter6.GeometricMorphismCategories

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.AccessibleLimitConeFunctors
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter7.SmallProObjects

/-!
# Accessibility of the ∞-category of geometric morphisms

[HTT Proposition 6.3.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620) (April 9, 2017,
printed p. 602): for ∞-topoi `X` and `Y`, the ∞-category `Fun^*(Y, X)` of the inverse image functors
of geometric morphisms from `X` to `Y` is accessible.

## The proof

As in HTT, `Y` is presented by a small ∞-category `A` with finite limits, a model of the
`κ`-compact objects for a suitable `κ`. Then `Y` is a localization `R : P(A) ⟶ Y`, and the functor
`k : A ⟶ Y` which `R` extends is left exact.

The inverse images are the left exact functors in the ∞-category `Fun^L(Y, X)` of functors which
preserve small colimits, and `Fun^L(Y, X)` is accessible. An object `f` of `Fun^L(Y, X)` is left
exact if and only if `k ≫ f` is left exact, by HTT Proposition 6.1.5.2. This means that `f` sends a
small set of cones to limit cones: the images under `k` of the final objects and of the pullback
squares of `A`. These conditions define an accessible subcategory, because small filtered colimits
in `X` are left exact.

HTT expresses the conditions by homotopy fiber products and intersections of accessible
∞-categories (HTT Propositions 5.4.4.3 and 5.4.7.10) and describes `Fun^L(Y, X)` by `κ`-small
colimits in `A`. These results are not used here.

## Main results

* `IsInfinityTopos.isIndAccessible_funInverseImages`: HTT Proposition 6.3.1.13.
* `IsInfinityTopos.isAccessibleFunctor_funInverseImages_ι`: the inclusion into `Fun(Y, X)` is an
  accessible functor.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Left exactness as a small set of conditions -/

/-- The maps between small simplicial sets form a small set. -/
private theorem small_hom {K C : SSet.{v}} (hK : FunctorToTypes.Small.{u} K)
    (hC : FunctorToTypes.Small.{u} C) : Small.{u} (K ⟶ C) := by
  have (n : ℕ) : Small.{u} (K _⦋n⦌) := hK _
  have (n : ℕ) : Small.{u} (C _⦋n⦌) := hC _
  refine small_of_injective (β := ∀ n : ℕ, K _⦋n⦌ → C _⦋n⦌) (f := fun f n ↦ f.app (op ⦋n⦌))
    fun f g h ↦ ?_
  ext ⟨⟨n⟩⟩ x
  exact congrFun (congrFun h n) x

private theorem small_hom_leftCone (K : SSet.{v}) [K.Finite] {C : SSet.{v}}
    (hC : FunctorToTypes.Small.{u} C) : Small.{u} (simplicialLeftCone K ⟶ C) := by
  have h₀ (n) : Finite ((Δ[0] : SSet.{v}).obj n) := inferInstance
  have h₁ (n) : Finite (K.obj n) := inferInstance
  exact small_hom (smallJoin (fun n ↦ @Countable.toSmall _ (h₀ n).to_countable)
    fun n ↦ @Countable.toSmall _ (h₁ n).to_countable) hC

/-- The shapes of the finite limits which detect left exactness: the empty diagram and the
cospan. -/
private def cospanOrEmpty (b : Bool) : SSet.{v} := if b then Λ[2, 2] else ⊥_ SSet.{v}

private instance finite_cospanOrEmpty (b : Bool) : (cospanOrEmpty.{v} b).Finite := by
  cases b
  · exact inferInstanceAs ((⊥_ SSet.{v}).Finite)
  · exact inferInstanceAs ((Λ[2, 2] : SSet.{v}).Finite)

/-- A functor from an ∞-category with finite limits is left exact if and only if it sends the limit
cones on the empty diagram and on cospans to limit cones. -/
private theorem isLeftExact_iff_cospanOrEmpty {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (f : C ⟶ D) : IsLeftExact f ↔
      ∀ (b : Bool) (c : simplicialLeftCone (cospanOrEmpty b) ⟶ C), IsLimitDiagram c →
        IsLimitDiagram (c ≫ f) := by
  refine ⟨fun h b c hc ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hC f).1 h
      (cospanOrEmpty b) c hc,
    fun h ↦ isLeftExact_of_preservesFinalObjects_and_pullbackSquares hC (fun x hx ↦ ?_)
      fun σ hσ ↦ ?_⟩
  · have h₁ := h false (SSet.const x) ((isFinal_iff_isLimitDiagram_empty x).1 hx)
    exact (isFinal_iff_isLimitDiagram_empty _).2
      ((congrArg IsLimitDiagram (SSet.const_comp x f)).mp h₁)
  · exact (congrArg IsLimitDiagram (Category.assoc _ σ f)).mp (h true _ hσ)

/-- Left exactness of the functors from a small ∞-category with finite limits is tested on a small
family of cones on finite simplicial sets. -/
private theorem exists_cones_isLeftExact_iff {C : SSet.{v}} [C.Quasicategory]
    (hs : FunctorToTypes.Small.{u} C) (hC : AdmitsFiniteColimits C.op) :
    ∃ (J : Type u) (K : J → SSet.{v}) (_ : ∀ j, (K j).Finite)
      (c : ∀ j, simplicialLeftCone (K j) ⟶ C), ∀ {D : SSet.{v}} [D.Quasicategory] (f : C ⟶ D),
        (∀ j, IsLimitDiagram (c j ≫ f)) ↔ IsLeftExact f := by
  let J₀ := Σ b, {c : simplicialLeftCone (cospanOrEmpty.{v} b) ⟶ C // IsLimitDiagram c}
  have (b : Bool) : Small.{u} (simplicialLeftCone (cospanOrEmpty.{v} b) ⟶ C) :=
    small_hom_leftCone _ hs
  have : Small.{u} J₀ := @small_sigma _ _ _ fun b ↦ small_subtype _ _
  refine ⟨Shrink.{u} J₀, fun j ↦ cospanOrEmpty ((equivShrink J₀).symm j).1,
    fun _ ↦ finite_cospanOrEmpty _, fun j ↦ ((equivShrink J₀).symm j).2.1, fun f ↦ ?_⟩
  rw [isLeftExact_iff_cospanOrEmpty hC]
  have h₀ (t : J₀) : (equivShrink.{u} J₀).symm (equivShrink J₀ t) = t := Equiv.symm_apply_apply _ t
  exact ⟨fun h b c hc ↦ (congrArg (fun t : J₀ ↦ IsLimitDiagram (t.2.1 ≫ f)) (h₀ ⟨b, c, hc⟩)).mp
      (h (equivShrink J₀ ⟨b, c, hc⟩)),
    fun h j ↦ h _ _ ((equivShrink J₀).symm j).2.2⟩

/-- **Left exactness of colimit preserving functors on an ∞-topos.** For an ∞-topos `Y` there is a
small family of cones in `Y` on finite simplicial sets such that a functor from `Y` to an ∞-topos
which preserves small colimits is left exact if and only if it sends these cones to limit cones.
Moreover, `Y` is a localization of the presheaves on a small ∞-category. -/
private theorem exists_presentation_and_cones {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory) (R : PresheafAmbient.presheaves.{u, u + 1} A ⟶ Y)
      (G : Y ⟶ PresheafAmbient.presheaves.{u, u + 1} A) (J : Type u) (K : J → SSet.{u + 1})
      (_ : ∀ j, (K j).Finite) (c : ∀ j, simplicialLeftCone (K j) ⟶ Y),
      IsQuasicategoryLeftAdjoint R G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∀ {X : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} X → ∀ f : Y ⟶ X,
          PreservesSmallColimits.{u} f → ((∀ j, IsLimitDiagram (c j ≫ f)) ↔ IsLeftExact f) := by
  have hid : SimplicialMap.IsCategoricalEquivalence (𝟙 Y) := .of_isIso _
  obtain ⟨A, _, R, G, -, hA, adj, hG, hRl, hAl, -, -⟩ :=
    hY.exists_leftExact_presheafLocalization_of_isFullyFaithful hY.isPresentableQuasicategory
      hY.admitsFiniteColimits_op (U := 𝟙 Y) ((SimplicialMap.isGeometricEquivalence_iff _).1 hid).1
      (fun c hc ↦ hc) (isLeftExact_of_isCategoricalEquivalence hid)
  let LA : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have : A.op.Quasicategory := quasicategory_op
  have : LA.op.Quasicategory := quasicategory_op
  have hLA : AdmitsFiniteColimits LA.op := isKappaClosed_aleph0_iff_admitsFiniteColimits.1
    (isKappaClosed_aleph0_iff_admitsFiniteColimits.2 hA).uliftFunctor
  let i : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let j : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have := quasicategory_lifted.{u, u + 1} A
  let k : LA ⟶ Y := i.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A ≫ R
  have hk : IsLeftExact k :=
    IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso i.hom)) hAl
  obtain ⟨J, K, hK, c, hc⟩ := exists_cones_isLeftExact_iff
    (fun _ ↦ small_of_injective ULift.down_injective) hLA
  refine ⟨A, inferInstance, R, G, J, K, hK, fun j ↦ c j ≫ k, adj, hG, fun {X} hX f hf ↦ ?_⟩
  have := hX.quasicategory_ambient
  have h₁ : (∀ j, IsLimitDiagram ((c j ≫ k) ≫ f)) ↔ IsLeftExact (k ≫ f) :=
    (forall_congr' fun j ↦ iff_of_eq (congrArg IsLimitDiagram (Category.assoc (c j) k f))).trans
      (hc (k ≫ f))
  refine h₁.trans ⟨fun h ↦ ?_, fun h ↦ IsKappaLeftExact.comp hk h⟩
  have hT : IsLeftExact (j.hom ≫ R ≫ f) := by
    refine hX.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp hA (fun {K} _ q hq ↦ ?_) h
    have h := hf _ (adj.isColimitDiagram_comp _
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.hom) q).2 hq))
    exact h
  have hRf : IsLeftExact (j.inv ≫ j.hom ≫ R ≫ f) :=
    IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso j.inv)) hT
  rw [j.inv_hom_id_assoc] at hRf
  have h₂ : IsLeftExact (G ≫ R ≫ f) :=
    IsKappaLeftExact.comp (adj.isLeftExact_right hY.admitsFiniteColimits_op) hRf
  exact isLeftExact_of_areHomotopic_of_finiteLimits hY.admitsFiniteColimits_op
    ((adj.areHomotopic_counit hG).comp_right f) h₂

/-! ### Inverse images of geometric morphisms -/

/-- An accessible full subcategory of an accessible full subcategory of `C` gives an accessible
full subcategory of `C`. -/
private theorem isIndAccessible_and_isAccessibleFunctor_of_nested {C : SSet.{u + 1}}
    [C.Quasicategory] {P P' : ObjectProperty C.HomotopyCategory}
    (hP : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory C P).ι)
    {Q : ObjectProperty (fullSubcategory C P : SSet.{u + 1}).HomotopyCategory}
    (hQ : IsIndAccessible.{u} (fullSubcategory (fullSubcategory C P) Q : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (fullSubcategory (fullSubcategory C P : SSet.{u + 1}) Q).ι)
    (h : ∀ x : C _⦋0⦌, P' (HomotopyCategory.mk x) ↔ ∃ hx : P (HomotopyCategory.mk x),
      Q (HomotopyCategory.mk ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩)) :
    IsIndAccessible.{u} (fullSubcategory C P' : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory C P').ι := by
  let F := fullSubcategory C P
  let B := fullSubcategory (F : SSet.{u + 1}) Q
  let D := fullSubcategory C P'
  have : (F : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (B : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let g : (B : SSet.{u + 1}) ⟶ D := Subcomplex.lift (B.ι ≫ F.ι)
    (range_le_fullSubcategory_of_vertices _ _ fun b ↦ (h _).2
      ⟨(mem_fullSubcategory_obj_zero P _).1 b.val.2, (mem_fullSubcategory_obj_zero Q _).1 b.2⟩)
  have hg : g ≫ D.ι = B.ι ≫ F.ι := Subcomplex.lift_ι _ _
  have hge : categoricalEquivalences g := by
    refine categoricalEquivalences_of_isFullyFaithful_comp (i := D.ι)
      (isFullyFaithful_fullSubcategory_ι _) ?_ fun d ↦ ?_
    · rw [hg]
      exact .comp (isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
    · obtain ⟨hx, hx'⟩ := (h d.val).1 ((mem_fullSubcategory_obj_zero P' _).1 d.2)
      exact ⟨⟨⟨d.val, (mem_fullSubcategory_obj_zero P _).2 hx⟩,
        (mem_fullSubcategory_obj_zero Q _).2 hx'⟩, ⟨Iso.refl _⟩⟩
  have hD : IsIndAccessible.{u} (D : SSet.{u + 1}) :=
    isIndAccessible_iff.2 ((isIndAccessible_iff.1 hQ.1).of_categoricalEquivalences hge)
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hge
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨g, h₂, h₁⟩
  refine ⟨hD, ?_⟩
  have hsa : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} s := by
    obtain ⟨-, κ, hκ⟩ := isIndAccessible_iff.1 hD
    exact ⟨AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hD, κ,
      AccessibleFunctorsDefinition.isSmallKappaContinuous_of_categoricalEquivalences hs hκ.1⟩
  have h₃ : AreHomotopic (s ≫ B.ι ≫ F.ι) D.ι := by
    have h₃ := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).comp_right D.ι
    rwa [Category.assoc, hg, Category.id_comp] at h₃
  exact (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_areHomotopic h₃).1
    (hsa.comp (hQ.2.comp hP))

variable {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  (hY : IsInfinityTopos.{u, u + 1} Y)
include hX hY

private theorem isIndAccessible_and_isAccessibleFunctor_funInverseImages :
    IsIndAccessible.{u} (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (funInverseImages.{u, u + 1} Y X).ι := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have := colimitPreservingFunctors_quasicategory.{u, u + 1} Y X
  obtain ⟨A, _, R, G, J, K, _, c, adj, hG, hc⟩ := exists_presentation_and_cones hY
  obtain ⟨hF, hFι⟩ := hX.isIndAccessible_colimitPreservingFunctors
    (isIndAccessible_iff.2 hY.isPresentableQuasicategory.1) adj hG
  let F := colimitPreservingFunctors.{u, u + 1} Y X
  let Q : ObjectProperty (F : SSet.{u + 1}).HomotopyCategory := fun x ↦ ∀ j, IsLimitDiagram
    (c j ≫ (functionSpaceVertexEquiv Y X).symm (HomotopyCategory.objEquiv x).val)
  refine isIndAccessible_and_isAccessibleFunctor_of_nested hFι
    (hX.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram hF hFι c
      (P := Q) fun _ ↦ Iff.rfl) fun x ↦ ?_
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv Y X).surjective x
  have h₁ := mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact hX hY f
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h₁
  refine (mem_funInverseImages_obj_zero_iff _).symm.trans (h₁.trans ?_)
  have hf : (functionSpaceVertexEquiv Y X).symm (functionSpaceVertexEquiv Y X f) = f :=
    Equiv.symm_apply_apply _ f
  have h₂ : colimitPreservingProperty.{u, u + 1} Y X
      (HomotopyCategory.mk (functionSpaceVertexEquiv Y X f)) ↔ PreservesSmallColimits.{u} f :=
    iff_of_eq (congrArg (fun t : Y ⟶ X ↦ PreservesSmallColimits.{u} t) hf)
  have h₃ (hx) : Q (HomotopyCategory.mk ⟨functionSpaceVertexEquiv Y X f, hx⟩) ↔
      ∀ j, IsLimitDiagram (c j ≫ f) :=
    forall_congr' fun j ↦ iff_of_eq (congrArg (fun t : Y ⟶ X ↦ IsLimitDiagram (c j ≫ t)) hf)
  exact ⟨fun h ↦ ⟨h₂.2 h.1, (h₃ _).2 ((hc hX f h.1).2 h.2)⟩,
    fun ⟨h, h'⟩ ↦ ⟨h₂.1 h, (hc hX f (h₂.1 h)).1 ((h₃ _).1 h')⟩⟩

/-- **[HTT Proposition 6.3.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).** Let `X`
and `Y` be ∞-topoi. Then the ∞-category `Fun^*(Y, X)` of the inverse images of geometric morphisms
from `X` to `Y` is accessible, in the sense of HTT Definition 5.4.2.1. -/
theorem IsInfinityTopos.isIndAccessible_funInverseImages :
    IsIndAccessible.{u} (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}) :=
  (isIndAccessible_and_isAccessibleFunctor_funInverseImages hX hY).1

/-- For ∞-topoi `X` and `Y`, the inclusion of `Fun^*(Y, X)` into `Fun(Y, X)` is an accessible
functor: it commutes with small `κ`-filtered colimits for some small regular cardinal `κ`. -/
theorem IsInfinityTopos.isAccessibleFunctor_funInverseImages_ι :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (funInverseImages.{u, u + 1} Y X).ι :=
  (isIndAccessible_and_isAccessibleFunctor_funInverseImages hX hY).2

end

end HigherToposTheory
