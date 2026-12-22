module

public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Localization at a collection of morphisms

[HTT Warning 5.2.7.3, printed p. 365](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383).

`IsLocalizationAt S f` says that `f : C ⟶ D` is obtained by inverting the collection `S` of
morphisms of `C`: `f` inverts `S`, and for every quasicategory `E` precomposition with `f` is
fully faithful with essential image the functors that invert `S`. Here `E` ranges over the
universe of `C` and `D`.

* A localization functor in the sense of Definition 5.2.7.2 has this property for the collection
  of all morphisms that it inverts (`IsLocalizationFunctor.isLocalizationAt`).
* The converse fails (`exists_isLocalizationAt_not_isLocalizationFunctor`). If a category `A` has
  an initial object, then `N(A) ⟶ Δ⁰` is the localization at all morphisms
  (`isLocalizationAt_nerve_point`), with a fully faithful left adjoint. For a poset `A` it has a
  right adjoint only if `A` has a greatest element (`IsLocalizationFunctor.exists_forall_le`).

The warning also points to Proposition 5.5.4.15 for many cases in which the converse holds. That
proposition is not treated here.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A functor `F` inverts a collection `S` of morphisms of `C` when it carries each member of `S`
to an equivalence. -/
@[expose] def InvertsMorphisms {C K : SSet.{u}} (S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop)
    (F : C ⟶ K) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), S e → IsIso (homMk (e.map F))

/-- The more general notion of localization in HTT Warning 5.2.7.3: `f : C ⟶ D` is obtained by
inverting the collection `S` of morphisms of `C`. The functor `f` inverts `S`, and for every
quasicategory `E` precomposition with `f` is fully faithful, with essential image the functors
that invert `S`. -/
@[expose] def IsLocalizationAt {C D : SSet.{u}} (S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop)
    (f : C ⟶ D) : Prop :=
  InvertsMorphisms S f ∧ ∀ (E : SSet.{u}) [E.Quasicategory],
    SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
      ∀ p : C ⟶ E, (mapHomotopyCategory ((pre f).app E)).essImage
        (mk (functionSpaceVertexEquiv C E p)) ↔ InvertsMorphisms S p

/-- **HTT Warning 5.2.7.3, first assertion.** A localization functor exhibits its target as the
localization of its source at the edges that it inverts. This is Proposition 5.2.7.12. -/
theorem IsLocalizationFunctor.isLocalizationAt {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : IsLocalizationFunctor f) :
    IsLocalizationAt (fun _ _ e ↦ IsIso (homMk (e.map f))) f :=
  ⟨fun _ _ _ h ↦ h, fun E _ ↦ ⟨hf.precomposition_isFullyFaithful E,
    hf.mem_essImage_precomposition_iff⟩⟩

/-- If a functor `L` with strict section `R` admits a natural transformation from `L ≫ R` to the
identity whose components lie in the collection of edges inverted by `L`, then `L` is the
localization at that collection. -/
theorem isLocalizationAt_of_section {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (hR : R ≫ L = 𝟙 D) (η : SSet.Homotopy (L ≫ R) (𝟙 C))
    (hη : ∀ x, IsIso (homMk
      ((Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x).map L))) :
    IsLocalizationAt (fun _ _ e ↦ IsIso (homMk (e.map L))) L := by
  refine ⟨fun _ _ _ h ↦ h, fun E _ ↦ ?_⟩
  have h := localizationPrecomposition_isCategoricalEquivalence_of_section (K := E) hR η hη
  exact ⟨precomposition_isFullyFaithful_of_isCategoricalEquivalence h,
    mem_essImage_precomposition_iff_of_isCategoricalEquivalence h⟩

private theorem isIso_homMk_point {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (e : (Δ[0] : SSet.{u}).Edge x y) :
    IsIso (homMk e) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have := homotopyCategory_isGroupoid_of_kanComplex (X := (Δ[0] : SSet.{u}))
  infer_instance

private theorem hom_point_ext {X : SSet.{u}} (f g : X ⟶ (Δ[0] : SSet.{u})) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext f g

/-- The nerve of a category with an initial object becomes a point after inverting all its
morphisms. -/
theorem isLocalizationAt_nerve_point {A : Type u} [SmallCategory A] {a : A}
    (ha : Limits.IsInitial a) (f : nerve A ⟶ (Δ[0] : SSet.{u})) :
    IsLocalizationAt (fun _ _ _ ↦ True) f := by
  let R : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (ComposableArrows.mk₀ a)
  let α : (Functor.const A).obj a ⟶ 𝟭 A := { app := fun x ↦ ha.to x }
  have h₀ : nerveMap ((Functor.const A).obj a) = f ≫ R := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have h₁ : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl
  let H := nerveNatTransHomotopy α
  let η : SSet.Homotopy (f ≫ R) (𝟙 (nerve A)) :=
    simplicialHomotopyOfCylinder H.h (H.h₀.trans h₀) (H.h₁.trans h₁)
  have h := isLocalizationAt_of_section (hom_point_ext _ _) η fun _ ↦ isIso_homMk_point _
  have hS : (fun ⦃x y : (nerve A) _⦋0⦌⦄ (e : (nerve A).Edge x y) ↦ IsIso (homMk (e.map f))) =
      fun _ _ _ ↦ True := by
    funext x y e
    exact eq_true (isIso_homMk_point _)
  exact hS ▸ h

/-- If the projection of a poset to a point is a localization functor, then the poset has a
greatest element: the value of the right adjoint. -/
theorem IsLocalizationFunctor.exists_forall_le {A : Type u} [PartialOrder A]
    {f : nerve A ⟶ (Δ[0] : SSet.{u})} (hf : IsLocalizationFunctor f) : ∃ m : A, ∀ a, a ≤ m := by
  obtain ⟨g, adj, -⟩ := hf
  obtain ⟨η, -⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨(g.app (op ⦋0⦌) z).obj 0, fun a ↦ ?_⟩
  have hz : f.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = z :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h : a ≤ (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (ComposableArrows.mk₀ a))).obj 0 :=
    leOfHom (nerve.homEquiv (η.component (ComposableArrows.mk₀ a)))
  rwa [hz] at h

/-- **HTT Warning 5.2.7.3, second assertion.** Some functor of small quasicategories is obtained
by inverting a collection of morphisms but is not a localization in the sense of
Definition 5.2.7.2. The witness is the projection of the walking span, the poset with a least
element and two incomparable elements above it, to a point. -/
theorem exists_isLocalizationAt_not_isLocalizationFunctor :
    ∃ (C D : SSet.{u}) (_ : C.Quasicategory) (_ : D.Quasicategory) (f : C ⟶ D)
      (S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop),
      IsLocalizationAt S f ∧ ¬ IsLocalizationFunctor f := by
  let A := WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1})
  refine ⟨nerve A, Δ[0], inferInstance, inferInstance, SSet.const (stdSimplex.obj₀Equiv.symm 0),
    fun _ _ _ ↦ True, isLocalizationAt_nerve_point (isInitialBot (α := A)) _, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h.exists_forall_le
  have h₁ := hm ((Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : A)
  have h₂ := hm ((Sum.inr PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : A)
  induction m using WithBot.recBotCoe with
  | bot => exact absurd h₁ (WithBot.not_coe_le_bot _)
  | coe m =>
    rcases m with m | m
    · exact Sum.not_inr_le_inl (WithBot.coe_le_coe.1 h₂)
    · exact Sum.not_inl_le_inr (WithBot.coe_le_coe.1 h₁)

end

end HigherToposTheory
