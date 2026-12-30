module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorization
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Connective morphisms and truncated objects in an ∞-topos

We specialize the results on connective morphisms and truncated objects to an ∞-topos `X`.

- `IsInfinityTopos.isIso_nativePrecomposition_overcategoryVertex`: one direction of
  [HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680), in all degrees.
- `IsInfinityTopos.isEffectiveEpimorphism_iff_nativePrecomposition`: both directions for effective
  epimorphisms, which are the `0`-connective morphisms.
- `IsInfinityTopos.isEffectiveEpimorphism_of_isPushout`: effective epimorphisms are stable under
  pushouts, the case `n = 0` of
  [HTT Corollary 6.5.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=682).
- `IsInfinityTopos.mem_hypercompletion_of_isTruncatedObject`: truncated objects are hypercomplete,
  [HTT Lemma 6.5.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687).

For the second and third result we need Čech nerves. They exist because `X` has small limits
(`IsInfinityTopos.exists_isLimitDiagram`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (simplicialJoinInr)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_isLimitDiagram_functorSpaces {J K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} J] (q : J ⟶ (ihom K).obj spaces.{u}) :
    ∃ c : simplicialLeftCone J ⟶ (ihom K).obj spaces.{u},
      simplicialJoinInr _ _ ≫ c = q ∧ IsLimitDiagram c :=
  exists_limitDiagram_functorSimplicialSet q fun a ↦ by
    obtain ⟨c, hc, -, hl⟩ := exists_limitDiagram_spaces (q ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hl⟩

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- An ∞-topos has all small limits. -/
theorem exists_isLimitDiagram (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (d : K ⟶ X) :
    ∃ q : simplicialLeftCone K ⟶ X, simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨C, hC, L, R, hAdj, hR, -, -⟩ := hX
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact ReflectiveTargetLimits.exists_target_limit
    (hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp) :
      IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom))
    (hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1)
    exists_isLimitDiagram_functorSpaces d

/-- Every morphism of an ∞-topos has a Čech nerve. -/
private theorem exists_cechNerve (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V f :=
  exists_isCechNerveOf_of_hasZeroTruncationLimits
    (GroupoidResolution.hasZeroTruncationLimits_of_smallLimits fun K hK D ↦ by
      let : FunctorToTypes.Small.{u} K := fun d ↦ by
        have := hK d
        exact @small_lift (K.obj d) this
      exact hX.exists_isLimitDiagram D) f

/-- **HTT Corollary 6.5.1.14**, one direction, in an ∞-topos. If `f : x ⟶ y` is
`(n + 1)`-connective and `w` is an `n`-truncated object of the slice `X_{/y}`, then
`Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence. -/
theorem isIso_nativePrecomposition_overcategoryVertex (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    {x y : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    {f : Edge x y} (hf : IsNConnective (connectivityDegreeOfInt (n + 1)) f)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hw : IsTruncatedObject n w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) :=
  hX.connectivityAmbient.isIso_nativePrecomposition_overcategoryVertex hf e hw

/-- **HTT Corollary 6.5.1.14 in degree zero.** A morphism `f : x ⟶ y` of an ∞-topos is an effective
epimorphism if and only if `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for every
`(-1)`-truncated object `w` of the slice `X_{/y}`. -/
theorem isEffectiveEpimorphism_iff_nativePrecomposition (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    {f : Edge x y} (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y))) :
    IsEffectiveEpimorphism f ↔ ∀ w, IsTruncatedObject (-1) w →
      IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) := by
  obtain ⟨V, hV⟩ := hX.exists_cechNerve f
  exact hX.connectivityAmbient.isEffectiveEpimorphism_iff_nativePrecomposition hV e

/-- **HTT Corollary 6.5.1.17 in degree zero.** In an ∞-topos, a pushout `g` of an effective
epimorphism `f` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_isPushout (hX : IsInfinityTopos.{u, u + 1} X)
    {x x' y y' : X _⦋0⦌} {f : Edge x x'} {g : Edge y y'}
    {F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hF₀ : edgeOfArrowVertex (edgeSource F) = SSet.yonedaEquiv.symm f.edge)
    (hF₁ : edgeOfArrowVertex (edgeTarget F) = SSet.yonedaEquiv.symm g.edge)
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism g := by
  obtain ⟨V, hV⟩ := hX.exists_cechNerve g
  exact hX.connectivityAmbient.isEffectiveEpimorphism_of_isPushout hF hF₀ hF₁ hV hf

/-- **HTT Lemma 6.5.2.9.** Every truncated object of an ∞-topos is hypercomplete. -/
theorem mem_hypercompletion_of_isTruncatedObject (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    {x : X _⦋0⦌} (hx : IsTruncatedObject n x) : x ∈ (hypercompletion X).obj (op ⦋0⦌) :=
  hX.connectivityAmbient.mem_hypercompletion_of_isTruncatedObject hx

end IsInfinityTopos

end

end HigherToposTheory
