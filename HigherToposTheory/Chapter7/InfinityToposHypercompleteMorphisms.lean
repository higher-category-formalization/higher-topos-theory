module

public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.HypercompleteMorphismDescent

import HigherToposTheory.Chapter5.SaturatedClosure
import HigherToposTheory.Chapter5.SaturatedClassExamples
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Hypercomplete morphisms of an ∞-topos

Let `X` be an ∞-topos. We specialize the results on hypercomplete morphisms to `X`.

* `IsInfinityTopos.isHypercompleteMorphism_iff_of_coproduct`:
  [HTT Remark 6.5.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691). A morphism
  `f : x ⟶ y` is hypercomplete if its base changes along a small family of morphisms `yᵢ ⟶ y` are
  hypercomplete, provided that the induced morphism from the coproduct of the `yᵢ` to `y` is an
  effective epimorphism.
* `IsInfinityTopos.isHypercompleteMorphism_iff_mem_hypercompletion`: a morphism is hypercomplete
  exactly when it is a hypercomplete object of the slice over its target, as in
  [HTT Remark 6.5.2.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691).
* `IsInfinityTopos.isSaturated_connectiveEdges`: the `n`-connective morphisms form a saturated class
  for every `n`. For `n = ∞` this is the first assertion of HTT Remark 6.5.2.21.
* `IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete_iff`: the factorization
  system of HTT Remark 6.5.2.21 exists if and only if the objects of the slices have localizations
  to the hypercomplete objects with `∞`-connective units. The module
  `HigherToposTheory.Chapter7.HypercompletionExistence` shows that this holds in every ∞-topos.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_nerve_discrete (I : Type (u + 1)) [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I) : SSet.{u + 1}) := by
  intro n
  refine small_of_injective (β := I) (f := fun F : ComposableArrows (Discrete I) n.unop.len ↦
    (F.obj 0).as) fun F G h ↦ ?_
  have key (F : ComposableArrows (Discrete I) n.unop.len) (i) : F.obj i = F.obj 0 :=
    Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))).symm
  exact CategoryTheory.Functor.ext
    (fun i ↦ (key F i).trans ((Discrete.ext h).trans (key G i).symm))
    fun _ _ _ ↦ Subsingleton.elim _ _

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Remark 6.5.2.21.** A morphism `f : x ⟶ y` of an ∞-topos is hypercomplete if and only if it
is a hypercomplete object of the slice over `y`. -/
theorem IsInfinityTopos.isHypercompleteMorphism_iff_mem_hypercompletion
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y) :
    IsHypercompleteMorphism f ↔ overcategoryVertex f ∈ (hypercompletion
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (op ⦋0⦌) :=
  HigherToposTheory.isHypercompleteMorphism_iff_mem_hypercompletion
    hX.connectivityAmbient.exists_isInfinityColimit f

/-- **HTT Remark 6.5.2.22**, for one effective epimorphism. In a pullback square of an ∞-topos with
left side `f'`, right side `f` and bottom side an effective epimorphism, `f'` is hypercomplete if
and only if `f` is. -/
theorem IsInfinityTopos.isHypercompleteMorphism_iff_of_isPullbackSquare
    (hX : IsInfinityTopos.{u, u + 1} X) {x' x y' y : X _⦋0⦌} {f' : Edge x' y'} {q' : Edge x' x}
    {q : Edge y' y} {f : Edge x y} {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs : IsPullbackSquare s)
    (h : IsSquareWithSides s f' q' q f) (hq : IsEffectiveEpimorphism q) :
    IsHypercompleteMorphism f' ↔ IsHypercompleteMorphism f :=
  hX.connectivityAmbient.isHypercompleteMorphism_iff_of_isPullbackSquare hs h hq

/-- **HTT Remark 6.5.2.22.** Let `f : x ⟶ y` be a morphism of an ∞-topos and let `qᵢ : yᵢ ⟶ y` be a
small family of morphisms. Let `c` exhibit an object as the coproduct of the `yᵢ` with coprojections
`jᵢ`, and let `p` be the morphism from the coproduct to `y` induced by the `qᵢ`. If `p` is an
effective epimorphism and the base change `f'ᵢ` of `f` along `qᵢ` is hypercomplete for every `i`,
then `f` is hypercomplete. The converse holds too. -/
theorem IsInfinityTopos.isHypercompleteMorphism_iff_of_coproduct
    (hX : IsInfinityTopos.{u, u + 1} X) {I : Type (u + 1)} [Small.{u} I]
    {c : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X} (hc : IsColimitDiagram c)
    {x y : X _⦋0⦌} {f : Edge x y} {x' y' : I → X _⦋0⦌} {j : ∀ i, Edge (y' i) (colimitConeApex c)}
    (hj : ∀ i, (j i).edge =
      (colimitConeLeg c (SSet.yonedaEquiv (discreteNerveVertex I i))).edge)
    {p : Edge (colimitConeApex c) y} (hp : IsEffectiveEpimorphism p) {q : ∀ i, Edge (y' i) y}
    (hq : ∀ i, homMk (j i) ≫ homMk p = homMk (q i))
    {f' : ∀ i, Edge (x' i) (y' i)} {q' : ∀ i, Edge (x' i) x}
    {s : I → ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X)} (hs : ∀ i, IsPullbackSquare (s i))
    (h : ∀ i, IsSquareWithSides (s i) (f' i) (q' i) (q i) f) :
    (∀ i, IsHypercompleteMorphism (f' i)) ↔ IsHypercompleteMorphism f := by
  have := small_nerve_discrete I
  exact hX.connectivityAmbient.isHypercompleteMorphism_iff_of_coproduct
    (hX.hasSmallUniversalColimits _) (fun d ↦ by
      obtain ⟨k, hk, hk'⟩ := hX.admitsSmallColimits d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨k, hk⟩, ?_⟩
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hk') hc hj hp hq hs h

omit [X.Quasicategory] in
private theorem isNConnective_top_iff_forall {x y : X _⦋0⦌} (f : Edge x y) :
    IsNConnective ⊤ f ↔ ∀ m : ℕ, IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  ⟨fun h _ ↦ h.mono le_top, fun h ↦ ⟨(h 0).1, fun k _ ↦
    (h (k + 1)).2 k (by exact_mod_cast k.lt_succ_self)⟩⟩

/-- **HTT Remark 6.5.2.21**, first assertion. The `∞`-connective morphisms of an ∞-topos form a
saturated class. The same holds for the `n`-connective morphisms, for every `n`: they are the left
class of a factorization system if `n` is finite, and the `∞`-connective morphisms are those which
are `n`-connective for all finite `n`. -/
theorem IsInfinityTopos.isSaturated_connectiveEdges (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) : IsSaturated.{u + 1, u} (connectiveEdges X n) := by
  have key (k : ℤ) (hk : -2 ≤ k) :
      IsSaturated.{u + 1, u} (connectiveEdges X (connectivityDegreeOfInt (k + 1))) :=
    (hX.isFactorizationSystem_connective_truncated hk).isSaturated_left hX.admitsSmallColimits
  have key' (m : ℕ) :
      IsSaturated.{u + 1, u} (connectiveEdges X ((m : WithTop ℕ) : WithBot (WithTop ℕ))) := by
    simpa using key (m - 1) (by lia)
  induction n with
  | bot => simpa [connectivityDegreeOfInt_of_neg] using key (-2) le_rfl
  | coe n =>
    induction n with
    | top =>
      have h : connectiveEdges X ⊤ =
          ⋂ m : ℕ, connectiveEdges X ((m : WithTop ℕ) : WithBot (WithTop ℕ)) :=
        Set.ext fun f ↦ by
          rw [Set.mem_iInter]
          exact isNConnective_top_iff_forall _
      exact h ▸ isSaturated_iInter _ key'
    | coe m => exact key' m

/-- The factorization system of **HTT Remark 6.5.2.21** and localizations. In an ∞-topos the
`∞`-connective and the hypercomplete morphisms form a factorization system if and only if for every
morphism `f : x ⟶ y` the object `f` of the slice over `y` has a localization with respect to the
hypercomplete objects of the slice whose unit is `∞`-connective. So this is a reformulation: it does
not prove that the factorization system exists. HTT gets the factorization system from
[HTT Proposition 5.5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504), because the
class of `∞`-connective morphisms is saturated and of small generation
([HTT Proposition 6.5.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=686)). The existence
is `IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete` in
`HigherToposTheory.Chapter7.HypercompletionExistence`. -/
theorem IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete_iff
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsFactorizationSystem (connectiveEdges X ⊤) (hypercompleteEdges X) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
        ∃ (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (e : Edge (overcategoryVertex f) w), IsNConnective ⊤ e ∧
            IsLocalizationMorphism (fun z : (simplicialOvercategory
              (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory ↦
                IsLocal (infinityConnectiveEdges _) (HomotopyCategory.objEquiv z))
              (SSet.yonedaEquiv.symm e.edge) :=
  hX.connectivityAmbient.isFactorizationSystem_infinityConnective_hypercomplete_iff

end

end HigherToposTheory
