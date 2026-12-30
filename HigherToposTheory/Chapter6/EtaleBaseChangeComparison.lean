module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
public import HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.AdjointKanExtension
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Arrow-category deformation and base-change comparison for HTT Lemma 6.3.5.21

This module formalizes the resolution of the proof erratum in
[HTT Lemma 6.3.5.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646)
(April 9, 2017, printed pp. 628–629, proof continuation
[PDF p. 647](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=647)),
documented in Hub issue
[#3665](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665).

The printed statement of Lemma 6.3.5.21 (that `Shv̂(LTopᵒᵖ)` is an ∞-topos in `U` and that
restriction `F ↦ F_X` preserves `U`-small colimits and finite limits) is not refuted. Rather,
the proof's equivalence `(a) ⇔ (b) ⇒ (c) ⇔ (d)` has an endpoint/Kan-extension variance error:
printed `(b)` requires inverting common-target squares `(u, id_Z) : (v ∘ u) ⟶ v`, whereas
printed `(c)` asks for the source-endpoint map `S(id_X) ⟶ S(f)` and printed `(d)` asks for a
left Kan extension along the diagonal embedding `δ`.

## Main results

1. **Higher arrow-category deformation (`v ⊣ δ`) and dual source deformation (`δ ⊣ ev₀`)**:
   For any quasicategory `C` and any full subquasicategory `E = arrowSubcategory C P ⊆ Fun(Δ¹, C)`
   containing all identity arrows (`ContainsIdentities C P`), the pointwise-maximum deformation
   `H(f, t)(s) = f(max(s, t))` (`arrowTargetDeformation`) factors through `E` and yields a strict
   reflective adjunction `targetEval ⊣ identityArrowEmbedding` (`isUnit_targetDeformationUnit`,
   `isQuasicategoryLeftAdjoint_targetEval`, `isFullyFaithful_identityArrowEmbedding`,
   `isLocalizationFunctor_targetEval`) with unit component `η_f = (f, id_{v(f)}) : f ⟶ δ(v(f))`
   (`targetDeformationUnit_component_source`, `targetDeformationUnit_component_target`).
   Dually, the pointwise-minimum deformation `H'(f, t)(s) = f(min(s, t))`
   (`arrowSourceDeformation`) yields `identityArrowEmbedding ⊣ sourceEval`
   (`isQuasicategoryLeftAdjoint_identityArrowEmbedding_sourceEval`) and the canonical printed
   source-comparison edge `printedSourceComparisonEdge : δ(ev₀(f)) ⟶ f`.
2. **Corrected `(b) ⇔ (c) ⇔ (d)` on arbitrary quasicategories**:
   For arbitrary quasicategories `C, D` and any diagram `S : E ⟶ D`, the five conditions
   - `InvertsCommonTargetTriangles C P S` (printed `(b)` on commutative triangles of `P`-arrows),
   - `InvertsTargetEquivalences C P S` (`InvertsLocalizationEdges (targetEval C P) S`),
   - `InvertsTargetUnitComponents C P hId S` (corrected `(c)`: `S(f) ⟶ S(id_{v(f)})`),
   - `IsPointwiseRightKan (identityArrowImage C P hId) S` (corrected `(d)`: pointwise right Kan
     extension of `S|_{E₀}`), and
   - membership in the essential image of `v^*` (equivalently `AreHomotopic S (v ≫ δ ≫ S)`)
   are all equivalent (`corrected_conditions_tfae`). We also prove the true part of the printed
   proof: printed `(c)` is genuinely equivalent to printed `(d)` (pointwise left Kan extension)
   (`invertsPrintedSourceComparison_iff_isPointwiseLeftKan`).
3. **Direct functor-category adjunction `δ^* ⊣ v^*` and equivalence `Fun_η(E, D) ≃ Fun(C, D)`**:
   Whiskering the deformation gives `isUnit_functorRestrictionUnit` and
   `isQuasicategoryLeftAdjoint_identityRestriction`, and restricts to mutually inverse categorical
   equivalences `targetPrecomposition` and `identityRestrictionOnInverting` between `Fun(C, D)`
   and `targetInvertingFunctors C P D` (`isCategoricalEquivalence_targetPrecomposition`,
   `isCategoricalEquivalence_identityRestrictionOnInverting`). Given any family of fiber functors
   `fiberIn i : (X i).op ⟶ E`, this equivalence restricts cleanly to the fiberwise small-limit
   sheaf subcategories (`isCategoricalEquivalence_sheafTargetPrecomposition`,
   `isCategoricalEquivalence_sheafIdentityRestriction`), matching
   `UniversalToposSheafMorphisms.sheavesOnLTop`.
4. **Formal refutation of printed `(b) ⇒ (c)` and `(b) ⇒ (d)`**:
   On the walking arrow `C = Δ[1]`, `D = Δ[1]`, `S = targetEval Δ[1] ⊤` satisfies printed `(b)`
   and all corrected conditions, yet fails printed `(c)` (`refute_printed_b_implies_c_arrow`) and
   fails printed `(d)` (`refute_printed_b_implies_leftKan_arrow`). A nondegenerate ∞-topos
   separation witness on `spaces.{u} ⊗ spaces.{u} ⟶ spaces.{u}`
   (`nondegenerate_spacesProd_printed_c_failure`) shows that postcomposition with the projection
   `pr₁` identifies the non-homotopic endofunctors `𝟙` and `pr₁ ≫ diag` (disagreeing at
   `(onePointSpace, emptySpace)`), confirming that no degenerate-topos convention is involved.

## Attribution

The erratum analysis, correction, counterexamples, and higher arrow-category deformation proof
are adapted from the mathematical proofs posted by **Yonoha** (Keima Akasaka) on Hub issue `#3665`:
- Erratum analysis, corrected `(b)–(d)`, and degenerate/nondegenerate counterexamples:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665
- Ordinary right-Kan comparison donor:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-7968443533
- All-degree higher arrow-category deformation `H(f, t)(s) = f(max(s, t))`, strict reflective
  adjunction `v ⊣ δ`, direct functor-category equivalence `δ^* : Fun_η(E, D) ≃ Fun(C, D) : v^*`,
  and fiberwise sheaf restriction:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-8026517086
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint quasicategory_op simplicialHomotopyOfCylinder)
open HigherToposTheory.UniversalToposSheafMorphisms
  (PreservesSmallLimits sheavesOnLTop mem_sheavesOnLTop_obj_zero
    IsToposPresheafSheaf restrictToTopos)
open SSet.HomotopyCategory (homMk homMk_comp_homMk mk)
open scoped Simplicial CategoryTheory.Prod

set_option autoImplicit false

universe u v w

namespace HigherToposTheory.EtaleBaseChangeComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pointwise max/min interval maps and arrow-category deformations -/

/-- Local helper constructing an `SSet.Homotopy` whose underlying cylinder `.h` is definitionally
equal to the given map `K`. -/
private def mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (K : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ K = f) (h₁ : SSet.ι₁ ≫ K = g) :
    SSet.Homotopy f g where
  h := K
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- The pointwise-maximum simplicial map `Δ¹ × Δ¹ ⟶ Δ¹`, `(s, t) ↦ max(s, t)`. -/
@[expose] def maxInterval : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun j ↦ max (x.1.down.toOrderHom j) (x.2.down.toOrderHom j), fun _ _ h ↦
      max_le_max (x.1.down.toOrderHom.monotone h) (x.2.down.toOrderHom.monotone h)⟩)
  naturality {_ _} _ := rfl

/-- The pointwise-minimum simplicial map `Δ¹ × Δ¹ ⟶ Δ¹`, `(s, t) ↦ min(s, t)`. -/
@[expose] def minInterval : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun j ↦ min (x.1.down.toOrderHom j) (x.2.down.toOrderHom j), fun _ _ h ↦
      min_le_min (x.1.down.toOrderHom.monotone h) (x.2.down.toOrderHom.monotone h)⟩)
  naturality {_ _} _ := rfl

/-- The identity-arrow embedding `C ⟶ Fun(Δ¹, C)` sending each simplex to the constant arrow
simplex. -/
@[expose] def constArrowFunctor (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

@[reassoc (attr := simp)]
theorem constArrowFunctor_comp_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constArrowFunctor C ≫ arrowEndpoint C i = 𝟙 C := by
  change constArrowFunctor C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C = 𝟙 C
  rw [← Category.id_comp (constArrowFunctor C), comp_evalAtVertex, Category.id_comp,
    constArrowFunctor, uncurry_curry, CartesianMonoidalCategory.lift_snd]

theorem constArrowFunctor_app_zero (C : SSet.{u}) (x : C _⦋0⦌) :
    (constArrowFunctor C).app (op ⦋0⦌) x = functionSpaceVertexEquiv Δ[1] C (SSet.const x) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm ((constArrowFunctor C).app (op ⦋0⦌) x) =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ constArrowFunctor C := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [h1, constArrowFunctor, uncurry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have h2 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] C (SSet.const x)) =
      e.inv ≫ curry' (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) := by
    simp [functionSpaceVertexEquiv, e]
  rw [h2, uncurry_natural_left, curry', uncurry_curry, SSet.comp_const, SSet.comp_const]

@[reassoc (attr := simp)]
theorem ι₀_comp_maxInterval :
    (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ maxInterval = 𝟙 Δ[1] := by
  ext ⟨⟨n⟩⟩ s i
  change (max (s.down.toOrderHom i) 0).val = (s.down.toOrderHom i).val
  exact congrArg Fin.val (max_eq_left (Fin.zero_le _))

@[reassoc (attr := simp)]
theorem ι₁_comp_maxInterval :
    (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ maxInterval =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  ext ⟨⟨n⟩⟩ s i
  change (max (s.down.toOrderHom i) 1).val = (1 : Fin 2).val
  exact congrArg Fin.val (max_eq_right (Fin.le_last _))

@[reassoc (attr := simp)]
theorem leftZero_comp_maxInterval :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      maxInterval = 𝟙 Δ[1] := by
  ext ⟨⟨n⟩⟩ t i
  change (max 0 (t.down.toOrderHom i)).val = (t.down.toOrderHom i).val
  exact congrArg Fin.val (max_eq_right (Fin.zero_le _))

@[reassoc (attr := simp)]
theorem leftOne_comp_maxInterval :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      maxInterval = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  ext ⟨⟨n⟩⟩ t i
  change (max 1 (t.down.toOrderHom i)).val = (1 : Fin 2).val
  exact congrArg Fin.val (max_eq_left (Fin.le_last _))

@[reassoc (attr := simp)]
theorem ι₀_comp_minInterval :
    (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ minInterval =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext ⟨⟨n⟩⟩ s i
  change (min (s.down.toOrderHom i) 0).val = (0 : Fin 2).val
  exact congrArg Fin.val (min_eq_right (Fin.zero_le _))

@[reassoc (attr := simp)]
theorem ι₁_comp_minInterval :
    (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ minInterval = 𝟙 Δ[1] := by
  ext ⟨⟨n⟩⟩ s i
  change (min (s.down.toOrderHom i) 1).val = (s.down.toOrderHom i).val
  exact congrArg Fin.val (min_eq_left (Fin.le_last _))

@[reassoc (attr := simp)]
theorem leftZero_comp_minInterval :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      minInterval = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext ⟨⟨n⟩⟩ t i
  change (min 0 (t.down.toOrderHom i)).val = (0 : Fin 2).val
  exact congrArg Fin.val (min_eq_left (Fin.zero_le _))

@[reassoc (attr := simp)]
theorem leftOne_comp_minInterval :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      minInterval = 𝟙 Δ[1] := by
  ext ⟨⟨n⟩⟩ t i
  change (min 1 (t.down.toOrderHom i)).val = (t.down.toOrderHom i).val
  exact congrArg Fin.val (min_eq_right (Fin.le_last _))

/-- The arrow-category cylinder deformation `H : Fun(Δ¹, C) ⊗ Δ¹ ⟶ Fun(Δ¹, C)` given by
`H(f, t)(s) = f(max(s, t))`. At `t = 0` it is the identity, and at `t = 1` it collapses every
arrow `f` to `id_{f(1)}`. -/
@[expose] def arrowTargetDeformation (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  curry (lift
    (lift (fst Δ[1] (Arr ⊗ Δ[1])) (snd Δ[1] (Arr ⊗ Δ[1]) ≫ snd Arr Δ[1]) ≫ maxInterval)
    (snd Δ[1] (Arr ⊗ Δ[1]) ≫ fst Arr Δ[1]) ≫ (ihom.ev Δ[1]).app C)

/-- The dual arrow-category cylinder deformation `H' : Fun(Δ¹, C) ⊗ Δ¹ ⟶ Fun(Δ¹, C)` given by
`H'(f, t)(s) = f(min(s, t))`. At `t = 0` it collapses every arrow `f` to `id_{f(0)}`, and at
`t = 1` it is the identity. -/
@[expose] def arrowSourceDeformation (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  curry (lift
    (lift (fst Δ[1] (Arr ⊗ Δ[1])) (snd Δ[1] (Arr ⊗ Δ[1]) ≫ snd Arr Δ[1]) ≫ minInterval)
    (snd Δ[1] (Arr ⊗ Δ[1]) ≫ fst Arr Δ[1]) ≫ (ihom.ev Δ[1]).app C)

private theorem uncurry_arrowTargetDeformation_comp {C T : SSet.{u}}
    (p : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (q : T ⟶ Δ[1]) :
    uncurry (lift p q ≫ arrowTargetDeformation C) =
      lift (lift (fst Δ[1] T) (snd Δ[1] T ≫ q) ≫ maxInterval) (snd Δ[1] T ≫ p) ≫
        (ihom.ev Δ[1]).app C := by
  rw [arrowTargetDeformation, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

private theorem uncurry_arrowSourceDeformation_comp {C T : SSet.{u}}
    (p : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (q : T ⟶ Δ[1]) :
    uncurry (lift p q ≫ arrowSourceDeformation C) =
      lift (lift (fst Δ[1] T) (snd Δ[1] T ≫ q) ≫ minInterval) (snd Δ[1] T ≫ p) ≫
        (ihom.ev Δ[1]).app C := by
  rw [arrowSourceDeformation, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

private theorem arrowEndpoint_eq_eval {C : SSet.{u}} (i : Fin 2) :
    arrowEndpoint C i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) C :=
  rfl

@[reassoc (attr := simp)]
theorem ι₀_comp_arrowTargetDeformation (C : SSet.{u}) :
    SSet.ι₀ ≫ arrowTargetDeformation C = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj C) := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  apply MonoidalClosed.uncurry_injective
  have hι : (SSet.ι₀ : Arr ⟶ Arr ⊗ Δ[1]) =
      lift (𝟙 Arr) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := rfl
  rw [hι, uncurry_arrowTargetDeformation_comp, uncurry_id_eq_ev]
  have h1 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      maxInterval = fst Δ[1] Arr := by
    have h2 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        fst Δ[1] Arr ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ι₀_comp_maxInterval, Category.comp_id]
  rw [h1, Category.comp_id]
  have h3 : lift (fst Δ[1] Arr) (snd Δ[1] Arr) = 𝟙 (Δ[1] ⊗ Arr) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h3, Category.id_comp]

@[reassoc (attr := simp)]
theorem ι₁_comp_arrowTargetDeformation (C : SSet.{u}) :
    SSet.ι₁ ≫ arrowTargetDeformation C = arrowEndpoint C 1 ≫ constArrowFunctor C := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  apply MonoidalClosed.uncurry_injective
  have hι : (SSet.ι₁ : Arr ⟶ Arr ⊗ Δ[1]) =
      lift (𝟙 Arr) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := rfl
  rw [hι, uncurry_arrowTargetDeformation_comp, constArrowFunctor, uncurry_natural_left,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, arrowEndpoint_eq_eval,
    ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  have h1 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      maxInterval = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    have h2 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        fst Δ[1] Arr ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ι₁_comp_maxInterval, SSet.comp_const]
  rw [h1, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

@[reassoc (attr := simp)]
theorem arrowTargetDeformation_comp_target (C : SSet.{u}) :
    arrowTargetDeformation C ≫ arrowEndpoint C 1 =
      fst ((ihom (Δ[1] : SSet.{u})).obj C) Δ[1] ≫ arrowEndpoint C 1 := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  rw [arrowEndpoint_eq_eval, comp_evalAtVertex, ← Category.id_comp (evalAtVertex _ C),
    comp_evalAtVertex, uncurry_id_eq_ev]
  have hid : arrowTargetDeformation C = lift (fst Arr Δ[1]) (snd Arr Δ[1]) ≫ arrowTargetDeformation C := by
    rw [show lift (fst Arr Δ[1]) (snd Arr Δ[1]) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.id_comp]
  rw [hid, uncurry_arrowTargetDeformation_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Arr ⊗ Δ[1])) ≫
      lift (fst Δ[1] (Arr ⊗ Δ[1])) (snd Δ[1] (Arr ⊗ Δ[1]) ≫ snd Arr Δ[1]) ≫ maxInterval =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Arr ⊗ Δ[1])) ≫
        lift (fst Δ[1] (Arr ⊗ Δ[1])) (snd Δ[1] (Arr ⊗ Δ[1]) ≫ snd Arr Δ[1]) =
        snd Arr Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h2, Category.assoc, leftOne_comp_maxInterval, SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    exact h1
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]

@[reassoc (attr := simp)]
theorem constArrowFunctor_whiskerRight_arrowTargetDeformation (C : SSet.{u}) :
    (constArrowFunctor C ▷ (Δ[1] : SSet.{u})) ≫ arrowTargetDeformation C =
      fst C Δ[1] ≫ constArrowFunctor C := by
  let δC := constArrowFunctor C
  apply MonoidalClosed.uncurry_injective
  have hw : (δC ▷ (Δ[1] : SSet.{u})) = lift (fst C Δ[1] ≫ δC) (snd C Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hw, uncurry_arrowTargetDeformation_comp, uncurry_natural_left,
    show uncurry δC = snd Δ[1] C from uncurry_curry _,
    CartesianMonoidalCategory.whiskerLeft_snd]
  have hcomp : lift (lift (fst Δ[1] (C ⊗ Δ[1])) (snd Δ[1] (C ⊗ Δ[1]) ≫ snd C Δ[1]) ≫ maxInterval)
      (snd Δ[1] (C ⊗ Δ[1]) ≫ fst C Δ[1] ≫ δC) =
      lift (lift (fst Δ[1] (C ⊗ Δ[1])) (snd Δ[1] (C ⊗ Δ[1]) ≫ snd C Δ[1]) ≫ maxInterval)
        (snd Δ[1] (C ⊗ Δ[1]) ≫ fst C Δ[1]) ≫ (Δ[1] ◁ δC) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hcomp, Category.assoc, ← uncurry_eq, show uncurry δC = snd Δ[1] C from uncurry_curry _]
  exact CartesianMonoidalCategory.lift_snd _ _

@[reassoc (attr := simp)]
theorem ι₀_comp_arrowSourceDeformation (C : SSet.{u}) :
    SSet.ι₀ ≫ arrowSourceDeformation C = arrowEndpoint C 0 ≫ constArrowFunctor C := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  apply MonoidalClosed.uncurry_injective
  have hι : (SSet.ι₀ : Arr ⟶ Arr ⊗ Δ[1]) =
      lift (𝟙 Arr) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := rfl
  rw [hι, uncurry_arrowSourceDeformation_comp, constArrowFunctor, uncurry_natural_left,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, arrowEndpoint_eq_eval,
    ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  have h1 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      minInterval = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    have h2 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        fst Δ[1] Arr ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ι₀_comp_minInterval, SSet.comp_const]
  rw [h1, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

@[reassoc (attr := simp)]
theorem ι₁_comp_arrowSourceDeformation (C : SSet.{u}) :
    SSet.ι₁ ≫ arrowSourceDeformation C = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj C) := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  apply MonoidalClosed.uncurry_injective
  have hι : (SSet.ι₁ : Arr ⟶ Arr ⊗ Δ[1]) =
      lift (𝟙 Arr) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := rfl
  rw [hι, uncurry_arrowSourceDeformation_comp, uncurry_id_eq_ev]
  have h1 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      minInterval = fst Δ[1] Arr := by
    have h2 : lift (fst Δ[1] Arr) (snd Δ[1] Arr ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        fst Δ[1] Arr ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ι₁_comp_minInterval, Category.comp_id]
  rw [h1, Category.comp_id]
  have h3 : lift (fst Δ[1] Arr) (snd Δ[1] Arr) = 𝟙 (Δ[1] ⊗ Arr) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h3, Category.id_comp]

@[reassoc (attr := simp)]
theorem arrowSourceDeformation_comp_source (C : SSet.{u}) :
    arrowSourceDeformation C ≫ arrowEndpoint C 0 =
      fst ((ihom (Δ[1] : SSet.{u})).obj C) Δ[1] ≫ arrowEndpoint C 0 := by
  let Arr := (ihom (Δ[1] : SSet.{u})).obj C
  rw [arrowEndpoint_eq_eval, comp_evalAtVertex, ← Category.id_comp (evalAtVertex _ C),
    comp_evalAtVertex, uncurry_id_eq_ev]
  have hid : arrowSourceDeformation C = lift (fst Arr Δ[1]) (snd Arr Δ[1]) ≫ arrowSourceDeformation C := by
    rw [show lift (fst Arr Δ[1]) (snd Arr Δ[1]) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.id_comp]
  rw [hid, uncurry_arrowSourceDeformation_comp, ← Category.assoc, ← Category.assoc]
  congr 1

@[reassoc (attr := simp)]
theorem constArrowFunctor_whiskerRight_arrowSourceDeformation (C : SSet.{u}) :
    (constArrowFunctor C ▷ (Δ[1] : SSet.{u})) ≫ arrowSourceDeformation C =
      fst C Δ[1] ≫ constArrowFunctor C := by
  let δC := constArrowFunctor C
  apply MonoidalClosed.uncurry_injective
  have hw : (δC ▷ (Δ[1] : SSet.{u})) = lift (fst C Δ[1] ≫ δC) (snd C Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hw, uncurry_arrowSourceDeformation_comp, uncurry_natural_left,
    show uncurry δC = snd Δ[1] C from uncurry_curry _,
    CartesianMonoidalCategory.whiskerLeft_snd]
  have hcomp : lift (lift (fst Δ[1] (C ⊗ Δ[1])) (snd Δ[1] (C ⊗ Δ[1]) ≫ snd C Δ[1]) ≫ minInterval)
      (snd Δ[1] (C ⊗ Δ[1]) ≫ fst C Δ[1] ≫ δC) =
      lift (lift (fst Δ[1] (C ⊗ Δ[1])) (snd Δ[1] (C ⊗ Δ[1]) ≫ snd C Δ[1]) ≫ minInterval)
        (snd Δ[1] (C ⊗ Δ[1]) ≫ fst C Δ[1]) ≫ (Δ[1] ◁ δC) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hcomp, Category.assoc, ← uncurry_eq, show uncurry δC = snd Δ[1] C from uncurry_curry _]
  exact CartesianMonoidalCategory.lift_snd _ _

/-! ### Section 2: Full arrow subcategories containing identities, `v ⊣ δ`, and `δ ⊣ ev₀` -/

section ArrowSubcategory

variable (C : SSet.{u}) (P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory)

/-- The full subquasicategory `E ⊆ Fun(Δ¹, C)` spanned by a class `P` of arrows in `C`. -/
abbrev arrowSubcategory : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) P

instance quasicategory_arrowSubcategory [C.Quasicategory] :
    (arrowSubcategory C P : SSet.{u}).Quasicategory := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  exact fullSubcategory_quasicategory P

/-- Source evaluation `ev₀ : E ⟶ C` on the full arrow subcategory `E ⊆ Fun(Δ¹, C)`. -/
@[expose] def sourceEval : (arrowSubcategory C P : SSet.{u}) ⟶ C :=
  (arrowSubcategory C P).ι ≫ arrowEndpoint C 0

/-- Target evaluation `ev₁ : E ⟶ C` on the full arrow subcategory `E ⊆ Fun(Δ¹, C)`. -/
@[expose] def targetEval : (arrowSubcategory C P : SSet.{u}) ⟶ C :=
  (arrowSubcategory C P).ι ≫ arrowEndpoint C 1

/-- The hypothesis that the arrow class `P` contains every identity arrow `id_x` in `C`. -/
@[expose] def ContainsIdentities : Prop :=
  ∀ x : C _⦋0⦌, P (mk ((constArrowFunctor C).app (op ⦋0⦌) x))

variable (hId : ContainsIdentities C P)

/-- The identity-arrow embedding `δ : C ⟶ E` sending `x` to `id_x`. -/
@[expose] def identityArrowEmbedding : C ⟶ (arrowSubcategory C P : SSet.{u}) :=
  Subcomplex.lift (constArrowFunctor C)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ hId x)

@[reassoc (attr := simp)]
theorem identityArrowEmbedding_ι :
    identityArrowEmbedding C P hId ≫ (arrowSubcategory C P).ι = constArrowFunctor C :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem identityArrowEmbedding_comp_targetEval :
    identityArrowEmbedding C P hId ≫ targetEval C P = 𝟙 C := by
  rw [targetEval, ← Category.assoc, identityArrowEmbedding_ι,
    constArrowFunctor_comp_arrowEndpoint]

@[reassoc (attr := simp)]
theorem identityArrowEmbedding_comp_sourceEval :
    identityArrowEmbedding C P hId ≫ sourceEval C P = 𝟙 C := by
  rw [sourceEval, ← Category.assoc, identityArrowEmbedding_ι,
    constArrowFunctor_comp_arrowEndpoint]

/-- Factorization of `arrowTargetDeformation` into the full arrow subcategory `E`. -/
@[expose] def restrictedTargetDeformation :
    (arrowSubcategory C P : SSet.{u}) ⊗ Δ[1] ⟶ (arrowSubcategory C P : SSet.{u}) :=
  Subcomplex.lift (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C) (by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨f, k⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases j
    · have h₀ : (SSet.ι₀ : (arrowSubcategory C P : SSet.{u}) ⟶ _) ≫
          (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C) =
          (arrowSubcategory C P).ι := by
        have h : SSet.ι₀ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
            (arrowSubcategory C P).ι ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, ι₀_comp_arrowTargetDeformation, Category.comp_id]
      have hx := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) f
      change ((((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C).app (op ⦋0⦌)
        (f, stdSimplex.obj₀Equiv.symm 0)) = f.val at hx
      exact hx.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 f.property
    · have h₁ : (SSet.ι₁ : (arrowSubcategory C P : SSet.{u}) ⟶ _) ≫
          (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C) =
          targetEval C P ≫ constArrowFunctor C := by
        have h : SSet.ι₁ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
            (arrowSubcategory C P).ι ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, ι₁_comp_arrowTargetDeformation, ← Category.assoc]
        rfl
      have hx := ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) f
      change ((((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C).app (op ⦋0⦌)
        (f, stdSimplex.obj₀Equiv.symm 1)) =
        (constArrowFunctor C).app (op ⦋0⦌) ((targetEval C P).app (op ⦋0⦌) f) at hx
      exact hx.symm ▸ hId _)

@[reassoc (attr := simp)]
theorem restrictedTargetDeformation_ι :
    restrictedTargetDeformation C P hId ≫ (arrowSubcategory C P).ι =
      ((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowTargetDeformation C :=
  Subcomplex.lift_ι _ _

/-- Factorization of `arrowSourceDeformation` into the full arrow subcategory `E`. -/
@[expose] def restrictedSourceDeformation :
    (arrowSubcategory C P : SSet.{u}) ⊗ Δ[1] ⟶ (arrowSubcategory C P : SSet.{u}) :=
  Subcomplex.lift (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C) (by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨f, k⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases j
    · have h₀ : (SSet.ι₀ : (arrowSubcategory C P : SSet.{u}) ⟶ _) ≫
          (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C) =
          sourceEval C P ≫ constArrowFunctor C := by
        have h : SSet.ι₀ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
            (arrowSubcategory C P).ι ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, ι₀_comp_arrowSourceDeformation, ← Category.assoc]
        rfl
      have hx := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) f
      change ((((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C).app (op ⦋0⦌)
        (f, stdSimplex.obj₀Equiv.symm 0)) =
        (constArrowFunctor C).app (op ⦋0⦌) ((sourceEval C P).app (op ⦋0⦌) f) at hx
      exact hx.symm ▸ hId _
    · have h₁ : (SSet.ι₁ : (arrowSubcategory C P : SSet.{u}) ⟶ _) ≫
          (((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C) =
          (arrowSubcategory C P).ι := by
        have h : SSet.ι₁ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
            (arrowSubcategory C P).ι ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, ι₁_comp_arrowSourceDeformation, Category.comp_id]
      have hx := ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) f
      change ((((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C).app (op ⦋0⦌)
        (f, stdSimplex.obj₀Equiv.symm 1)) = f.val at hx
      exact hx.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 f.property)

@[reassoc (attr := simp)]
theorem restrictedSourceDeformation_ι :
    restrictedSourceDeformation C P hId ≫ (arrowSubcategory C P).ι =
      ((arrowSubcategory C P).ι ▷ Δ[1]) ≫ arrowSourceDeformation C :=
  Subcomplex.lift_ι _ _

/-- The coherent unit transformation `η : 𝟙 E ⟶ targetEval ≫ identityArrowEmbedding` obtained
from the pointwise-maximum deformation on `E`. -/
def targetDeformationUnit :
    AdjunctionUnitTransformation (targetEval C P) (identityArrowEmbedding C P hId) :=
  mkHomotopy (restrictedTargetDeformation C P hId)
    ((cancel_mono (arrowSubcategory C P).ι).1 (by
      rw [Category.assoc, restrictedTargetDeformation_ι, Category.id_comp]
      have h : SSet.ι₀ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
          (arrowSubcategory C P).ι ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, h, Category.assoc, ι₀_comp_arrowTargetDeformation, Category.comp_id]))
    ((cancel_mono (arrowSubcategory C P).ι).1 (by
      rw [Category.assoc, restrictedTargetDeformation_ι, Category.assoc, identityArrowEmbedding_ι]
      have h : SSet.ι₁ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
          (arrowSubcategory C P).ι ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, h, Category.assoc, ι₁_comp_arrowTargetDeformation, ← Category.assoc]
      rfl))

@[simp]
theorem targetDeformationUnit_h :
    (targetDeformationUnit C P hId).h = restrictedTargetDeformation C P hId := by
  unfold targetDeformationUnit mkHomotopy
  rfl

/-- The coherent counit homotopy `ε : sourceEval ≫ identityArrowEmbedding ⟶ 𝟙 E` obtained from
the pointwise-minimum deformation on `E` (matching the printed source comparison `(id_X, f)`). -/
def sourceDeformationCounit :
    SSet.Homotopy (sourceEval C P ≫ identityArrowEmbedding C P hId)
      (𝟙 (arrowSubcategory C P : SSet.{u})) :=
  mkHomotopy (restrictedSourceDeformation C P hId)
    ((cancel_mono (arrowSubcategory C P).ι).1 (by
      rw [Category.assoc, restrictedSourceDeformation_ι, Category.assoc, identityArrowEmbedding_ι]
      have h : SSet.ι₀ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
          (arrowSubcategory C P).ι ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, h, Category.assoc, ι₀_comp_arrowSourceDeformation, ← Category.assoc]
      rfl))
    ((cancel_mono (arrowSubcategory C P).ι).1 (by
      rw [Category.assoc, restrictedSourceDeformation_ι, Category.id_comp]
      have h : SSet.ι₁ ≫ ((arrowSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) =
          (arrowSubcategory C P).ι ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, h, Category.assoc, ι₁_comp_arrowSourceDeformation, Category.comp_id]))

@[simp]
theorem sourceDeformationCounit_h :
    (sourceDeformationCounit C P hId).h = restrictedSourceDeformation C P hId := by
  unfold sourceDeformationCounit mkHomotopy
  rfl

@[reassoc (attr := simp)]
theorem targetDeformationUnit_h_comp_targetEval :
    (targetDeformationUnit C P hId).h ≫ targetEval C P =
      fst (arrowSubcategory C P : SSet.{u}) Δ[1] ≫ targetEval C P := by
  change restrictedTargetDeformation C P hId ≫ (arrowSubcategory C P).ι ≫ arrowEndpoint C 1 = _
  rw [← Category.assoc, restrictedTargetDeformation_ι, Category.assoc,
    arrowTargetDeformation_comp_target, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rfl

@[reassoc (attr := simp)]
theorem identityArrowEmbedding_whiskerRight_targetDeformationUnit_h :
    (identityArrowEmbedding C P hId ▷ (Δ[1] : SSet.{u})) ≫ (targetDeformationUnit C P hId).h =
      fst C Δ[1] ≫ identityArrowEmbedding C P hId := by
  apply (cancel_mono (arrowSubcategory C P).ι).1
  change ((identityArrowEmbedding C P hId ▷ Δ[1]) ≫ restrictedTargetDeformation C P hId) ≫
    (arrowSubcategory C P).ι = _
  rw [Category.assoc, restrictedTargetDeformation_ι, Category.assoc, identityArrowEmbedding_ι,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, identityArrowEmbedding_ι,
    constArrowFunctor_whiskerRight_arrowTargetDeformation]

@[reassoc (attr := simp)]
theorem sourceDeformationCounit_h_comp_sourceEval :
    (sourceDeformationCounit C P hId).h ≫ sourceEval C P =
      fst (arrowSubcategory C P : SSet.{u}) Δ[1] ≫ sourceEval C P := by
  change restrictedSourceDeformation C P hId ≫ (arrowSubcategory C P).ι ≫ arrowEndpoint C 0 = _
  rw [← Category.assoc, restrictedSourceDeformation_ι, Category.assoc,
    arrowSourceDeformation_comp_source, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rfl

@[reassoc (attr := simp)]
theorem identityArrowEmbedding_whiskerRight_sourceDeformationCounit_h :
    (identityArrowEmbedding C P hId ▷ (Δ[1] : SSet.{u})) ≫ (sourceDeformationCounit C P hId).h =
      fst C Δ[1] ≫ identityArrowEmbedding C P hId := by
  apply (cancel_mono (arrowSubcategory C P).ι).1
  change ((identityArrowEmbedding C P hId ▷ Δ[1]) ≫ restrictedSourceDeformation C P hId) ≫
    (arrowSubcategory C P).ι = _
  rw [Category.assoc, restrictedSourceDeformation_ι, Category.assoc, identityArrowEmbedding_ι,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, identityArrowEmbedding_ι,
    constArrowFunctor_whiskerRight_arrowSourceDeformation]

private theorem ev_lift_id_const_arrow {C : SSet.{u}}
    (f : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const f) ≫ (ihom.ev Δ[1]).app C =
      (functionSpaceVertexEquiv Δ[1] C).symm f := by
  let g := (functionSpaceVertexEquiv Δ[1] C).symm f
  have hg : functionSpaceVertexEquiv Δ[1] C g = f := Equiv.apply_symm_apply _ _
  have hL : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (functionSpaceVertexEquiv Δ[1] C g)) ≫
      (ihom.ev Δ[1]).app C = g := by
    let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀
    have hconst : (SSet.const (functionSpaceVertexEquiv Δ[1] C g) : (Δ[1] : SSet.{u}) ⟶ _) =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ e.inv ≫ curry' g := by
      have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] C g) = e.inv ≫ curry' g := by
        simp [functionSpaceVertexEquiv, e]
      rw [← h0, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (functionSpaceVertexEquiv Δ[1] C g)) ≫
        (ihom.ev Δ[1]).app C =
        lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ e.inv) ≫
          uncurry (curry' g) := by
      rw [uncurry_eq, ← Category.assoc, hconst]
      congr 1
    rw [h1, curry', uncurry_curry]
    have hρ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ e.inv) ≫
        (ρ_ (Δ[1] : SSet.{u})).hom = 𝟙 Δ[1] := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [← Category.assoc, hρ, Category.id_comp]
  rw [← hg, hL, Equiv.symm_apply_apply]

/-- Source-endpoint readback of the unit component `η_f : f ⟶ δ(v(f))`: its `ev₀`-image is the
arrow `f` itself. -/
theorem targetDeformationUnit_component_source (f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌) :
    (((targetDeformationUnit C P hId).component f).map (sourceEval C P)).edge =
      SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] C).symm f.val) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda,
    Equiv.symm_apply_apply]
  change (IntervalCorrespondence.intervalEdge f ≫ (targetDeformationUnit C P hId).h) ≫
    (arrowSubcategory C P).ι ≫ arrowEndpoint C 0 = _
  rw [targetDeformationUnit_h, Category.assoc, restrictedTargetDeformation_ι_assoc]
  have h1 : IntervalCorrespondence.intervalEdge f ≫ ((arrowSubcategory C P).ι ▷ Δ[1]) =
      lift (SSet.const f.val) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  rw [← Category.assoc, h1, ← Category.assoc, arrowEndpoint_eq_eval, comp_evalAtVertex,
    uncurry_arrowTargetDeformation_comp]
  have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) ≫ maxInterval)
        (snd Δ[1] Δ[1] ≫ SSet.const f.val) =
      lift (𝟙 Δ[1]) (SSet.const f.val) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      have h3 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h3, leftZero_comp_maxInterval, CartesianMonoidalCategory.lift_fst]
    · simp [SSet.comp_const]
  rw [← Category.assoc, h2, ev_lift_id_const_arrow]

/-- Target-endpoint readback of the unit component `η_f : f ⟶ δ(v(f))`: its `ev₁`-image is the
identity edge at `v(f)`. -/
theorem targetDeformationUnit_component_target (f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌) :
    (((targetDeformationUnit C P hId).component f).map (targetEval C P)).edge =
      (Edge.id ((targetEval C P).app (op ⦋0⦌) f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda]
  rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  rw [Category.assoc, targetDeformationUnit_h_comp_targetEval, ← Category.assoc]
  simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]

/-- The canonical printed source-comparison edge `(id_{f(0)}, f) : δ(ev₀(f)) ⟶ f` appearing in
HTT Lemma 6.3.5.21 printed condition `(c)`. -/
@[expose] def printedSourceComparisonEdge (f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌) :
    (arrowSubcategory C P : SSet.{u}).Edge
      ((sourceEval C P ≫ identityArrowEmbedding C P hId).app (op ⦋0⦌) f) f :=
  Edge.ofSimplicialObjectHomotopy (sourceDeformationCounit C P hId).toSimplicialObjectHomotopy f

/-- Source-endpoint readback of `printedSourceComparisonEdge`: its `ev₀`-image is `id_{f(0)}`. -/
theorem printedSourceComparisonEdge_source (f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌) :
    ((printedSourceComparisonEdge C P hId f).map (sourceEval C P)).edge =
      (Edge.id ((sourceEval C P).app (op ⦋0⦌) f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, printedSourceComparisonEdge,
    simplicialHomotopy_component_yoneda]
  rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  rw [Category.assoc, sourceDeformationCounit_h_comp_sourceEval, ← Category.assoc]
  simp [SSet.const_comp]

/-- Target-endpoint readback of `printedSourceComparisonEdge`: its `ev₁`-image is the arrow `f`
itself. -/
theorem printedSourceComparisonEdge_target (f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌) :
    ((printedSourceComparisonEdge C P hId f).map (targetEval C P)).edge =
      SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] C).symm f.val) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, printedSourceComparisonEdge,
    simplicialHomotopy_component_yoneda, Equiv.symm_apply_apply]
  change (lift (SSet.const f) (𝟙 Δ[1]) ≫ (sourceDeformationCounit C P hId).h) ≫
    (arrowSubcategory C P).ι ≫ arrowEndpoint C 1 = _
  rw [sourceDeformationCounit_h, Category.assoc, restrictedSourceDeformation_ι_assoc]
  have h1 : lift (SSet.const f) (𝟙 (Δ[1] : SSet.{u})) ≫ ((arrowSubcategory C P).ι ▷ Δ[1]) =
      lift (SSet.const f.val) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [← Category.assoc, h1, ← Category.assoc, arrowEndpoint_eq_eval, comp_evalAtVertex,
    uncurry_arrowSourceDeformation_comp]
  have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) ≫ minInterval)
        (snd Δ[1] Δ[1] ≫ SSet.const f.val) =
      lift (𝟙 Δ[1]) (SSet.const f.val) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      have h3 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h3, leftOne_comp_minInterval, CartesianMonoidalCategory.lift_fst]
    · simp [SSet.comp_const]
  rw [← Category.assoc, h2, ev_lift_id_const_arrow]

/-- **Strict reflective adjunction `v ⊣ δ`.** On any quasicategory `C` and any identity-containing
full arrow subcategory `E ⊆ Fun(Δ¹, C)`, `targetDeformationUnit` is the unit of an adjunction
`targetEval ⊣ identityArrowEmbedding`. -/
theorem isUnit_targetDeformationUnit [C.Quasicategory] :
    (targetDeformationUnit C P hId).IsUnit :=
  (targetDeformationUnit C P hId).isUnit_of_strict
    (identityArrowEmbedding_comp_targetEval C P hId)
    (targetDeformationUnit_h_comp_targetEval C P hId)
    (identityArrowEmbedding_whiskerRight_targetDeformationUnit_h C P hId)

/-- Target evaluation `v : E ⟶ C` is left adjoint to the identity-arrow embedding `δ : C ⟶ E`. -/
theorem isQuasicategoryLeftAdjoint_targetEval [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (targetEval C P) (identityArrowEmbedding C P hId) :=
  (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨targetDeformationUnit C P hId, isUnit_targetDeformationUnit C P hId⟩

private theorem isFullyFaithful_comp_local {A B D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  intro x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map f).map x y)) :=
    hf x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  change IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map (f ≫ g)).map x y))
  rw [coherentRealization.map_comp]
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))
  rw [Functor.map_comp]
  infer_instance

/-- The identity-arrow embedding `δ : C ⟶ E` is fully faithful. -/
theorem isFullyFaithful_identityArrowEmbedding [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (identityArrowEmbedding C P hId) := by
  let : (arrowSubcategory C P : SSet.{u}).Quasicategory := quasicategory_arrowSubcategory C P
  let : C.op.Quasicategory := quasicategory_op
  let : (arrowSubcategory C P : SSet.{u}).op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : (arrowSubcategory C P : SSet.{u}).op.op.Quasicategory := quasicategory_op
  let : ((opFunctor.{u} ⋙ opFunctor.{u}).obj C).Quasicategory := quasicategory_op
  let : ((opFunctor.{u} ⋙ opFunctor.{u}).obj (arrowSubcategory C P : SSet.{u})).Quasicategory :=
    quasicategory_op
  let : ((𝟭 SSet.{u}).obj C).Quasicategory := ‹C.Quasicategory›
  let : ((𝟭 SSet.{u}).obj (arrowSubcategory C P : SSet.{u})).Quasicategory :=
    quasicategory_arrowSubcategory C P
  have hOp : SimplicialMap.IsFullyFaithful (opFunctor.map (identityArrowEmbedding C P hId)) :=
    ((isQuasicategoryLeftAdjoint_targetEval C P hId).op.isFullyFaithful_iff_areHomotopic_id).2 (by
      rw [← CategoryTheory.Functor.map_comp, identityArrowEmbedding_comp_targetEval,
        CategoryTheory.Functor.map_id]
      exact AreHomotopic.refl _)
  have hOpOp : SimplicialMap.IsFullyFaithful
      (opFunctor.map (opFunctor.map (identityArrowEmbedding C P hId))) :=
    SimplicialMap.isFullyFaithful_op hOp
  have hEq : identityArrowEmbedding C P hId =
      (SSet.opFunctorCompOpFunctorIso.app C).inv ≫
        opFunctor.map (opFunctor.map (identityArrowEmbedding C P hId)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (arrowSubcategory C P : SSet.{u})).hom := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality (identityArrowEmbedding C P hId)
    exact ((Iso.inv_comp_eq _).2 hn).symm
  rw [hEq]
  have h1 : SimplicialMap.IsFullyFaithful (SSet.opFunctorCompOpFunctorIso.app C).inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (SSet.categoricalEquivalences.of_isIso _))).1
  have h2 : SimplicialMap.IsFullyFaithful
      (SSet.opFunctorCompOpFunctorIso.app (arrowSubcategory C P : SSet.{u})).hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (SSet.categoricalEquivalences.of_isIso _))).1
  exact isFullyFaithful_comp_local h1 (isFullyFaithful_comp_local hOpOp h2)

/-- Target evaluation `v : E ⟶ C` is a localization functor (HTT Definition 5.2.7.2). -/
theorem isLocalizationFunctor_targetEval [C.Quasicategory] (hId : ContainsIdentities C P) :
    IsLocalizationFunctor (targetEval C P) :=
  ⟨identityArrowEmbedding C P hId, isQuasicategoryLeftAdjoint_targetEval C P hId,
    isFullyFaithful_identityArrowEmbedding C P hId⟩

/-- **Dual coreflective adjunction `δ ⊣ ev₀`.** On opposites, `sourceEvalᵒᵖ` is left adjoint to
`identityArrowEmbeddingᵒᵖ`, with unit given by reversing `sourceDeformationCounit`. -/
theorem isQuasicategoryLeftAdjoint_sourceEval_op [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint
      (opFunctor.map (sourceEval C P))
      (opFunctor.map (identityArrowEmbedding C P hId)) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let : C.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let ε := sourceDeformationCounit C P hId
  let rev : (Δ[1] : SSet.{u}) ⟶ Δ[1].op := (stdSimplex.opIso.{u} ⦋1⦌).inv
  let hOp : E.op ⊗ (Δ[1] : SSet.{u}) ⟶ E.op :=
    { app := fun d ↦ ↾fun p ↦ opObjEquiv.symm
        (ε.h.app d (opObjEquiv p.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d p.2)))
      naturality := fun d₁ d₂ f ↦ by
        rcases d₁ with ⟨⟨n₁⟩⟩
        rcases d₂ with ⟨⟨n₂⟩⟩
        ext p
        let f' : Opposite.op ⦋n₁⦌ ⟶ Opposite.op ⦋n₂⦌ := (SimplexCategory.rev.map f.unop).op
        have hrev := ConcreteCategory.congr_hom (rev.naturality f) p.2
        have hnat := ConcreteCategory.congr_hom (ε.h.naturality f')
          ((opObjEquiv p.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app (op ⦋n₁⦌) p.2)) :
            (E ⊗ (Δ[1] : SSet.{u})) _⦋n₁⦌)
        change ε.h.app (op ⦋n₂⦌) (((E ⊗ (Δ[1] : SSet.{u})).map f')
            (opObjEquiv p.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app (op ⦋n₁⦌) p.2))) =
          E.map f' (ε.h.app (op ⦋n₁⦌)
            (opObjEquiv p.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app (op ⦋n₁⦌) p.2))) at hnat
        change opObjEquiv.symm (ε.h.app (op ⦋n₂⦌) (opObjEquiv (E.op.map f p.1),
          opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app (op ⦋n₂⦌) (Δ[1].map f p.2)))) =
          opObjEquiv.symm (E.map f' (opObjEquiv (opObjEquiv.symm (ε.h.app (op ⦋n₁⦌)
            (opObjEquiv p.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app (op ⦋n₁⦌) p.2))))))
        rw [Equiv.apply_symm_apply, ← hnat]
        congr 2
        refine Prod.ext rfl ?_
        exact congrArg (opObjEquiv (X := (Δ[1] : SSet.{u}))) hrev }
  have hOp₀ : SSet.ι₀ ≫ hOp = 𝟙 E.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hrev : opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d (stdSimplex.const 1 0 d)) =
        stdSimplex.const 1 1 d := by
      apply stdSimplex.ext; intro j; rfl
    change opObjEquiv.symm (ε.h.app d (opObjEquiv x,
      opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d (stdSimplex.const 1 0 d)))) = x
    rw [hrev]
    change opObjEquiv.symm ((SSet.ι₁ ≫ ε.h).app d (opObjEquiv x)) = x
    rw [ε.h₁]; exact Equiv.symm_apply_apply _ _
  have hOp₁ : SSet.ι₁ ≫ hOp =
      opFunctor.map (sourceEval C P) ≫ opFunctor.map (identityArrowEmbedding C P hId) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hrev : opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d (stdSimplex.const 1 1 d)) =
        stdSimplex.const 1 0 d := by
      apply stdSimplex.ext; intro j; rfl
    change opObjEquiv.symm (ε.h.app d (opObjEquiv x,
      opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d (stdSimplex.const 1 1 d)))) = _
    rw [hrev]
    change opObjEquiv.symm ((SSet.ι₀ ≫ ε.h).app d (opObjEquiv x)) = _
    rw [ε.h₀]; rfl
  let ηOp : AdjunctionUnitTransformation
      (opFunctor.map (sourceEval C P))
      (opFunctor.map (identityArrowEmbedding C P hId)) :=
    mkHomotopy hOp hOp₀ hOp₁
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨ηOp, ?_⟩
  refine ηOp.isUnit_of_strict
    (by rw [← CategoryTheory.Functor.map_comp, identityArrowEmbedding_comp_sourceEval,
      CategoryTheory.Functor.map_id]) ?_ ?_
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    let q : (E ⊗ (Δ[1] : SSet.{u})) _⦋d.unop.len⦌ :=
      (opObjEquiv x.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d x.2))
    have hs := ConcreteCategory.congr_hom
      (congr_app (sourceDeformationCounit_h_comp_sourceEval C P hId) d) q
    exact congrArg opObjEquiv.symm hs
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    let q : (C ⊗ (Δ[1] : SSet.{u})) _⦋d.unop.len⦌ :=
      (opObjEquiv x.1, opObjEquiv (X := (Δ[1] : SSet.{u})) (rev.app d x.2))
    have hs := ConcreteCategory.congr_hom
      (congr_app (identityArrowEmbedding_whiskerRight_sourceDeformationCounit_h C P hId) d) q
    exact congrArg opObjEquiv.symm hs

/-- The identity-arrow embedding `δ : C ⟶ E` is left adjoint to source evaluation `ev₀ : E ⟶ C`. -/
theorem isQuasicategoryLeftAdjoint_identityArrowEmbedding_sourceEval [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (identityArrowEmbedding C P hId) (sourceEval C P) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let : C.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : E.op.op.Quasicategory := quasicategory_op
  have hOpOp : IsQuasicategoryLeftAdjoint
      (opFunctor.map (opFunctor.map (identityArrowEmbedding C P hId)))
      (opFunctor.map (opFunctor.map (sourceEval C P))) :=
    (isQuasicategoryLeftAdjoint_sourceEval_op C P hId).op
  let a : C ⟶ C.op.op := (SSet.opFunctorCompOpFunctorIso.app C).inv
  let b : E ⟶ E.op.op := (SSet.opFunctorCompOpFunctorIso.app E).inv
  have ha : SSet.categoricalEquivalences a := SSet.categoricalEquivalences.of_isIso a
  have hb : SSet.categoricalEquivalences b := SSet.categoricalEquivalences.of_isIso b
  have hf : identityArrowEmbedding C P hId ≫ b =
      a ≫ opFunctor.map (opFunctor.map (identityArrowEmbedding C P hId)) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality (identityArrowEmbedding C P hId)
  have hg : sourceEval C P ≫ a =
      b ≫ opFunctor.map (opFunctor.map (sourceEval C P)) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality (sourceEval C P)
  exact hOpOp.of_categoricalEquivalences ha hb (hf ▸ AreHomotopic.refl _) (hg ▸ AreHomotopic.refl _)

end ArrowSubcategory

/-! ### Section 3: Common-target triangles `(b)`, corrected `(c)`, `(d)`, and `Fun_η(E, D) ≃ Fun(C, D)` -/

section EquivalenceOfConditions

/-- The canonical monotone square map `Δ¹ × Δ¹ ⟶ Δ²` sending
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 2`, `(1, 1) ↦ 2`.
Precomposing a 2-simplex `σ : Δ² ⟶ C` (`X → Y → Z`) yields the common-target square
`(X → Z) ⟶ (Y → Z)` with source side `X → Y` and target side `id_Z`. -/
@[expose] def triangleToCommonTargetSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun j ↦ if x.1.down.toOrderHom j = 0 then (x.2.down.toOrderHom j).castSucc else 2,
      fun j₁ j₂ hj ↦ by
        have h1 : x.1.down.toOrderHom j₁ ≤ x.1.down.toOrderHom j₂ := x.1.down.toOrderHom.monotone hj
        have h2 : x.2.down.toOrderHom j₁ ≤ x.2.down.toOrderHom j₂ := x.2.down.toOrderHom.monotone hj
        by_cases h : x.1.down.toOrderHom j₂ = 0
        · have h' : x.1.down.toOrderHom j₁ = 0 := le_antisymm (h ▸ h1) (Fin.zero_le _)
          simp only [h, h', ↓reduceIte]
          exact Fin.castSucc_le_castSucc_iff.mpr h2
        · simp only [h, ↓reduceIte]
          split_ifs <;> exact Fin.le_last _⟩)
  naturality {_ _} _ := rfl

@[reassoc (attr := simp)]
theorem ι₀_comp_triangleToCommonTargetSquare :
    (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ triangleToCommonTargetSquare =
      stdSimplex.δ (1 : Fin 3) := by
  ext ⟨⟨n⟩⟩ s i
  change (if s.down.toOrderHom i = 0 then ((0 : Fin 2)).castSucc else (2 : Fin 3)).val =
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (s.down.toOrderHom i)).val
  generalize s.down.toOrderHom i = k
  fin_cases k <;> rfl

@[reassoc (attr := simp)]
theorem ι₁_comp_triangleToCommonTargetSquare :
    (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ triangleToCommonTargetSquare =
      stdSimplex.δ (0 : Fin 3) := by
  ext ⟨⟨n⟩⟩ s i
  change (if s.down.toOrderHom i = 0 then ((1 : Fin 2)).castSucc else (2 : Fin 3)).val =
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (s.down.toOrderHom i)).val
  generalize s.down.toOrderHom i = k
  fin_cases k <;> rfl

@[reassoc (attr := simp)]
theorem leftOne_comp_triangleToCommonTargetSquare :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      triangleToCommonTargetSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
  ext ⟨⟨n⟩⟩ t i
  rfl

@[reassoc (attr := simp)]
theorem triangleToCommonTargetSquare_comp_σ₁ :
    triangleToCommonTargetSquare.{u} ≫ stdSimplex.σ (1 : Fin 2) = maxInterval.{u} := by
  ext ⟨⟨n⟩⟩ ⟨s, t⟩ i
  change ((SimplexCategory.σ (1 : Fin 2)).toOrderHom
    (if s.down.toOrderHom i = 0 then (t.down.toOrderHom i).castSucc else 2)).val =
    (max (s.down.toOrderHom i) (t.down.toOrderHom i)).val
  generalize s.down.toOrderHom i = a
  generalize t.down.toOrderHom i = b
  fin_cases a <;> fin_cases b <;> rfl

variable (C : SSet.{u}) (P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory)

private theorem commonTargetTriangle_end {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) (j : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      curry (triangleToCommonTargetSquare ≫ σ) =
    SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] C
      (if j = 0 then stdSimplex.δ (1 : Fin 3) ≫ σ else stdSimplex.δ (0 : Fin 3) ≫ σ)) := by
  apply MonoidalClosed.uncurry_injective
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have hc : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] C
      (if j = 0 then stdSimplex.δ (1 : Fin 3) ≫ σ else stdSimplex.δ (0 : Fin 3) ≫ σ)) =
      e.inv ≫ curry' (if j = 0 then stdSimplex.δ (1 : Fin 3) ≫ σ else stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    simp [functionSpaceVertexEquiv, e]
  rw [hc, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry, uncurry_curry]
  have hcomp : ((Δ[1] : SSet.{u}) ◁ SSet.const (stdSimplex.obj₀Equiv.symm j)) =
      ((Δ[1] ◁ e.inv) ≫ (ρ_ (Δ[1] : SSet.{u})).hom) ≫
        (if j = 0 then SSet.ι₀ else SSet.ι₁) := by
    fin_cases j
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hcomp, Category.assoc, Category.assoc]
  congr 1
  fin_cases j
  · change (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.ι₀ ≫ triangleToCommonTargetSquare ≫ σ =
      (ρ_ (Δ[1] : SSet.{u})).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ σ
    rw [← Category.assoc SSet.ι₀, ι₀_comp_triangleToCommonTargetSquare]
  · change (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.ι₁ ≫ triangleToCommonTargetSquare ≫ σ =
      (ρ_ (Δ[1] : SSet.{u})).hom ≫ stdSimplex.δ (0 : Fin 3) ≫ σ
    rw [← Category.assoc SSet.ι₁, ι₁_comp_triangleToCommonTargetSquare]

private theorem commonTargetTriangle_range (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))))
    (h₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ)))) :
    Subcomplex.range (curry (triangleToCommonTargetSquare ≫ σ)) ≤ arrowSubcategory C P := by
  apply range_le_fullSubcategory_of_vertices
  intro k
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  have hj := congrArg SSet.yonedaEquiv (commonTargetTriangle_end σ j)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hj
  change P (mk ((curry (triangleToCommonTargetSquare ≫ σ)).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm j)))
  rw [hj]
  fin_cases j
  · simpa using h₁
  · simpa using h₀

/-- Given a 2-simplex `σ : Δ² ⟶ C` (`X → Y → Z`) whose edges `X → Z` and `Y → Z` lie in `P`,
the induced common-target edge `(X → Z) ⟶ (Y → Z)` in `arrowSubcategory C P`. -/
def commonTargetTriangleEdge (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))))
    (h₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ)))) :
    (arrowSubcategory C P : SSet.{u}).Edge
      ⟨functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ),
        (mem_fullSubcategory_obj_zero _ _).2 h₁⟩
      ⟨functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ),
        (mem_fullSubcategory_obj_zero _ _).2 h₀⟩ := by
  let eLift : (Δ[1] : SSet.{u}) ⟶ (arrowSubcategory C P : SSet.{u}) :=
    Subcomplex.lift (curry (triangleToCommonTargetSquare ≫ σ))
      (commonTargetTriangle_range C P σ h₁ h₀)
  refine Edge.mk (SSet.yonedaEquiv eLift) ?_ ?_
  · apply Subtype.ext
    have hδ : (arrowSubcategory C P).ι.app (op ⦋0⦌)
        ((arrowSubcategory C P : SSet.{u}).δ 1 (SSet.yonedaEquiv eLift)) =
        (curry (triangleToCommonTargetSquare ≫ σ)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact ConcreteCategory.congr_hom
        (congr_app (Subcomplex.lift_ι (curry (triangleToCommonTargetSquare ≫ σ))
          (commonTargetTriangle_range C P σ h₁ h₀)) (op ⦋0⦌)) _
    have hj := congrArg SSet.yonedaEquiv (commonTargetTriangle_end σ 0)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hj
    exact hδ.trans (by simpa using hj)
  · apply Subtype.ext
    have hδ : (arrowSubcategory C P).ι.app (op ⦋0⦌)
        ((arrowSubcategory C P : SSet.{u}).δ 0 (SSet.yonedaEquiv eLift)) =
        (curry (triangleToCommonTargetSquare ≫ σ)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact ConcreteCategory.congr_hom
        (congr_app (Subcomplex.lift_ι (curry (triangleToCommonTargetSquare ≫ σ))
          (commonTargetTriangle_range C P σ h₁ h₀)) (op ⦋0⦌)) _
    have hj := congrArg SSet.yonedaEquiv (commonTargetTriangle_end σ 1)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hj
    exact hδ.trans (by simpa using hj)

private theorem commonTargetTriangleEdge_yoneda (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))))
    (h₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ)))) :
    SSet.yonedaEquiv.symm (commonTargetTriangleEdge C P σ h₁ h₀).edge ≫
      (arrowSubcategory C P).ι = curry (triangleToCommonTargetSquare ≫ σ) := by
  unfold commonTargetTriangleEdge
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (Subcomplex.lift _ _)) ≫ _ = _
  rw [Equiv.symm_apply_apply, Subcomplex.lift_ι]

/-- The `targetEval`-image of `commonTargetTriangleEdge` is an identity edge. -/
theorem commonTargetTriangleEdge_target (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))))
    (h₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ)))) :
    ((commonTargetTriangleEdge C P σ h₁ h₀).map (targetEval C P)).edge =
      (Edge.id (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2))).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  rw [targetEval, ← Category.assoc, commonTargetTriangleEdge_yoneda, arrowEndpoint_eq_eval,
    comp_evalAtVertex, uncurry_curry, ← Category.assoc, leftOne_comp_triangleToCommonTargetSquare,
    SSet.const_comp]

/-- **Printed condition `(b)` of HTT Lemma 6.3.5.21.** A diagram `S : E ⟶ D` inverts every
common-target square `(X → Z) ⟶ (Y → Z)` induced by a commutative triangle `X → Y → Z` of
arrows in `P`. -/
@[expose] def InvertsCommonTargetTriangles {D : SSet.{u}}
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) : Prop :=
  ∀ (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (_ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (2 : Fin 3) ≫ σ))))
    (h₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))))
    (h₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ)))),
    IsIso (homMk ((commonTargetTriangleEdge C P σ h₁ h₀).map S))

/-- The localization edge-inversion condition: `S : E ⟶ D` inverts every edge of `E` whose
target projection `ev₁(α)` is an equivalence in `C`. -/
abbrev InvertsTargetEquivalences {D : SSet.{u}}
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) : Prop :=
  InvertsLocalizationEdges (targetEval C P) S

/-- **Corrected condition `(c)` of HTT Lemma 6.3.5.21.** `S : E ⟶ D` inverts every canonical
target-unit edge `η_f : f ⟶ δ(v(f))` (`S(f : X → Y) ⟶ S(id_Y)` along `(f, id_Y)`). -/
@[expose] def InvertsTargetUnitComponents (hId : ContainsIdentities C P) {D : SSet.{u}}
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) : Prop :=
  ∀ f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌,
    IsIso (homMk (((targetDeformationUnit C P hId).component f).map S))

/-- **Printed condition `(c)` of HTT Lemma 6.3.5.21** (which fails under printed `(b)`):
`S : E ⟶ D` inverts every source-comparison edge `(id_X, f) : δ(ev₀(f)) ⟶ f`. -/
@[expose] def InvertsPrintedSourceComparison (hId : ContainsIdentities C P) {D : SSet.{u}}
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) : Prop :=
  ∀ f : (arrowSubcategory C P : SSet.{u}) _⦋0⦌,
    IsIso (homMk ((printedSourceComparisonEdge C P hId f).map S))

/-- The essential image `E₀ ⊆ E` of the identity-arrow embedding `δ : C ⟶ E`
(modeling `LTop₀ ⊆ Fun^ét(Δ¹, LTop)` in HTT Lemma 6.3.5.21, printed p. 629). -/
@[expose] def identityArrowImage (hId : ContainsIdentities C P) :
    ObjectProperty (arrowSubcategory C P : SSet.{u}).HomotopyCategory :=
  fun z ↦ ∃ x : C _⦋0⦌, Nonempty (z ≅ mk ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x))

private theorem isIso_homMk_of_edge_eq_local {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    {e : X.Edge a b} {e' : X.Edge a' b'} (h : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst ha; subst hb
  rw [Edge.ext h]

theorem invertsCommonTargetTriangles_of_invertsTargetEquivalences {D : SSet.{u}}
    {S : (arrowSubcategory C P : SSet.{u}) ⟶ D}
    (hS : InvertsTargetEquivalences C P S) :
    InvertsCommonTargetTriangles C P S := by
  intro σ _ h₁ h₀
  apply hS (commonTargetTriangleEdge C P σ h₁ h₀)
  rw [isIso_homMk_of_edge_eq_local (commonTargetTriangleEdge_target C P σ h₁ h₀),
    HomotopyCategory.homMk_id]
  infer_instance

theorem invertsTargetUnitComponents_of_invertsCommonTargetTriangles (hId : ContainsIdentities C P)
    {D : SSet.{u}} {S : (arrowSubcategory C P : SSet.{u}) ⟶ D}
    (hS : InvertsCommonTargetTriangles C P S) :
    InvertsTargetUnitComponents C P hId S := by
  intro f
  let g : (Δ[1] : SSet.{u}) ⟶ C := (functionSpaceVertexEquiv Δ[1] C).symm f.val
  have hg : functionSpaceVertexEquiv Δ[1] C g = f.val := Equiv.apply_symm_apply _ _
  let σ : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.σ (1 : Fin 2) ≫ g
  have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = g := by
    rw [← Category.assoc, CosimplicialObject.δ_comp_σ_succ' stdSimplex
      (by rfl : (2 : Fin 3) = (1 : Fin 2).succ), Category.id_comp]
  have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = g := by
    rw [← Category.assoc, CosimplicialObject.δ_comp_σ_self' stdSimplex
      (by rfl : (1 : Fin 3) = (1 : Fin 2).castSucc), Category.id_comp]
  have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      SSet.const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have h0 : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      ext ⟨⟨n⟩⟩ s i
      change ((SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (s.down.toOrderHom i))).val = (1 : Fin 2).val
      generalize s.down.toOrderHom i = a
      fin_cases a <;> rfl
    rw [← Category.assoc, h0, SSet.const_comp]
  have hP₂ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (2 : Fin 3) ≫ σ))) := by
    rw [hd₂, hg]; exact (mem_fullSubcategory_obj_zero _ _).1 f.property
  have hP₁ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (1 : Fin 3) ≫ σ))) := by
    rw [hd₁, hg]; exact (mem_fullSubcategory_obj_zero _ _).1 f.property
  have hP₀ : P (mk (functionSpaceVertexEquiv Δ[1] C (stdSimplex.δ (0 : Fin 3) ≫ σ))) := by
    rw [hd₀, ← constArrowFunctor_app_zero]; exact hId _
  have hTri := hS σ hP₂ hP₁ hP₀
  refine (isIso_homMk_of_edge_eq_local ?_).1 hTri
  rw [Edge.map_edge, Edge.map_edge]
  congr 1
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_mono (arrowSubcategory C P).ι).1
  rw [AdjunctionUnitTransformation.component_yoneda, targetDeformationUnit_h,
    Category.assoc, restrictedTargetDeformation_ι]
  rw [commonTargetTriangleEdge_yoneda]
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_curry, show σ = stdSimplex.σ (1 : Fin 2) ≫ g from rfl, ← Category.assoc,
    triangleToCommonTargetSquare_comp_σ₁]
  have hInt : IntervalCorrespondence.intervalEdge f ≫ ((arrowSubcategory C P).ι ▷ Δ[1]) =
      lift (SSet.const f.val) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  rw [← Category.assoc, hInt, uncurry_arrowTargetDeformation_comp]
  have hPair : lift (fst (Δ[1] : SSet.{u}) Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) = 𝟙 (Δ[1] ⊗ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hEqR : lift (lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) ≫ maxInterval)
      (snd Δ[1] Δ[1] ≫ SSet.const f.val) =
      maxInterval ≫ lift (𝟙 Δ[1]) (SSet.const f.val) := by
    rw [hPair, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
        Category.comp_id]
    · simp [SSet.comp_const]
  rw [hEqR, Category.assoc, ev_lift_id_const_arrow]

private theorem adjUnit_component_eq_ofSimplicialObjectHomotopy {A B : SSet.{u}}
    {f : A ⟶ B} {g : B ⟶ A} (η : AdjunctionUnitTransformation f g) (x : A _⦋0⦌) :
    η.component x = Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda, simplicialHomotopy_component_yoneda]

theorem invertsTargetEquivalences_of_invertsTargetUnitComponents (hId : ContainsIdentities C P)
    [C.Quasicategory] {D : SSet.{u}} [D.Quasicategory]
    {S : (arrowSubcategory C P : SSet.{u}) ⟶ D}
    (hS : InvertsTargetUnitComponents C P hId S) :
    InvertsTargetEquivalences C P S := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  intro x y e he
  let η := targetDeformationUnit C P hId
  let T := η.toSimplicialObjectHomotopy
  have hNat : homMk e ≫ homMk (η.component y) =
      homMk (η.component x) ≫ homMk (e.map (targetEval C P ≫ identityArrowEmbedding C P hId)) := by
    have h1 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy T e)
    have h2 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' T e)
    have hid : homMk (e.map (𝟙 E)) = homMk e := congrArg homMk (Edge.ext rfl)
    rw [adjUnit_component_eq_ofSimplicialObjectHomotopy η x,
      adjUnit_component_eq_ofSimplicialObjectHomotopy η y, ← hid]
    exact h1.trans h2.symm
  have hMap := congrArg (mapHomotopyCategory S).map hNat
  rw [Functor.map_comp, Functor.map_comp] at hMap
  have hIsoX : IsIso ((mapHomotopyCategory S).map (homMk (η.component x))) := hS x
  have hIsoY : IsIso ((mapHomotopyCategory S).map (homMk (η.component y))) := hS y
  have hIsoR : IsIso ((mapHomotopyCategory S).map
      (homMk (e.map (targetEval C P ≫ identityArrowEmbedding C P hId)))) := by
    have h : (mapHomotopyCategory S).map
        (homMk (e.map (targetEval C P ≫ identityArrowEmbedding C P hId))) =
        (mapHomotopyCategory (identityArrowEmbedding C P hId ≫ S)).map
          (homMk (e.map (targetEval C P))) := rfl
    rw [h]
    have : IsIso (homMk (e.map (targetEval C P))) := he
    exact (mapHomotopyCategory (identityArrowEmbedding C P hId ≫ S)).map_isIso _
  have hComp : IsIso ((mapHomotopyCategory S).map (homMk e) ≫
      (mapHomotopyCategory S).map (homMk (η.component y))) := by
    rw [hMap]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right ((mapHomotopyCategory S).map (homMk e))
    ((mapHomotopyCategory S).map (homMk (η.component y)))

/-- Auxiliary homotopy-extension lemma along any monomorphism into a quasicategory. -/
private theorem exists_homotopic_extension_of_mono {A B D : SSet.{u}} [D.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ D) {b : A ⟶ D} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ D, i ≫ q' = b ∧ AreHomotopic q q' := by
  let j := SSet.coherentIso.{u}
  let : j.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨L, hL, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  let q' := lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L
  refine ⟨q', ?_, (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨L, hL, rfl⟩⟩
  have hi : i ≫ lift (𝟙 B) (SSet.const coherentIso.x₁) =
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ (i ▷ j) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerRight,
      Category.comp_id, Category.id_comp, SSet.comp_const]
  rw [← Category.assoc, hi, Category.assoc, hr, h₁]

/-- Pointwise left Kan extension is invariant under homotopy of ambient diagrams. -/
private theorem isPointwiseLeftKan_iff_of_areHomotopic {B D : SSet.{u}}
    [D.Quasicategory] (Q : ObjectProperty B.HomotopyCategory) {F G : B ⟶ D}
    (h : AreHomotopic F G) :
    FullInclusionKanExtension.IsPointwiseLeftKan Q F ↔
      FullInclusionKanExtension.IsPointwiseLeftKan Q G := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  obtain ⟨e⟩ := h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
  have hRel := PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso Q
    (terminal.from D) e
  have hAbs (K : B ⟶ D) : FullInclusionKanExtension.IsPointwiseLeftKan Q K ↔
      PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q
        ((fullSubcategory B Q).ι ≫ K) (terminal.from D) (K ≫ terminal.from D) K := by
    constructor
    · intro hK
      refine ⟨rfl, rfl, fun x ↦ ?_⟩
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
      exact hK x
    · intro hK x
      have hx := hK.pointwise x
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff] at hx
      exact hx
  exact (hAbs F).trans (hRel.trans (hAbs G).symm)

/-- Two maps into a full subcategory are homotopic if they are homotopic in the ambient
∞-category. -/
private theorem areHomotopic_fullSubcategory_of_comp_ι {K B : SSet.{u}} [B.Quasicategory]
    {Q : ObjectProperty B.HomotopyCategory} {f g : K ⟶ (fullSubcategory B Q : SSet.{u})}
    (h : AreHomotopic (f ≫ (fullSubcategory B Q).ι) (g ≫ (fullSubcategory B Q).ι)) :
    AreHomotopic f g := by
  let : (fullSubcategory B Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  have hRange : Subcomplex.range β.h ≤ fullSubcategory B Q := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, t⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · have hk := ConcreteCategory.congr_hom (congr_app β.h₀ (op ⦋0⦌)) k
      exact hk.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) k).property
    · have hk := ConcreteCategory.congr_hom (congr_app β.h₁ (op ⦋0⦌)) k
      exact hk.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) k).property
  let β' : SSet.Homotopy f g := mkHomotopy (Subcomplex.lift β.h hRange)
    ((cancel_mono (fullSubcategory B Q).ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, β.h₀]))
    ((cancel_mono (fullSubcategory B Q).ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, β.h₁]))
  refine areHomotopic_of_forall_isIso β' fun k ↦ ?_
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  let := ff.full; let := ff.faithful
  have hEdge : ((Edge.ofSimplicialObjectHomotopy β'.toSimplicialObjectHomotopy k).map
      (fullSubcategory B Q).ι).edge =
      (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy k).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
      simplicialHomotopy_component_yoneda, Category.assoc]
    exact congrArg (IntervalCorrespondence.intervalEdge k ≫ ·) (Subcomplex.lift_ι β.h hRange)
  have : IsIso ((mapHomotopyCategory (fullSubcategory B Q).ι).map
      (homMk (Edge.ofSimplicialObjectHomotopy β'.toSimplicialObjectHomotopy k))) := by
    change IsIso (homMk ((Edge.ofSimplicialObjectHomotopy β'.toSimplicialObjectHomotopy k).map
      (fullSubcategory B Q).ι))
    rw [isIso_homMk_of_edge_eq_local hEdge]
    exact hβ k
  exact isIso_of_reflects_iso _ (mapHomotopyCategory (fullSubcategory B Q).ι)

/-- Direct duality between `IsPointwiseRightKan` and `IsPointwiseLeftKan` on opposites. -/
private theorem isPointwiseRightKan_iff_isPointwiseLeftKan_op {B D : SSet.{u}}
    [D.Quasicategory] (Q : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    IsPointwiseRightKan Q F ↔
      FullInclusionKanExtension.IsPointwiseLeftKan
        (PointwiseKanExtension.oppositeObjectProperty Q) (opFunctor.map F) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from D) :=
    (quasicategory_iff_innerFibration D).1 inferInstance
  let : D.op.Quasicategory := quasicategory_op
  have hOpTerm : IsTerminal (⊤_ SSet.{u}).op :=
    terminalIsTerminal.isTerminalObj SSet.opFunctor
  have hPt (x : B _⦋0⦌) :
      IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone Q F x) ↔
        IsColimitDiagram (PointwiseKanExtension.inducedCommaCone
          (PointwiseKanExtension.oppositeObjectProperty Q) (opFunctor.map F)
          (opObjEquiv.symm x)) := by
    have h1 : IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone Q F x) ↔
        PointwiseKanExtension.IsRelativeLimitDiagram (terminal.from D)
          (PointwiseKanExtension.inducedRightCommaCone Q F x) := by
      change IsLimitDiagram _ ↔
        PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map (terminal.from D))
          (oppositeLimitConeDiagram (PointwiseKanExtension.inducedRightCommaCone Q F x))
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isLimitDiagram_iff_isColimitDiagram_opposite]
      exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hOpTerm
        (opFunctor.map (terminal.from D))
        (oppositeLimitConeDiagram (PointwiseKanExtension.inducedRightCommaCone Q F x))).symm
    have h2 := PointwiseKanExtension.isRelativeLimitDiagram_iff_oppositeRightCommaCone Q
      (terminal.from D) (PointwiseKanExtension.inducedRightCommaCone Q F x)
    rw [PointwiseKanExtension.oppositeRightCommaCone_induced] at h2
    have h3 : PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map (terminal.from D))
        (PointwiseKanExtension.inducedCommaCone
          (PointwiseKanExtension.oppositeObjectProperty Q) (opFunctor.map F)
          (opObjEquiv.symm x)) ↔
        IsColimitDiagram (PointwiseKanExtension.inducedCommaCone
          (PointwiseKanExtension.oppositeObjectProperty Q) (opFunctor.map F)
          (opObjEquiv.symm x)) := by
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared]
      exact isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hOpTerm
        (opFunctor.map (terminal.from D))
        (PointwiseKanExtension.inducedCommaCone
          (PointwiseKanExtension.oppositeObjectProperty Q) (opFunctor.map F)
          (opObjEquiv.symm x))
    exact h1.trans (h2.trans h3)
  rw [isPointwiseRightKan_iff]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective y
    exact (hPt x).1 (h x)
  · intro h x
    exact (hPt x).2 (h (opObjEquiv.symm x))

/-- Pointwise right Kan extension is invariant under homotopy of ambient diagrams. -/
private theorem isPointwiseRightKan_iff_of_areHomotopic {B D : SSet.{u}}
    [D.Quasicategory] (Q : ObjectProperty B.HomotopyCategory) {F G : B ⟶ D}
    (h : AreHomotopic F G) :
    IsPointwiseRightKan Q F ↔ IsPointwiseRightKan Q G := by
  let : D.op.Quasicategory := quasicategory_op
  rw [isPointwiseRightKan_iff_isPointwiseLeftKan_op, isPointwiseRightKan_iff_isPointwiseLeftKan_op]
  exact isPointwiseLeftKan_iff_of_areHomotopic _ h.opFunctor_map

/-- For any full subcategory inclusion `i : E₀ ⟶ E` with right adjoint `r : E ⟶ E₀`, any diagram
`r ≫ T` is a pointwise left Kan extension of its restriction along `i`. -/
private theorem isPointwiseLeftKan_of_leftAdjoint_fullSubcategory {E D : SSet.{u}}
    [E.Quasicategory] [D.Quasicategory] (Q : ObjectProperty E.HomotopyCategory)
    (r : E ⟶ (fullSubcategory E Q : SSet.{u}))
    (hAdj : IsQuasicategoryLeftAdjoint (fullSubcategory E Q).ι r)
    (T : (fullSubcategory E Q : SSet.{u}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan Q (r ≫ T) := by
  let : (fullSubcategory E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  obtain ⟨η, hη, hKan⟩ := hAdj.exists_leftKanExtension
  have hExt : IsLeftKanExtensionAlong (η.leftExtension T).toCylinder := hKan T
  have hSrc : LeftExtensionCylinder.sourceIn (fullSubcategory E Q).ι ≫
      (η.leftExtension T).toCylinder = T :=
    LeftExtension.sourceIn_toCylinder (η.leftExtension T)
  have hTgt : LeftExtensionCylinder.targetIn (fullSubcategory E Q).ι ≫
      (η.leftExtension T).toCylinder = r ≫ T := by
    rw [LeftExtension.targetIn_toCylinder, AdjunctionUnitTransformation.leftExtension_target]
  obtain ⟨f, hf₀, hfKan⟩ := (FullInclusionKanExtension.exists_leftKanExtensionAlong_iff Q T).1
    ⟨(η.leftExtension T).toCylinder, hSrc, hExt⟩
  -- Both `(η.leftExtension T).toCylinder` and `identityExtensionCylinder Q f` factor over
  -- `mixed Q` as zero-fiber left Kan diagrams with identical zero-fiber restriction `T`.
  let : SSet.InnerFibration (FullInclusionKanExtension.time Q) :=
    ⟨((isCocartesianFibration_iff_shared _).1
      (FullInclusionKanExtension.isCocartesianFibration_time Q)).1⟩
  let : (FullInclusionKanExtension.mixed Q : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (FullInclusionKanExtension.time Q)
  let : Mono (FullInclusionKanExtension.cylinderIn Q) :=
    FullInclusionKanExtension.mono_cylinderIn Q
  obtain ⟨G, hG, hGKan⟩ := hExt.exists_factorization_diagram
    (FullInclusionKanExtension.time Q) (FullInclusionKanExtension.cylinderIn Q)
    (FullInclusionKanExtension.categoricalEquivalences_cylinderIn Q)
    (FullInclusionKanExtension.cylinderIn_time Q)
  have hF0 : LeftKanExtension.IsLeftKanFromZeroFiber (FullInclusionKanExtension.time Q)
      (FullInclusionKanExtension.forgetTime Q ≫ f) :=
    (FullInclusionKanExtension.isLeftKanFromZeroFiber_forgetTime_iff Q f).2 hfKan
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  have hRelG := (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise _ G).1 hGKan
  have hRelF := (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise _
    (FullInclusionKanExtension.forgetTime Q ≫ f)).1 hF0
  have hPrefixEq :
      (fullSubcategory (FullInclusionKanExtension.mixed Q)
        (LeftKanExtension.zeroVertices (FullInclusionKanExtension.time Q))).ι ≫ G =
      (fullSubcategory (FullInclusionKanExtension.mixed Q)
        (LeftKanExtension.zeroVertices (FullInclusionKanExtension.time Q))).ι ≫
        (FullInclusionKanExtension.forgetTime Q ≫ f) := by
    have hSourceG : FullInclusionKanExtension.sourceIn Q ≫ G = T := by
      rw [← FullInclusionKanExtension.sourceIn_cylinderIn Q, Category.assoc, hG, hSrc]
    have hSourceF : FullInclusionKanExtension.sourceIn Q ≫
        (FullInclusionKanExtension.forgetTime Q ≫ f) = T := by
      rw [← Category.assoc, FullInclusionKanExtension.sourceIn_forgetTime Q, hf₀]
    let zIso := LeftKanExtension.zeroFiberIsoFullSubcategory (FullInclusionKanExtension.time Q)
    have hComp : ((FullInclusionKanExtension.sourceFiberIso Q).hom ≫ zIso.hom) ≫
        (fullSubcategory (FullInclusionKanExtension.mixed Q)
          (LeftKanExtension.zeroVertices (FullInclusionKanExtension.time Q))).ι =
        FullInclusionKanExtension.sourceIn Q := by
      rw [Category.assoc, LeftKanExtension.zeroFiberIsoFullSubcategory_hom_ι,
        FullInclusionKanExtension.sourceFiberIso_hom_inclusion]
    have hEpi : Epi ((FullInclusionKanExtension.sourceFiberIso Q).hom ≫ zIso.hom) :=
      epi_comp _ _
    apply (cancel_epi ((FullInclusionKanExtension.sourceFiberIso Q).hom ≫ zIso.hom)).1
    rw [← Category.assoc, ← Category.assoc, hComp, hSourceG, hSourceF]
  have hRelG' : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension
      (LeftKanExtension.zeroVertices (FullInclusionKanExtension.time Q))
      ((fullSubcategory _ _).ι ≫ (FullInclusionKanExtension.forgetTime Q ≫ f))
      (terminal.from D) (terminal.from _) G := by
    rw [← hPrefixEq]; exact hRelG
  have hHomG : AreHomotopic G (FullInclusionKanExtension.forgetTime Q ≫ f) :=
    hRelG'.areHomotopic ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
      hRelF
  have hHomTgt : AreHomotopic (r ≫ T) f := by
    have h1 := hHomG.comp_left (FullInclusionKanExtension.targetIn Q)
    have hL : FullInclusionKanExtension.targetIn Q ≫ G = r ≫ T := by
      rw [← FullInclusionKanExtension.targetIn_cylinderIn Q, Category.assoc, hG, hTgt]
    have hR : FullInclusionKanExtension.targetIn Q ≫ FullInclusionKanExtension.forgetTime Q ≫ f = f := by
      rw [← Category.assoc, FullInclusionKanExtension.targetIn_forgetTime Q, Category.id_comp]
    rwa [hL, hR] at h1
  exact (isPointwiseLeftKan_iff_of_areHomotopic Q hHomTgt).2 hfKan

/-- On `E₀ = identityArrowImage`, the unit `η` restricts to an equivalence cylinder, giving
`AreHomotopic (E₀.ι ≫ (v ≫ δ)) E₀.ι` and `IsQuasicategoryLeftAdjoint (v ≫ δ₀) E₀.ι`. -/
private theorem isIso_targetDeformationUnit_on_identityArrowImage [C.Quasicategory]
    (hId : ContainsIdentities C P)
    (f : (fullSubcategory (arrowSubcategory C P : SSet.{u})
      (identityArrowImage C P hId) : SSet.{u}) _⦋0⦌) :
    IsIso (homMk ((targetDeformationUnit C P hId).component f.val)) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  obtain ⟨x, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero _ _).1 f.property
  obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  let η := targetDeformationUnit C P hId
  let T := η.toSimplicialObjectHomotopy
  have hNat : homMk u ≫ homMk (η.component ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)) =
      homMk (η.component f.val) ≫
        homMk (u.map (targetEval C P ≫ identityArrowEmbedding C P hId)) := by
    have h1 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy T u)
    have h2 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' T u)
    have hid : homMk (u.map (𝟙 E)) = homMk u := congrArg homMk (Edge.ext rfl)
    rw [adjUnit_component_eq_ofSimplicialObjectHomotopy η _,
      adjUnit_component_eq_ofSimplicialObjectHomotopy η _, ← hid]
    exact h1.trans h2.symm
  have hIsoX : IsIso (homMk (η.component ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x))) := by
    have hConst : SSet.yonedaEquiv.symm
        (η.component ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)).edge =
        SSet.const ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x) := by
      rw [AdjunctionUnitTransformation.component_yoneda]
      have hW := identityArrowEmbedding_whiskerRight_targetDeformationUnit_h C P hId
      have h1 : IntervalCorrespondence.intervalEdge ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x) =
          IntervalCorrespondence.intervalEdge x ≫
            (identityArrowEmbedding C P hId ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      rw [h1, Category.assoc, hW, ← Category.assoc]
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    have hσ : (Edge.id ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)).edge =
        SSet.yonedaEquiv (SSet.const ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x) :
          (Δ[1] : SSet.{u}) ⟶ E) := by
      change E.map (SimplexCategory.σ 0).op _ = E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _
      congr 3; ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [isIso_homMk_of_edge_eq_local (e' := Edge.id _) (by
      rw [hσ, ← hConst, Equiv.apply_symm_apply]), HomotopyCategory.homMk_id]
    infer_instance
  have hIsoU : IsIso (homMk u) := hu.symm ▸ inferInstance
  have hIsoMapU : IsIso (homMk (u.map (targetEval C P ≫ identityArrowEmbedding C P hId))) := by
    change IsIso ((mapHomotopyCategory (targetEval C P ≫ identityArrowEmbedding C P hId)).map
      (homMk u))
    infer_instance
  have hComp : IsIso (homMk (η.component f.val) ≫
      homMk (u.map (targetEval C P ≫ identityArrowEmbedding C P hId))) := by
    rw [← hNat]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (homMk (η.component f.val))
    (homMk (u.map (targetEval C P ≫ identityArrowEmbedding C P hId)))

private def identityArrowEmbeddingToImage (hId : ContainsIdentities C P) :
    C ⟶ (fullSubcategory (arrowSubcategory C P : SSet.{u})
      (identityArrowImage C P hId) : SSet.{u}) :=
  Subcomplex.lift (identityArrowEmbedding C P hId)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ⟨x, ⟨Iso.refl _⟩⟩)

@[reassoc (attr := simp)]
private theorem identityArrowEmbeddingToImage_ι (hId : ContainsIdentities C P) :
    identityArrowEmbeddingToImage C P hId ≫
      (fullSubcategory (arrowSubcategory C P : SSet.{u}) (identityArrowImage C P hId)).ι =
    identityArrowEmbedding C P hId :=
  Subcomplex.lift_ι _ _

private theorem areHomotopic_identityArrowImage_comp_targetEval_δ [C.Quasicategory]
    (hId : ContainsIdentities C P) :
    let E₀ := fullSubcategory (arrowSubcategory C P : SSet.{u}) (identityArrowImage C P hId)
    AreHomotopic E₀.ι (E₀.ι ≫ targetEval C P ≫ identityArrowEmbedding C P hId) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let E₀ := fullSubcategory E (identityArrowImage C P hId)
  let η := targetDeformationUnit C P hId
  let β : SSet.Homotopy E₀.ι (E₀.ι ≫ targetEval C P ≫ identityArrowEmbedding C P hId) :=
    mkHomotopy ((E₀.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h)
      (by
        have h : SSet.ι₀ ≫ (E₀.ι ▷ (Δ[1] : SSet.{u})) = E₀.ι ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, η.h₀, Category.comp_id])
      (by
        have h : SSet.ι₁ ≫ (E₀.ι ▷ (Δ[1] : SSet.{u})) = E₀.ι ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, η.h₁])
  refine areHomotopic_of_forall_isIso β fun f ↦ ?_
  have hEdge : (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy f).edge =
      (η.component f.val).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda, AdjunctionUnitTransformation.component_yoneda]
    change IntervalCorrespondence.intervalEdge f ≫ (E₀.ι ▷ Δ[1]) ≫ η.h =
      IntervalCorrespondence.intervalEdge f.val ≫ η.h
    rw [← Category.assoc]
    congr 1
  rw [isIso_homMk_of_edge_eq_local hEdge]
  exact isIso_targetDeformationUnit_on_identityArrowImage C P hId f

private theorem isQuasicategoryLeftAdjoint_targetEval_toImage [C.Quasicategory]
    (hId : ContainsIdentities C P) :
    let E₀ := fullSubcategory (arrowSubcategory C P : SSet.{u}) (identityArrowImage C P hId)
    IsQuasicategoryLeftAdjoint
      (targetEval C P ≫ identityArrowEmbeddingToImage C P hId) E₀.ι := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let E₀ := fullSubcategory E (identityArrowImage C P hId)
  let : (E₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let f := targetEval C P ≫ identityArrowEmbeddingToImage C P hId
  let η : AdjunctionUnitTransformation f E₀.ι :=
    mkHomotopy (targetDeformationUnit C P hId).h
      (targetDeformationUnit C P hId).h₀
      (by
        rw [(targetDeformationUnit C P hId).h₁, Category.assoc,
          identityArrowEmbeddingToImage_ι])
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, ?_⟩
  refine η.isUnit_of_isIso ?_ (fun x ↦ ?_) (fun y ↦ ?_)
  · apply areHomotopic_fullSubcategory_of_comp_ι
    rw [Category.assoc, Category.assoc, identityArrowEmbeddingToImage_ι, Category.id_comp]
    exact (areHomotopic_identityArrowImage_comp_targetEval_δ C P hId).symm
  · have hEdge : ((η.component x).map f).edge =
        ((Edge.id ((targetEval C P).app (op ⦋0⦌) x)).map
          (identityArrowEmbeddingToImage C P hId)).edge := by
      have hCompEq : (η.component x).edge = ((targetDeformationUnit C P hId).component x).edge := by
        rw [adjUnit_component_eq_ofSimplicialObjectHomotopy η x,
          adjUnit_component_eq_ofSimplicialObjectHomotopy (targetDeformationUnit C P hId) x]
        apply SSet.yonedaEquiv.symm.injective
        rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]; rfl
      rw [Edge.map_edge, hCompEq]
      change (identityArrowEmbeddingToImage C P hId).app (op ⦋1⦌)
        (((targetDeformationUnit C P hId).component x).map (targetEval C P)).edge = _
      rw [targetDeformationUnit_component_target]
      rfl
    rw [isIso_homMk_of_edge_eq_local hEdge]
    change IsIso ((mapHomotopyCategory (identityArrowEmbeddingToImage C P hId)).map
      (homMk (Edge.id _)))
    rw [HomotopyCategory.homMk_id]
    infer_instance
  · have hCompEq : (η.component (E₀.ι.app (op ⦋0⦌) y)).edge =
        ((targetDeformationUnit C P hId).component y.val).edge := by
      rw [adjUnit_component_eq_ofSimplicialObjectHomotopy η _,
        adjUnit_component_eq_ofSimplicialObjectHomotopy (targetDeformationUnit C P hId) _]
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]; rfl
    rw [isIso_homMk_of_edge_eq_local hCompEq]
    exact isIso_targetDeformationUnit_on_identityArrowImage C P hId y

/-- Every pulled-back diagram `v ≫ F : E ⟶ D` is a pointwise right Kan extension of its
restriction to `E₀ = identityArrowImage`. -/
theorem isPointwiseRightKan_targetEval_comp [C.Quasicategory] (hId : ContainsIdentities C P)
    {D : SSet.{u}} [D.Quasicategory] (F : C ⟶ D) :
    IsPointwiseRightKan (identityArrowImage C P hId) (targetEval C P ≫ F) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let : E.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let Q := identityArrowImage C P hId
  let Qop := PointwiseKanExtension.oppositeObjectProperty Q
  let E₀ := fullSubcategory E Q
  let : (E₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  let : (E₀ : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (fullSubcategory E.op Qop : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Qop
  let e := PointwiseKanExtension.fullSubcategoryOppositeIso Q
  have hAdjOp := (isQuasicategoryLeftAdjoint_targetEval_toImage C P hId).op
  let r' : E.op ⟶ (fullSubcategory E.op Qop : SSet.{u}) :=
    opFunctor.map (targetEval C P ≫ identityArrowEmbeddingToImage C P hId) ≫ e.hom
  have hAdj' : IsQuasicategoryLeftAdjoint (fullSubcategory E.op Qop).ι r' := by
    have hComp := isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_iso e.symm) hAdjOp
    have hLeft : e.symm.hom ≫ opFunctor.map E₀.ι = (fullSubcategory E.op Qop).ι := by
      change e.inv ≫ opFunctor.map E₀.ι = _
      rw [← PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι Q, Iso.inv_hom_id_assoc]
    have hRight : opFunctor.map (targetEval C P ≫ identityArrowEmbeddingToImage C P hId) ≫ e.symm.inv =
        r' := rfl
    rwa [hLeft, hRight] at hComp
  let T : (fullSubcategory E.op Qop : SSet.{u}) ⟶ D.op :=
    e.inv ≫ opFunctor.map (E₀.ι ≫ targetEval C P ≫ F)
  have hFactor : r' ≫ T = opFunctor.map (targetEval C P ≫ F) := by
    dsimp only [r', T]
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
      Category.assoc, ← Category.assoc (identityArrowEmbeddingToImage C P hId),
      identityArrowEmbeddingToImage_ι, ← Category.assoc (identityArrowEmbedding C P hId),
      identityArrowEmbedding_comp_targetEval, Category.id_comp]
  have hLeftKan : FullInclusionKanExtension.IsPointwiseLeftKan Qop
      (opFunctor.map (targetEval C P ≫ F)) := by
    rw [← hFactor]
    exact isPointwiseLeftKan_of_leftAdjoint_fullSubcategory Qop r' hAdj' T
  exact (isPointwiseRightKan_iff_isPointwiseLeftKan_op Q (targetEval C P ≫ F)).2 hLeftKan

/-- **Corrected `(b) ⇔ (c) ⇔ (d)` for HTT Lemma 6.3.5.21 on arbitrary quasicategories.**
For any quasicategories `C, D`, any identity-containing full arrow subcategory `E ⊆ Fun(Δ¹, C)`,
and any diagram `S : E ⟶ D`, the following five conditions are equivalent:
1. `InvertsCommonTargetTriangles C P S` (printed `(b)` on commutative triangles),
2. `InvertsTargetEquivalences C P S` (`S` inverts every edge whose `ev₁`-image is an equivalence),
3. `InvertsTargetUnitComponents C P hId S` (corrected `(c)`: `S(f) ⟶ S(id_{v(f)})` is invertible),
4. `IsPointwiseRightKan (identityArrowImage C P hId) S` (corrected `(d)`: pointwise right Kan
   extension of `S|_{E₀}`),
5. `AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S)` (equivalently `S` lies
   in the essential image of `(pre (targetEval C P)).app D`). -/
theorem corrected_conditions_tfae [C.Quasicategory] (hId : ContainsIdentities C P)
    {D : SSet.{u}} [D.Quasicategory] (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) :
    List.TFAE
      [ InvertsCommonTargetTriangles C P S
      , InvertsTargetEquivalences C P S
      , InvertsTargetUnitComponents C P hId S
      , IsPointwiseRightKan (identityArrowImage C P hId) S
      , AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) ] := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let Q := identityArrowImage C P hId
  let E₀ := fullSubcategory E Q
  have h13 : InvertsCommonTargetTriangles C P S → InvertsTargetUnitComponents C P hId S :=
    invertsTargetUnitComponents_of_invertsCommonTargetTriangles C P hId
  have h32 : InvertsTargetUnitComponents C P hId S → InvertsTargetEquivalences C P S :=
    invertsTargetEquivalences_of_invertsTargetUnitComponents C P hId
  have h21 : InvertsTargetEquivalences C P S → InvertsCommonTargetTriangles C P S :=
    invertsCommonTargetTriangles_of_invertsTargetEquivalences C P
  have h25 : InvertsTargetEquivalences C P S →
      AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) := by
    intro hInv
    have hEss := ((isLocalizationFunctor_targetEval C P hId).mem_essImage_precomposition_iff S).2 hInv
    obtain ⟨G, ⟨e⟩⟩ := hEss
    let g := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv G)
    have hG : functionSpaceVertexEquiv C D g = HomotopyCategory.objEquiv G :=
      Equiv.apply_symm_apply _ _
    have hHomG : AreHomotopic (targetEval C P ≫ g) S := by
      rw [areHomotopic_iff_functionSpaceIsoClass_eq]
      apply Quotient.sound
      have h : (mapHomotopyCategory ((pre (targetEval C P)).app D)).obj G =
          mk (functionSpaceVertexEquiv E D (targetEval C P ≫ g)) := by
        rw [← functionSpaceVertexEquiv_pre, hG]; rfl
      exact ⟨eqToIso h.symm ≪≫ e⟩
    have hδ : AreHomotopic g (identityArrowEmbedding C P hId ≫ S) := by
      have h := hHomG.comp_left (identityArrowEmbedding C P hId)
      rwa [← Category.assoc, identityArrowEmbedding_comp_targetEval, Category.id_comp] at h
    exact hHomG.symm.trans (hδ.comp_left (targetEval C P))
  have h54 : AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) →
      IsPointwiseRightKan Q S := by
    intro hHom
    exact (isPointwiseRightKan_iff_of_areHomotopic Q hHom).2
      (isPointwiseRightKan_targetEval_comp C P hId (identityArrowEmbedding C P hId ≫ S))
  have h45 : IsPointwiseRightKan Q S →
      AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) := by
    intro hKan
    let S' : E ⟶ D := targetEval C P ≫ identityArrowEmbedding C P hId ≫ S
    have hRestr : AreHomotopic (E₀.ι ≫ S') (E₀.ι ≫ S) := by
      have h := (areHomotopic_identityArrowImage_comp_targetEval_δ C P hId).symm.comp_right S
      simpa only [S', Category.assoc] using h
    obtain ⟨S'', hS''Restr, hS''Hom⟩ := exists_homotopic_extension_of_mono E₀.ι S' hRestr
    have hKan'' : IsPointwiseRightKan Q S'' :=
      (isPointwiseRightKan_iff_of_areHomotopic Q hS''Hom).1
        (isPointwiseRightKan_targetEval_comp C P hId (identityArrowEmbedding C P hId ≫ S))
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
    let : SSet.InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
    let : D.op.Quasicategory := quasicategory_op
    have hTermOp : IsTerminal (opFunctor.obj (⊤_ SSet.{u})) :=
      IsTerminal.ofUniqueHom
        (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
          opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
        (fun X m ↦ by
          apply SSet.opEquivalence.inverse.map_injective
          let h1 : (SSet.opEquivalence.inverse.obj (opFunctor.obj (⊤_ SSet.{u}))) ≅ ⊤_ SSet.{u} :=
            (SSet.opEquivalence.unitIso.app (⊤_ SSet.{u})).symm
          exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
    have hpOp : SSet.categoricalFibrations (opFunctor.map (terminal.from D)) := by
      have hCat : SSet.categoricalFibrations (terminal.from D.op) :=
        (quasicategory_iff_categoricalFibrations_terminal_from D.op).1 inferInstance
      let eTerm : opFunctor.obj (⊤_ SSet.{u}) ≅ ⊤_ SSet.{u} :=
        IsTerminal.uniqueUpToIso hTermOp terminalIsTerminal
      exact (SSet.categoricalFibrations.arrow_mk_iso_iff
        (Arrow.isoMk (Iso.refl D.op) eTerm (terminalIsTerminal.hom_ext _ _))).2 hCat
    have hRelS := (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension Q S).1 hKan
    have hRelS'' := (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension Q S'').1 hKan''
    have hRelS''' : PointwiseKanExtension.IsPointwiseRelativeRightKanExtension Q
        (E₀.ι ≫ S) (terminal.from D) (terminal.from E) S'' := by
      rw [← hS''Restr]; exact hRelS''
    have hOpHom := hRelS.areHomotopic_op hpOp hRelS'''
    exact (AreHomotopic.of_opFunctor_map hOpHom).trans hS''Hom.symm
  have h52 : AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) →
      InvertsTargetEquivalences C P S := by
    intro hHom
    apply ((isLocalizationFunctor_targetEval C P hId).mem_essImage_precomposition_iff S).1
    refine ⟨mk (functionSpaceVertexEquiv C D (identityArrowEmbedding C P hId ≫ S)), ?_⟩
    obtain ⟨e⟩ := hHom.symm
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
    have hObj : (mapHomotopyCategory ((pre (targetEval C P)).app D)).obj
        (mk (functionSpaceVertexEquiv C D (identityArrowEmbedding C P hId ≫ S))) =
        mk (functionSpaceVertexEquiv E D (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S)) := by
      rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre]
    exact ⟨eqToIso hObj ≪≫ e⟩
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_have 2 → 5 := h25
  tfae_have 5 → 4 := h54
  tfae_have 4 → 5 := h45
  tfae_have 5 → 2 := h52
  tfae_finish

/-- Equivalence with membership in the essential image of `v^* = (pre (targetEval C P)).app D`. -/
theorem invertsTargetUnitComponents_iff_mem_essImage [C.Quasicategory]
    (hId : ContainsIdentities C P) {D : SSet.{u}} [D.Quasicategory]
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) :
    InvertsTargetUnitComponents C P hId S ↔
      (mapHomotopyCategory ((pre (targetEval C P)).app D)).essImage
        (mk (functionSpaceVertexEquiv (arrowSubcategory C P : SSet.{u}) D S)) := by
  have h23 : InvertsTargetEquivalences C P S ↔ InvertsTargetUnitComponents C P hId S :=
    (corrected_conditions_tfae C P hId S).out 2 3
  rw [← h23]
  exact ((isLocalizationFunctor_targetEval C P hId).mem_essImage_precomposition_iff S).symm

/-- **Printed `(c) ⇔ (d)` holds genuinely (with left Kan extension).** A diagram `S : E ⟶ D`
inverts the printed source-comparison edges `(id_X, f) : δ(ev₀(f)) ⟶ f` if and only if `S` is a
pointwise left Kan extension of `S|_{E₀}`. Together with `refute_printed_b_implies_c_arrow`,
this pinpoints that the error in HTT Lemma 6.3.5.21 is specifically `(b) ⇒ (c)` (and `(d)`
being left rather than right Kan). -/
theorem invertsPrintedSourceComparison_iff_isPointwiseLeftKan [C.Quasicategory]
    (hId : ContainsIdentities C P) {D : SSet.{u}} [D.Quasicategory]
    (S : (arrowSubcategory C P : SSet.{u}) ⟶ D) :
    InvertsPrintedSourceComparison C P hId S ↔
      FullInclusionKanExtension.IsPointwiseLeftKan (identityArrowImage C P hId) S := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let Q := identityArrowImage C P hId
  let E₀ := fullSubcategory E Q
  let : (E₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  let ε := sourceDeformationCounit C P hId
  -- First show `sourceEval` is right adjoint to `identityArrowEmbedding` and `E₀.ι ⊣ sourceEval ≫ δ₀`.
  have hIsoOnE₀ (f : (E₀ : SSet.{u}) _⦋0⦌) :
      IsIso (homMk (printedSourceComparisonEdge C P hId f.val)) := by
    obtain ⟨x, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero _ _).1 f.property
    obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
    let T := ε.toSimplicialObjectHomotopy
    have hNat : homMk (u.map (sourceEval C P ≫ identityArrowEmbedding C P hId)) ≫
        homMk (printedSourceComparisonEdge C P hId ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)) =
        homMk (printedSourceComparisonEdge C P hId f.val) ≫ homMk u := by
      have h1 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy T u)
      have h2 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' T u)
      have hid : homMk (u.map (𝟙 E)) = homMk u := congrArg homMk (Edge.ext rfl)
      rw [← hid]
      exact h1.trans h2.symm
    have hIsoX : IsIso (homMk
        (printedSourceComparisonEdge C P hId ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x))) := by
      have hConst : SSet.yonedaEquiv.symm
          (printedSourceComparisonEdge C P hId ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)).edge =
          SSet.const ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x) := by
        rw [printedSourceComparisonEdge, simplicialHomotopy_component_yoneda]
        have hW := identityArrowEmbedding_whiskerRight_sourceDeformationCounit_h C P hId
        have h1 : lift (SSet.const ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const x) (𝟙 Δ[1]) ≫ (identityArrowEmbedding C P hId ▷ (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
        rw [h1, Category.assoc, hW, ← Category.assoc]
        simp [SSet.const_comp]
      have hσ : (Edge.id ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x)).edge =
          SSet.yonedaEquiv (SSet.const ((identityArrowEmbedding C P hId).app (op ⦋0⦌) x) :
            (Δ[1] : SSet.{u}) ⟶ E) := by
        change E.map (SimplexCategory.σ 0).op _ = E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _
        congr 3; ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [isIso_homMk_of_edge_eq_local (e' := Edge.id _) (by
        rw [hσ, ← hConst, Equiv.apply_symm_apply]), HomotopyCategory.homMk_id]
      infer_instance
    have hIsoU : IsIso (homMk u) := hu.symm ▸ inferInstance
    have hIsoMapU : IsIso (homMk (u.map (sourceEval C P ≫ identityArrowEmbedding C P hId))) := by
      change IsIso ((mapHomotopyCategory (sourceEval C P ≫ identityArrowEmbedding C P hId)).map
        (homMk u))
      infer_instance
    have hComp : IsIso (homMk (printedSourceComparisonEdge C P hId f.val) ≫ homMk u) := by
      rw [← hNat]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right (homMk (printedSourceComparisonEdge C P hId f.val)) (homMk u)
  have hE₀Hom : AreHomotopic (E₀.ι ≫ sourceEval C P ≫ identityArrowEmbedding C P hId) E₀.ι := by
    let β : SSet.Homotopy (E₀.ι ≫ sourceEval C P ≫ identityArrowEmbedding C P hId) E₀.ι :=
      mkHomotopy ((E₀.ι ▷ (Δ[1] : SSet.{u})) ≫ ε.h)
        (by
          have h : SSet.ι₀ ≫ (E₀.ι ▷ (Δ[1] : SSet.{u})) = E₀.ι ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, h, Category.assoc, ε.h₀])
        (by
          have h : SSet.ι₁ ≫ (E₀.ι ▷ (Δ[1] : SSet.{u})) = E₀.ι ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, h, Category.assoc, ε.h₁, Category.comp_id])
    refine areHomotopic_of_forall_isIso β fun f ↦ ?_
    have hEdge : (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy f).edge =
        (printedSourceComparisonEdge C P hId f.val).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, printedSourceComparisonEdge,
        simplicialHomotopy_component_yoneda]
      change IntervalCorrespondence.intervalEdge f ≫ (E₀.ι ▷ Δ[1]) ≫ ε.h =
        IntervalCorrespondence.intervalEdge f.val ≫ ε.h
      rw [← Category.assoc]
      congr 1
    rw [isIso_homMk_of_edge_eq_local hEdge]
    exact hIsoOnE₀ f
  have hAdjE₀ : IsQuasicategoryLeftAdjoint E₀.ι
      (sourceEval C P ≫ identityArrowEmbeddingToImage C P hId) := by
    -- `δ₀ : C ⟶ E₀` is an equivalence with inverse `E₀.ι ≫ sourceEval` (`δ₀ ≫ E₀.ι ≫ sourceEval = 𝟙 C`
    -- and `(E₀.ι ≫ sourceEval) ≫ δ₀ ≃ 𝟙 E₀`), and `δ ⊣ sourceEval`.
    have hδ₀Inv : AreHomotopic (E₀.ι ≫ sourceEval C P ≫ identityArrowEmbeddingToImage C P hId)
        (𝟙 (E₀ : SSet.{u})) := by
      apply areHomotopic_fullSubcategory_of_comp_ι
      rw [Category.assoc, Category.assoc, identityArrowEmbeddingToImage_ι, Category.id_comp]
      exact hE₀Hom
    have hAdjδ₀ : IsQuasicategoryLeftAdjoint (E₀.ι ≫ sourceEval C P)
        (identityArrowEmbeddingToImage C P hId) :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id hδ₀Inv (by
        rw [← Category.assoc, identityArrowEmbeddingToImage_ι,
          identityArrowEmbedding_comp_sourceEval]
        exact AreHomotopic.refl _)
    have hComp := isQuasicategoryLeftAdjoint_comp _ _ _ _
      hAdjδ₀ (isQuasicategoryLeftAdjoint_identityArrowEmbedding_sourceEval C P hId)
    have hRight : sourceEval C P ≫ identityArrowEmbeddingToImage C P hId =
        sourceEval C P ≫ identityArrowEmbeddingToImage C P hId := rfl
    have hLeft : AreHomotopic ((E₀.ι ≫ sourceEval C P) ≫ identityArrowEmbedding C P hId) E₀.ι := by
      simpa only [Category.assoc] using hE₀Hom
    exact hComp.of_areHomotopic_left hLeft
  have hSrcKan (F : C ⟶ D) :
      FullInclusionKanExtension.IsPointwiseLeftKan Q (sourceEval C P ≫ F) := by
    have hEq : (sourceEval C P ≫ identityArrowEmbeddingToImage C P hId) ≫
        (E₀.ι ≫ sourceEval C P ≫ F) = sourceEval C P ≫ F := by
      rw [Category.assoc, ← Category.assoc (identityArrowEmbeddingToImage C P hId),
        identityArrowEmbeddingToImage_ι, ← Category.assoc (identityArrowEmbedding C P hId),
        identityArrowEmbedding_comp_sourceEval, Category.id_comp]
    rw [← hEq]
    exact isPointwiseLeftKan_of_leftAdjoint_fullSubcategory Q
      (sourceEval C P ≫ identityArrowEmbeddingToImage C P hId) hAdjE₀ (E₀.ι ≫ sourceEval C P ≫ F)
  constructor
  · intro hS
    let β : SSet.Homotopy (sourceEval C P ≫ identityArrowEmbedding C P hId ≫ S) S :=
      mkHomotopy (ε.h ≫ S)
        (by rw [← Category.assoc, ε.h₀, Category.assoc])
        (by rw [← Category.assoc, ε.h₁, Category.id_comp])
    have hHom : AreHomotopic (sourceEval C P ≫ identityArrowEmbedding C P hId ≫ S) S := by
      refine areHomotopic_of_forall_isIso β fun f ↦ ?_
      have hEdge : (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy f).edge =
          ((printedSourceComparisonEdge C P hId f).map S).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
          printedSourceComparisonEdge, simplicialHomotopy_component_yoneda, Category.assoc]
        rfl
      rw [isIso_homMk_of_edge_eq_local hEdge]
      exact hS f
    exact (isPointwiseLeftKan_iff_of_areHomotopic Q hHom).1
      (hSrcKan (identityArrowEmbedding C P hId ≫ S))
  · intro hKan
    let S' : E ⟶ D := sourceEval C P ≫ identityArrowEmbedding C P hId ≫ S
    have hRestr : AreHomotopic (E₀.ι ≫ S') (E₀.ι ≫ S) := by
      simpa only [S', Category.assoc] using hE₀Hom.comp_right S
    obtain ⟨S'', hS''Restr, hS''Hom⟩ := exists_homotopic_extension_of_mono E₀.ι S' hRestr
    have hKan'' : FullInclusionKanExtension.IsPointwiseLeftKan Q S'' :=
      (isPointwiseLeftKan_iff_of_areHomotopic Q hS''Hom).1
        (hSrcKan (identityArrowEmbedding C P hId ≫ S))
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
    let : SSet.InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
    have hToRel (K : E ⟶ D) (hK : FullInclusionKanExtension.IsPointwiseLeftKan Q K) :
        PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q
          (E₀.ι ≫ K) (terminal.from D) (terminal.from E) K :=
      ⟨rfl, terminal.hom_ext _ _, fun x ↦ by
        rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
          ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
        exact hK x⟩
    have hRelS := hToRel S hKan
    have hRelS'' : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q
        (E₀.ι ≫ S) (terminal.from D) (terminal.from E) S'' := by
      rw [← hS''Restr]; exact hToRel S'' hKan''
    have hHom : AreHomotopic S S' :=
      (hRelS.areHomotopic ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
        hRelS'').trans hS''Hom.symm
    obtain ⟨γ, hγ⟩ := hHom.exists_homotopy
    intro f
    let e := printedSourceComparisonEdge C P hId f
    let T := γ.toSimplicialObjectHomotopy
    have hNat : homMk (e.map S) ≫ homMk (Edge.ofSimplicialObjectHomotopy T f) =
        homMk (Edge.ofSimplicialObjectHomotopy T
          ((sourceEval C P ≫ identityArrowEmbedding C P hId).app (op ⦋0⦌) f)) ≫
          homMk (e.map S') := by
      have h1 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy T e)
      have h2 := homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' T e)
      exact h1.trans h2.symm
    have hIso1 := hγ f
    have hIso2 := hγ ((sourceEval C P ≫ identityArrowEmbedding C P hId).app (op ⦋0⦌) f)
    have hIsoS' : IsIso (homMk (e.map S')) := by
      have hIdEdge : (e.map S').edge =
          ((Edge.id ((sourceEval C P).app (op ⦋0⦌) f)).map
            (identityArrowEmbedding C P hId ≫ S)).edge := by
        change (identityArrowEmbedding C P hId ≫ S).app (op ⦋1⦌)
          ((printedSourceComparisonEdge C P hId f).map (sourceEval C P)).edge = _
        rw [printedSourceComparisonEdge_source]; rfl
      rw [isIso_homMk_of_edge_eq_local hIdEdge]
      change IsIso ((mapHomotopyCategory (identityArrowEmbedding C P hId ≫ S)).map
        (homMk (Edge.id _)))
      rw [HomotopyCategory.homMk_id]; infer_instance
    have hComp : IsIso (homMk (e.map S) ≫ homMk (Edge.ofSimplicialObjectHomotopy T f)) := by
      rw [hNat]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right (homMk (e.map S))
      (homMk (Edge.ofSimplicialObjectHomotopy T f))

/-! ### Section 4: Direct functor-category adjunction `δ^* ⊣ v^*`, `Fun_η(E, D) ≃ Fun(C, D)`, and sheaf restriction -/

/-- Whiskering the arrow-category target deformation `η : 𝟙 E ⟶ v ≫ δ` yields the unit
transformation `𝟙 Fun(E, D) ⟶ δ^* ≫ v^*` on functor quasicategories. -/
def functorRestrictionUnit (hId : ContainsIdentities C P) (D : SSet.{u}) :
    AdjunctionUnitTransformation
      ((pre (identityArrowEmbedding C P hId)).app D)
      ((pre (targetEval C P)).app D) :=
  let E : SSet.{u} := arrowSubcategory C P
  let F := (ihom E).obj D
  let H : E ⊗ Δ[1] ⟶ E := (targetDeformationUnit C P hId).h
  let cyl : F ⊗ Δ[1] ⟶ F :=
    curry (lift
      (lift (fst E (F ⊗ Δ[1])) (snd E (F ⊗ Δ[1]) ≫ snd F Δ[1]) ≫ H)
      (snd E (F ⊗ Δ[1]) ≫ fst F Δ[1]) ≫ (ihom.ev E).app D)
  have hAt (i : Fin 2) :
      lift (𝟙 F) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ cyl =
        (pre (lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H)).app D := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((pre _).app D),
      uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc]
    congr 1
  mkHomotopy cyl
    (by
      change lift (𝟙 F) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ cyl = 𝟙 F
      rw [hAt 0]
      change (pre (SSet.ι₀ ≫ (targetDeformationUnit C P hId).h)).app D = 𝟙 F
      rw [(targetDeformationUnit C P hId).h₀, MonoidalClosed.pre_id]; rfl)
    (by
      change lift (𝟙 F) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ cyl = _
      rw [hAt 1]
      change (pre (SSet.ι₁ ≫ (targetDeformationUnit C P hId).h)).app D = _
      rw [(targetDeformationUnit C P hId).h₁]
      rfl)

private theorem functorRestrictionUnit_h (hId : ContainsIdentities C P) (D : SSet.{u}) :
    (functorRestrictionUnit C P hId D).h =
      curry (lift
        (lift (fst (arrowSubcategory C P : SSet.{u})
            (((ihom (arrowSubcategory C P : SSet.{u})).obj D) ⊗ Δ[1]))
          (snd (arrowSubcategory C P : SSet.{u})
            (((ihom (arrowSubcategory C P : SSet.{u})).obj D) ⊗ Δ[1]) ≫
            snd ((ihom (arrowSubcategory C P : SSet.{u})).obj D) Δ[1]) ≫
          (targetDeformationUnit C P hId).h)
        (snd (arrowSubcategory C P : SSet.{u})
          (((ihom (arrowSubcategory C P : SSet.{u})).obj D) ⊗ Δ[1]) ≫
          fst ((ihom (arrowSubcategory C P : SSet.{u})).obj D) Δ[1]) ≫
        (ihom.ev (arrowSubcategory C P : SSet.{u})).app D) := by
  unfold functorRestrictionUnit mkHomotopy
  rfl

/-- **Direct functor-category adjunction `δ^* ⊣ v^*`.** On arbitrary quasicategories `C, D`,
`functorRestrictionUnit` is strictly the unit of an adjunction
`(pre (identityArrowEmbedding C P hId)).app D ⊣ (pre (targetEval C P)).app D`. -/
theorem isUnit_functorRestrictionUnit (hId : ContainsIdentities C P) (D : SSet.{u})
    [D.Quasicategory] :
    (functorRestrictionUnit C P hId D).IsUnit := by
  let E : SSet.{u} := arrowSubcategory C P
  let : ((ihom E).obj D).Quasicategory := functorSimplicialSet_quasicategory E D
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let R := (pre (identityArrowEmbedding C P hId)).app D
  let Pfun := (pre (targetEval C P)).app D
  refine (functorRestrictionUnit C P hId D).isUnit_of_strict ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← pre_map, identityArrowEmbedding_comp_targetEval,
      MonoidalClosed.pre_id]
    rfl
  · apply MonoidalClosed.uncurry_injective
    change uncurry ((functorRestrictionUnit C P hId D).h ≫
        (pre (identityArrowEmbedding C P hId)).app D) =
      uncurry (fst _ _ ≫ (pre (identityArrowEmbedding C P hId)).app D)
    rw [uncurry_pre_app, uncurry_pre_app, functorRestrictionUnit_h, uncurry_curry,
      ← Category.assoc]
    have h1 : (identityArrowEmbedding C P hId ▷ ((ihom E).obj D ⊗ Δ[1])) ≫
        lift (lift (fst E _) (snd E _ ≫ snd _ _) ≫ (targetDeformationUnit C P hId).h)
          (snd E _ ≫ fst _ _) =
        lift (fst C _ ≫ identityArrowEmbedding C P hId) (snd C _ ≫ fst _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
        have h2 : (identityArrowEmbedding C P hId ▷ ((ihom E).obj D ⊗ Δ[1])) ≫
            lift (fst E _) (snd E _ ≫ snd _ _) =
            lift (fst C _) (snd C _ ≫ snd _ _) ≫ (identityArrowEmbedding C P hId ▷ Δ[1]) := rfl
        rw [h2, Category.assoc, identityArrowEmbedding_whiskerRight_targetDeformationUnit_h,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst]
        simp
      · rfl
    rw [h1, uncurry_eq, ← Category.assoc]
    congr 1
  · apply MonoidalClosed.uncurry_injective
    rw [functorRestrictionUnit_h, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h1 : (E ◁ (Pfun ▷ Δ[1])) ≫
        lift (lift (fst E _) (snd E _ ≫ snd _ _) ≫ (targetDeformationUnit C P hId).h)
          (snd E _ ≫ fst _ _) ≫ (ihom.ev E).app D =
        lift (lift (fst E _) (snd E _ ≫ snd _ _) ≫ (targetDeformationUnit C P hId).h ≫ targetEval C P)
          (snd E _ ≫ fst _ _) ≫ (ihom.ev C).app D := by
      have h2 : (E ◁ (Pfun ▷ Δ[1])) ≫
          lift (lift (fst E _) (snd E _ ≫ snd _ _) ≫ (targetDeformationUnit C P hId).h)
            (snd E _ ≫ fst _ _) =
          lift (lift (fst E _) (snd E _ ≫ snd _ _) ≫ (targetDeformationUnit C P hId).h)
            (snd E _ ≫ fst _ _) ≫ (E ◁ Pfun) := rfl
      rw [← Category.assoc, h2, Category.assoc, ← uncurry_eq]
      change _ ≫ uncurry (𝟙 ((ihom C).obj D) ≫ (pre (targetEval C P)).app D) = _
      rw [uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc]
      congr 1
    rw [Category.assoc, h1, targetDeformationUnit_h_comp_targetEval]
    change _ = uncurry (fst _ _ ≫ (pre (targetEval C P)).app D)
    rw [uncurry_pre_app, uncurry_eq, ← Category.assoc (targetEval C P ▷ _)]
    congr 1

/-- Restriction along `δ` is left adjoint to pullback along `v`: `δ^* ⊣ v^*`. -/
theorem isQuasicategoryLeftAdjoint_identityRestriction (hId : ContainsIdentities C P)
    (D : SSet.{u}) [D.Quasicategory] :
    IsQuasicategoryLeftAdjoint
      ((pre (identityArrowEmbedding C P hId)).app D)
      ((pre (targetEval C P)).app D) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : ((ihom E).obj D).Quasicategory := functorSimplicialSet_quasicategory E D
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨functorRestrictionUnit C P hId D, isUnit_functorRestrictionUnit C P hId D⟩

/-- The full subquasicategory `Fun_η(E, D) ⊆ Fun(E, D)` spanned by diagrams satisfying the
equivalent corrected conditions `(b) ⇔ (c) ⇔ (d)`. -/
abbrev targetInvertingFunctors (D : SSet.{u}) :
    ((ihom (arrowSubcategory C P : SSet.{u})).obj D).Subcomplex :=
  localizationInvertingFunctors (targetEval C P) D

/-- Pullback `v^* : Fun(C, D) ⟶ Fun_η(E, D)` restricted to the target-inverting diagrams. -/
@[expose] def targetPrecomposition (D : SSet.{u}) :
    (ihom C).obj D ⟶ (targetInvertingFunctors C P D : SSet.{u}) :=
  localizationPrecomposition (targetEval C P) D

/-- Restriction `δ^* : Fun_η(E, D) ⟶ Fun(C, D)` along the identity-arrow embedding. -/
@[expose] def identityRestrictionOnInverting (hId : ContainsIdentities C P) (D : SSet.{u}) :
    (targetInvertingFunctors C P D : SSet.{u}) ⟶ (ihom C).obj D :=
  (targetInvertingFunctors C P D).ι ≫ (pre (identityArrowEmbedding C P hId)).app D

@[reassoc (attr := simp)]
theorem targetPrecomposition_comp_identityRestrictionOnInverting (hId : ContainsIdentities C P)
    (D : SSet.{u}) :
    targetPrecomposition C P D ≫ identityRestrictionOnInverting C P hId D = 𝟙 ((ihom C).obj D) := by
  rw [targetPrecomposition, identityRestrictionOnInverting,
    ← Category.assoc, localizationPrecomposition_ι, ← NatTrans.comp_app, ← pre_map,
    identityArrowEmbedding_comp_targetEval, MonoidalClosed.pre_id]
  rfl

/-- **Diagram restriction equivalence `Fun(C, D) ≃ Fun_η(E, D)` (forward).** -/
theorem isCategoricalEquivalence_targetPrecomposition [C.Quasicategory]
    (hId : ContainsIdentities C P) (D : SSet.{u}) [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (targetPrecomposition C P D) :=
  (isLocalizationFunctor_targetEval C P hId).precomposition_isCategoricalEquivalence D

/-- **Diagram restriction equivalence `δ^* : Fun_η(E, D) ≃ Fun(C, D)` (inverse).** -/
theorem isCategoricalEquivalence_identityRestrictionOnInverting [C.Quasicategory]
    (hId : ContainsIdentities C P) (D : SSet.{u}) [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (identityRestrictionOnInverting C P hId D) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  have hp : SSet.categoricalEquivalences (targetPrecomposition C P D) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_targetPrecomposition C P hId D)
  have hcomp : SSet.categoricalEquivalences
      (targetPrecomposition C P D ≫ identityRestrictionOnInverting C P hId D) := by
    rw [targetPrecomposition_comp_identityRestrictionOnInverting]
    exact SSet.categoricalEquivalences.id_mem _
  exact SSet.categoricalEquivalences.of_precomp _ _ hp hcomp

/-! #### Source-specific fiberwise small-limit sheaf restriction (`@Yonoha` `#3665#issuecomment-8026517086` §3) -/

section SheafRestriction

variable {ι : Type w} {X : ι → SSet.{u}}

/-- The full subcategory of `Fun(E, D)` spanned by diagrams satisfying both the target-inversion
condition (`Fun_η(E, D)`) and preservation of `v`-small limits on each fiber `fiberIn i`. -/
abbrev sheafTargetInvertingFunctors
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u}) :
    ((ihom (arrowSubcategory C P : SSet.{u})).obj D).Subcomplex :=
  fullSubcategory ((ihom (arrowSubcategory C P : SSet.{u})).obj D) fun F ↦
    InvertsTargetEquivalences C P
        ((functionSpaceVertexEquiv _ D).symm (HomotopyCategory.objEquiv F)) ∧
      ∀ i : ι, PreservesSmallLimits.{v}
        (fiberIn i ≫ (functionSpaceVertexEquiv _ D).symm (HomotopyCategory.objEquiv F))

/-- Pullback `v^*` restricted from `sheavesOnLTop` to `sheafTargetInvertingFunctors`. -/
@[expose] def sheafTargetPrecomposition
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u}) :
    (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D : SSet.{u}) ⟶
      (sheafTargetInvertingFunctors.{u, v} C P fiberIn D : SSet.{u}) :=
  Subcomplex.lift ((sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D).ι ≫
    (pre (targetEval C P)).app D) (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      let F := (functionSpaceVertexEquiv C D).symm z.val
      have hF : IsToposPresheafSheaf.{v} (fun i ↦ fiberIn i ≫ targetEval C P) F :=
        (mem_sheavesOnLTop_obj_zero _ D z.val).1 z.property
      have hEq : (functionSpaceVertexEquiv _ D).symm
          (((pre (targetEval C P)).app D).app (op ⦋0⦌) z.val) = targetEval C P ≫ F := by
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv C D) z.val,
          functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      change InvertsTargetEquivalences C P
          ((functionSpaceVertexEquiv _ D).symm (((pre (targetEval C P)).app D).app (op ⦋0⦌) z.val)) ∧
        ∀ i, PreservesSmallLimits.{v}
          (fiberIn i ≫ (functionSpaceVertexEquiv _ D).symm
            (((pre (targetEval C P)).app D).app (op ⦋0⦌) z.val))
      rw [hEq]
      refine ⟨fun _ _ e he ↦ ?_, fun i ↦ ?_⟩
      · change IsIso ((mapHomotopyCategory F).map (homMk (e.map (targetEval C P))))
        have : IsIso (homMk (e.map (targetEval C P))) := he
        exact (mapHomotopyCategory F).map_isIso _
      · simpa only [restrictToTopos, Category.assoc] using hF i)

/-- Restriction `δ^*` from `sheafTargetInvertingFunctors` back to `sheavesOnLTop`. -/
@[expose] def sheafIdentityRestriction [C.Quasicategory] (hId : ContainsIdentities C P)
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u})
    [D.Quasicategory] :
    (sheafTargetInvertingFunctors.{u, v} C P fiberIn D : SSet.{u}) ⟶
      (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D : SSet.{u}) :=
  Subcomplex.lift ((sheafTargetInvertingFunctors.{u, v} C P fiberIn D).ι ≫
    (pre (identityArrowEmbedding C P hId)).app D) (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      let E : SSet.{u} := arrowSubcategory C P
      let S := (functionSpaceVertexEquiv E D).symm z.val
      have hS := (mem_fullSubcategory_obj_zero _ _).1 z.property
      have hSInv : InvertsTargetEquivalences C P S := hS.1
      have hSLim : ∀ i, PreservesSmallLimits.{v} (fiberIn i ≫ S) := hS.2
      have hHom : AreHomotopic S (targetEval C P ≫ identityArrowEmbedding C P hId ≫ S) :=
        ((corrected_conditions_tfae C P hId S).out 2 5).mp hSInv
      have hEq : (functionSpaceVertexEquiv C D).symm
          (((pre (identityArrowEmbedding C P hId)).app D).app (op ⦋0⦌) z.val) =
          identityArrowEmbedding C P hId ≫ S := by
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv E D) z.val,
          functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      change IsToposPresheafSheaf.{v} (fun i ↦ fiberIn i ≫ targetEval C P)
        ((functionSpaceVertexEquiv C D).symm
          (((pre (identityArrowEmbedding C P hId)).app D).app (op ⦋0⦌) z.val))
      rw [hEq]
      intro i K _ q hq
      have hLim1 : IsLimitDiagram (q ≫ (fiberIn i ≫ S)) := hSLim i q hq
      have hHomQ : AreHomotopic (q ≫ (fiberIn i ≫ S))
          (q ≫ restrictToTopos (fiberIn i ≫ targetEval C P) (identityArrowEmbedding C P hId ≫ S)) := by
        have h1 := (hHom.comp_left (fiberIn i)).comp_left q
        simpa only [restrictToTopos, Category.assoc] using h1
      exact (isLimitDiagram_iff_of_areHomotopic hHomQ).1 hLim1)

@[reassoc (attr := simp)]
theorem sheafTargetPrecomposition_ι
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u}) :
    sheafTargetPrecomposition.{u, v} C P fiberIn D ≫
      (sheafTargetInvertingFunctors.{u, v} C P fiberIn D).ι =
    (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D).ι ≫
      (pre (targetEval C P)).app D :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem sheafIdentityRestriction_ι [C.Quasicategory] (hId : ContainsIdentities C P)
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u})
    [D.Quasicategory] :
    sheafIdentityRestriction.{u, v} C P hId fiberIn D ≫
      (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D).ι =
    (sheafTargetInvertingFunctors.{u, v} C P fiberIn D).ι ≫
      (pre (identityArrowEmbedding C P hId)).app D :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem sheafTargetPrecomposition_comp_sheafIdentityRestriction [C.Quasicategory]
    (hId : ContainsIdentities C P)
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u})
    [D.Quasicategory] :
    sheafTargetPrecomposition.{u, v} C P fiberIn D ≫
      sheafIdentityRestriction.{u, v} C P hId fiberIn D =
    𝟙 (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D : SSet.{u}) := by
  apply (cancel_mono (sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D).ι).1
  rw [Category.assoc, sheafIdentityRestriction_ι, ← Category.assoc,
    sheafTargetPrecomposition_ι, Category.assoc, ← NatTrans.comp_app,
    ← pre_map, identityArrowEmbedding_comp_targetEval,
    MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- **Sheaf restriction equivalence `Shv̂(C) ≃ Y₀` (forward).** The arrow-category equivalence
restricts cleanly to the fiberwise small-limit sheaf subcategories. -/
theorem isCategoricalEquivalence_sheafTargetPrecomposition [C.Quasicategory]
    (hId : ContainsIdentities C P)
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u})
    [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (sheafTargetPrecomposition.{u, v} C P fiberIn D) := by
  let E : SSet.{u} := arrowSubcategory C P
  let : E.Quasicategory := quasicategory_arrowSubcategory C P
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : ((ihom E).obj D).Quasicategory := functorSimplicialSet_quasicategory E D
  let ShC := sheavesOnLTop.{v} (fun i ↦ fiberIn i ≫ targetEval C P) D
  let ShE := sheafTargetInvertingFunctors.{u, v} C P fiberIn D
  let : (ShC : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (ShE : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := sheafTargetPrecomposition.{u, v} C P fiberIn D
  let r := sheafIdentityRestriction.{u, v} C P hId fiberIn D
  have hpr : p ≫ r = 𝟙 (ShC : SSet.{u}) :=
    sheafTargetPrecomposition_comp_sheafIdentityRestriction C P hId fiberIn D
  have hrp : AreHomotopic (r ≫ p) (𝟙 (ShE : SSet.{u})) := by
    apply areHomotopic_fullSubcategory_of_comp_ι
    have hComp : (r ≫ p) ≫ ShE.ι =
        ShE.ι ≫ (pre (identityArrowEmbedding C P hId)).app D ≫ (pre (targetEval C P)).app D := by
      rw [Category.assoc, sheafTargetPrecomposition_ι, ← Category.assoc,
        sheafIdentityRestriction_ι, Category.assoc]
    rw [hComp, Category.id_comp]
    let ηF := functorRestrictionUnit C P hId D
    let β : SSet.Homotopy ShE.ι
        (ShE.ι ≫ (pre (identityArrowEmbedding C P hId)).app D ≫ (pre (targetEval C P)).app D) :=
      mkHomotopy ((ShE.ι ▷ Δ[1]) ≫ ηF.h)
        (by
          have h : SSet.ι₀ ≫ (ShE.ι ▷ (Δ[1] : SSet.{u})) = ShE.ι ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, h, Category.assoc, ηF.h₀, Category.comp_id])
        (by
          have h : SSet.ι₁ ≫ (ShE.ι ▷ (Δ[1] : SSet.{u})) = ShE.ι ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, h, Category.assoc, ηF.h₁])
    refine (areHomotopic_of_forall_isIso β fun z ↦ ?_).symm
    let S := (functionSpaceVertexEquiv E D).symm z.val
    have hz : functionSpaceVertexEquiv E D S = z.val := Equiv.apply_symm_apply _ _
    have hSInv : InvertsTargetEquivalences C P S := ((mem_fullSubcategory_obj_zero _ _).1 z.property).1
    have hSUnit : InvertsTargetUnitComponents C P hId S :=
      ((corrected_conditions_tfae C P hId S).out 2 3).mp hSInv
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun f ↦ ?_
    have hEval : ((Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy z).map
        (evalAtVertex f D)).edge = (((targetDeformationUnit C P hId).component f).map S).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
        Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda]
      change (IntervalCorrespondence.intervalEdge z ≫ (ShE.ι ▷ Δ[1]) ≫ ηF.h) ≫
        evalAtVertex f D = _
      have hInt : IntervalCorrespondence.intervalEdge z ≫ (ShE.ι ▷ (Δ[1] : SSet.{u})) =
          lift (SSet.const z.val) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      rw [← Category.assoc, hInt, Category.assoc, comp_evalAtVertex]
      rw [functorRestrictionUnit_h, uncurry_curry, ← Category.assoc]
      have hLeft : ((lift (SSet.const z.val) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (SSet.const f) (𝟙 (((ihom (arrowSubcategory C P : SSet.{u})).obj D) ⊗ Δ[1]))) ≫
          lift (lift (fst (arrowSubcategory C P : SSet.{u}) _)
              (snd (arrowSubcategory C P : SSet.{u}) _ ≫ snd _ _) ≫
              (targetDeformationUnit C P hId).h)
            (snd (arrowSubcategory C P : SSet.{u}) _ ≫ fst _ _)) =
          (IntervalCorrespondence.intervalEdge f ≫ (targetDeformationUnit C P hId).h) ≫
            lift (𝟙 (arrowSubcategory C P : SSet.{u})) (SSet.const z.val) := rfl
      rw [← Category.assoc (lift (SSet.const z.val) (𝟙 Δ[1]) ≫ _), hLeft, Category.assoc]
      have hEvZ : lift (𝟙 E) (SSet.const z.val) ≫ (ihom.ev E).app D = S := by
        rw [← hz]
        let eT := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
          SSet.stdSimplex.isTerminalObj₀
        have hconst : (SSet.const (functionSpaceVertexEquiv E D S) : E ⟶ _) =
            SSet.stdSimplex.isTerminalObj₀.from E ≫ eT.inv ≫ curry' S := by
          have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv E D S) = eT.inv ≫ curry' S := by
            simp [functionSpaceVertexEquiv, eT]
          rw [← h0, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        have hL : lift (𝟙 E) (SSet.const (functionSpaceVertexEquiv E D S)) ≫ (ihom.ev E).app D =
            lift (𝟙 E) (SSet.stdSimplex.isTerminalObj₀.from E ≫ eT.inv) ≫ uncurry (curry' S) := by
          rw [uncurry_eq, ← Category.assoc, hconst]
          congr 1
        rw [hL, curry', uncurry_curry]
        have hρ : lift (𝟙 E) (SSet.stdSimplex.isTerminalObj₀.from E ≫ eT.inv) ≫ (ρ_ E).hom = 𝟙 E := rfl
        rw [← Category.assoc, hρ, Category.id_comp]
      rw [hEvZ]
    change IsIso (homMk ((Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy z).map
      (evalAtVertex f D)))
    rw [isIso_homMk_of_edge_eq_local hEval]
    exact hSUnit f
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  exact (categoricalEquivalences_iff_exists_inverse p).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hpr ▸ AreHomotopic.refl _),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hrp⟩

/-- **Sheaf restriction equivalence `δ^* : Y₀ ≃ Shv̂(C)` (inverse).** -/
theorem isCategoricalEquivalence_sheafIdentityRestriction [C.Quasicategory]
    (hId : ContainsIdentities C P)
    (fiberIn : ∀ i : ι, (X i).op ⟶ (arrowSubcategory C P : SSet.{u})) (D : SSet.{u})
    [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence
      (sheafIdentityRestriction.{u, v} C P hId fiberIn D) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  have hp : SSet.categoricalEquivalences (sheafTargetPrecomposition.{u, v} C P fiberIn D) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_sheafTargetPrecomposition C P hId fiberIn D)
  have hcomp : SSet.categoricalEquivalences
      (sheafTargetPrecomposition.{u, v} C P fiberIn D ≫
        sheafIdentityRestriction.{u, v} C P hId fiberIn D) := by
    rw [sheafTargetPrecomposition_comp_sheafIdentityRestriction]
    exact SSet.categoricalEquivalences.id_mem _
  exact SSet.categoricalEquivalences.of_precomp _ _ hp hcomp

end SheafRestriction

end EquivalenceOfConditions

/-! ### Section 5: Formal refutations of printed `(b) ⇒ (c)` and `(b) ⇒ (d)` -/

section Refutations

/-- The non-identity arrow `0 → 1` in `Δ[1]`, viewed as a vertex of `arrowSubcategory Δ[1] ⊤`. -/
@[expose] def walkingArrowNonIdVertex :
    (arrowSubcategory (Δ[1] : SSet.{u}) ⊤ : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv Δ[1] Δ[1] (𝟙 Δ[1]),
    (mem_fullSubcategory_obj_zero _ _).2 trivial⟩

private theorem walkingArrow_nonId_not_isIso :
    ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) := by
  intro hIso
  let e := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let invHom : mk ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) ⟶
      mk ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := inv (homMk e)
  obtain ⟨g, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom invHom
  have h0 : g.edge.down.toOrderHom 0 = (1 : Fin 2) := by
    have hs := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v.down.toOrderHom 0) g.src_eq
    exact hs
  have h1 : g.edge.down.toOrderHom 1 = (0 : Fin 2) := by
    have ht := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v.down.toOrderHom 0) g.tgt_eq
    exact ht
  have hle : g.edge.down.toOrderHom 0 ≤ g.edge.down.toOrderHom 1 :=
    g.edge.down.toOrderHom.monotone (Fin.zero_le 1)
  rw [h0, h1] at hle
  exact Nat.not_succ_le_zero 0 hle

/-- **Formal refutation of printed `(b) ⇒ (c)` in HTT Lemma 6.3.5.21.**
For `C = D = Δ[1]`, `P = ⊤`, and `S = targetEval Δ[1] ⊤ : Fun(Δ¹, Δ[1]) ⟶ Δ[1]`,
`S` satisfies printed `(b)` (and every corrected condition `(b)`, `(c)`, `(d)`),
yet fails printed `(c)` because `S(id_0 ⟶ (0 → 1)) = (0 → 1)` is not invertible in `Δ[1]`. -/
theorem refute_printed_b_implies_c_arrow :
    InvertsCommonTargetTriangles (Δ[1] : SSet.{u}) ⊤ (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      InvertsTargetEquivalences (Δ[1] : SSet.{u}) ⊤ (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      InvertsTargetUnitComponents (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial)
        (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      IsPointwiseRightKan (identityArrowImage (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial))
        (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      ¬ InvertsPrintedSourceComparison (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial)
        (targetEval (Δ[1] : SSet.{u}) ⊤) := by
  have hId : ContainsIdentities (Δ[1] : SSet.{u}) ⊤ := fun _ ↦ trivial
  have hInv : InvertsTargetEquivalences (Δ[1] : SSet.{u}) ⊤ (targetEval (Δ[1] : SSet.{u}) ⊤) :=
    fun _ _ _ he ↦ he
  have hTfae := corrected_conditions_tfae (Δ[1] : SSet.{u}) ⊤ hId (targetEval (Δ[1] : SSet.{u}) ⊤)
  refine ⟨(hTfae.out 2 1).mp hInv, hInv, (hTfae.out 2 3).mp hInv, (hTfae.out 2 4).mp hInv, ?_⟩
  intro hPrinted
  have hIso := hPrinted (walkingArrowNonIdVertex.{u})
  have hEdge : ((printedSourceComparisonEdge (Δ[1] : SSet.{u}) ⊤ hId
      walkingArrowNonIdVertex.{u}).map (targetEval (Δ[1] : SSet.{u}) ⊤)).edge =
      (Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).edge := by
    rw [printedSourceComparisonEdge_target, walkingArrowNonIdVertex, Equiv.symm_apply_apply]
    rfl
  exact walkingArrow_nonId_not_isIso ((isIso_homMk_of_edge_eq_local hEdge).1 hIso)

/-- **Formal refutation of printed `(b) ⇒ (d)` (left Kan extension) in HTT Lemma 6.3.5.21.**
The same diagram `S = targetEval Δ[1] ⊤` satisfies printed `(b)` and is a pointwise right Kan
extension of `S|_{E₀}`, yet is not a pointwise left Kan extension of `S|_{E₀}`. -/
theorem refute_printed_b_implies_leftKan_arrow :
    InvertsCommonTargetTriangles (Δ[1] : SSet.{u}) ⊤ (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      ¬ FullInclusionKanExtension.IsPointwiseLeftKan
          (identityArrowImage (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial))
          (targetEval (Δ[1] : SSet.{u}) ⊤) := by
  have hId : ContainsIdentities (Δ[1] : SSet.{u}) ⊤ := fun _ ↦ trivial
  refine ⟨refute_printed_b_implies_c_arrow.1, fun hLKan ↦ ?_⟩
  exact refute_printed_b_implies_c_arrow.2.2.2.2
    ((invertsPrintedSourceComparison_iff_isPointwiseLeftKan (Δ[1] : SSet.{u}) ⊤ hId
      (targetEval (Δ[1] : SSet.{u}) ⊤)).2 hLKan)

/-- **Nondegenerate ∞-topos separation witness (`@Yonoha` Hub `#3665`).**
On the nondegenerate product ∞-topos `X = 𝒮 × 𝒮` (`spaces.{u} ⊗ spaces.{u}`), the first
projection `pr₁ : X ⟶ 𝒮` and the composite `pr₁ ≫ diag : X ⟶ X` satisfy:
1. `𝟙 X ≫ pr₁ = (pr₁ ≫ diag) ≫ pr₁` (postcomposition with the étale projection `pr₁` identifies
   `𝟙 X` and `pr₁ ≫ diag`);
2. `¬ AreHomotopic (𝟙 X) (pr₁ ≫ diag)` (they disagree at the object `(onePointSpace, emptySpace)`
   since `spacesπ₀` separates `emptySpace` from `onePointSpace`). -/
theorem nondegenerate_spacesProd_printed_c_failure :
    let X : SSet.{u + 1} := spaces.{u} ⊗ spaces.{u}
    let pr₁ : X ⟶ spaces.{u} := fst spaces.{u} spaces.{u}
    let diag : spaces.{u} ⟶ X := lift (𝟙 spaces.{u}) (𝟙 spaces.{u})
    (𝟙 X ≫ pr₁ = (pr₁ ≫ diag) ≫ pr₁) ∧ ¬ AreHomotopic (𝟙 X) (pr₁ ≫ diag) := by
  let X : SSet.{u + 1} := spaces.{u} ⊗ spaces.{u}
  let pr₁ : X ⟶ spaces.{u} := fst spaces.{u} spaces.{u}
  let diag : spaces.{u} ⟶ X := lift (𝟙 spaces.{u}) (𝟙 spaces.{u})
  refine ⟨by simp, fun hHom ↦ ?_⟩
  let pt : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
  let emp : spaces.{u} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{u}
  let u₀ : X _⦋0⦌ := (pt, emp)
  have hSnd : AreHomotopic ((SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ 𝟙 X ≫ snd spaces.{u} spaces.{u})
      ((SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ (pr₁ ≫ diag) ≫ snd spaces.{u} spaces.{u}) :=
    (hHom.comp_right (snd spaces.{u} spaces.{u})).comp_left (SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  obtain ⟨γ, hγ⟩ := hSnd.exists_homotopy
  have hIso : IsIso (homMk (Edge.ofSimplicialObjectHomotopy γ.toSimplicialObjectHomotopy
      (stdSimplex.obj₀Equiv.symm 0))) := hγ (stdSimplex.obj₀Equiv.symm 0)
  have hSrc : ((SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ 𝟙 X ≫ snd spaces.{u} spaces.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = emp := rfl
  have hTgt : ((SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ (pr₁ ≫ diag) ≫ snd spaces.{u} spaces.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = pt := rfl
  let e : mk emp ≅ mk pt :=
    eqToIso (congrArg mk hSrc.symm) ≪≫
      asIso (homMk (Edge.ofSimplicialObjectHomotopy γ.toSimplicialObjectHomotopy
        (stdSimplex.obj₀Equiv.symm 0))) ≪≫
      eqToIso (congrArg mk hTgt)
  let piIso := spacesπ₀.{u}.mapIso e
  have hPtObj : spacesπ₀.{u}.obj (mk pt) = π₀ onePointSpace.{u}.obj := by
    rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan]
  have hEmpObj : spacesπ₀.{u}.obj (mk emp) = π₀ presheaves.emptySpace.{u}.obj := by
    rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan]
  have hPt : spacesπ₀.{u}.obj (mk pt) :=
    hPtObj.symm ▸ π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit
  have hEmp : π₀ presheaves.emptySpace.{u}.obj := hEmpObj ▸ piIso.inv hPt
  induction hEmp with | _ v => exact v.elim

end Refutations

end

end HigherToposTheory.EtaleBaseChangeComparison
