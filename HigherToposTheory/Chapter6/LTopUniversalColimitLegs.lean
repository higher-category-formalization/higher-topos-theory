module

public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.RepresentableToposSheaves
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SmallColimitDescent

/-!
# Universal Colimit Legs on Mounted `lTopSheaves` (toward HTT Remark 6.3.5.24)

This module wires the mounted `LTop` universal-morphism system
(`HigherToposTheory.LTopUniversalSheafMorphisms.lTopUniversalMorphismSystem`,
`IsUniversalLTopSheafMorphism`) into the abstract colimit-descent machinery of
`HigherToposTheory.RepresentableToposSheaves` (`isUniversal_colimitLeg`) using the now-proved
[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(`IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`),
[HTT Remark 6.3.5.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644)
(`isInfinityTopos_largeSheaves`), and
[HTT Remark 6.3.5.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=645)
(`largeGeometricMorphism`), advancing
[HTT Remark 6.3.5.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed p. 630) on mounted `lTopSheaves.{u} = Shv̂(LTopᵒᵖ)`.

## Main declarations

1. **Unconditional colimit descent & large inverse-image colimit preservation (6.1.3.9, 6.3.5.17–18)**:
   - `hasSmallColimitDescent_of_isInfinityTopos`: every ∞-topos satisfies `HasSmallColimitDescent`.
   - `hasSmallColimitDescent_largeSheaves` and `hasSmallColimitDescent_largeSheaves_small`:
     for every ∞-topos `Y`, `largeSheaves.{u} Y = Shv_{Ŝ}(Y)` unconditionally satisfies
     `(u + 1)`-small and `u`-small colimit descent.
   - `preservesSmallColimits_largeGeometricMorphism_inverseImage` and
     `preservesSmallColimits_largeGeometricMorphism_inverseImage_small`: for every geometric
     morphism `f : Y ⟶ X`, `(largeGeometricMorphism.{u} f).inverseImage` unconditionally preserves
     `(u + 1)`-small and `u`-small colimits.

2. **Exact equivalence between `LTopUniversalSheafMorphisms` and `BaseChangeTransformation`**:
   - `lTopBaseChangeTransformation` and `lTopBaseChangeFamily`: the family of
     `BaseChangeTransformation (lTopSheaves.{u})` objects obtained by currying
     `lTopBaseChangeComparison f`.
   - `isUniversalAt_lTopBaseChangeTransformation_iff` and `isUniversal_lTopBaseChangeFamily_iff`:
     exact identification of `IsUniversalAt` / `IsUniversal` with
     `IsPullbackSquare (inducedLTopSquare f α)` / `IsUniversalLTopSheafMorphism α`.

3. **Universal colimit legs on mounted `lTopSheaves.{u}` (partial toward HTT Remark 6.3.5.24)**:
   - `isCartesianTransformation_lTopBaseChange_of_universalEdges` and
     `isPullbackSquare_inducedLTopSquare_colimitLeg`: unconditionally for any `(u + 1)`-small
     diagram cone `p : K▷ ⟶ lTopSheaves.{u}` whose source and target restrictions along `f : Y ⟶ X`
     are colimit diagrams, universality on edges of `K` implies Cartesianness on the entire cone
     and pullback-square universality on every colimit leg `colimitLeg p v`.
   - `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit` and
     `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small`: unconditionally for
     any cone `p : K▷ ⟶ lTopSheaves.{u}` whose restriction `p ≫ lTopSheafRestriction hZ` is a
     colimit diagram for every ∞-topos `Z`, universality on all edges of `K` implies
     `IsUniversalLTopSheafMorphism (colimitLeg p v)` for every vertex `v` of `K`.
   - `isUniversalLTopSheafMorphism_colimitLeg` and `isUniversalLTopSheafMorphism_colimitLeg_small`:
     given ONLY HTT Lemma 6.3.5.21's colimit preservation of `lTopSheafRestriction hZ`, every
     small colimit diagram `p : K▷ ⟶ lTopSheaves.{u}` with universal transition edges has
     universal colimit legs `colimitLeg p v`.

This module is a scoped partial step toward HTT Remark 6.3.5.24: all mounted prerequisites
(`6.1.3.9`, `6.3.5.17`, `6.3.5.18`, `6.3.5.19`, `6.3.5.22`) are now discharged unconditionally,
leaving ONLY HTT Lemma `6.3.5.21`'s `PreservesSmallColimits (lTopSheafRestriction hZ)` as an
explicit hypothesis.

## Attribution

- Dependency refresh removing `6.1.3.9` and `6.3.5.18` from the missing inputs for HTT Remark
  6.3.5.24 and scoping the remaining premise strictly to `6.3.5.21`:
  `@kotonagusi`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3923#issuecomment-8129315307`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.LTopUniversalColimitLegs

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Unconditional colimit descent (6.1.3.9, 6.3.5.17) and large inverse-image colimit preservation (6.3.5.18) -/

/-- Every `u`-small simplicial set is `(u + 1)`-small. -/
private theorem small_succ_of_small {K : SSet.{v}} [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u + 1} K :=
  fun d ↦ Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u + 1, u}.symm)

/-- **HTT Theorem 6.1.3.9(4) → `HasSmallColimitDescent`.**
Every ∞-topos `X` unconditionally satisfies `HasSmallColimitDescent`. -/
theorem hasSmallColimitDescent_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    HasSmallColimitDescent.{u} X :=
  fun _ _ _ h0 h1 hBase ↦
    (hX.isColimitDiagram_iff_isCartesianTransformation h1 hBase).1 h0

/-- **Unconditional `(u + 1)`-small colimit descent in `Shv_{Ŝ}(Y) = largeSheaves.{u} Y`**
(HTT Theorem 6.1.3.9 + Remark 6.3.5.17). -/
theorem hasSmallColimitDescent_largeSheaves {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    HasSmallColimitDescent.{u + 1} (largeSheaves.{u} Y : SSet.{u + 2}) :=
  hasSmallColimitDescent_of_isInfinityTopos (isInfinityTopos_largeSheaves.{u} hY)

/-- **Unconditional `u`-small colimit descent in `Shv_{Ŝ}(Y) = largeSheaves.{u} Y`.** -/
theorem hasSmallColimitDescent_largeSheaves_small {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    HasSmallColimitDescent.{u} (largeSheaves.{u} Y : SSet.{u + 2}) := by
  intro K _
  have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small.{u, u + 2}
  exact hasSmallColimitDescent_largeSheaves hY K

/-- **Unconditional `(u + 1)`-small colimit preservation of `f̂^* : Shv_{Ŝ}(X) ⟶ Shv_{Ŝ}(Y)`**
(HTT Remark 6.3.5.18 + Proposition 5.2.3.5). -/
theorem preservesSmallColimits_largeGeometricMorphism_inverseImage {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (largeGeometricMorphism.{u} f).inverseImage := by
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
    (isInfinityTopos_largeSheaves.{u} f.targetTopos).quasicategory_ambient
  have : (largeSheaves.{u} Y : SSet.{u + 2}).Quasicategory :=
    (isInfinityTopos_largeSheaves.{u} f.sourceTopos).quasicategory_ambient
  intro K _ q hq
  exact (largeGeometricMorphism.{u} f).adjunction.isColimitDiagram_comp q hq

/-- **Unconditional `u`-small colimit preservation of `f̂^* : Shv_{Ŝ}(X) ⟶ Shv_{Ŝ}(Y)`.** -/
theorem preservesSmallColimits_largeGeometricMorphism_inverseImage_small {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    PresheafAmbient.PreservesSmallColimits.{u} (largeGeometricMorphism.{u} f).inverseImage := by
  intro K _ q hq
  have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small.{u, u + 2}
  exact preservesSmallColimits_largeGeometricMorphism_inverseImage f q hq

/-! ### Section 2: Exact bridge between `LTopUniversalSheafMorphisms` and `BaseChangeTransformation` -/

/-- The `RepresentableToposSheaves.BaseChangeTransformation` on mounted `lTopSheaves.{u}`
associated to a geometric morphism `f : Y ⟶ X`, obtained by currying `lTopBaseChangeComparison f`. -/
@[expose] def lTopBaseChangeTransformation {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    BaseChangeTransformation (lTopSheaves.{u} : SSet.{u + 2}) where
  target := (largeSheaves.{u} Y : SSet.{u + 2})
  quasicategory := (isInfinityTopos_largeSheaves.{u} f.sourceTopos).quasicategory_ambient
  comparison := curry ((β_ (Δ[1] : SSet.{u + 2}) (lTopSheaves.{u} : SSet.{u + 2})).hom ≫
    lTopBaseChangeComparison.{u} f)

@[simp]
theorem lTopBaseChangeTransformation_target {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (lTopBaseChangeTransformation.{u} f).target = (largeSheaves.{u} Y : SSet.{u + 2}) :=
  rfl

private theorem curry_braiding_comp_arrowEndpoint {E D : SSet.{v}}
    (θ : E ⊗ (Δ[1] : SSet.{v}) ⟶ D) (i : Fin 2) :
    curry ((β_ (Δ[1] : SSet.{v}) E).hom ≫ θ) ≫ arrowEndpoint D i =
      lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ θ := by
  rw [curry_arrowEndpoint, ← Category.assoc]
  congr 1

@[simp]
theorem lTopBaseChangeTransformation_sourceFunctor {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (lTopBaseChangeTransformation.{u} f).sourceFunctor =
      lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage := by
  dsimp only [BaseChangeTransformation.sourceFunctor, lTopBaseChangeTransformation]
  rw [curry_braiding_comp_arrowEndpoint]
  exact lTopBaseChangeComparison_zero.{u} f

@[simp]
theorem lTopBaseChangeTransformation_targetFunctor {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (lTopBaseChangeTransformation.{u} f).targetFunctor =
      lTopSheafRestriction.{u} f.sourceTopos := by
  dsimp only [BaseChangeTransformation.targetFunctor, lTopBaseChangeTransformation]
  rw [curry_braiding_comp_arrowEndpoint]
  exact lTopBaseChangeComparison_one.{u} f

/-- Uncurrying `α ≫ (lTopBaseChangeTransformation f).comparison` yields the braided
`inducedLTopSquare f α`. -/
theorem uncurry_comp_lTopBaseChangeTransformation {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    uncurry (α ≫ (lTopBaseChangeTransformation.{u} f).comparison) =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ inducedLTopSquare.{u} f α := by
  dsimp only [lTopBaseChangeTransformation, inducedLTopSquare,
    UniversalMorphismSystem.inducedSquare, lTopUniversalMorphismSystem,
    UniversalMorphismSystem.ofSheavesOnLTop]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Exact equivalence between `RepresentableToposSheaves.IsUniversalAt` on
`lTopBaseChangeTransformation f` and `IsPullbackSquare (inducedLTopSquare f α)`. -/
theorem isUniversalAt_lTopBaseChangeTransformation_iff {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsUniversalAt (lTopBaseChangeTransformation.{u} f) α ↔
      IsPullbackSquare (inducedLTopSquare.{u} f α) := by
  rw [isUniversalAt_iff_isPullbackSquare, uncurry_comp_lTopBaseChangeTransformation]
  exact isPullbackSquare_swap (inducedLTopSquare.{u} f α)

/-- The full family of base-change transformations on mounted `lTopSheaves.{u}` indexed by all
geometric morphisms `GeometricMorphismObj.{u}`. -/
@[expose] def lTopBaseChangeFamily :
    GeometricMorphismObj.{u} → BaseChangeTransformation (lTopSheaves.{u} : SSet.{u + 2}) :=
  fun j ↦ lTopBaseChangeTransformation.{u} j.morphism

/-- Exact equivalence between `RepresentableToposSheaves.IsUniversal lTopBaseChangeFamily` and
`LTopUniversalSheafMorphisms.IsUniversalLTopSheafMorphism`. -/
theorem isUniversal_lTopBaseChangeFamily_iff
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsUniversal lTopBaseChangeFamily.{u} α ↔ IsUniversalLTopSheafMorphism.{u} α := by
  rw [isUniversalLTopSheafMorphism_iff]
  constructor
  · intro h X Y f
    exact (isUniversalAt_lTopBaseChangeTransformation_iff f α).1
      (h ⟨⟨X, f.targetTopos⟩, ⟨Y, f.sourceTopos⟩, f⟩)
  · intro h j
    exact (isUniversalAt_lTopBaseChangeTransformation_iff j.morphism α).2
      (h j.source.space j.target.space j.morphism)

/-! ### Section 3: Universal colimit legs on mounted `lTopSheaves.{u}` (toward HTT Remark 6.3.5.24) -/

/-- **Unconditional cone-level Cartesian descent on mounted `lTopSheaves.{u}` (HTT Theorem 6.1.3.9
+ Remarks 6.3.5.17–18).**
Given any `(u + 1)`-small diagram cone `p : K▷ ⟶ lTopSheaves.{u}` and any geometric morphism
`f : Y ⟶ X` such that `p ≫ lTopSheafRestriction f.targetTopos` and
`p ≫ lTopSheafRestriction f.sourceTopos` are colimit diagrams, if every edge of `K` maps to a
pullback square under `inducedLTopSquare f`, then the cone transformation
`p ≫ (lTopBaseChangeTransformation f).comparison` is Cartesian. -/
theorem isCartesianTransformation_lTopBaseChange_of_universalEdges
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hX : IsColimitDiagram (p ≫ lTopSheafRestriction.{u} f.targetTopos))
    (hY : IsColimitDiagram (p ≫ lTopSheafRestriction.{u} f.sourceTopos))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsPullbackSquare (inducedLTopSquare.{u} f
        (e ≫ simplicialRightConeDiagram.app K ≫ p))) :
    IsCartesianTransformation (p ≫ (lTopBaseChangeTransformation.{u} f).comparison) := by
  refine isCartesianTransformation_cone_of_universalEdges (lTopBaseChangeTransformation.{u} f) p
    (hasSmallColimitDescent_largeSheaves.{u} f.sourceTopos K) ?_ ?_ fun e ↦
      (isUniversalAt_lTopBaseChangeTransformation_iff f _).2 (hEdges e)
  · rw [lTopBaseChangeTransformation_sourceFunctor, ← Category.assoc]
    exact preservesSmallColimits_largeGeometricMorphism_inverseImage f _ hX
  · rw [lTopBaseChangeTransformation_targetFunctor]
    exact hY

/-- **Unconditional single-morphism colimit-leg universality on mounted `lTopSheaves.{u}`.**
Under the hypotheses of `isCartesianTransformation_lTopBaseChange_of_universalEdges`, every
colimit leg `colimitLeg p v` satisfies `IsPullbackSquare (inducedLTopSquare f (colimitLeg p v))`. -/
theorem isPullbackSquare_inducedLTopSquare_colimitLeg
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hX : IsColimitDiagram (p ≫ lTopSheafRestriction.{u} f.targetTopos))
    (hY : IsColimitDiagram (p ≫ lTopSheafRestriction.{u} f.sourceTopos))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsPullbackSquare (inducedLTopSquare.{u} f
        (e ≫ simplicialRightConeDiagram.app K ≫ p)))
    (v : K _⦋0⦌) :
    IsPullbackSquare (inducedLTopSquare.{u} f (colimitLeg p v)) := by
  rw [← isUniversalAt_lTopBaseChangeTransformation_iff]
  refine isUniversalAt_colimitLeg (lTopBaseChangeTransformation.{u} f) p
    (hasSmallColimitDescent_largeSheaves.{u} f.sourceTopos K) ?_ ?_
    (fun e ↦ (isUniversalAt_lTopBaseChangeTransformation_iff f _).2 (hEdges e)) v
  · rw [lTopBaseChangeTransformation_sourceFunctor, ← Category.assoc]
    exact preservesSmallColimits_largeGeometricMorphism_inverseImage f _ hX
  · rw [lTopBaseChangeTransformation_targetFunctor]
    exact hY

/-- **Unconditional global colimit-leg universality on mounted `lTopSheaves.{u}` for cones whose
restrictions are colimit diagrams.**
For any `(u + 1)`-small cone `p : K▷ ⟶ lTopSheaves.{u}` such that `p ≫ lTopSheafRestriction hZ` is
a colimit diagram in `largeSheaves Z` for every ∞-topos `Z`, if every transition edge of `K` is a
universal morphism (`IsUniversalLTopSheafMorphism`), then every colimit leg `colimitLeg p v` is
universal (`IsUniversalLTopSheafMorphism (colimitLeg p v)`). -/
theorem isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      IsColimitDiagram (p ≫ lTopSheafRestriction.{u} hZ))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) := by
  rw [isUniversalLTopSheafMorphism_iff]
  intro X Y f
  exact isPullbackSquare_inducedLTopSquare_colimitLeg f p
    (hRestr f.targetTopos) (hRestr f.sourceTopos)
    (fun e ↦ (isUniversalLTopSheafMorphism_iff _).1 (hEdges e) X Y f) v

/-- The `u`-small specialization of `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit`. -/
theorem isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      IsColimitDiagram (p ≫ lTopSheafRestriction.{u} hZ))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) := by
  have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small.{u, u + 2}
  exact isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit p hRestr hEdges v

/-- **HTT Remark 6.3.5.24 on mounted `lTopSheaves.{u}` (partial — parametrized ONLY by HTT Lemma
6.3.5.21's colimit preservation of `lTopSheafRestriction`).**
Let `p : K▷ ⟶ lTopSheaves.{u}` be a `(u + 1)`-small colimit diagram (`IsColimitDiagram p`).
Assuming every restriction functor `lTopSheafRestriction hZ : lTopSheaves.{u} ⟶ largeSheaves.{u} Z`
preserves `(u + 1)`-small colimits (HTT Lemma 6.3.5.21), if every edge `e : Δ[1] ⟶ K` maps to a
universal morphism in `lTopSheaves.{u}`, then every colimit leg `colimitLeg p v : p(v) ⟶ colim p`
is universal (`IsUniversalLTopSheafMorphism`). -/
theorem isUniversalLTopSheafMorphism_colimitLeg
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hZ))
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hp : IsColimitDiagram p)
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) := by
  rw [← isUniversal_lTopBaseChangeFamily_iff]
  refine isUniversal_colimitLeg.{u + 1} lTopBaseChangeFamily.{u}
    (fun j ↦ hasSmallColimitDescent_largeSheaves.{u} j.morphism.sourceTopos)
    (fun j ↦ by
      dsimp only [lTopBaseChangeFamily]
      rw [lTopBaseChangeTransformation_sourceFunctor]
      intro L _ q hq
      rw [← Category.assoc]
      exact preservesSmallColimits_largeGeometricMorphism_inverseImage j.morphism _
        (hRestr j.morphism.targetTopos q hq))
    (fun j ↦ by
      dsimp only [lTopBaseChangeFamily]
      rw [lTopBaseChangeTransformation_targetFunctor]
      exact hRestr j.morphism.sourceTopos)
    p hp (fun e ↦ (isUniversal_lTopBaseChangeFamily_iff _).2 (hEdges e)) v

/-- **`u`-small specialization of HTT Remark 6.3.5.24 on mounted `lTopSheaves.{u}`** (partial —
parametrized ONLY by `u`-small colimit preservation of `lTopSheafRestriction hZ`). -/
theorem isUniversalLTopSheafMorphism_colimitLeg_small
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hZ))
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hp : IsColimitDiagram p)
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) := by
  have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small.{u, u + 2}
  exact isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit p
    (fun hZ ↦ hRestr hZ p hp) hEdges v

end

end HigherToposTheory.LTopUniversalColimitLegs
