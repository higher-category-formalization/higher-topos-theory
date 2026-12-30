module

import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.ToposFilteredColimits
import HigherToposTheory.Chapter7.ToposShape.PowerShape
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Examples for the global-sections square on a compact Hausdorff space

1. **Instances.** The square of `HigherToposTheory.CompactGlobalSectionsMate` along the geometric
   morphism `Γ : Shv(Y) ⟶ 𝒮` is left adjointable when `X` is the unit interval or the Cantor space
   and `Y` is the real line.
2. **A moving check.** Let `X` be the discrete two-point space and take the geometric morphism
   `𝒮 × 𝒮 ⟶ 𝒮` with the diagonal as inverse image and the product as direct image. The sheaf of
   spaces `F` on `X` with a point over `{true}` and no sections over `{false}` is not constant. At
   `F`, the push-pull transformation `Δ(Γ F) ⟶ Γ(L F)` of the square on `Shv_KU(X; -)` is an
   identity.
3. **The ordinary comparison, compact case.** For a compact space `X`, a space `Y` and a discrete
   space `A`, continuous maps `Y ⟶ C(X, A)` into the *discrete* set `C(X, A)` are the same as
   continuous maps `Y × X ⟶ A`. We check this on a map `h(y, x) = y₀ xor x₀` of the Cantor space
   whose curried sections vary with `y`. On paper, this bijection is the global-sections
   comparison for the constant sheaf `A` and the inverse image `Set ⟶ Shv(Y; Set)`, evaluated on
   an open subset of `Y`
   ([Yonoha's compact evaluation check](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4071#issuecomment-8027397227)).
   That identification with the push-pull transformation of the Book is not formalized here.
4. **The ordinary comparison, noncompact case.** For the discrete space `X = ℕ`, the Set-level
   comparison `Hom(Y, D(Bool^ℕ)) ⟶ ∏_ℕ Hom(Y, D(Bool))`, where `D` is the discrete topology, is
   injective and not surjective on the Cantor space `Y`: the coordinate projections do not come
   from a locally constant map. For a finite set in place of `ℕ` it is bijective. This shows only
   that the Set-level comparison fails for `X = ℕ`.

Parts 3 and 4 are adapted from
[Yonoha's compact evaluation check](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4071#issuecomment-8027397227)
and [Yonoha's discrete product check](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4071#issuecomment-8024863800)
on Hub #4071.
-/

open CategoryTheory Topology Set
open HigherToposTheory HigherToposTheory.CompactGlobalSectionsMate

namespace HigherToposTheory.Examples.CompactGlobalSectionsMate

noncomputable section

/-! ### Instances -/

/-- The unit interval and the real line. -/
example : IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
    (X := ULift.{1} unitInterval) (constantSheafFunctor_isLeftAdjoint (ULift.{1} ℝ)))) :=
  isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor _ _

/-- The Cantor space `Bool^ℕ`. -/
abbrev Cantor : Type := ℕ → Bool

/-- The Cantor space and the real line. The Cantor space is compact Hausdorff and totally
disconnected, but it is not discrete. -/
example : IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
    (X := ULift.{1} Cantor) (constantSheafFunctor_isLeftAdjoint (ULift.{1} ℝ)))) :=
  isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor _ _

/-! ### A moving check on two points -/

section TwoPoints

open Opposite SSet TopologicalSpace CompactOrOpen ToposShape FunctorFilteredColimits
open scoped Simplicial

/-- The discrete two-point space, in the universe of the simplices of `spaces.{0}`. -/
abbrev TwoPoints : Type 1 := ULift.{1} Bool

/-- The open point `{b}`. -/
def point (b : Bool) : Opens TwoPoints := ⟨{ULift.up b}, isOpen_discrete _⟩

/-- `𝒮 × 𝒮`, as the power `𝒮 ^ Bool`. -/
abbrev spacesPair : SSet.{1} := ∏ᶜ fun _ : ULift.{1} Bool ↦ spaces.{0}

/-- The geometric morphism `𝒮 × 𝒮 ⟶ 𝒮` whose inverse image is the diagonal. -/
abbrev pairMorphism : GeometricMorphism.{0, 1} spacesPair spaces.{0} :=
  powerMorphism (ULift.{1} Bool)

instance : spacesPair.Quasicategory := pairMorphism.sourceTopos.quasicategory

/-- The diagonal `𝒮 ⟶ 𝒮 × 𝒮` is left adjoint to the product. -/
theorem diagonal_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint pairMorphism.inverseImage pairMorphism.pushforward :=
  pairMorphism.adjunction

/-- The sheaf of spaces with a point over `{true}` and no sections over `{false}`. -/
def movingSheaf : (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) _⦋0⦌ :=
  openSubterminal (point true)

/-- `movingSheaf` has sections over `{true}`. -/
example : Nonempty ((sheafSections movingSheaf (point true)) _⦋0⦌) :=
  nonempty_sheafSections_openSubterminal_iff.2 le_rfl

/-- `movingSheaf` has no sections over `{false}`. So it is not constant. -/
example : IsEmpty ((sheafSections movingSheaf (point false)) _⦋0⦌) := by
  refine not_nonempty_iff.1 fun h ↦ ?_
  have h' := nonempty_sheafSections_openSubterminal_iff.1 h
  have hm : ULift.up false ∈ (point true : Set TwoPoints) := h' rfl
  simp [point] at hm

/-- `movingSheaf`, as an object of `Shv_KU(X; 𝒮)`. -/
def movingMixedSheaf : (compactOrOpenSheaves TwoPoints spaces.{0} : SSet.{1}).HomotopyCategory :=
  HomotopyCategory.mk ((sheafExtension TwoPoints spaces.{0} hasLeftExactFilteredColimits_spaces).app
    (op ⦋0⦌) movingSheaf)

/-- **The push-pull transformation at `movingSheaf` is an identity.** For the adjunctions of
`exists_pushPullTransform_mixedGlobalSections_eq_eqToHom`, the component at `movingMixedSheaf` of
the push-pull transformation of the square
```
  Shv_KU(X; 𝒮 × 𝒮) --(- ≫ ×)--> Shv_KU(X; 𝒮)
         |Γ                         |Γ
       𝒮 × 𝒮  -------- × -------->  𝒮
```
is the identity of `Δ(F(X)) = (L F)(X)`. -/
example : ∃ (a : mapHomotopyCategory pairMorphism.inverseImage ⊣
      mapHomotopyCategory pairMorphism.pushforward)
    (adj : mapHomotopyCategory (mixedLeft (X := TwoPoints) diagonal_isLeftAdjoint
        pairMorphism.leftExact hasLeftExactFilteredColimits_spaces
        pairMorphism.sourceTopos.hasLeftExactFilteredColimits
        (admitsSmallLimits_of_isInfinityTopos pairMorphism.sourceTopos)) ⊣
      mapHomotopyCategory (mixedRight (X := TwoPoints) diagonal_isLeftAdjoint
        hasLeftExactFilteredColimits_spaces)),
    ∃ e, (pushPullTransform a adj (strictSquareIso
      (mixedRight_mixedGlobalSections (X := TwoPoints) diagonal_isLeftAdjoint
        hasLeftExactFilteredColimits_spaces)).hom).app movingMixedSheaf = eqToHom e := by
  obtain ⟨a, adj, h⟩ := exists_pushPullTransform_mixedGlobalSections_eq_eqToHom
    (X := TwoPoints) diagonal_isLeftAdjoint pairMorphism.leftExact
    hasLeftExactFilteredColimits_spaces
    pairMorphism.sourceTopos.hasLeftExactFilteredColimits
    (admitsSmallLimits_of_isInfinityTopos pairMorphism.sourceTopos)
  exact ⟨a, adj, h movingMixedSheaf⟩

/-- The square on sheaves for the same geometric morphism and any compact Hausdorff space. -/
example : IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
    (X := TwoPoints) diagonal_isLeftAdjoint)) :=
  isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism pairMorphism

end TwoPoints

section Cantor

/-! ### The ordinary comparison on a compact space -/

section Evaluation

variable {Y X A : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace A]

/-- Continuous maps from `Y` to the set `C(X, A)` with the discrete topology. -/
abbrev DiscFamilies (Y X A : Type) [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace A] :=
  @ContinuousMap Y C(X, A) _ ⊥

/-- The comparison `u ↦ ((y, x) ↦ u(y)(x))`. -/
def uncurrying (f : DiscFamilies Y X A) : C(Y × X, A) := by
  letI : TopologicalSpace C(X, A) := ⊥
  letI : DiscreteTopology C(X, A) := ⟨rfl⟩
  refine ⟨fun p ↦ f p.1 p.2, ?_⟩
  apply continuous_def.2
  intro s hs
  apply isOpen_prod_iff.2
  intro y x hp
  refine ⟨f ⁻¹' {f y}, (f y) ⁻¹' s, f.continuous.isOpen_preimage _ (isOpen_discrete _),
    (f y).continuous.isOpen_preimage _ hs, by simp, hp, ?_⟩
  intro q hq
  change f q.1 q.2 ∈ s
  rw [Set.mem_singleton_iff.mp hq.1]
  exact hq.2

/-- The section `x ↦ h(y, x)`. -/
def slice (h : C(Y × X, A)) (y : Y) : C(X, A) :=
  ⟨fun x ↦ h (y, x), h.continuous.comp (Continuous.prodMk_right y)⟩

/-- If `X` is compact and `A` is discrete, then `y ↦ h(y, -)` is locally constant. This uses the
tube lemma. -/
theorem slice_continuous [DiscreteTopology A] [CompactSpace X] (h : C(Y × X, A)) :
    @Continuous Y C(X, A) _ ⊥ (slice h) := by
  let _ : TopologicalSpace C(X, A) := ⊥
  let _ : DiscreteTopology C(X, A) := ⟨rfl⟩
  apply continuous_discrete_rng.2
  intro g
  apply isOpen_iff_mem_nhds.2
  intro y hy
  let E : Set (Y × X) := {p | h p = h (y, p.2)}
  have hE : IsOpen E := by
    have c₂ : Continuous (fun p : Y × X ↦ h (y, p.2)) :=
      h.continuous.comp (continuous_const.prodMk continuous_snd)
    exact (h.continuous.prodMk c₂).isOpen_preimage {p : A × A | p.1 = p.2} (isOpen_discrete _)
  have hprod : ({y} : Set Y) ×ˢ (Set.univ : Set X) ⊆ E := by
    intro p hp
    change h p = h (y, p.2)
    rw [← Set.mem_singleton_iff.mp hp.1]
  obtain ⟨U, V, hU, -, hyU, hXV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hE hprod
  apply Filter.mem_of_superset (hU.mem_nhds (hyU (Set.mem_singleton y)))
  intro z hz
  have hh : slice h z = slice h y :=
    ContinuousMap.ext fun x ↦ hUV (show (z, x) ∈ U ×ˢ V from ⟨hz, hXV (Set.mem_univ x)⟩)
  change slice h z ∈ ({g} : Set C(X, A))
  rw [hh]
  exact hy

/-- The inverse of the comparison. -/
def currying [DiscreteTopology A] [CompactSpace X] (h : C(Y × X, A)) : DiscFamilies Y X A := by
  letI : TopologicalSpace C(X, A) := ⊥
  exact ⟨slice h, slice_continuous h⟩

/-- **The comparison is bijective if `X` is compact.** -/
def evaluationEquiv (Y X A : Type) [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace X] : DiscFamilies Y X A ≃ C(Y × X, A) where
  toFun := uncurrying
  invFun := currying
  left_inv f := by
    let _ : TopologicalSpace C(X, A) := ⊥
    exact ContinuousMap.ext fun y ↦ ContinuousMap.ext fun x ↦ rfl
  right_inv h := ContinuousMap.ext fun p ↦ rfl

/-- A continuous map `Cantor × Cantor ⟶ Bool`, `h(y, x) = y₀ xor x₀`. -/
def moving : C(Cantor × Cantor, Bool) :=
  ⟨fun p ↦ Bool.xor (p.1 0) (p.2 0), by
    have c : Continuous (fun p : Bool × Bool ↦ Bool.xor p.1 p.2) := continuous_of_discreteTopology
    have c₀ : Continuous (fun v : Cantor ↦ v 0) := continuous_apply 0
    have c₁ : Continuous (fun p : Cantor × Cantor ↦ p.1 0) := c₀.comp continuous_fst
    have c₂ : Continuous (fun p : Cantor × Cantor ↦ p.2 0) := c₀.comp continuous_snd
    exact c.comp (c₁.prodMk c₂)⟩

/-- The family of sections of `moving` is not constant. -/
example : currying moving (fun _ ↦ false) ≠ currying moving (fun _ ↦ true) := by
  intro h
  have e := congrArg (fun g : C(Cantor, Bool) ↦ g (fun _ ↦ false)) h
  change false = true at e
  contradiction

/-- The comparison recovers `moving` from its family of sections. -/
example : uncurrying (currying moving) = moving :=
  (evaluationEquiv Cantor Cantor Bool).right_inv moving

end Evaluation

/-! ### The ordinary comparison on a noncompact space -/

section Product

/-- The coordinate projection `y ↦ y i` of the Cantor space. -/
def coordinate (i : ℕ) : TopCat.of Cantor ⟶ TopCat.discrete.obj Bool :=
  TopCat.ofHom ⟨fun x ↦ x i, continuous_apply i⟩

/-- The comparison `Hom(Y, D(Bool^I)) ⟶ ∏_I Hom(Y, D(Bool))`, given by composition with the
coordinate projections. -/
def comparison {I : Type} (f : TopCat.of Cantor ⟶ TopCat.discrete.obj (I → Bool)) :
    I → (TopCat.of Cantor ⟶ TopCat.discrete.obj Bool) :=
  fun i ↦ f ≫ TopCat.discrete.map (TypeCat.ofHom fun x ↦ x i)

/-- No point of the Cantor space is open. -/
theorem not_isOpen_singleton (x : Cantor) : ¬ IsOpen ({x} : Set Cantor) := by
  intro hx
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds
    (hx.mem_nhds (Set.mem_singleton x)) (fun i ↦ !(x i))
  obtain ⟨k, hk⟩ := I.exists_notMem
  have H := congrFun (Set.mem_singleton_iff.mp hI) k
  simp [Finset.piecewise, hk] at H

/-- The comparison is injective. -/
example {I : Type} : Function.Injective (comparison (I := I)) := by
  intro f g h
  exact TopCat.ext fun x ↦ funext fun i ↦
    congrArg (fun a : TopCat.of Cantor ⟶ TopCat.discrete.obj Bool ↦ a x) (congrFun h i)

/-- **The comparison is not surjective for `I = ℕ`.** The family of coordinate projections would
come from a map with the underlying function of the identity, but no point of the Cantor space is
open. -/
example : ¬ Function.Surjective (comparison (I := ℕ)) := by
  intro hs
  obtain ⟨f, hf⟩ := hs coordinate
  have hval (x : Cantor) : f x = x :=
    funext fun i ↦ congrArg (fun g : TopCat.of Cantor ⟶ TopCat.discrete.obj Bool ↦ g x)
      (congrFun hf i)
  let x : Cantor := fun _ ↦ false
  have hpre := f.hom.continuous.isOpen_preimage {x} (trivial : @IsOpen (ℕ → Bool) ⊥ {x})
  have heq : f ⁻¹' ({x} : Set (TopCat.discrete.obj (ℕ → Bool))) = ({x} : Set Cantor) := by
    ext y
    change f y = x ↔ y = x
    rw [hval]
    rfl
  rw [heq] at hpre
  exact not_isOpen_singleton x hpre

/-- The comparison is surjective for a finite index set `I`. -/
example (I : Type) [Finite I] : Function.Surjective (comparison (I := I)) := by
  intro g
  have ht : (Pi.topologicalSpace : TopologicalSpace (I → Bool)) = ⊥ := DiscreteTopology.eq_bot
  have hc : @Continuous Cantor (I → Bool) _ ⊥ (fun x i ↦ g i x) := by
    rw [← ht]
    exact continuous_pi fun i ↦ (g i).hom.continuous
  exact ⟨@TopCat.ofHom Cantor (I → Bool) _ ⊥
    (@ContinuousMap.mk Cantor (I → Bool) _ ⊥ (fun x i ↦ g i x) hc), funext fun _ ↦ rfl⟩

end Product

end Cantor

end

end HigherToposTheory.Examples.CompactGlobalSectionsMate
