module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
public import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter5.ContinuousFunctorLimits
public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.ProductAdjunctions
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ProductInfinityTopos
public import HigherToposTheory.Chapter6.ProductLimits
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.OpenSubsetSlices

import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
import HigherToposTheory.Chapter1.EnrichedDiagramLimits
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The shape counit of a Pro-space need not be an equivalence (HTT Warning 7.1.6.16)

Partial formalization toward
[HTT Warning 7.1.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017, printed p. 716): if `X̂` is a Pro-space (an accessible left exact functor
`𝒮 ⟶ 𝒮`), then the shape `Sh(𝒮_{/X̂})` of its associated ∞-topos of local systems `𝒮_{/X̂}`
is not necessarily equivalent to `X̂`; in general one has only a canonical counit morphism
`Sh(𝒮_{/X̂}) ⟶ X̂` in `Pro(𝒮)`.

## Scope note

This module constructs the cofiltered tail Pro-space `X̂_tail = tailGermSpaces`
(`Y ↦ colim_n Y^{k ≥ n}`), proves unconditionally that any ∞-topos admitting a homotopy-compatible
cone of geometric morphisms to `{∏_{k ≥ n} 𝒮}` collapses to `Δ[0]` with shape not equivalent to
`X̂_tail`, constructs the single morphism `tailShapeCounit : Sh(Δ[0]) ⟶ X̂_tail` and proves it is
not an equivalence, and proves the positive contrast `Sh(∏_A 𝒮) ≃ powerSpaces A` (where `∏_A 𝒮`
stands for `𝒮_{/A}`). It does **not** define the general local-systems ∞-topos `𝒮_{/X̂}` (the limit
of the diagram `θ` on p. 716) or the general counit `Sh(𝒮_{/X̂}) ⟶ X̂`, nor does it formalize that
the tail tower is cofinal in the diagram classified by `tailGermSpaces`, the equivalences
`𝒮_{/Tail n} ≃ ∏_{k ≥ n} 𝒮` with their transition functors, or the limit property identifying
`𝒮_{/X̂_tail}` with `Δ[0]`.

All definitions in this file are scoped inside `HigherToposTheory.ProSpaceShapeCounitFailure`
so that this module stays completely standalone on `origin/main` and avoids namespace collisions.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory EnrichedOrdinaryCategory
  Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod Cardinal

universe u v

namespace HigherToposTheory

namespace ProSpaceShapeCounitFailure

noncomputable section

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 1: Scoped Pro-spaces, shapes, and counits (HTT 7.1.6.1, 7.1.6.3, 7.1.6.16) -/

/-- **HTT Definition 7.1.6.1 (scoped).** A functor `F : 𝒮 ⟶ 𝒮` is a Pro-space if it is left exact
and accessible (preserves `u`-small `κ`-filtered colimits for some `u`-small regular cardinal `κ`). -/
@[expose] def IsProSpace (F : spaces.{u} ⟶ spaces.{u}) : Prop :=
  IsLeftExact F ∧ ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize F κ

/-- A bundled Pro-space: an accessible left exact endofunctor of `spaces.{u}`. -/
structure ProSpace : Type (u + 1) where
  /-- The underlying endofunctor `𝒮 ⟶ 𝒮`. -/
  functor : spaces.{u} ⟶ spaces.{u}
  /-- Left exactness (HTT Remark 5.3.2.2). -/
  leftExact : IsLeftExact functor
  /-- Accessibility (HTT Definition 5.3.4.5 / 5.4.2.5). -/
  accessible : ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize functor κ

theorem ProSpace.isProSpace (X : ProSpace.{u}) : IsProSpace X.functor :=
  ⟨X.leftExact, X.accessible⟩

/-- **HTT Definition 7.1.6.1 (scoped).** The full subcategory `Pro(𝒮) ⊆ Fun(𝒮, 𝒮)ᵒᵖ` spanned by
accessible left exact functors `𝒮 ⟶ 𝒮`. -/
@[expose] def proSpacesSubcategory : ((ihom spaces.{u}).obj spaces.{u}).op.Subcomplex :=
  fullSubcategory ((ihom spaces.{u}).obj spaces.{u}).op fun x ↦
    IsProSpace ((functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      (SSet.opObjEquiv (HomotopyCategory.objEquiv x)))

/-- **HTT Definition 7.1.6.3 (scoped).** The shape of an ∞-topos `X` equipped with its terminal
geometric morphism `q : X ⟶ 𝒮`, defined as the endofunctor `q_* ∘ q^* : 𝒮 ⟶ 𝒮`. -/
@[expose] def shapeFunctor {X : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    spaces.{u} ⟶ spaces.{u} :=
  q.inverseImage ≫ q.pushforward

/-- The shape functor `q_* ∘ q^*` of any geometric morphism `q : X ⟶ 𝒮` is left exact. -/
theorem isLeftExact_shapeFunctor {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) : IsLeftExact (shapeFunctor q) :=
  q.leftExact.comp (q.adjunction.isLeftExact_right q.sourceTopos.admitsFiniteColimits_op)

/-- Equivalence of Pro-spaces in `Pro(𝒮) ⊆ Fun(𝒮, 𝒮)ᵒᵖ`, i.e., homotopy equivalence in
`Fun(𝒮, 𝒮)`. -/
@[expose] def IsEquivProSpace (F G : spaces.{u} ⟶ spaces.{u}) : Prop :=
  AreHomotopic F G

/-- A morphism `F ⟶ G` in `Pro(𝒮) ⊆ Fun(𝒮, 𝒮)ᵒᵖ` is an edge `G ⟶ F` in `Fun(𝒮, 𝒮)`. -/
abbrev ProSpaceMorphism (F G : spaces.{u} ⟶ spaces.{u}) : Type (u + 1) :=
  Edge (X := (ihom spaces.{u}).obj spaces.{u})
    (functionSpaceVertexEquiv spaces.{u} spaces.{u} G)
    (functionSpaceVertexEquiv spaces.{u} spaces.{u} F)

/-- A morphism in `Pro(𝒮)` is an equivalence if its underlying edge in `Fun(𝒮, 𝒮)` is an
isomorphism in the homotopy category. -/
@[expose] def ProSpaceMorphism.IsEquivalence {F G : spaces.{u} ⟶ spaces.{u}}
    (α : ProSpaceMorphism F G) : Prop :=
  IsIso (homMk α)

/-- Equivalent Pro-spaces have isomorphic values at every space `y` in the homotopy category
`h𝒮`. -/
theorem nonempty_iso_eval_of_isEquivProSpace {F G : spaces.{u} ⟶ spaces.{u}}
    (h : IsEquivProSpace F G) (y : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) y) ≅
      HomotopyCategory.mk (G.app (op ⦋0⦌) y)) := by
  rw [IsEquivProSpace, AreHomotopic,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  have e' := (SSet.mapHomotopyCategory (evalAtVertex y spaces.{u})).mapIso e
  change HomotopyCategory.mk ((evalAtVertex y spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} F)) ≅
    HomotopyCategory.mk ((evalAtVertex y spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} G)) at e'
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at e'
  exact ⟨e'⟩

/-- Equivalent Pro-spaces have bijective `π₀` at every space `y`. -/
theorem nonempty_equiv_pi0_of_isEquivProSpace {F G : spaces.{u} ⟶ spaces.{u}}
    (h : IsEquivProSpace F G) (y : spaces.{u} _⦋0⦌) :
    Nonempty (π₀ (spaces.vertexEquiv (F.app (op ⦋0⦌) y)).obj ≃
      π₀ (spaces.vertexEquiv (G.app (op ⦋0⦌) y)).obj) := by
  obtain ⟨e⟩ := nonempty_iso_eval_of_isEquivProSpace h y
  exact ⟨(spacesπ₀.mapIso e).toEquiv⟩

/-- If `F(y)` has nonempty vertices while `G(y)` has empty vertices, then `F` and `G` are not
equivalent as Pro-spaces. -/
theorem not_isEquivProSpace_of_nonempty_isEmpty {F G : spaces.{u} ⟶ spaces.{u}}
    (y : spaces.{u} _⦋0⦌)
    (hF : Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) y)).obj _⦋0⦌))
    (hG : IsEmpty ((spaces.vertexEquiv (G.app (op ⦋0⦌) y)).obj _⦋0⦌)) :
    ¬ IsEquivProSpace F G := by
  intro h
  obtain ⟨e⟩ := nonempty_equiv_pi0_of_isEquivProSpace h y
  obtain ⟨x⟩ := hF
  obtain ⟨z, _⟩ := π₀.mk_surjective (e (π₀.mk x))
  exact hG.false z

/-- If a morphism `α : F ⟶ G` in `Pro(𝒮)` is an equivalence, then `F` and `G` are equivalent
Pro-spaces. -/
theorem isEquivProSpace_of_proSpaceMorphism_isEquivalence {F G : spaces.{u} ⟶ spaces.{u}}
    {α : ProSpaceMorphism F G} (hα : α.IsEquivalence) : IsEquivProSpace F G := by
  rw [IsEquivProSpace, AreHomotopic,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have : IsIso (homMk α) := hα
  exact ⟨(asIso (homMk α)).symm⟩

/-! ### Section 2: Ordinary `Set`-level Pro-object model (`Pro(Set)`) -/

/-- The `n`-th tail set `{k : ℕ // n ≤ k}`, lifted to universe `u`. -/
abbrev Tail (n : ℕ) : Type u := ULift.{u} {k : ℕ // n ≤ k}

/-- Inclusion `Tail n → Tail m` for `m ≤ n`. -/
@[expose] def tailIncl {m n : ℕ} (h : m ≤ n) (x : Tail.{u} n) : Tail.{u} m :=
  ⟨⟨x.down.val, le_trans h x.down.property⟩⟩

/-- The inverse limit `lim_n Tail n` of the cofiltered tail tower in `Type u`. -/
@[expose] def SetTailLimit : Type u :=
  { f : ∀ n : ℕ, Tail.{u} n // ∀ {m n : ℕ} (h : m ≤ n), tailIncl h (f n) = f m }

/-- The inverse limit of the cofiltered tail tower `{k ≥ n}` is empty. -/
theorem setTailLimit_isEmpty : IsEmpty SetTailLimit.{u} := by
  refine ⟨fun x ↦ ?_⟩
  let k := (x.val 0).down.val
  have h := congrArg (fun t : Tail.{u} 0 ↦ t.down.val) (x.property (Nat.zero_le (k + 1)))
  have hle : k + 1 ≤ (x.val (k + 1)).down.val := (x.val (k + 1)).down.property
  dsimp [tailIncl] at h
  omega

/-- Eventual equality of `ℕ`-indexed sequences in a type `Y`. -/
@[expose] def tailGermSetoid (Y : Type u) : Setoid (ℕ → Y) where
  r f g := ∃ N : ℕ, ∀ k, N ≤ k → f k = g k
  iseqv :=
    ⟨fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩,
     fun ⟨N, h⟩ ↦ ⟨N, fun k hk ↦ (h k hk).symm⟩,
     fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun k hk ↦
       (h₁ k ((le_max_left N₁ N₂).trans hk)).trans (h₂ k ((le_max_right N₁ N₂).trans hk))⟩⟩

/-- The `Set`-level Pro-object `X̂(Y) = colim_n (Tail n → Y) ≅ (ℕ → Y) / ~_ev`. -/
abbrev SetTailProFunctor (Y : Type u) : Type u :=
  Quotient (tailGermSetoid Y)

/-- Functorial action of `SetTailProFunctor` on functions. -/
@[expose] def SetTailProFunctor.map {Y Z : Type u} (g : Y → Z) :
    SetTailProFunctor Y → SetTailProFunctor Z :=
  Quotient.lift (fun f ↦ Quotient.mk (tailGermSetoid Z) (g ∘ f)) fun _ _ ⟨N, h⟩ ↦
    Quotient.sound ⟨N, fun k hk ↦ congrArg g (h k hk)⟩

/-- `SetTailProFunctor` vanishes on the empty type `PEmpty`. -/
theorem setTailProFunctor_empty_isEmpty : IsEmpty (SetTailProFunctor PEmpty.{u + 1}) :=
  ⟨Quotient.lift (fun f ↦ (f 0).elim) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩

/-- `SetTailProFunctor` is a singleton on `PUnit`. -/
@[instance_reducible] def setTailProFunctor_punit_unique :
    Unique (SetTailProFunctor PUnit.{u + 1}) where
  default := Quotient.mk _ (fun _ ↦ PUnit.unit)
  uniq := Quotient.ind fun _ ↦ Quotient.sound ⟨0, fun _ _ ↦ rfl⟩

/-- Explicit family of pairwise distinct germs in `SetTailProFunctor (ULift Bool)`. -/
@[expose] def setTailBoolWitness (m : ℕ) : SetTailProFunctor (ULift.{u} Bool) :=
  Quotient.mk (tailGermSetoid _) (fun k ↦ ULift.up (decide (k % (m + 1) = 0)))

/-- The germs `setTailBoolWitness m` are pairwise distinct, showing `X̂(Bool)` is infinite. -/
theorem setTailBoolWitness_injective : Function.Injective setTailBoolWitness.{u} := by
  intro m₁ m₂ h
  by_contra hne
  have hrel : ∃ N : ℕ, ∀ k, N ≤ k →
      ULift.up (decide (k % (m₁ + 1) = 0)) = ULift.up (decide (k % (m₂ + 1) = 0)) :=
    Quotient.exact h
  obtain ⟨N, hN⟩ := hrel
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h.symm (Ne.symm hne) (fun k hk ↦ (hN k hk).symm) (by omega)
  let k := (N + 1) * (m₁ + 1) * (m₂ + 1) + (m₁ + 1)
  have hkN : N ≤ k := by
    have h1 : 1 ≤ (m₁ + 1) * (m₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : N + 1 ≤ (N + 1) * ((m₁ + 1) * (m₂ + 1)) := Nat.le_mul_of_pos_right _ h1
    have h3 : (N + 1) * (m₁ + 1) * (m₂ + 1) = (N + 1) * ((m₁ + 1) * (m₂ + 1)) := Nat.mul_assoc _ _ _
    omega
  have hm₁ : k % (m₁ + 1) = 0 := by
    have hk : k = ((N + 1) * (m₂ + 1) + 1) * (m₁ + 1) := by ring
    rw [hk, Nat.mul_mod_left]
  have hm₂ : k % (m₂ + 1) ≠ 0 := by
    have hk : k = ((N + 1) * (m₁ + 1)) * (m₂ + 1) + (m₁ + 1) := by ring
    rw [hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have heq := congrArg ULift.down (hN k hkN)
  simp [hm₁, hm₂] at heq

/-- `SetTailProFunctor (ULift Bool)` is infinite. -/
theorem setTailProFunctor_bool_infinite : Infinite (SetTailProFunctor (ULift.{u} Bool)) :=
  Infinite.of_injective setTailBoolWitness setTailBoolWitness_injective

/-- The `Set`-level shape of the slice topos `Set_{/A}`: `Sh(Set_{/A})(Y) = (A → Y)`. -/
abbrev SetSliceShape (A Y : Type u) : Type u := A → Y

/-- The canonical counit comparison `SetTailProFunctor Y → SetSliceShape SetTailLimit Y`,
corresponding to `Sh(Set_{/lim_n X_n}) ⟶ X̂` in `Pro(Set)`. -/
@[expose] def setTailShapeCounit (Y : Type u) :
    SetTailProFunctor Y → SetSliceShape SetTailLimit.{u} Y :=
  fun _ x ↦ (setTailLimit_isEmpty.false x).elim

/-- The `Set`-level counit fails to be a bijection at `PEmpty`. -/
theorem not_bijective_setTailShapeCounit_empty :
    ¬ Function.Bijective (setTailShapeCounit.{u} PEmpty.{u + 1}) := by
  intro h
  obtain ⟨y, _⟩ := h.2 (fun x ↦ (setTailLimit_isEmpty.false x).elim)
  exact setTailProFunctor_empty_isEmpty.false y

/-- The `Set`-level counit fails to be a bijection at `ULift Bool`. -/
theorem not_bijective_setTailShapeCounit_bool :
    ¬ Function.Bijective (setTailShapeCounit.{u} (ULift.{u} Bool)) := by
  intro h
  have h01 : setTailShapeCounit (ULift.{u} Bool) (setTailBoolWitness 0) =
      setTailShapeCounit (ULift.{u} Bool) (setTailBoolWitness 1) := by
    funext x
    exact (setTailLimit_isEmpty.false x).elim
  have := setTailBoolWitness_injective (h.1 h01)
  omega

/-- Positive contrast in `Pro(Set)`: for any representable Pro-set `Y ↦ (A → Y)`, the canonical
counit `Sh(Set_{/A}) ⟶ (A → -)` is the identity, hence a bijection for every `Y`. -/
theorem bijective_setRepresentableCounit (A Y : Type u) :
    Function.Bijective (id : SetSliceShape A Y → (A → Y)) :=
  Function.bijective_id

/-! ### Section 3: Enriched functor diagrams into `spaces.{u}` -/

/-- A small category `C` indexing a strict diagram of enriched endofunctors on `KanCat.{u}`
connected by enriched natural transformations. -/
private structure KanEnrichedDiagram (C : Type u) [SmallCategory C] where
  obj : C → EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u}
  nat : ∀ {p q : C}, (p ⟶ q) → ∀ X : KanCat.{u}, (obj p).obj X ⟶ (obj q).obj X
  nat_id : ∀ (p : C) (X : KanCat.{u}), nat (𝟙 p) X = 𝟙 ((obj p).obj X)
  nat_comp : ∀ {p q r : C} (f : p ⟶ q) (g : q ⟶ r) (X : KanCat.{u}),
    nat (f ≫ g) X = nat f X ≫ nat g X
  natural : ∀ {p q : C} (f : p ⟶ q) (X Y : KanCat.{u}),
    (obj p).map X Y ≫ eHomWhiskerLeft SSet.{u} ((obj p).obj X) (nat f Y) =
      (obj q).map X Y ≫ eHomWhiskerRight SSet.{u} (nat f X) ((obj q).obj Y)

namespace KanEnrichedDiagram

private theorem eq_of_map_to_downwardHom {n : ℕ}
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (h : j.as < i.as) {X Y : SSet.{u}} (r : X ⟶ (i ⟶[SSet.{u}] j)) (f g : X ⟶ Y) :
    f = g := by
  ext d x
  exact (not_le_of_gt h (SimplicialThickening.Path.le
    (show SimplicialThickening.Path i.as j.as from (r.app d x).obj 0))).elim

private theorem slice_uncurry_aux {A K C : SSet.{v}} (q : K ⟶ (ihom A).obj C) (k : K _⦋0⦌) :
    lift (𝟙 A) (SSet.const k) ≫ uncurry q =
      (functionSpaceVertexEquiv A C).symm (q.app (op ⦋0⦌) k) := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv A C).surjective (q.app (op ⦋0⦌) k)
  have hk : SSet.yonedaEquiv.symm k ≫ q =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
  have hs : lift (𝟙 A) (SSet.const k) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ A ◁ SSet.yonedaEquiv.symm k := by
    rw [lift_whiskerLeft, SSet.yonedaEquiv_symm_zero k, SSet.comp_const]
  have hUF : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{v}) ≫ F := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]
  rw [← hF, Equiv.symm_apply_apply, hs, Category.assoc, ← uncurry_natural_left, hk,
    hUF, lift_fst_assoc, Category.id_comp]

/-- The simplex of `spaces.{u}` produced by pairing an `n`-simplex of `spaces.{u}` with an
`n`-simplex of `nerve C`. -/
private def pairSimplex {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C) {n : ℕ}
    (c : spaces.{u} _⦋n⦌) (σ : ComposableArrows C n) : spaces.{u} _⦋n⦌ where
  obj i := (D.obj (σ.obj i.as.down)).obj (c.obj i)
  map i j :=
    if h : i.as.down ≤ j.as.down then
      c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j) ≫
        eHomWhiskerLeft SSet.{u} _ (D.nat (σ.map (homOfLE h)) (c.obj j))
    else
      (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge h)).to _
  map_id i := by
    rw [dite_eq_left le_rfl]
    have hid : homOfLE (le_rfl : i.as.down ≤ i.as.down) = 𝟙 i.as.down := Subsingleton.elim _ _
    rw [hid, σ.map_id, D.nat_id, eHomWhiskerLeft_id, Category.comp_id, c.map_id_assoc,
      (D.obj _).map_id]
  map_comp i j k := by
    by_cases hij : i.as.down ≤ j.as.down
    · by_cases hjk : j.as.down ≤ k.as.down
      · have hik : i.as.down ≤ k.as.down := hij.trans hjk
        rw [dite_eq_left hij, dite_eq_left hjk, dite_eq_left hik]
        let f := σ.map (homOfLE hij)
        let g := σ.map (homOfLE hjk)
        have hfg : σ.map (homOfLE hik) = f ≫ g := by
          rw [show homOfLE hik = homOfLE hij ≫ homOfLE hjk from Subsingleton.elim _ _, σ.map_comp]
        rw [hfg, D.nat_comp, eHomWhiskerLeft_comp]
        have hstep1 :
            ((D.obj (σ.obj i.as.down)).obj (c.obj i) ⟶[SSet.{u}]
              (D.obj (σ.obj j.as.down)).obj (c.obj j)) ◁
                eHomWhiskerLeft SSet.{u} ((D.obj (σ.obj j.as.down)).obj (c.obj j))
                  (D.nat g (c.obj k)) ≫
            eComp SSet.{u} _ _ _ =
            eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} ((D.obj (σ.obj i.as.down)).obj (c.obj i))
                (D.nat g (c.obj k)) :=
          (eComp_eHomWhiskerLeft SSet.{u} _ _ (D.nat g (c.obj k))).symm
        have hstep2 :
            eHomWhiskerLeft SSet.{u} ((D.obj (σ.obj i.as.down)).obj (c.obj i))
              (D.nat f (c.obj j)) ▷
                ((D.obj (σ.obj j.as.down)).obj (c.obj j) ⟶[SSet.{u}]
                  (D.obj (σ.obj j.as.down)).obj (c.obj k)) ≫
            eComp SSet.{u} _ _ _ =
            ((D.obj (σ.obj i.as.down)).obj (c.obj i) ⟶[SSet.{u}]
              (D.obj (σ.obj i.as.down)).obj (c.obj j)) ◁
                eHomWhiskerRight SSet.{u} (D.nat f (c.obj j))
                  ((D.obj (σ.obj j.as.down)).obj (c.obj k)) ≫
            eComp SSet.{u} _ _ _ :=
          EnrichedFunctorCategory.eComp_middle (V := SSet.{u}) (D.nat f (c.obj j))
        have hstep3 :
            ((D.obj (σ.obj i.as.down)).obj (c.obj i) ⟶[SSet.{u}]
              (D.obj (σ.obj i.as.down)).obj (c.obj j)) ◁
                eHomWhiskerLeft SSet.{u} ((D.obj (σ.obj i.as.down)).obj (c.obj j))
                  (D.nat f (c.obj k)) ≫
            eComp SSet.{u} _ _ _ =
            eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} ((D.obj (σ.obj i.as.down)).obj (c.obj i))
                (D.nat f (c.obj k)) :=
          (eComp_eHomWhiskerLeft SSet.{u} _ _ (D.nat f (c.obj k))).symm
        symm
        calc
          ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj j))) ⊗ₘ
            (c.map j k ≫ (D.obj (σ.obj j.as.down)).map (c.obj j) (c.obj k) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)))) ≫
            eComp SSet.{u} _ _ _
            = ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j) ≫
                eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj j))) ⊗ₘ
              (c.map j k ≫ (D.obj (σ.obj j.as.down)).map (c.obj j) (c.obj k))) ≫
              (_ ◁ eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k))) ≫
              eComp SSet.{u} _ _ _ := by
                simp only [tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]
          _ = ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                (c.map j k ≫ (D.obj (σ.obj j.as.down)).map (c.obj j) (c.obj k))) ≫
              (eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj j)) ▷ _) ≫
              eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                rw [hstep1]
                simp only [tensorHom_def, Category.assoc, comp_whiskerRight, whisker_exchange_assoc]
          _ = ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                (c.map j k ≫ (D.obj (σ.obj j.as.down)).map (c.obj j) (c.obj k) ≫
                  eHomWhiskerRight SSet.{u} (D.nat f (c.obj j)) _)) ≫
              eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                rw [← Category.assoc (eHomWhiskerLeft _ _ _ ▷ _), hstep2]
                simp only [tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]
          _ = ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                (c.map j k ≫ (D.obj (σ.obj i.as.down)).map (c.obj j) (c.obj k) ≫
                  eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k)))) ≫
              eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                rw [← D.natural f (c.obj j) (c.obj k)]
          _ = ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                (c.map j k ≫ (D.obj (σ.obj i.as.down)).map (c.obj j) (c.obj k))) ≫
              eComp SSet.{u} _ _ _ ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k)) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                have : ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                    (c.map j k ≫ (D.obj (σ.obj i.as.down)).map (c.obj j) (c.obj k) ≫
                      eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k)))) =
                    ((c.map i j ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j)) ⊗ₘ
                      (c.map j k ≫ (D.obj (σ.obj i.as.down)).map (c.obj j) (c.obj k))) ≫
                    (_ ◁ eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k))) := by
                  simp only [tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]
                rw [this, Category.assoc, ← Category.assoc (_ ◁ _), hstep3, Category.assoc]
          _ = (c.map i j ⊗ₘ c.map j k) ≫ eComp SSet.{u} (c.obj i) (c.obj j) (c.obj k) ≫
              (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj k) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k)) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                rw [← tensorHom_comp_tensorHom_assoc,
                  ← Category.assoc ((D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj j) ⊗ₘ _),
                  ← (D.obj (σ.obj i.as.down)).map_comp (c.obj i) (c.obj j) (c.obj k),
                  Category.assoc]
          _ = eComp SSet.{u} i j k ≫ c.map i k ≫ (D.obj (σ.obj i.as.down)).map (c.obj i) (c.obj k) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat f (c.obj k)) ≫
              eHomWhiskerLeft SSet.{u} _ (D.nat g (c.obj k)) := by
                rw [← Category.assoc (c.map i j ⊗ₘ c.map j k), ← c.map_comp i j k, Category.assoc]
      · exact eq_of_map_to_downwardHom (i := j) (j := k) (lt_of_not_ge hjk) (snd _ _) _ _
    · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge hij) (fst _ _) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pairSimplex_naturality {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C)
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : spaces.{u} _⦋n⦌) (σ : ComposableArrows C n) :
    D.pairSimplex (spaces.{u}.map α.op c) ((nerve C).map α.op σ) =
      spaces.{u}.map α.op (D.pairSimplex c σ) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (SimplicialThickening (ULift.{u} (Fin (n + 1)))) :=
    SimplicialThickening.functor α.toOrderHom.uliftMap
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  change (D.pairSimplex (T.comp SSet.{u} c) ((nerve C).map α.op σ)).map i j =
    T.map i j ≫ (D.pairSimplex c σ).map (T.obj i) (T.obj j)
  by_cases h : i.as.down ≤ j.as.down
  · have h' : (T.obj i).as.down ≤ (T.obj j).as.down := α.toOrderHom.monotone h
    dsimp only [pairSimplex]
    rw [dite_eq_left h, dite_eq_left h']
    simp only [EnrichedFunctor.comp, Category.assoc]
    rfl
  · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge h) (𝟙 _) _ _

/-- The pairing map `spaces.{u} ⊗ UL(nerve C) ⟶ spaces.{u}`. -/
private def toSpacesFamily {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C) :
    spaces.{u} ⊗ UL.obj (nerve C) ⟶ spaces.{u} where
  app _ := ↾fun p ↦ D.pairSimplex p.1 p.2.down
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c, ⟨σ⟩⟩
    exact D.pairSimplex_naturality α.unop c σ

/-- The curried diagram `UL(nerve C) ⟶ Fun(spaces.{u}, spaces.{u})`. -/
private def toFunctorSpace {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C) :
    UL.obj (nerve C) ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  curry D.toSpacesFamily

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `D.toFunctorSpace` at a vertex `p : C` recovers `SimplicialNerve.map (D.obj p)`. -/
private theorem toFunctorSpace_vertex {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C)
    (p : C) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      (D.toFunctorSpace.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm p))) =
    SimplicialNerve.map (D.obj p) := by
  have h := slice_uncurry_aux D.toFunctorSpace (ULift.up (nerveEquiv.symm p))
  rw [← h, toFunctorSpace, uncurry_curry]
  ext d c
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  let σ : ComposableArrows C d.unop.len :=
    ((SSet.const (X := spaces.{u}) (Y := UL.obj (nerve C)) (ULift.up (nerveEquiv.symm p))).app d c).down
  change (D.pairSimplex c σ).map i j = (c.comp SSet.{u} (D.obj p)).map i j
  by_cases hij : i.as.down ≤ j.as.down
  · dsimp only [pairSimplex, EnrichedFunctor.comp]
    rw [dite_eq_left hij]
    change c.map i j ≫ (D.obj p).map (c.obj i) (c.obj j) ≫
      eHomWhiskerLeft SSet.{u} _ (D.nat (𝟙 p) (c.obj j)) = _
    rw [D.nat_id, eHomWhiskerLeft_id, Category.comp_id]
  · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge hij) (𝟙 _) _ _

/-- The ordinary functor `C ⥤ SSet.{u}` obtained by evaluating `D` at a Kan complex `K`. -/
private def evalFunctor {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C)
    (K : KanCat.{u}) : C ⥤ SSet.{u} where
  obj p := ((D.obj p).obj K).obj
  map f := (D.nat f K).hom
  map_id p := congrArg (·.hom) (D.nat_id p K)
  map_comp f g := congrArg (·.hom) (D.nat_comp f g K)

private theorem evalFunctor_kan {C : Type u} [SmallCategory C] (D : KanEnrichedDiagram C)
    (K : KanCat.{u}) (p : C) : ((D.evalFunctor K).obj p).KanComplex :=
  ((D.obj p).obj K).property

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `D.toFunctorSpace` at a space `spaces.ofKan K` gives the literal
`strictKanDiagramNerve` of `D.evalFunctor K`. -/
private theorem toFunctorSpace_evalAtVertex {C : Type u} [SmallCategory C]
    (D : KanEnrichedDiagram C) (K : KanCat.{u}) :
    D.toFunctorSpace ≫ evalAtVertex (spaces.ofKan K) spaces.{u} =
      strictKanDiagramNerve (D.evalFunctor K) (D.evalFunctor_kan K) := by
  rw [toFunctorSpace, comp_evalAtVertex, uncurry_curry]
  ext d ⟨σ⟩
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  let c : spaces.{u}.obj d :=
    (SSet.const (spaces.ofKan K) : UL.obj (nerve C) ⟶ spaces.{u}).app d (ULift.up σ)
  change (D.pairSimplex c σ).map i j =
    (ordinaryChainSimplex (σ ⋙ strictKanDiagram (D.evalFunctor K) (D.evalFunctor_kan K))).map i j
  by_cases h : i.as.down ≤ j.as.down
  · dsimp only [pairSimplex]
    rw [dite_eq_left h, ordinaryChainSimplex_map _ i j h]
    change (toUnit _ ≫ eId SSet.{u} K) ≫ (D.obj (σ.obj i.as.down)).map K K ≫
      eHomWhiskerLeft SSet.{u} _ (D.nat (σ.map (homOfLE h)) K) =
      toUnit _ ≫ eHomEquiv SSet.{u} (D.nat (σ.map (homOfLE h)) K)
    rw [Category.assoc, (D.obj _).map_id_assoc]
    congr 1
  · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge h) (𝟙 _) _ _

end KanEnrichedDiagram

/-! ### Section 4: Discrete power Pro-spaces `powerSpaces A` -/

/-- The `A`-fold power simplicial set `Y^A`, with `d`-simplices `A → Y_d`. -/
@[expose] def powerSSet (A : Type u) (Y : SSet.{u}) : SSet.{u} where
  obj d := A → Y.obj d
  map θ := ↾fun f a ↦ Y.map θ (f a)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ funext fun a ↦
    ConcreteCategory.congr_hom (Y.map_id _) (f a)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun f ↦ funext fun a ↦
    ConcreteCategory.congr_hom (Y.map_comp _ _) (f a)

/-- Coordinate projection `powerSSet A Y ⟶ Y` at `a : A`. -/
@[expose] def powerEval (A : Type u) (Y : SSet.{u}) (a : A) : powerSSet A Y ⟶ Y where
  app _ := ↾fun f ↦ f a
  naturality _ _ _ := rfl

/-- Universal map into `powerSSet A Y` from a family of maps `X ⟶ Y`. -/
@[expose] def powerLift {A : Type u} {X Y : SSet.{u}} (g : A → (X ⟶ Y)) :
    X ⟶ powerSSet A Y where
  app d := ↾fun x a ↦ (g a).app d x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun a ↦
    ConcreteCategory.congr_hom ((g a).naturality θ) x

@[simp]
private theorem powerLift_eval {A : Type u} {X Y : SSet.{u}} (g : A → (X ⟶ Y)) (a : A) :
    powerLift g ≫ powerEval A Y a = g a := rfl

private theorem power_hom_ext {A : Type u} {X Y : SSet.{u}} {f g : X ⟶ powerSSet A Y}
    (h : ∀ a, f ≫ powerEval A Y a = g ≫ powerEval A Y a) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  funext a
  exact ConcreteCategory.congr_hom (congr_app (h a) d) x

/-- Functorial action of `powerSSet A` on morphisms of simplicial sets. -/
@[expose] def powerMap (A : Type u) {X Y : SSet.{u}} (f : X ⟶ Y) :
    powerSSet A X ⟶ powerSSet A Y :=
  powerLift fun a ↦ powerEval A X a ≫ f

/-- Contravariant reindexing `powerSSet B Y ⟶ powerSSet A Y` along `u : A → B`. -/
@[expose] def powerReindex {A B : Type u} (u : A → B) (Y : SSet.{u}) :
    powerSSet B Y ⟶ powerSSet A Y :=
  powerLift fun a ↦ powerEval B Y (u a)

/-- A power of a Kan complex is a Kan complex. -/
instance kanComplex_powerSSet (A : Type u) (Y : SSet.{u}) [Y.KanComplex] :
    (powerSSet A Y).KanComplex := by
  apply (kanComplex_iff_hornFilling (powerSSet A Y)).2
  intro n i g
  choose σ hσ using fun a : A ↦
    (kanComplex_iff_hornFilling Y).1 inferInstance n i (g ≫ powerEval A Y a)
  refine ⟨powerLift σ, power_hom_ext fun a ↦ ?_⟩
  rw [Category.assoc, powerLift_eval]
  exact hσ a

/-- The `A`-fold power of a Kan complex, as an object of `KanCat.{u}`. -/
abbrev powerKan (A : Type u) (Y : KanCat.{u}) : KanCat.{u} :=
  have : Y.obj.KanComplex := Y.property
  KanCat.of (powerSSet A Y.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `uncurry` of `eComp` in `KanCat.{u}` evaluates sequentially. -/
private theorem uncurry_kanEComp (X Y Z : KanCat.{u}) :
    uncurry (A := X.obj) (eComp SSet.{u} X Y Z) =
      (α_ X.obj ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).inv ≫
        ((ihom.ev X.obj).app Y.obj ▷ (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj := by
  let _ := MonoidalClosed.enrichedCategorySelf SSet.{u}
  change uncurry (A := X.obj) (eComp SSet.{u} X.obj Y.obj Z.obj) = _
  rw [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq, uncurry_curry,
    MonoidalClosed.compTranspose_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `uncurry` of `eId` in `KanCat.{u}` is the right unitor. -/
private theorem uncurry_kanEId (X : KanCat.{u}) :
    uncurry (A := X.obj) (eId SSet.{u} X) = (ρ_ X.obj).hom := by
  let _ := MonoidalClosed.enrichedCategorySelf SSet.{u}
  change uncurry (A := X.obj) (eId SSet.{u} X.obj) = _
  rw [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
/-- The `A`-fold power enriched functor `KanCat.{u} ⟶ KanCat.{u}`. -/
@[expose] def powerEnriched (A : Type u) : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj := powerKan A
  map X Y := curry (A := (powerKan A X).obj) (powerLift fun a ↦
    (powerEval A X.obj a ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)
  map_id X := by
    apply uncurry_injective (A := (powerKan A X).obj)
    apply power_hom_ext
    intro a
    rw [uncurry_natural_left, uncurry_curry, Category.assoc, powerLift_eval, uncurry_kanEId]
    have h1 : (powerSSet A X.obj ◁ eId SSet.{u} X) ≫
        (powerEval A X.obj a ▷ (ihom X.obj).obj X.obj) =
        (powerEval A X.obj a ▷ 𝟙_ SSet.{u}) ≫ (X.obj ◁ eId SSet.{u} X) :=
      whisker_exchange _ _
    rw [← Category.assoc, h1, Category.assoc]
    have h2 : (X.obj ◁ eId SSet.{u} X) ≫ (ihom.ev X.obj).app X.obj =
        uncurry (A := X.obj) (eId SSet.{u} X) := rfl
    rw [h2, uncurry_kanEId]
    exact rightUnitor_naturality (powerEval A X.obj a)
  map_comp X Y Z := by
    apply uncurry_injective (A := (powerKan A X).obj)
    apply power_hom_ext
    intro a
    rw [uncurry_natural_left, uncurry_curry, Category.assoc, powerLift_eval, uncurry_natural_left,
      uncurry_kanEComp]
    have hL : (powerSSet A X.obj ◁ eComp SSet.{u} X Y Z) ≫
        (powerEval A X.obj a ▷ (ihom X.obj).obj Z.obj) ≫ (ihom.ev X.obj).app Z.obj =
        (powerEval A X.obj a ▷ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)) ≫
          (α_ X.obj ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).inv ≫
          ((ihom.ev X.obj).app Y.obj ▷ (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj := by
      have hex : (powerSSet A X.obj ◁ (eComp SSet.{u} X Y Z :
            ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj) ⟶ (ihom X.obj).obj Z.obj)) ≫
          (powerEval A X.obj a ▷ (ihom X.obj).obj Z.obj) =
          (powerEval A X.obj a ▷ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)) ≫
            (X.obj ◁ (eComp SSet.{u} X Y Z :
              ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj) ⟶ (ihom X.obj).obj Z.obj)) :=
        whisker_exchange _ _
      rw [← Category.assoc, hex, Category.assoc]
      exact congrArg (powerEval A X.obj a ▷ _ ≫ ·) (uncurry_kanEComp X Y Z)
    rw [hL]
    have hR1 : (powerSSet A X.obj ◁
        (curry (A := (powerKan A X).obj) (powerLift fun b ↦
            (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj) ⊗ₘ
          curry (A := (powerKan A Y).obj) (powerLift fun b ↦
            (powerEval A Y.obj b ▷ (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj))) ≫
        (α_ _ _ _).inv ≫ ((ihom.ev _).app _ ▷ _) ≫ (ihom.ev _).app _ ≫
        powerEval A Z.obj a =
        (α_ (powerSSet A X.obj) ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).inv ≫
          (((powerEval A X.obj a ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj) ▷
            (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj := by
      have hm1 : (powerSSet A X.obj ◁
          (curry (A := (powerKan A X).obj) (powerLift fun b ↦
              (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj) ⊗ₘ
            curry (A := (powerKan A Y).obj) (powerLift fun b ↦
              (powerEval A Y.obj b ▷ (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj))) ≫
          (α_ _ _ _).inv =
          (α_ _ _ _).inv ≫
            (((powerSSet A X.obj ◁ curry (A := (powerKan A X).obj) (powerLift fun b ↦
                (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)) ▷ _) ≫
              (_ ◁ curry (A := (powerKan A Y).obj) (powerLift fun b ↦
                (powerEval A Y.obj b ▷ (ihom Y.obj).obj Z.obj) ≫ (ihom.ev Y.obj).app Z.obj))) := by
        simp [tensorHom_def]
      rw [← Category.assoc, hm1, Category.assoc, Category.assoc]
      congr 1
    have hassoc : (powerEval A X.obj a ▷ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)) ≫
        (α_ X.obj ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).inv =
        (α_ (powerSSet A X.obj) ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).inv ≫
          ((powerEval A X.obj a ▷ (ihom X.obj).obj Y.obj) ▷ (ihom Y.obj).obj Z.obj) :=
      (associator_inv_naturality_left (powerEval A X.obj a)
        ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj)).symm
    rw [← Category.assoc, hassoc, Category.assoc, ← comp_whiskerRight_assoc]
    exact hR1.symm

/-- The `A`-fold power endofunctor `Y ↦ Y^A` on `spaces.{u}`. -/
@[expose] def powerSpaces (A : Type u) : spaces.{u} ⟶ spaces.{u} :=
  SimplicialNerve.map (powerEnriched A)

theorem powerSpaces_vertex (A : Type u) (K : KanCat.{u}) :
    (powerSpaces A).app (op ⦋0⦌) (spaces.ofKan K) = spaces.ofKan (powerKan A K) :=
  spaces.vertexEquiv.injective rfl

/-! #### Limit cone, left exactness, and accessibility of `powerSpaces A` -/

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `powerEval A _ a` is an enriched natural transformation `powerEnriched A ⟹ id`. -/
private theorem powerEval_enrichedNatural (A : Type u) (a : A) (X Y : KanCat.{u}) :
    (powerEnriched A).map X Y ≫
        eHomWhiskerLeft SSet.{u} (powerKan A X) (ObjectProperty.homMk (powerEval A Y.obj a)) =
      (EnrichedFunctor.id SSet.{u} KanCat.{u}).map X Y ≫
        eHomWhiskerRight SSet.{u} (ObjectProperty.homMk (powerEval A X.obj a)) Y := by
  apply uncurry_injective (A := (powerKan A X).obj)
  rw [uncurry_natural_left]
  change ((powerKan A X).obj ◁ (powerEnriched A).map X Y) ≫
      uncurry (A := (powerKan A X).obj) ((ihom (powerKan A X).obj).map (powerEval A Y.obj a)) =
    uncurry (A := (powerKan A X).obj) (𝟙 _ ≫ (pre (powerEval A X.obj a)).app Y.obj)
  rw [uncurry_ihom_map, ← Category.assoc, Category.id_comp, ← Category.id_comp ((pre _).app Y.obj),
    uncurry_pre_app, uncurry_id_eq_ev]
  change uncurry ((powerEnriched A).map X Y) ≫ powerEval A Y.obj a = _
  dsimp only [powerEnriched]
  rw [uncurry_curry, powerLift_eval]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `powerReindex u` is an enriched natural transformation
`powerEnriched B ⟹ powerEnriched A`. -/
private theorem powerReindex_enrichedNatural {A B : Type u} (u : A → B) (X Y : KanCat.{u}) :
    (powerEnriched B).map X Y ≫
        eHomWhiskerLeft SSet.{u} (powerKan B X)
          (ObjectProperty.homMk (X := powerKan B Y) (Y := powerKan A Y) (powerReindex u Y.obj)) =
      (powerEnriched A).map X Y ≫
        eHomWhiskerRight SSet.{u}
          (ObjectProperty.homMk (X := powerKan B X) (Y := powerKan A X) (powerReindex u X.obj))
          (powerKan A Y) := by
  apply uncurry_injective (A := (powerKan B X).obj)
  apply power_hom_ext
  intro a
  rw [uncurry_natural_left, uncurry_natural_left]
  change ((powerKan B X).obj ◁ (powerEnriched B).map X Y) ≫
      uncurry (A := (powerKan B X).obj) ((ihom (powerKan B X).obj).map (powerReindex u Y.obj)) ≫
      powerEval A Y.obj a =
    ((powerKan B X).obj ◁ (powerEnriched A).map X Y) ≫
      uncurry (A := (powerKan B X).obj) ((pre (powerReindex u X.obj)).app (powerKan A Y).obj) ≫
      powerEval A Y.obj a
  rw [uncurry_ihom_map, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev,
    Category.assoc, Category.assoc]
  dsimp only [powerEnriched]
  have hL : ((powerKan B X).obj ◁ curry (A := (powerKan B X).obj) (powerLift fun b ↦
        (powerEval B X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)) ≫
      (ihom.ev (powerKan B X).obj).app (powerKan B Y).obj =
      powerLift fun b ↦ (powerEval B X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj :=
    uncurry_curry (A := (powerKan B X).obj)
      (powerLift fun b ↦ (powerEval B X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)
  have hR : ((powerKan A X).obj ◁ curry (A := (powerKan A X).obj) (powerLift fun b ↦
        (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)) ≫
      (ihom.ev (powerKan A X).obj).app (powerKan A Y).obj =
      powerLift fun b ↦ (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj :=
    uncurry_curry (A := (powerKan A X).obj)
      (powerLift fun b ↦ (powerEval A X.obj b ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj)
  rw [← Category.assoc ((powerKan B X).obj ◁ _), hL, powerReindex, powerLift_eval,
    powerLift_eval, whisker_exchange_assoc,
    ← Category.assoc ((powerKan A X).obj ◁ _), hR, powerLift_eval]
  change (powerEval B X.obj (u a) ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj =
    (powerReindex u X.obj ▷ (ihom X.obj).obj Y.obj) ≫
      (powerEval A X.obj a ▷ (ihom X.obj).obj Y.obj) ≫ (ihom.ev X.obj).app Y.obj
  rw [← comp_whiskerRight_assoc, powerReindex, powerLift_eval]

/-- The cone indexing category `Join (Discrete PUnit) (Discrete A)`. -/
private abbrev PowerConeIdx (A : Type u) : Type u :=
  Join (Discrete PUnit.{u + 1}) (Discrete A)

private theorem eq_of_joinRightHom {A : Type u} {a b : Discrete A}
    (f : (Join.right a : PowerConeIdx A) ⟶ Join.right b) : a = b := by
  cases a; cases b
  exact congrArg Discrete.mk
    (Discrete.eq_of_hom ((Join.inclRightFullyFaithful (Discrete PUnit.{u + 1}) (Discrete A)).preimage f))

/-- The enriched diagram on `Join (Discrete PUnit) (Discrete A)` with apex `powerEnriched A`
and constant base `EnrichedFunctor.id`. -/
private def powerConeDiagram (A : Type u) : KanEnrichedDiagram (PowerConeIdx A) where
  obj
    | .left _ => powerEnriched A
    | .right _ => EnrichedFunctor.id SSet.{u} KanCat.{u}
  nat {p q} f X :=
    match p, q, f with
    | .left _, .left _, _ => 𝟙 _
    | .left _, .right a, _ => ObjectProperty.homMk (powerEval A X.obj a.as)
    | .right a, .right b, f => by
      obtain rfl : a = b := eq_of_joinRightHom f
      exact 𝟙 _
  nat_id p X := by
    cases p <;> rfl
  nat_comp {p q r} f g X := by
    match p, q, r, f, g with
    | .left _, .left _, .left _, _, _ => simp
    | .left _, .left _, .right _, _, _ => simp
    | .left _, .right a, .right b, _, g =>
      obtain rfl : a = b := eq_of_joinRightHom g
      simp
    | .right a, .right b, .right c, f, g =>
      obtain rfl : a = b := eq_of_joinRightHom f
      obtain rfl : a = c := eq_of_joinRightHom g
      simp
  natural {p q} f X Y := by
    match p, q, f with
    | .left _, .left _, _ => simp
    | .left _, .right a, _ => exact powerEval_enrichedNatural A a.as X Y
    | .right a, .right b, f =>
      obtain rfl : a = b := eq_of_joinRightHom f
      simp

/-- The universal cone `tA` in `PowerConeIdx A` over `Join.inclRight : Discrete A ⥤ PowerConeIdx A`. -/
private def powerConeIdxCone (A : Type u) :
    Cone (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A)) where
  pt := Join.left (Discrete.mk PUnit.unit)
  π :=
    { app a := Join.edge (Discrete.mk PUnit.unit) a
      naturality a b f := by
        cases a; cases b
        obtain rfl := Discrete.eq_of_hom f
        exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The cone `simplicialLeftCone (UL(nerve (Discrete A))) ⟶ Fun(spaces, spaces)` exhibiting
`powerSpaces A` as the `A`-fold product of `𝟙 spaces`. -/
private def powerSpacesCone (A : Type u) :
    simplicialLeftCone (UL.obj (nerve (Discrete A))) ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  (liftLeftConeIso.{u, u + 1} (nerve (Discrete A))).inv ≫
    UL.map (nerveLeftCone (powerConeIdxCone A)) ≫ (powerConeDiagram A).toFunctorSpace

private theorem powerSpacesCone_evalAtVertex (A : Type u) (K : KanCat.{u}) :
    powerSpacesCone A ≫ evalAtVertex (spaces.ofKan K) spaces.{u} =
      strictKanCone (nerveLeftCone (powerConeIdxCone A))
        ((powerConeDiagram A).evalFunctor K) ((powerConeDiagram A).evalFunctor_kan K) := by
  rw [powerSpacesCone, Category.assoc, Category.assoc, KanEnrichedDiagram.toFunctorSpace_evalAtVertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nervePoint_eq_const {C : Type u} [SmallCategory C] (c : C) :
    nervePoint c = SSet.const (nerveEquiv.symm c) :=
  SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const]; rfl)

/-- Fiber identification `sectionSpace (relativeNerveProjection F) (nervePoint c) ≅ F.obj c`. -/
private def relativeNervePointSectionIso {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (c : C) :
    sectionSpace (relativeNerveProjection F) (nervePoint c) ≅ F.obj c :=
  pointSectionSpaceIso (relativeNerveProjection F) (nervePoint c) ≪≫
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ nerve C ↦ pullback (relativeNerveProjection F) g)
      (nervePoint_eq_const c)) ≪≫
    relativeNerveFiberIso F c

private theorem eqToIso_pullback_inv_fst {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) :
    (eqToIso (congrArg (fun g : Y ⟶ Z ↦ pullback f g) h)).inv ≫ pullback.fst f g₁ =
      pullback.fst f g₂ := by
  subst h; simp

private theorem eqToHom_pointSectionSpaceIso_fst {E S : SSet.{u}} (p : E ⟶ S)
    {g₁ g₂ : (Δ[0] : SSet.{u}) ⟶ S} (h : g₁ = g₂) :
    eqToHom (congrArg (sectionSpace p) h) ≫ (pointSectionSpaceIso p g₂).hom ≫ pullback.fst p g₂ =
      (pointSectionSpaceIso p g₁).hom ≫ pullback.fst p g₁ := by
  subst h; simp

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNervePointSectionIso_inv_eq {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (c : C) :
    (relativeNervePointSectionIso F c).inv ≫
      (pointSectionSpaceIso (relativeNerveProjection F) (nervePoint c)).hom ≫
        pullback.fst (relativeNerveProjection F) (nervePoint c) =
      relativeNerveFiberInclusion F c := by
  simp only [relativeNervePointSectionIso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [eqToIso_pullback_inv_fst (relativeNerveProjection F) (nervePoint_eq_const c)]
  exact (isPullback_relativeNerveFiber F c).isoPullback_hom_fst

set_option backward.isDefEq.respectTransparency false in
/-- At any Kan complex `K`, the strict cone `powerSSet A K ⟶ K` is a limit diagram in `spaces`. -/
private theorem isLimitDiagram_powerSpacesCone_eval (A : Type u) (K : KanCat.{u}) :
    IsLimitDiagram (powerSpacesCone A ≫ evalAtVertex (spaces.ofKan K) spaces.{u}) := by
  rw [powerSpacesCone_evalAtVertex, isLimitDiagram_strictKanCone_iff]
  let F := (powerConeDiagram A).evalFunctor K
  let hF := (powerConeDiagram A).evalFunctor_kan K
  let p := relativeNerveProjection F
  have hp : leftFibrations p := leftFibrations_relativeNerveProjection F hF
  let L : SSet.{u} := nerve (Discrete A)
  let κ : simplicialLeftCone L ⟶ nerve (PowerConeIdx A) := nerveLeftCone (powerConeIdxCone A)
  let leg : ∀ c : PowerConeIdx A, powerSSet A K.obj ⟶ F.obj c := fun c ↦
    match c with
    | .left _ => 𝟙 (powerSSet A K.obj)
    | .right a => powerEval A K.obj a.as
  have hleg : ∀ {c₁ c₂ : PowerConeIdx A} (f : c₁ ⟶ c₂), leg c₁ ≫ F.map f = leg c₂ := by
    intro c₁ c₂ f
    match c₁, c₂, f with
    | .left _, .left _, _ => exact Category.comp_id _
    | .left _, .right _, _ => exact Category.id_comp _
    | .right a, .right b, f =>
      obtain rfl : a = b := eq_of_joinRightHom f
      exact Category.comp_id _
  -- Construct the constant-section map `powerSSet A K.obj ⟶ sectionSpace p κ`.
  let constSecMap : simplicialLeftCone L ⊗ powerSSet A K.obj ⟶ relativeNerve F :=
    { app d := ↾fun ⟨x, s⟩ ↦
        { base := κ.app d x
          value j := SSet.stdSimplex.map
              (RelativeNerve.prefixInclusion (show j.val ≤ d.unop.len from Nat.le_of_lt_succ j.isLt)) ≫
              SSet.yonedaEquiv.symm s ≫ leg ((κ.app d x).obj j)
          compatible {i j} h := by
            let σ : ComposableArrows (PowerConeIdx A) d.unop.len := κ.app d x
            change SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
                SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
                  SSet.yonedaEquiv.symm s ≫ leg (σ.obj j) =
              SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
                (SSet.yonedaEquiv.symm s ≫ leg (σ.obj i)) ≫ F.map (σ.map (homOfLE h))
            rw [Category.assoc, hleg (σ.map (homOfLE h)), ← Category.assoc,
              ← Category.assoc, ← SSet.stdSimplex.map_comp]
            rfl }
      naturality {d e} θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ ↦ by
        have hEq : κ.app e ((simplicialLeftCone L).map θ x) =
            (nerve (PowerConeIdx A)).map θ (κ.app d x) :=
          ConcreteCategory.congr_hom (κ.naturality θ) x
        refine RelativeNerve.Simplex.ext_value hEq fun j ↦ ?_
        have hyon : SSet.yonedaEquiv.symm ((powerSSet A K.obj).map θ s) =
            SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm s := by
          apply SSet.hom_ext
          intro c
          apply ConcreteCategory.hom_ext
          intro x
          obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
          have h1 : (SSet.yonedaEquiv.symm ((powerSSet A K.obj).map θ s)).app c
              (stdSimplex.objEquiv.symm g) =
              (powerSSet A K.obj).map g.op ((powerSSet A K.obj).map θ s) :=
            SSet.yonedaEquiv_symm_app_objEquiv_symm ((powerSSet A K.obj).map θ s) g
          have h2 : (SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm s).app c
              (stdSimplex.objEquiv.symm g) =
              (powerSSet A K.obj).map (g ≫ θ.unop).op s :=
            SSet.yonedaEquiv_symm_app_objEquiv_symm s (g ≫ θ.unop)
          rw [h1, h2, op_comp, Functor.map_comp]
          rfl
        have hval : (SSet.stdSimplex.map
              (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm ((powerSSet A K.obj).map θ s)) =
            SSet.stdSimplex.map (RelativeNerve.prefixRestriction θ.unop j) ≫
              SSet.stdSimplex.map
                (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.unop.toOrderHom j).isLt)) ≫
              SSet.yonedaEquiv.symm s := by
          rw [hyon, ← Category.assoc, ← Category.assoc,
            ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
          rfl
        have hheq : ∀ {σ₁ σ₂ : ComposableArrows (PowerConeIdx A) e.unop.len}
            (_ : σ₁ = σ₂) {u v : Δ[j.val] ⟶ powerSSet A K.obj} (_ : u = v),
            HEq (u ≫ leg (σ₁.obj j)) (v ≫ leg (σ₂.obj j)) := by
          intro σ₁ σ₂ hσ u v huv; subst hσ huv; rfl
        have hval' : SSet.stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
              SSet.yonedaEquiv.symm ((powerSSet A K.obj).map θ s) =
            SSet.stdSimplex.map (RelativeNerve.prefixRestriction θ.unop j) ≫
              SSet.stdSimplex.map
                (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.unop.toOrderHom j).isLt)) ≫
              SSet.yonedaEquiv.symm s := hval
        change HEq
          (SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
            SSet.yonedaEquiv.symm ((powerSSet A K.obj).map θ s) ≫
            leg ((κ.app e ((simplicialLeftCone L).map θ x)).obj j))
          (SSet.stdSimplex.map (RelativeNerve.prefixRestriction θ.unop j) ≫
            SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
            SSet.yonedaEquiv.symm s ≫ leg ((κ.app d x).obj (θ.unop.toOrderHom j)))
        rw [← Category.assoc, ← Category.assoc (SSet.stdSimplex.map (RelativeNerve.prefixInclusion _)),
          ← Category.assoc (SSet.stdSimplex.map (RelativeNerve.prefixRestriction _ _))]
        exact hheq hEq (by rw [hval', ← Category.assoc]) }
  have hconstSec : constSecMap ≫ p = fst (simplicialLeftCone L) (powerSSet A K.obj) ≫ κ := rfl
  let constSec : powerSSet A K.obj ⟶ sectionSpace p κ :=
    (sectionSpaceHomEquiv p κ (powerSSet A K.obj)).symm ⟨constSecMap, hconstSec⟩
  -- For any `v : Δ[0] ⟶ simplicialLeftCone L` landing at `c : PowerConeIdx A`, restricting
  -- `constSec` along `v` corresponds under `relativeNervePointSectionIso F c` to `leg c`.
  have hRestrictPt (v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone L) (c : PowerConeIdx A)
      (hv : v ≫ κ = nervePoint c) :
      constSec ≫ sectionSpaceRestriction v p κ ≫ eqToHom (congrArg (sectionSpace p) hv) ≫
        (relativeNervePointSectionIso F c).hom = leg c := by
    rw [← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv]
    have hfst_cancel : ∀ {X : SSet.{u}} {f₁ f₂ : X ⟶ sectionSpace p (nervePoint c)},
        f₁ ≫ (pointSectionSpaceIso p (nervePoint c)).hom ≫ pullback.fst p (nervePoint c) =
        f₂ ≫ (pointSectionSpaceIso p (nervePoint c)).hom ≫ pullback.fst p (nervePoint c) →
        f₁ = f₂ := by
      intro X f₁ f₂ h
      apply (cancel_mono (pointSectionSpaceIso p (nervePoint c)).hom).1
      apply pullback.hom_ext
      · simpa only [Category.assoc] using h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply hfst_cancel
    rw [Category.assoc, Category.assoc, Category.assoc, relativeNervePointSectionIso_inv_eq,
      eqToHom_pointSectionSpaceIso_fst p hv,
      ← Category.assoc (sectionSpaceRestriction _ _ _), ← Category.assoc constSec]
    have hPoint : (constSec ≫ sectionSpaceRestriction v p κ ≫ (pointSectionSpaceIso p (v ≫ κ)).hom) ≫
        pullback.fst p (v ≫ κ) =
        lift (stdSimplex.isTerminalObj₀.from (powerSSet A K.obj) ≫ v) (𝟙 (powerSSet A K.obj)) ≫
          constSecMap := by
      rw [Category.assoc, Category.assoc, pointSectionSpaceIso_hom_fst]
      have h1 := sectionSpaceHomEquiv_comp_restriction p κ v constSec
      rw [show sectionSpaceHomEquiv p κ (powerSSet A K.obj) constSec =
        ⟨constSecMap, hconstSec⟩ from Equiv.apply_symm_apply _ _] at h1
      have hcot : ∀ (X : SSet.{u}) (f : powerSSet A K.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj X),
          f ≫ pointCotensorNatIso.hom.app X =
          lift (stdSimplex.isTerminalObj₀.from (powerSSet A K.obj)) (𝟙 (powerSSet A K.obj)) ≫
            uncurry f := fun X f ↦ by
        rw [pointCotensorNatIso_hom_app, ← Category.assoc]
        have hlift : f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
            lift (stdSimplex.isTerminalObj₀.from (powerSSet A K.obj)) (𝟙 (powerSSet A K.obj)) ≫
              ((Δ[0] : SSet.{u}) ◁ f) := by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
        rw [hlift, Category.assoc]
        rfl
      rw [← Category.assoc, ← Category.assoc,
        hcot (relativeNerve F)
          ((constSec ≫ sectionSpaceRestriction v p κ) ≫
            pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) (functionSpaceDiagramPoint (v ≫ κ)))]
      change lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (sectionSpaceHomEquiv p (v ≫ κ) _ (constSec ≫ sectionSpaceRestriction v p κ)).val = _
      rw [h1, ← Category.assoc, lift_whiskerRight]
    rw [hPoint]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    let pt0 : (Δ[0] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
    have hbase_v : κ.app d (v.app d pt0) = (nervePoint c).app d pt0 :=
      ConcreteCategory.congr_hom (congr_app hv d) pt0
    refine RelativeNerve.Simplex.ext_value hbase_v fun j ↦ ?_
    change HEq
      (SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫ SSet.yonedaEquiv.symm s ≫
        leg ((κ.app d (v.app d pt0)).obj j))
      (SSet.stdSimplex.map (RelativeNerve.prefixInclusion _) ≫
        SSet.yonedaEquiv.symm ((leg c).app d s))
    rw [← SSet.yonedaEquiv_symm_comp]
    have hobj : (κ.app d (v.app d pt0)).obj j = c :=
      congrArg (fun σ : ComposableArrows (PowerConeIdx A) d.unop.len ↦ σ.obj j) hbase_v
    have hheq : ∀ {c₁ c₂ : PowerConeIdx A} (_ : c₁ = c₂),
        HEq (SSet.stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm s ≫ leg c₁)
          (SSet.stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm s ≫ leg c₂) := by
      intro c₁ c₂ hc; subst hc; rfl
    exact hheq hobj
  -- (1) Apex restriction of `constSec` is an isomorphism.
  have hPtIso : IsIso (constSec ≫ sectionSpaceRestriction (simplicialLeftConePoint.app L) p κ) := by
    have hcomp := hRestrictPt (simplicialLeftConePoint.app L) (Join.left ⟨PUnit.unit⟩)
      (simplicialLeftConePoint_nerveLeftCone (powerConeIdxCone A))
    change (constSec ≫ sectionSpaceRestriction (simplicialLeftConePoint.app L) p κ) ≫
      (eqToHom _ ≫ (relativeNervePointSectionIso F (Join.left ⟨PUnit.unit⟩)).hom) =
      𝟙 (powerSSet A K.obj) at hcomp
    have : IsIso (eqToHom (congrArg (sectionSpace p)
        (simplicialLeftConePoint_nerveLeftCone (powerConeIdxCone A))) ≫
        (relativeNervePointSectionIso F (Join.left ⟨PUnit.unit⟩)).hom) := inferInstance
    have : IsIso ((constSec ≫ sectionSpaceRestriction (simplicialLeftConePoint.app L) p κ) ≫
        (eqToHom (congrArg (sectionSpace p)
          (simplicialLeftConePoint_nerveLeftCone (powerConeIdxCone A))) ≫
          (relativeNervePointSectionIso F (Join.left ⟨PUnit.unit⟩)).hom)) := by
      rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_right (constSec ≫ sectionSpaceRestriction (simplicialLeftConePoint.app L) p κ)
      (eqToHom _ ≫ (relativeNervePointSectionIso F (Join.left ⟨PUnit.unit⟩)).hom)
  -- (2) Base restriction of `constSec` is an isomorphism.
  have hBaseIso : IsIso (constSec ≫ sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ) := by
    let g := constSec ≫ sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ
    let b := simplicialLeftConeDiagram.app L ≫ κ
    have hpt (a : A) : nervePoint (Discrete.mk a) ≫ b = nervePoint (Join.right (Discrete.mk a) : PowerConeIdx A) := by
      dsimp only [b]
      rw [simplicialLeftConeDiagram_nerveLeftCone]
      rfl
    have hrc (a : A) :
        sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ ≫
          sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b =
        sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
          eqToHom (congrArg (sectionSpace p) (Category.assoc _ _ _)) := by
      apply (sectionSpaceHomEquiv p (nervePoint (Discrete.mk a) ≫ b) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction]
      have hLHS : ((sectionSpaceHomEquiv p b (sectionSpace p κ))
          (sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ)).val =
          (simplicialLeftConeDiagram.app L ▷ sectionSpace p κ) ≫
            ((sectionSpaceHomEquiv p κ (sectionSpace p κ)) (𝟙 _)).val := by
        simpa only [Category.id_comp] using
          sectionSpaceHomEquiv_comp_restriction p κ (simplicialLeftConeDiagram.app L)
            (𝟙 (sectionSpace p κ))
      have hRHS : ((sectionSpaceHomEquiv p (nervePoint (Discrete.mk a) ≫ b) (sectionSpace p κ))
          (sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
            eqToHom (congrArg (sectionSpace p) (Category.assoc _ _ _)))).val =
          ((nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) ▷ sectionSpace p κ) ≫
            ((sectionSpaceHomEquiv p κ (sectionSpace p κ)) (𝟙 _)).val := by
        have h2 : ((sectionSpaceHomEquiv p ((nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) ≫ κ)
            (sectionSpace p κ))
            (sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ)).val =
            ((nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) ▷ sectionSpace p κ) ≫
              ((sectionSpaceHomEquiv p κ (sectionSpace p κ)) (𝟙 _)).val := by
          simpa only [Category.id_comp] using
            sectionSpaceHomEquiv_comp_restriction p κ
              (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L)
              (𝟙 (sectionSpace p κ))
        have hcast : ∀ {u₁ u₂ : (Δ[0] : SSet.{u}) ⟶ nerve (PowerConeIdx A)} (heq : u₁ = u₂)
            (m : sectionSpace p κ ⟶ sectionSpace p u₁),
            ((sectionSpaceHomEquiv p u₂ (sectionSpace p κ)) (m ≫ eqToHom (congrArg (sectionSpace p) heq))).val =
            ((sectionSpaceHomEquiv p u₁ (sectionSpace p κ)) m).val := by
          intro u₁ u₂ heq m; subst heq; simp
        exact (hcast (Category.assoc _ _ _) _).trans h2
      exact (congrArg (nervePoint (Discrete.mk a) ▷ sectionSpace p κ ≫ ·) hLHS).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm).trans hRHS.symm))
    have hEqTrans (a : A) :
        eqToHom (congrArg (sectionSpace p)
          (Category.assoc (nervePoint (Discrete.mk a)) (simplicialLeftConeDiagram.app L) κ)) ≫
        eqToHom (congrArg (sectionSpace p) (hpt a)) =
        eqToHom (congrArg (sectionSpace p)
          (show (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) ≫ κ =
            nervePoint (Join.right (Discrete.mk a) : PowerConeIdx A) from
            (Category.assoc _ _ _).trans (hpt a))) :=
      eqToHom_trans _ _
    let ev (a : A) : sectionSpace p b ⟶ K.obj :=
      sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b ≫
        eqToHom (congrArg (sectionSpace p) (hpt a)) ≫
        (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom
    let invMap : sectionSpace p b ⟶ powerSSet A K.obj := powerLift ev
    refine ⟨⟨invMap, ?_, ?_⟩⟩
    · apply power_hom_ext
      intro a
      rw [Category.assoc, powerLift_eval, Category.id_comp]
      have hStep :
          constSec ≫
            sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
            (eqToHom (congrArg (sectionSpace p)
              (Category.assoc (nervePoint (Discrete.mk a)) (simplicialLeftConeDiagram.app L) κ)) ≫
              eqToHom (congrArg (sectionSpace p) (hpt a))) ≫
            (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom =
          powerEval A K.obj a := by
        rw [hEqTrans a]
        exact hRestrictPt (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L)
          (Join.right (Discrete.mk a)) ((Category.assoc _ _ _).trans (hpt a))
      calc g ≫ ev a
          = constSec ≫
              (sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ ≫
                sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b) ≫
              eqToHom (congrArg (sectionSpace p) (hpt a)) ≫
              (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom := by
            simp only [g, ev, Category.assoc]
        _ = constSec ≫
              sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
              (eqToHom (congrArg (sectionSpace p)
                (Category.assoc (nervePoint (Discrete.mk a)) (simplicialLeftConeDiagram.app L) κ)) ≫
                eqToHom (congrArg (sectionSpace p) (hpt a))) ≫
              (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom := by
            rw [hrc a]; simp only [Category.assoc]
        _ = powerEval A K.obj a := hStep
    · apply (sectionSpaceHomEquiv p b _).injective
      apply Subtype.ext
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, u⟩
      -- Every simplex `x` of `L = nerve (Discrete A)` is constant at `a := (x.obj 0).as`.
      let a : A := (x.obj 0).as
      let pt0 : (Δ[0] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
      have hx : x = (nervePoint (Discrete.mk a)).app d pt0 := by
        refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        exact (Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le k))))).symm
      rw [hx]
      -- Compare by restricting `invMap ≫ g` and `𝟙` along `nervePoint (Discrete.mk a)`.
      have hRestEq : (invMap ≫ g) ≫ sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b =
          𝟙 (sectionSpace p b) ≫ sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b := by
        rw [Category.id_comp]
        apply (cancel_mono (eqToHom (congrArg (sectionSpace p) (hpt a)) ≫
          (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom)).1
        have hStep :
            constSec ≫
              sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
              (eqToHom (congrArg (sectionSpace p)
                (Category.assoc (nervePoint (Discrete.mk a)) (simplicialLeftConeDiagram.app L) κ)) ≫
                eqToHom (congrArg (sectionSpace p) (hpt a))) ≫
              (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom =
            powerEval A K.obj a := by
          rw [hEqTrans a]
          exact hRestrictPt (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L)
            (Join.right (Discrete.mk a)) ((Category.assoc _ _ _).trans (hpt a))
        calc (invMap ≫ g) ≫ sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b ≫
                eqToHom (congrArg (sectionSpace p) (hpt a)) ≫
                (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom
            = invMap ≫ constSec ≫
                (sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ ≫
                  sectionSpaceRestriction (nervePoint (Discrete.mk a)) p b) ≫
                eqToHom (congrArg (sectionSpace p) (hpt a)) ≫
                (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom := by
              simp only [g, Category.assoc]
          _ = invMap ≫
                (constSec ≫
                  sectionSpaceRestriction (nervePoint (Discrete.mk a) ≫ simplicialLeftConeDiagram.app L) p κ ≫
                  (eqToHom (congrArg (sectionSpace p)
                    (Category.assoc (nervePoint (Discrete.mk a)) (simplicialLeftConeDiagram.app L) κ)) ≫
                    eqToHom (congrArg (sectionSpace p) (hpt a))) ≫
                  (relativeNervePointSectionIso F (Join.right (Discrete.mk a))).hom) := by
              rw [hrc a]; simp only [Category.assoc]
          _ = invMap ≫ powerEval A K.obj a := by rw [hStep]
          _ = ev a := powerLift_eval ev a
      have hVal := congrArg (fun m ↦ (sectionSpaceHomEquiv p _ _ m).val.app d (pt0, u)) hRestEq
      rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_restriction] at hVal
      exact hVal
  -- (3) Combine via 2-out-of-3 on `simplicialGeometricWeakEquivalences`.
  have : (sectionSpace p κ).KanComplex := kanComplex_sectionSpace_left hp κ
  have : (sectionSpace p (simplicialLeftConePoint.app L ≫ κ)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  have : (sectionSpace p (simplicialLeftConeDiagram.app L ≫ κ)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  have : (powerSSet A K.obj).KanComplex :=
    have : K.obj.KanComplex := K.property
    kanComplex_powerSSet A K.obj
  have h23 : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hPtEquiv : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialLeftConePoint.app L) p κ) :=
    (geometric_iff_homotopyInverse _).2
      ((isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point L)).hasSimplicialHomotopyInverse_restriction hp κ)
  have hConstEquiv : simplicialGeometricWeakEquivalences constSec :=
    simplicialGeometricWeakEquivalences.of_postcomp constSec _ hPtEquiv
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hBaseEquiv : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app L) p κ) :=
    simplicialGeometricWeakEquivalences.of_precomp constSec _ hConstEquiv
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact (geometric_iff_homotopyInverse _).1 hBaseEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem powerSpacesCone_apex (A : Type u) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      ((powerSpacesCone A).app (op ⦋0⦌) (simplicialLeftConeVertex (UL.obj (nerve (Discrete A))))) =
    powerSpaces A := by
  have hv : (powerSpacesCone A).app (op ⦋0⦌) (simplicialLeftConeVertex (UL.obj (nerve (Discrete A)))) =
      (powerConeDiagram A).toFunctorSpace.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (Join.left (Discrete.mk PUnit.unit)))) := by
    have hpt : simplicialLeftConePoint.app (UL.obj (nerve (Discrete A))) ≫ powerSpacesCone A =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          UL.map (nervePoint (Join.left (Discrete.mk PUnit.unit) : PowerConeIdx A)) ≫
            (powerConeDiagram A).toFunctorSpace := by
      have h2 : simplicialLeftConePoint.app (UL.obj (nerve (Discrete A))) ≫
          (liftLeftConeIso.{u, u + 1} (nerve (Discrete A))).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ UL.map (simplicialLeftConePoint.app (nerve (Discrete A))) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have h1 : UL.map (simplicialLeftConePoint.app (nerve (Discrete A))) ≫
            (liftLeftConeIso.{u, u + 1} (nerve (Discrete A))).hom =
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialLeftConePoint.app (UL.obj (nerve (Discrete A))) :=
          uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ (nerve (Discrete A))
        rw [h1, Iso.inv_hom_id_assoc]
      rw [powerSpacesCone, ← Category.assoc, h2, Category.assoc, ← Category.assoc (UL.map _),
        ← Functor.map_comp, simplicialLeftConePoint_nerveLeftCone]
      rfl
    have h := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ (ihom spaces.{u}).obj spaces.{u} ↦
      SSet.yonedaEquiv f) hpt
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans rfl
  rw [hv, KanEnrichedDiagram.toFunctorSpace_vertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem powerSpacesCone_baseVertex (A : Type u) (l : (UL.obj (nerve (Discrete A))) _⦋0⦌) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      ((powerSpacesCone A).app (op ⦋0⦌) (leftConeBaseVertex l)) =
    𝟙 spaces.{u} := by
  let a : Discrete A := nerveEquiv l.down
  have hl : l = ULift.up (nerveEquiv.symm a) := by
    apply ULift.ext
    exact (nerveEquiv.symm_apply_apply l.down).symm
  have hbase : simplicialLeftConeDiagram.app (UL.obj (nerve (Discrete A))) ≫ powerSpacesCone A =
      UL.map (nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A))) ≫
        (powerConeDiagram A).toFunctorSpace := by
    rw [powerSpacesCone, ← Category.assoc, ← liftLeftConeIso_inclusion.{u, u + 1} (nerve (Discrete A)),
      Category.assoc (UL.map _), Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
      ← Functor.map_comp, simplicialLeftConeDiagram_nerveLeftCone]
  have hv : (powerSpacesCone A).app (op ⦋0⦌) (leftConeBaseVertex l) =
      (powerConeDiagram A).toFunctorSpace.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (Join.right a))) := by
    have h1 := ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) l
    change (powerSpacesCone A).app (op ⦋0⦌) (leftConeBaseVertex l) = _ at h1
    rw [h1, hl]
    rfl
  rw [hv, KanEnrichedDiagram.toFunctorSpace_vertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every discrete power functor `powerSpaces A : spaces ⟶ spaces` is left exact. -/
theorem isLeftExact_powerSpaces (A : Type u) : IsLeftExact (powerSpaces A) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).2
    fun K _ c hc ↦ ?_
  rw [← powerSpacesCone_apex A]
  refine isLimitDiagram_comp_of_pointwise c (powerSpacesCone A) (fun x ↦ ?_) (fun l ↦ ?_)
  · have hx := isLimitDiagram_powerSpacesCone_eval A (spaces.vertexEquiv (c.app (op ⦋0⦌) x))
    rwa [spaces.ofKan_vertexEquiv] at hx
  · rw [powerSpacesCone_baseVertex A l, Category.comp_id]
    exact hc

private theorem hasSmallKappaFilteredColimits_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} spaces.{u} κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {_} _ _ d := exists_colimitDiagram_spaces d

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaContinuous_id_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsSmallKappaContinuous.{u + 1, u, u} (𝟙 spaces.{u}) κ where
  domain := hasSmallKappaFilteredColimits_spaces hκ
  codomain := inferInstance
  preserves_colimit _ c hc := by rwa [Category.comp_id]

private theorem hasCardinalLT_discreteNerve_N (A : Type u) {κ : Cardinal.{u}}
    (hA : HasCardinalLT A κ) :
    HasCardinalLT (UL.obj (nerve (Discrete A))).N κ := by
  -- Every nondegenerate simplex of `nerve (Discrete A)` is a 0-simplex!
  have hInj : Function.Injective (fun s : (UL.obj (nerve (Discrete A))).N ↦
      (s.simplex.down.obj 0).as) := by
    intro s₁ s₂ h
    have hdim (s : (UL.obj (nerve (Discrete A))).N) : s.dim = 0 := by
      by_contra hne
      have hpos : 0 < s.dim := Nat.pos_of_ne_zero hne
      let x₀ : (UL.obj (nerve (Discrete A))) _⦋0⦌ :=
        ULift.up (ComposableArrows.mk₀ (s.simplex.down.obj 0))
      let π : ⦋s.dim⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋s.dim⦌ ⦋0⦌ 0
      have hπ : Epi π := by
        refine (SimplexCategory.epi_iff_surjective (f := π)).2 fun j ↦ ⟨0, (Fin.eq_zero j).symm⟩
      have hdeg : (UL.obj (nerve (Discrete A))).map π.op x₀ = s.simplex := by
        apply ULift.ext
        refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        exact Discrete.ext (Discrete.eq_of_hom (s.simplex.down.map (homOfLE (Fin.zero_le k))))
      have : s.simplex ∈ (UL.obj (nerve (Discrete A))).degenerate s.dim := by
        rw [SSet.mem_degenerate_iff]
        exact ⟨0, hpos, π, hπ, x₀, hdeg⟩
      exact s.nonDegenerate this
    have hd1 := hdim s₁
    have hd2 := hdim s₂
    rw [SSet.N.ext_iff]
    cases s₁ with | mk d₁ x₁ =>
    cases s₂ with | mk d₂ x₂ =>
    dsimp only at hd1 hd2 h
    subst hd1
    subst hd2
    have hx : x₁.val = x₂.val := by
      apply ULift.ext
      refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      exact Discrete.ext h
    exact congrArg (fun z ↦ SSet.S.mk z) hx
  exact hA.of_injective _ hInj

/-- For any regular cardinal `κ` strictly above `#A`, `powerSpaces A` is `κ`-continuous. -/
theorem isSmallKappaContinuous_powerSpaces (A : Type u) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hA : HasCardinalLT A κ) :
    IsSmallKappaContinuous.{u + 1, u, u} (powerSpaces A) κ := by
  have : FunctorToTypes.Small.{u} (UL.obj (nerve (Discrete A))) := fun _ ↦
    small_of_injective (f := fun x : (UL.obj (nerve (Discrete A))).obj _ ↦ x.down) ULift.down_injective
  have hCone : IsLimitDiagram (powerSpacesCone A) :=
    isLimitDiagram_functor_of_pointwise (powerSpacesCone A) fun a ↦ by
      rw [← spaces.ofKan_vertexEquiv a]
      exact isLimitDiagram_powerSpacesCone_eval A _
  rw [← powerSpacesCone_apex A]
  exact IsSmallKappaContinuous.of_isLimitDiagram
    (hasSmallKappaFilteredColimits_spaces hκ) (hasCardinalLT_discreteNerve_N A hA)
    (powerSpacesCone A) hCone fun l ↦ by
      rw [powerSpacesCone_baseVertex A l]
      exact isSmallKappaContinuous_id_spaces hκ

/-- `IsKappaContinuousOfSize` form of `isSmallKappaContinuous_powerSpaces`. -/
theorem isKappaContinuousOfSize_powerSpaces (A : Type u) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hA : HasCardinalLT A κ) :
    IsKappaContinuousOfSize (powerSpaces A) κ :=
  let h := isSmallKappaContinuous_powerSpaces A hκ hA
  ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular,
    fun hK d ↦ h.domain.exists_colimit hK d, fun hK c hc ↦ h.preserves_colimit hK c hc⟩

/-- Every discrete power functor `powerSpaces A` is a Pro-space (`IsProSpace`). -/
theorem isProSpace_powerSpaces (A : Type u) : IsProSpace (powerSpaces A) := by
  refine ⟨isLeftExact_powerSpaces A, Order.succ (max Cardinal.aleph0.{u} (Cardinal.mk A)), ?_⟩
  refine isKappaContinuousOfSize_powerSpaces A
    (Cardinal.isRegular_succ (le_max_left _ _)) ?_
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)

/-- Bundled representable Pro-space `powerProSpace A` for any `u`-small type `A`. -/
def powerProSpace (A : Type u) : ProSpace.{u} where
  functor := powerSpaces A
  leftExact := isLeftExact_powerSpaces A
  accessible := (isProSpace_powerSpaces A).2

/-! ### Section 5: The cofiltered-tail Pro-space `tailGermSpaces` -/

/-- The germ-at-infinity simplicial set `colim_n Y^{Tail n}` of a simplicial set `Y`. -/
@[expose] def tailGermSSet (Y : SSet.{u}) : SSet.{u} where
  obj d := SetTailProFunctor (Y.obj d)
  map θ := ↾SetTailProFunctor.map (Y.map θ)
  map_id d := by
    apply ConcreteCategory.hom_ext
    refine Quotient.ind fun f ↦ ?_
    exact Quotient.sound (s := tailGermSetoid (Y.obj d))
      ⟨0, fun k _ ↦ ConcreteCategory.congr_hom (Y.map_id d) (f k)⟩
  map_comp {d e c} θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext
    refine Quotient.ind fun f ↦ ?_
    exact Quotient.sound (s := tailGermSetoid (Y.obj c))
      ⟨0, fun k _ ↦ ConcreteCategory.congr_hom (Y.map_comp θ₁ θ₂) (f k)⟩

/-- Stage inclusion `powerSSet (Tail n) Y ⟶ tailGermSSet Y`. -/
@[expose] def tailGermIn (n : ℕ) (Y : SSet.{u}) :
    powerSSet (Tail.{u} n) Y ⟶ tailGermSSet Y where
  app d := ↾fun f ↦ Quotient.mk (tailGermSetoid (Y.obj d))
    (fun k ↦ if h : n ≤ k then f ⟨⟨k, h⟩⟩ else f ⟨⟨n, le_rfl⟩⟩)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun f ↦
    Quotient.sound (s := tailGermSetoid _) ⟨n, fun k hk ↦ by simp [dite_eq_left hk]; rfl⟩

private theorem tailReindex_comp_tailGermIn {m n : ℕ} (h : m ≤ n) (Y : SSet.{u}) :
    powerReindex (tailIncl h) Y ≫ tailGermIn n Y = tailGermIn m Y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  change Quotient.mk (tailGermSetoid _) _ = Quotient.mk (tailGermSetoid _) _
  exact Quotient.sound (s := tailGermSetoid _) ⟨n, fun k hk ↦ by
    simp [powerReindex, powerLift, powerEval, tailIncl, dite_eq_left hk,
      dite_eq_left (le_trans h hk)]; rfl⟩

/-- The `ℕ`-indexed sequential diagram `n ↦ powerSSet (Tail n) Y` in `SSet.{u}`. -/
private def tailPowerDiagram (Y : SSet.{u}) : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := powerSSet (Tail.{u} n.down) Y
  map h := powerReindex (tailIncl h.down.down) Y
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone exhibiting `tailGermSSet Y` as the sequential colimit of `tailPowerDiagram Y`. -/
private def tailGermCocone (Y : SSet.{u}) : Cocone (tailPowerDiagram Y) where
  pt := tailGermSSet Y
  ι :=
    { app n := tailGermIn n.down Y
      naturality _ _ h := by
        refine (tailReindex_comp_tailGermIn h.down.down Y).trans (Category.comp_id _).symm }

/-- `tailGermCocone Y` is a colimit cocone in `SSet.{u}`. -/
private def isColimit_tailGermCocone (Y : SSet.{u}) : IsColimit (tailGermCocone Y) where
  desc s :=
    { app d := ↾Quotient.lift
        (fun f : ℕ → Y.obj d ↦ (s.ι.app ⟨0⟩).app d (fun k : Tail.{u} 0 ↦ f k.down.val))
        fun f g hfg ↦ by
          obtain ⟨N, hN⟩ := hfg
          have hw := ConcreteCategory.congr_hom
            (congr_app (s.w (homOfLE (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨N⟩ from Nat.zero_le N))) d)
          have h1 := hw (fun k : Tail.{u} 0 ↦ f k.down.val)
          have h2 := hw (fun k : Tail.{u} 0 ↦ g k.down.val)
          refine h1.symm.trans (Eq.trans ?_ h2)
          change (s.ι.app ⟨N⟩).app d (fun k : Tail.{u} N ↦ f k.down.val) =
            (s.ι.app ⟨N⟩).app d (fun k : Tail.{u} N ↦ g k.down.val)
          congr 1
          funext k
          exact hN k.down.val k.down.property
      naturality {d e} θ := ConcreteCategory.hom_ext _ _ <| Quotient.ind fun (f : ℕ → Y.obj d) ↦
        ConcreteCategory.congr_hom ((s.ι.app ⟨0⟩).naturality θ) (fun k : Tail.{u} 0 ↦ f k.down.val) }
  fac s n := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro f
    let g₀ : Tail.{u} 0 → Y.obj d :=
      fun k ↦ if h : n.down ≤ k.down.val then f ⟨⟨k.down.val, h⟩⟩ else f ⟨⟨n.down, le_rfl⟩⟩
    have hw := ConcreteCategory.congr_hom
      (congr_app (s.w (homOfLE (show (⟨0⟩ : ULift.{u} ℕ) ≤ n from Nat.zero_le n.down))) d) g₀
    change (s.ι.app ⟨0⟩).app d g₀ = (s.ι.app n).app d f
    refine hw.symm.trans ?_
    change (s.ι.app n).app d (fun k : Tail.{u} n.down ↦ g₀ ⟨⟨k.down.val, Nat.zero_le _⟩⟩) =
      (s.ι.app n).app d f
    congr 1
    funext k
    simp [g₀, dite_eq_left k.down.property]
  uniq s m hm := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    refine Quotient.ind fun (f : ℕ → Y.obj d) ↦ ?_
    have h0 := ConcreteCategory.congr_hom (congr_app (hm ⟨0⟩) d) (fun k : Tail.{u} 0 ↦ f k.down.val)
    have hq : (tailGermIn 0 Y).app d (fun k : Tail.{u} 0 ↦ f k.down.val) =
        Quotient.mk (tailGermSetoid _) f :=
      Quotient.sound (s := tailGermSetoid _) ⟨0, fun k _ ↦ by simp⟩
    change m.app d (Quotient.mk (tailGermSetoid _) f) = _
    rw [← hq]
    exact h0

private instance : CategoryTheory.IsFiltered (ULift.{u} ℕ) where
  cocone_objs a b :=
    ⟨⟨max a.down b.down⟩, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨0⟩⟩

/-- `tailGermSSet Y` is a Kan complex whenever `Y` is a Kan complex. -/
instance kanComplex_tailGermSSet (Y : SSet.{u}) [Y.KanComplex] :
    (tailGermSSet Y).KanComplex := by
  have hKan : ∀ n : ULift.{u} ℕ, ((tailPowerDiagram Y).obj n).KanComplex :=
    fun n ↦ kanComplex_powerSSet (Tail.{u} n.down) Y
  have : (colimit (tailPowerDiagram Y)).KanComplex :=
    kanComplex_colimit_of_filtered (tailPowerDiagram Y) hKan
  let e : colimit (tailPowerDiagram Y) ≅ tailGermSSet Y :=
    colimit.isoColimitCocone ⟨tailGermCocone Y, isColimit_tailGermCocone Y⟩
  apply (kanComplex_iff_hornFilling (tailGermSSet Y)).2
  intro n i g
  obtain ⟨σ, hσ⟩ := (kanComplex_iff_hornFilling (colimit (tailPowerDiagram Y))).1 inferInstance
    n i (g ≫ e.inv)
  refine ⟨σ ≫ e.hom, ?_⟩
  rw [← Category.assoc, hσ, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- `tailGermSSet Y` as an object of `KanCat.{u}`. -/
abbrev tailGermKan (Y : KanCat.{u}) : KanCat.{u} :=
  have : Y.obj.KanComplex := Y.property
  KanCat.of (tailGermSSet Y.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Action of `ihom X Y` on `tailGermSSet X`, defined coordinatewise on representatives. -/
@[expose] def tailGermEvalMap (X Y : KanCat.{u}) :
    tailGermSSet X.obj ⊗ (ihom X.obj).obj Y.obj ⟶ tailGermSSet Y.obj where
  app d := ↾fun ⟨q, m⟩ ↦
    Quotient.lift
      (fun f : ℕ → X.obj.obj d ↦
        Quotient.mk (tailGermSetoid (Y.obj.obj d))
          (fun k ↦ ((ihom.ev X.obj).app Y.obj).app d (f k, m)))
      (fun f g hfg ↦ by
        obtain ⟨N, hN⟩ := hfg
        refine Quotient.sound (s := tailGermSetoid (Y.obj.obj d)) ⟨N, fun k hk ↦ ?_⟩
        exact congrArg (fun x ↦ ((ihom.ev X.obj).app Y.obj).app d (x, m)) (hN k hk)) q
  naturality {d e} θ := ConcreteCategory.hom_ext _ _ fun ⟨q, m⟩ ↦ by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := tailGermSetoid (X.obj.obj d)) q
    refine Quotient.sound (s := tailGermSetoid _) ⟨0, fun k _ ↦ ?_⟩
    exact congrArg (fun φ : (X.obj ⊗ (ihom X.obj).obj Y.obj).obj d ⟶ Y.obj.obj e ↦ φ (f k, m))
      (((ihom.ev X.obj).app Y.obj).naturality θ)

set_option backward.isDefEq.respectTransparency false in
/-- The germ-at-infinity enriched functor `KanCat.{u} ⟶ KanCat.{u}`. -/
@[expose] def tailGermEnriched : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj := tailGermKan
  map X Y := curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y)
  map_id X := by
    apply uncurry_injective (A := (tailGermKan X).obj)
    rw [uncurry_natural_left, uncurry_curry, uncurry_kanEId]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨q, u⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := tailGermSetoid (X.obj.obj d)) q
    refine Quotient.sound (s := tailGermSetoid _) ⟨0, fun k _ ↦ ?_⟩
    exact congrArg (fun φ : (X.obj ⊗ 𝟙_ SSet.{u}).obj d ⟶ X.obj.obj d ↦ φ (f k, u))
      (congr_app (uncurry_kanEId X) d)
  map_comp X Y Z := by
    apply uncurry_injective (A := (tailGermKan X).obj)
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_kanEComp]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨q, ⟨f, g⟩⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep (s := tailGermSetoid (X.obj.obj d)) q
    have h1 : ((tailGermKan X).obj ◁ curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y)) ≫
        (ihom.ev (tailGermKan X).obj).app (tailGermKan Y).obj = tailGermEvalMap X Y :=
      uncurry_curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y)
    have h2 : ((tailGermKan Y).obj ◁ curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z)) ≫
        (ihom.ev (tailGermKan Y).obj).app (tailGermKan Z).obj = tailGermEvalMap Y Z :=
      uncurry_curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z)
    have hR : ((tailGermKan X).obj ◁
        (curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y) ⊗ₘ
          curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z)) ≫
        (α_ _ _ _).inv ≫ ((ihom.ev _).app _ ▷ _) ≫ (ihom.ev _).app _).app d
          (Quotient.mk (tailGermSetoid _) x, (f, g)) =
        Quotient.mk (tailGermSetoid _) (fun j ↦
          ((ihom.ev Y.obj).app Z.obj).app d (((ihom.ev X.obj).app Y.obj).app d (x j, f), g)) := by
      have hm1 : (tailGermSSet X.obj ◁
          (curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y) ⊗ₘ
            curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z))) ≫
          (α_ _ _ _).inv =
          (α_ _ _ _).inv ≫
            (((tailGermSSet X.obj ◁ curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y)) ▷ _) ≫
              (_ ◁ curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z))) := by
        simp [tensorHom_def]
      have hm : (tailGermSSet X.obj ◁
          (curry (A := (tailGermKan X).obj) (tailGermEvalMap X Y) ⊗ₘ
            curry (A := (tailGermKan Y).obj) (tailGermEvalMap Y Z))) ≫
          (α_ _ _ _).inv ≫ ((ihom.ev _).app _ ▷ _) ≫ (ihom.ev _).app _ =
          (α_ _ _ _).inv ≫ (tailGermEvalMap X Y ▷ _) ≫ tailGermEvalMap Y Z := by
        rw [← Category.assoc, hm1, Category.assoc, Category.assoc,
          ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h1, whisker_exchange_assoc]
        congr 2
      rw [hm]
      rfl
    have hL' : ((tailGermSSet X.obj ◁ eComp SSet.{u} X Y Z) ≫ tailGermEvalMap X Z).app d
        (Quotient.mk (tailGermSetoid _) x, (f, g)) =
        Quotient.mk (tailGermSetoid _) (fun j ↦
          ((ihom.ev Y.obj).app Z.obj).app d (((ihom.ev X.obj).app Y.obj).app d (x j, f), g)) := by
      refine Quotient.sound (s := tailGermSetoid _) ⟨0, fun j _ ↦ ?_⟩
      exact congrArg (fun φ : (X.obj ⊗ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)).obj d ⟶
          Z.obj.obj d ↦ φ (x j, (f, g))) (congr_app (uncurry_kanEComp X Y Z) d)
    exact hL'.trans hR.symm

/-- The cofiltered-tail Pro-space functor `X̂_tail : spaces.{u} ⟶ spaces.{u}` sending `Y` to
`colim_n Y^{Tail n}`. -/
@[expose] def tailGermSpaces : spaces.{u} ⟶ spaces.{u} :=
  SimplicialNerve.map tailGermEnriched

theorem tailGermSpaces_vertex (K : KanCat.{u}) :
    tailGermSpaces.app (op ⦋0⦌) (spaces.ofKan K) = spaces.ofKan (tailGermKan K) :=
  spaces.vertexEquiv.injective rfl

set_option backward.isDefEq.respectTransparency false in
/-- `tailGermIn n` is an enriched natural transformation `powerEnriched (Tail n) ⟹ tailGermEnriched`. -/
private theorem tailGermIn_enrichedNatural (n : ℕ) (X Y : KanCat.{u}) :
    (powerEnriched (Tail.{u} n)).map X Y ≫
        eHomWhiskerLeft SSet.{u} (powerKan (Tail.{u} n) X)
          (ObjectProperty.homMk (X := powerKan (Tail.{u} n) Y) (Y := tailGermKan Y)
            (tailGermIn n Y.obj)) =
      tailGermEnriched.map X Y ≫
        eHomWhiskerRight SSet.{u}
          (ObjectProperty.homMk (X := powerKan (Tail.{u} n) X) (Y := tailGermKan X)
            (tailGermIn n X.obj)) (tailGermKan Y) := by
  apply uncurry_injective (A := (powerKan (Tail.{u} n) X).obj)
  rw [uncurry_natural_left, uncurry_natural_left]
  change ((powerKan (Tail.{u} n) X).obj ◁ (powerEnriched (Tail.{u} n)).map X Y) ≫
      uncurry (A := (powerKan (Tail.{u} n) X).obj)
        ((ihom (powerKan (Tail.{u} n) X).obj).map (tailGermIn n Y.obj)) =
    ((powerKan (Tail.{u} n) X).obj ◁ tailGermEnriched.map X Y) ≫
      uncurry (A := (powerKan (Tail.{u} n) X).obj)
        ((pre (tailGermIn n X.obj)).app (tailGermKan Y).obj)
  rw [uncurry_ihom_map, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev]
  have hL : ((powerKan (Tail.{u} n) X).obj ◁ (powerEnriched (Tail.{u} n)).map X Y) ≫
      (ihom.ev (powerKan (Tail.{u} n) X).obj).app ((powerEnriched (Tail.{u} n)).obj Y).obj =
      powerLift fun i ↦ ((powerEval (Tail.{u} n) X.obj i) ▷ _) ≫ (ihom.ev X.obj).app Y.obj :=
    uncurry_curry (A := (powerKan (Tail.{u} n) X).obj) _
  have hR : ((tailGermKan X).obj ◁ tailGermEnriched.map X Y) ≫
      (ihom.ev (tailGermKan X).obj).app (tailGermKan Y).obj = tailGermEvalMap X Y := by
    dsimp only [tailGermEnriched]
    exact uncurry_curry (A := (tailGermKan X).obj) _
  change (((powerKan (Tail.{u} n) X).obj ◁ (powerEnriched (Tail.{u} n)).map X Y) ≫
      (ihom.ev (powerKan (Tail.{u} n) X).obj).app ((powerEnriched (Tail.{u} n)).obj Y).obj) ≫
      tailGermIn n Y.obj =
    ((powerKan (Tail.{u} n) X).obj ◁ tailGermEnriched.map X Y) ≫
      (tailGermIn n X.obj ▷ _) ≫ (ihom.ev (tailGermKan X).obj).app (tailGermKan Y).obj
  rw [hL, whisker_exchange_assoc, hR]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, m⟩
  refine Quotient.sound (s := tailGermSetoid _) ⟨n, fun k hk ↦ ?_⟩
  simp only [tailGermIn, powerLift, powerEval, dite_eq_left hk]
  rfl

/-- The enriched cocone diagram on `OrdinaryRightCone (ULift ℕ)` with base `n ↦ powerEnriched (Tail n)`
and apex `tailGermEnriched`. -/
private def tailGermCoconeDiagram : KanEnrichedDiagram (OrdinaryRightCone (ULift.{u} ℕ)) where
  obj
    | .left n => powerEnriched (Tail.{u} n.down)
    | .right _ => tailGermEnriched
  nat {p q} f X :=
    match p, q, f with
    | .left m, .left n, f => ObjectProperty.homMk (powerReindex (tailIncl f.down.down.down) X.obj)
    | .left n, .right _, _ => ObjectProperty.homMk (tailGermIn n.down X.obj)
    | .right _, .right _, _ => 𝟙 _
  nat_id p X := by
    cases p <;> rfl
  nat_comp {p q r} f g X := by
    match p, q, r, f, g with
    | .left _, .left _, .left _, _, _ => rfl
    | .left m, .left n, .right _, f, _ =>
      exact ObjectProperty.hom_ext _ (tailReindex_comp_tailGermIn f.down.down.down X.obj).symm
    | .left _, .right _, .right _, _, _ => exact (Category.comp_id _).symm
    | .right _, .right _, .right _, _, _ => exact (Category.comp_id _).symm
  natural {p q} f X Y := by
    match p, q, f with
    | .left _, .left _, f => exact powerReindex_enrichedNatural (tailIncl f.down.down.down) X Y
    | .left n, .right _, _ => exact tailGermIn_enrichedNatural n.down X Y
    | .right _, .right _, _ => simp

/-- The lifted right cone isomorphism `UL(nerve (OrdinaryRightCone C)) ≅ simplicialRightCone (UL(nerve C))`. -/
private def liftedRightConeIso (C : Type u) [SmallCategory C] :
    UL.obj (nerve (OrdinaryRightCone C)) ≅ simplicialRightCone (UL.obj (nerve C)) :=
  UL.mapIso (OrdinaryRightCone.nerveIso C) ≪≫ uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌

/-- The cocone `simplicialRightCone (UL(nerve (ULift ℕ))) ⟶ Fun(spaces, spaces)` exhibiting
`tailGermSpaces` as the pointwise sequential colimit of `n ↦ powerSpaces (Tail n)`. -/
private def tailGermSpacesCone :
    simplicialRightCone (UL.obj (nerve (ULift.{u} ℕ))) ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  (liftedRightConeIso (ULift.{u} ℕ)).inv ≫ tailGermCoconeDiagram.toFunctorSpace

private theorem strictKanDiagramNerve_congr {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (h : F = G) (hF : ∀ c, (F.obj c).KanComplex)
    (hG : ∀ c, (G.obj c).KanComplex) :
    strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
  subst h; rfl

private theorem tailGermSpacesCone_evalAtVertex (K : KanCat.{u}) :
    tailGermSpacesCone ≫ evalAtVertex (spaces.ofKan K) spaces.{u} =
      strictKanCoconeNerve (tailGermCocone K.obj)
        (fun n ↦ have : K.obj.KanComplex := K.property; kanComplex_powerSSet (Tail.{u} n.down) K.obj)
        (have : K.obj.KanComplex := K.property; kanComplex_tailGermSSet K.obj) := by
  rw [tailGermSpacesCone, Category.assoc, KanEnrichedDiagram.toFunctorSpace_evalAtVertex]
  have hF : tailGermCoconeDiagram.evalFunctor K = coconeExtendToRightCone (tailGermCocone K.obj) := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
    match x, y, f with
    | .left _, .left _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .left _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .right _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg ((liftedRightConeIso (ULift.{u} ℕ)).inv ≫ ·)
    (strictKanDiagramNerve_congr hF _ _)

set_option backward.isDefEq.respectTransparency false in
/-- At every space `K`, `tailGermSpacesCone` evaluates to a colimit diagram in `spaces.{u}`. -/
private theorem isColimitDiagram_tailGermSpacesCone_eval (K : KanCat.{u}) :
    IsColimitDiagram (tailGermSpacesCone ≫ evalAtVertex (spaces.ofKan K) spaces.{u}) := by
  rw [tailGermSpacesCone_evalAtVertex]
  have : K.obj.KanComplex := K.property
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric (tailGermCocone K.obj)
    (fun n ↦ kanComplex_powerSSet (Tail.{u} n.down) K.obj) (kanComplex_tailGermSSet K.obj) ?_
  have : IsIso (Limits.colimit.desc (tailPowerDiagram K.obj) (tailGermCocone K.obj)) := by
    have hEq : Limits.colimit.desc (tailPowerDiagram K.obj) (tailGermCocone K.obj) =
        (colimit.isoColimitCocone ⟨tailGermCocone K.obj, isColimit_tailGermCocone K.obj⟩).hom := rfl
    rw [hEq]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem tailGermSpacesCone_baseVertex (k : (UL.obj (nerve (ULift.{u} ℕ))) _⦋0⦌) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      ((simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫ tailGermSpacesCone).app
        (op ⦋0⦌) k) =
    powerSpaces (Tail.{u} (nerveEquiv k.down).down) := by
  let n : ULift.{u} ℕ := nerveEquiv k.down
  have hk : k = ULift.up (nerveEquiv.symm n) := by
    apply ULift.ext; exact (nerveEquiv.symm_apply_apply k.down).symm
  have hbase : simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      tailGermSpacesCone =
      UL.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ))) ≫
        tailGermCoconeDiagram.toFunctorSpace := by
    have h1 : UL.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ))) ≫
        (liftedRightConeIso (ULift.{u} ℕ)).hom =
        simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) := by
      rw [liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_base]
      exact uliftJoinStdIso_inl _ _
    rw [tailGermSpacesCone, ← h1, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hbase, hk]
  exact KanEnrichedDiagram.toFunctorSpace_vertex tailGermCoconeDiagram (.left n)

set_option backward.isDefEq.respectTransparency false in
private theorem tailGermSpacesCone_apex :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      (colimitConeApex tailGermSpacesCone) = tailGermSpaces := by
  have h1 : UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) ≫
      (liftedRightConeIso (ULift.{u} ℕ)).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) := by
    rw [liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      ← Functor.map_comp, nervePoint_eq_const]
    have h2 : SSet.const (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)) :
        OrdinaryRightCone (ULift.{u} ℕ))) ≫ (OrdinaryRightCone.nerveIso (ULift.{u} ℕ)).hom =
        simplicialRightConePoint.app (nerve (ULift.{u} ℕ)) :=
      OrdinaryRightCone.nerveIso_hom_apex (ULift.{u} ℕ)
    rw [h2, uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
    have h3 : UL.map (simplicialJoinInr (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})) ≫
        (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
        simplicialJoinInr (UL.obj (nerve (ULift.{u} ℕ))) (UL.obj (Δ[0] : SSet.{u})) :=
      uliftJoinIso_inr _ _
    rw [show UL.map (simplicialRightConePoint.app (nerve (ULift.{u} ℕ))) ≫
        (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
        simplicialJoinInr (UL.obj (nerve (ULift.{u} ℕ))) (UL.obj (Δ[0] : SSet.{u})) from h3]
    exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
  have h2 : simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      (liftedRightConeIso (ULift.{u} ℕ)).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have hpt : simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      tailGermSpacesCone =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) ≫
          tailGermCoconeDiagram.toFunctorSpace := by
    rw [tailGermSpacesCone, ← Category.assoc, h2, Category.assoc]
  have hv : colimitConeApex tailGermSpacesCone =
      tailGermCoconeDiagram.toFunctorSpace.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1))))) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv (simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      tailGermSpacesCone) = _
    rw [hpt]
    rfl
  rw [hv, KanEnrichedDiagram.toFunctorSpace_vertex]
  rfl

private theorem isKappaFiltered_uliftNerveNat :
    IsKappaFiltered (UL.obj (nerve (ULift.{u} ℕ))) Cardinal.aleph0.{u} := by
  have h1 : IsKappaFiltered (nerve (ULift.{u} ℕ)) Cardinal.aleph0.{u} := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
    have : Finite B := by
      rw [hasCardinalLT_iff_cardinal_mk_lt] at hB
      exact Cardinal.lt_aleph0_iff_finite.1 hB
    by_cases hne : Nonempty B
    · obtain ⟨M, hM⟩ := Finite.exists_max (fun b : B ↦ (b.val : ULift.{u} ℕ).down)
      exact ⟨M.val, fun b hb ↦ hM ⟨b, hb⟩⟩
    · exact ⟨⟨0⟩, fun b hb ↦ (hne ⟨⟨b, hb⟩⟩).elim⟩
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u, u + 1, u}
      (nerve (ULift.{u} ℕ)) Cardinal.aleph0.{u}).2 ((isKappaFiltered_iff_shared _ _).1 h1))

set_option backward.isDefEq.respectTransparency false in
/-- **Left exactness of `tailGermSpaces`**: as a pointwise filtered colimit of left exact
discrete power functors `powerSpaces (Tail n)`, `tailGermSpaces` is left exact. -/
theorem isLeftExact_tailGermSpaces : IsLeftExact tailGermSpaces.{u} := by
  have : FunctorToTypes.Small.{u} (UL.obj (nerve (ULift.{u} ℕ))) := fun _ ↦
    small_of_injective (f := fun x : (UL.obj (nerve (ULift.{u} ℕ))).obj _ ↦ x.down)
      ULift.down_injective
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).2
    fun K _ c hc ↦ ?_
  rw [← tailGermSpacesCone_apex]
  refine isKappaFiltered_uliftNerveNat.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (hasCardinalLT_of_finite _ _ le_rfl) c tailGermSpacesCone
    (fun x ↦ by
      have hx := isColimitDiagram_tailGermSpacesCone_eval (spaces.vertexEquiv (c.app (op ⦋0⦌) x))
      rwa [spaces.ofKan_vertexEquiv] at hx)
    (fun k ↦ by
      rw [tailGermSpacesCone_baseVertex k]
      exact (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).1
        (isLeftExact_powerSpaces (Tail.{u} (nerveEquiv k.down).down)) K c hc)

set_option backward.isDefEq.respectTransparency false in
/-- **Accessibility (`ℵ₁`-continuity) of `tailGermSpaces`**: each stage `powerSpaces (Tail n)`
is `ℵ₁`-continuous (since `Tail n` is countable), and a pointwise colimit of `ℵ₁`-continuous
functors is `ℵ₁`-continuous. -/
theorem isKappaContinuousOfSize_tailGermSpaces :
    IsKappaContinuousOfSize tailGermSpaces.{u} (Order.succ Cardinal.aleph0.{u}) := by
  have hκ : (Order.succ Cardinal.aleph0.{u}).IsRegular := Cardinal.isRegular_succ le_rfl
  refine ⟨inferInstance, inferInstance, hκ,
    fun _ d ↦ exists_colimitDiagram_spaces d, fun {K} _ hK c hc ↦ ?_⟩
  rw [← tailGermSpacesCone_apex]
  refine isColimitDiagram_comp_of_pointwise c tailGermSpacesCone
    (fun x ↦ by
      have hx := isColimitDiagram_tailGermSpacesCone_eval (spaces.vertexEquiv (c.app (op ⦋0⦌) x))
      rwa [spaces.ofKan_vertexEquiv] at hx)
    (fun k ↦ by
      rw [tailGermSpacesCone_baseVertex k]
      have hTail : HasCardinalLT (Tail.{u} (nerveEquiv k.down).down)
          (Order.succ Cardinal.aleph0.{u}) := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        have hle : Cardinal.mk (Tail.{u} (nerveEquiv k.down).down) ≤ Cardinal.aleph0.{u} := by
          have h1 : Cardinal.mk (Tail.{u} (nerveEquiv k.down).down) ≤
              Cardinal.mk (ULift.{u} ℕ) :=
            Cardinal.mk_le_of_injective (f := fun t ↦ ULift.up t.down.val) fun a b h ↦ by
              apply ULift.ext; apply Subtype.ext; exact congrArg ULift.down h
          exact h1.trans (by simp)
        exact lt_of_le_of_lt hle (Order.lt_succ _)
      exact (isKappaContinuousOfSize_powerSpaces _ hκ hTail).preserves_colimit hK c hc)

/-- **`tailGermSpaces` is a genuine Pro-space (`IsProSpace`, HTT Definition 7.1.6.1).** -/
theorem isProSpace_tailGermSpaces : IsProSpace tailGermSpaces.{u} :=
  ⟨isLeftExact_tailGermSpaces, Order.succ Cardinal.aleph0.{u},
    isKappaContinuousOfSize_tailGermSpaces⟩

/-- The bundled cofiltered-tail Pro-space `X̂_tail ∈ Pro(𝒮)`. -/
def tailGermProSpace : ProSpace.{u} where
  functor := tailGermSpaces
  leftExact := isLeftExact_tailGermSpaces
  accessible := ⟨Order.succ Cardinal.aleph0.{u}, isKappaContinuousOfSize_tailGermSpaces⟩

/-! #### Explicit values of `tailGermSpaces` at `∅`, `*`, and `Bool` -/

/-- The empty Kan complex `∅ ∈ KanCat.{u}`. -/
abbrev emptyKan : KanCat.{u} := discreteKan PEmpty.{u + 1}

/-- The vertex of `spaces.{u}` corresponding to the empty space `∅`. -/
abbrev emptySpaceVertex : spaces.{u} _⦋0⦌ := spaces.ofKan emptyKan.{u}

/-- The empty space vertex is initial in `spaces.{u}`. -/
theorem isInitial_emptySpaceVertex : IsInitial spaces.{u} emptySpaceVertex.{u} :=
  (isInitial_spaces_iff_isEmpty _).2 ⟨fun x ↦ x.elim⟩

/-- `X̂_tail(∅)` has empty vertex set (so `X̂_tail` is NOT the empty/initial Pro-space). -/
theorem tailGermSpaces_empty_isEmpty :
    IsEmpty ((spaces.vertexEquiv (tailGermSpaces.{u}.app (op ⦋0⦌) emptySpaceVertex)).obj _⦋0⦌) := by
  rw [tailGermSpaces_vertex, spaces.vertexEquiv_ofKan]
  exact setTailProFunctor_empty_isEmpty

/-- `X̂_tail(*)` has a unique vertex (contractible/terminal). -/
theorem tailGermSpaces_point_unique :
    Nonempty (Unique ((spaces.vertexEquiv
      (tailGermSpaces.{u}.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))).obj _⦋0⦌)) := by
  rw [tailGermSpaces_vertex, spaces.vertexEquiv_ofKan]
  exact ⟨setTailProFunctor_punit_unique⟩

/-- `π₀(X̂_tail(Bool))` is infinite, further separating `X̂_tail` from the constant `*` shape. -/
theorem tailGermSpaces_bool_pi0_infinite :
    Infinite (π₀ (spaces.vertexEquiv
      (tailGermSpaces.{u}.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{u} Bool))))).obj) := by
  rw [tailGermSpaces_vertex, spaces.vertexEquiv_ofKan]
  let w : ℕ → (tailGermSSet (discreteKan (ULift.{u} Bool)).obj) _⦋0⦌ :=
    fun m ↦ setTailBoolWitness.{u} m
  refine Infinite.of_injective (fun m : ℕ ↦ π₀.mk (w m)) ?_
  intro m₁ m₂ h
  have hconst : ∀ {x y : (tailGermSSet (discreteKan (ULift.{u} Bool)).obj) _⦋0⦌},
      π₀.mk x = π₀.mk y → x = y := by
    intro x y hxy
    rw [π₀.mk_eq_mk_iff] at hxy
    induction hxy with
    | rel a b hab =>
      obtain ⟨e⟩ := hab
      have h0 := e.src_eq
      have h1 := e.tgt_eq
      have heq : (tailGermSSet (discreteKan (ULift.{u} Bool)).obj).δ 1 e.edge =
          (tailGermSSet (discreteKan (ULift.{u} Bool)).obj).δ 0 e.edge := by
        obtain ⟨f, hf⟩ := Quotient.exists_rep (s := tailGermSetoid (ULift.{u} Bool)) e.edge
        rw [← hf]
        exact Quotient.sound (s := tailGermSetoid _) ⟨0, fun _ _ ↦ rfl⟩
      exact h0.symm.trans (heq.trans h1)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact setTailBoolWitness_injective (hconst h)

/-! ### Section 6: Local-systems limit collapse `𝒮_{/X̂_tail} ≃ Δ[0]` -/

/-- Universe-lifted index type for the `n`-th tail slice `∏_{k ≥ n} spaces`. -/
abbrev TailIdx (n : ℕ) : Type (u + 1) := ULift.{u + 1} (Tail.{u} n)

private instance small_tailIdx (n : ℕ) : Small.{u} (TailIdx.{u} n) :=
  ⟨Tail.{u} n, ⟨Equiv.ulift⟩⟩

/-- The `n`-th slice ∞-topos `𝒮_{/Tail n} ≃ ∏_{k ≥ n} 𝒮`. -/
abbrev tailSliceTopos (n : ℕ) : SSet.{u + 1} :=
  ∏ᶜ fun _ : TailIdx.{u} n ↦ spaces.{u}

/-- Each stage `tailSliceTopos n` is an ∞-topos (HTT Proposition 6.3.2.1). -/
theorem isInfinityTopos_tailSliceTopos (n : ℕ) :
    IsInfinityTopos.{u, u + 1} (tailSliceTopos.{u} n) :=
  isInfinityTopos_pi fun _ ↦ isInfinityTopos_spaces

instance quasicategory_tailSliceTopos (n : ℕ) : (tailSliceTopos.{u} n).Quasicategory :=
  (isInfinityTopos_tailSliceTopos n).quasicategory_carrier

/-- Inverse image `tailSliceTopos m ⟶ tailSliceTopos n` (restriction along `Tail n ↪ Tail m`). -/
@[expose] def tailSliceInv {m n : ℕ} (h : m ≤ n) :
    tailSliceTopos.{u} m ⟶ tailSliceTopos.{u} n :=
  Pi.lift fun j : TailIdx.{u} n ↦
    Pi.π (fun _ : TailIdx.{u} m ↦ spaces.{u}) (ULift.up (tailIncl h j.down))

/-- Pushforward `tailSliceTopos n ⟶ tailSliceTopos m` (identity on `k ≥ n`, terminal `*` on
`m ≤ k < n`). -/
@[expose] def tailSlicePush {m n : ℕ} (_h : m ≤ n) :
    tailSliceTopos.{u} n ⟶ tailSliceTopos.{u} m :=
  open Classical in
  Pi.lift fun i : TailIdx.{u} m ↦
    if hi : n ≤ i.down.down.val then
      Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) (ULift.up (ULift.up ⟨i.down.down.val, hi⟩))
    else
      SSet.const (spaces.ofKan onePointSpace.{u})

theorem isQuasicategoryLeftAdjoint_tailSliceTransition {m n : ℕ} (h : m ≤ n) :
    IsQuasicategoryLeftAdjoint (tailSliceInv.{u} h) (tailSlicePush.{u} h) := by
  classical
  have key (i : TailIdx.{u} m) :
      ∃ (Y : SSet.{u + 1}) (f : spaces.{u} ⟶ Y) (g : Y ⟶ spaces.{u})
        (r : tailSliceTopos.{u} n ⟶ Y),
        IsQuasicategoryLeftAdjoint f g ∧
        r ≫ g = tailSlicePush.{u} h ≫ Pi.π (fun _ : TailIdx.{u} m ↦ spaces.{u}) i ∧
        (∀ hi : n ≤ i.down.down.val,
          ∃ e : spaces.{u} ≅ Y, f = e.hom ∧
            r = Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u})
              (ULift.up (ULift.up ⟨i.down.down.val, hi⟩)) ≫ e.hom) ∧
        (¬ n ≤ i.down.down.val → Nonempty (Limits.IsTerminal Y)) := by
    by_cases hi : n ≤ i.down.down.val
    · refine ⟨spaces.{u}, 𝟙 _, 𝟙 _,
        Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) (ULift.up (ULift.up ⟨i.down.down.val, hi⟩)),
        isQuasicategoryLeftAdjoint_of_areHomotopic_id
          (by rw [Category.comp_id]; exact .refl _) (by rw [Category.comp_id]; exact .refl _),
        by simp [tailSlicePush, dite_eq_left hi],
        fun _ ↦ ⟨Iso.refl _, rfl, (Category.comp_id _).symm⟩,
        fun h' ↦ (h' hi).elim⟩
    · refine ⟨(Δ[0] : SSet.{u + 1}), stdSimplex.isTerminalObj₀.from _,
        SSet.const (spaces.ofKan onePointSpace.{u}), stdSimplex.isTerminalObj₀.from _,
        isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_onePointSpace,
        by simp [tailSlicePush, hi],
        fun hi' ↦ (hi hi').elim,
        fun _ ↦ ⟨stdSimplex.isTerminalObj₀⟩⟩
  choose Y f g r hAdj hg hr hY using key
  let b : tailSliceTopos.{u} n ≅ ∏ᶜ Y :=
    { hom := Pi.lift r
      inv := Pi.lift fun j : TailIdx.{u} n ↦
        Pi.π Y (ULift.up (tailIncl h j.down)) ≫
          (hr (ULift.up (tailIncl h j.down)) j.down.down.property).choose.inv
      hom_inv_id := by
        apply Pi.hom_ext
        rintro ⟨⟨⟨k, hk⟩⟩⟩
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
        let i : TailIdx.{u} m := ULift.up (tailIncl h (ULift.up ⟨k, hk⟩))
        have hspec : r i = Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hk⟩⟩⟩ ≫
            (hr i hk).choose.hom := (hr i hk).choose_spec.2
        calc r i ≫ (hr i hk).choose.inv
            = (Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hk⟩⟩⟩ ≫ (hr i hk).choose.hom) ≫
                (hr i hk).choose.inv := congrArg (· ≫ _) hspec
          _ = Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hk⟩⟩⟩ := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = 𝟙 (tailSliceTopos.{u} n) ≫ Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hk⟩⟩⟩ :=
              (Category.id_comp _).symm
      inv_hom_id := by
        apply Pi.hom_ext
        rintro ⟨⟨⟨k, hk⟩⟩⟩
        rw [Category.assoc, Pi.lift_comp_π]
        by_cases hi : n ≤ k
        · let i : TailIdx.{u} m := ⟨⟨⟨k, hk⟩⟩⟩
          have hspec : r i = Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hi⟩⟩⟩ ≫
              (hr i hi).choose.hom := (hr i hi).choose_spec.2
          calc Pi.lift (fun j : TailIdx.{u} n ↦
                  Pi.π Y (ULift.up (tailIncl h j.down)) ≫
                    (hr (ULift.up (tailIncl h j.down)) j.down.down.property).choose.inv) ≫ r i
              = Pi.lift (fun j : TailIdx.{u} n ↦
                  Pi.π Y (ULift.up (tailIncl h j.down)) ≫
                    (hr (ULift.up (tailIncl h j.down)) j.down.down.property).choose.inv) ≫
                  Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hi⟩⟩⟩ ≫ (hr i hi).choose.hom :=
                congrArg (_ ≫ ·) hspec
            _ = (Pi.π Y i ≫ (hr i hi).choose.inv) ≫ (hr i hi).choose.hom := by
                rw [← Category.assoc, Pi.lift_comp_π]; rfl
            _ = 𝟙 (∏ᶜ Y) ≫ Pi.π Y i := by
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · exact (hY ⟨⟨⟨k, hk⟩⟩⟩ hi).some.hom_ext _ _ }
  have hPi : IsQuasicategoryLeftAdjoint (Limits.Pi.map f) (Limits.Pi.map g) :=
    isQuasicategoryLeftAdjoint_piMap hAdj
  refine hPi.of_endpointIso (Iso.refl _) b ?_ ?_
  · apply Pi.hom_ext
    rintro ⟨⟨⟨k, hk⟩⟩⟩
    rw [Iso.refl_hom, Category.id_comp, Category.assoc, Limits.Pi.map_π]
    by_cases hi : n ≤ k
    · let i : TailIdx.{u} m := ⟨⟨⟨k, hk⟩⟩⟩
      have ⟨hf, hr'⟩ := (hr i hi).choose_spec
      rw [Pi.lift_comp_π]
      exact (calc tailSliceInv.{u} h ≫ r i
          = tailSliceInv.{u} h ≫ Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) ⟨⟨⟨k, hi⟩⟩⟩ ≫
              (hr i hi).choose.hom := congrArg (_ ≫ ·) hr'
        _ = Pi.π (fun _ : TailIdx.{u} m ↦ spaces.{u}) i ≫ (hr i hi).choose.hom := by
            rw [← Category.assoc, tailSliceInv, Pi.lift_comp_π]; rfl
        _ = Pi.π (fun _ : TailIdx.{u} m ↦ spaces.{u}) i ≫ f i := congrArg (_ ≫ ·) hf.symm).symm
    · exact (hY ⟨⟨⟨k, hk⟩⟩⟩ hi).some.hom_ext _ _
  · apply Pi.hom_ext
    intro i
    rw [Iso.refl_hom, Category.comp_id, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc, hg i]

theorem isLeftExact_tailSliceInv {m n : ℕ} (h : m ≤ n) :
    IsLeftExact (tailSliceInv.{u} h) := by
  refine (isLeftExact_pi_iff (fun _ ↦ inferInstance)
    ((isInfinityTopos_tailSliceTopos m).admitsFiniteColimits_op) _).2 fun j ↦ ?_
  rw [tailSliceInv, Pi.lift_comp_π]
  exact isLeftExact_π (fun _ ↦ isInfinityTopos_spaces) (ULift.up (tailIncl h j.down))

/-- Transition geometric morphism `𝒮_{/Tail n} ⟶ 𝒮_{/Tail m}` for `m ≤ n`. -/
@[expose] def tailSliceTransition {m n : ℕ} (h : m ≤ n) :
    GeometricMorphism.{u, u + 1} (tailSliceTopos.{u} n) (tailSliceTopos.{u} m) where
  sourceTopos := isInfinityTopos_tailSliceTopos n
  targetTopos := isInfinityTopos_tailSliceTopos m
  pushforward := tailSlicePush h
  inverseImage := tailSliceInv h
  adjunction := isQuasicategoryLeftAdjoint_tailSliceTransition h
  leftExact := isLeftExact_tailSliceInv h

/-- The empty product of spaces is isomorphic to the point `Δ[0]`. -/
private def emptyProductIsoPoint :
    (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}) ≅ (Δ[0] : SSet.{u + 1}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := Pi.lift fun i ↦ i.elim
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ i.elim
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The trivial ∞-category `Δ[0]` is an ∞-topos (empty product of ∞-topoi). -/
theorem isInfinityTopos_trivialTopos : IsInfinityTopos.{u, u + 1} (Δ[0] : SSet.{u + 1}) :=
  (isInfinityTopos_pi (ι := PEmpty.{u + 2}) fun i ↦ i.elim).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso emptyProductIsoPoint.hom)

/-- The canonical geometric morphism `Δ[0] ⟶ 𝒮` from the trivial ∞-topos to `spaces`. -/
@[expose] def trivialToposTerminalMorphism :
    GeometricMorphism.{u, u + 1} (Δ[0] : SSet.{u + 1}) spaces.{u} where
  sourceTopos := isInfinityTopos_trivialTopos
  targetTopos := isInfinityTopos_spaces
  pushforward := SSet.const (spaces.ofKan onePointSpace.{u})
  inverseImage := stdSimplex.isTerminalObj₀.from spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_onePointSpace
  leftExact := by
    have : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}).Quasicategory :=
      quasicategory_pi_of_factors fun i ↦ i.elim
    have hEq : stdSimplex.isTerminalObj₀.from spaces.{u} =
        (Pi.lift fun i : PEmpty.{u + 2} ↦ i.elim) ≫ emptyProductIsoPoint.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    have hL : IsLeftExact (Pi.lift fun i : PEmpty.{u + 2} ↦ (i.elim : spaces.{u} ⟶ spaces.{u})) :=
      (isLeftExact_pi_iff (fun i : PEmpty.{u + 2} ↦ i.elim) admitsFiniteColimits_op_spaces _).2
        fun i ↦ i.elim
    exact hL.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso emptyProductIsoPoint.hom))

/-- The final vertex of `tailSliceTopos n` (constant `*` in every coordinate). -/
@[expose] def tailSliceFinalVertex (n : ℕ) : (tailSliceTopos.{u} n) _⦋0⦌ :=
  SSet.yonedaEquiv (Pi.lift fun _ : TailIdx.{u} n ↦
    SSet.const (spaces.ofKan onePointSpace.{u}))

theorem isFinal_tailSliceFinalVertex (n : ℕ) :
    IsFinal (tailSliceTopos.{u} n) (tailSliceFinalVertex.{u} n) := by
  refine (isFinal_pi_iff _).2 fun i ↦ ?_
  have h : (Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) i).app (op ⦋0⦌) (tailSliceFinalVertex n) =
      spaces.ofKan onePointSpace.{u} := by
    rw [tailSliceFinalVertex, ← SSet.yonedaEquiv_comp, Pi.lift_comp_π, SSet.yonedaEquiv_const]
  rw [h]
  exact isFinal_onePointSpace

/-- The initial vertex of `tailSliceTopos n` (constant `∅` in every coordinate). -/
private def tailSliceInitialVertex (n : ℕ) : (tailSliceTopos.{u} n) _⦋0⦌ :=
  SSet.yonedaEquiv (Pi.lift fun _ : TailIdx.{u} n ↦ SSet.const emptySpaceVertex.{u})

private theorem isInitial_tailSliceInitialVertex (n : ℕ) :
    IsInitial (tailSliceTopos.{u} n) (tailSliceInitialVertex.{u} n) := by
  refine (isInitial_pi_iff _).2 fun i ↦ ?_
  have h : (Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) i).app (op ⦋0⦌) (tailSliceInitialVertex n) =
      emptySpaceVertex.{u} := by
    rw [tailSliceInitialVertex, ← SSet.yonedaEquiv_comp, Pi.lift_comp_π, SSet.yonedaEquiv_const]
  rw [h]
  exact isInitial_emptySpaceVertex

/-- The canonical cone of geometric morphisms `Δ[0] ⟶ tailSliceTopos n`. -/
@[expose] def trivialToposTailCone (n : ℕ) :
    GeometricMorphism.{u, u + 1} (Δ[0] : SSet.{u + 1}) (tailSliceTopos.{u} n) where
  sourceTopos := isInfinityTopos_trivialTopos
  targetTopos := isInfinityTopos_tailSliceTopos n
  pushforward := SSet.const (tailSliceFinalVertex n)
  inverseImage := stdSimplex.isTerminalObj₀.from (tailSliceTopos.{u} n)
  adjunction := isQuasicategoryLeftAdjoint_const_of_isFinal (isFinal_tailSliceFinalVertex n)
  leftExact := by
    have : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}).Quasicategory :=
      quasicategory_pi_of_factors fun i ↦ i.elim
    have hEq : stdSimplex.isTerminalObj₀.from (tailSliceTopos.{u} n) =
        (Pi.lift fun i : PEmpty.{u + 2} ↦ i.elim) ≫ emptyProductIsoPoint.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    have hL : IsLeftExact (Pi.lift fun i : PEmpty.{u + 2} ↦
        (i.elim : tailSliceTopos.{u} n ⟶ spaces.{u})) :=
      (isLeftExact_pi_iff (fun i : PEmpty.{u + 2} ↦ i.elim)
        (isInfinityTopos_tailSliceTopos n).admitsFiniteColimits_op _).2 fun i ↦ i.elim
    exact hL.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso emptyProductIsoPoint.hom))

theorem trivialToposTailCone_compat {m n : ℕ} (h : m ≤ n) :
    (tailSliceTransition.{u} h).inverseImage ≫ (trivialToposTailCone.{u} n).inverseImage =
      (trivialToposTailCone.{u} m).inverseImage :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-! #### Preservation of initial and final objects, and the step-function colimit -/

private theorem isFinal_iff_isInitial_op {X : SSet.{u}} (x : X _⦋0⦌) :
    IsFinal X x ↔ IsInitial X.op (SSet.opObjEquiv.symm x) := by
  have h1 := isInitial_iff_isFinal_op (SSet.opObjEquiv.symm x)
  rw [h1]
  let he : X ≅ X.op.op := (opFunctorCompOpFunctorIso.app X).symm
  have hev : he.hom.app (op ⦋0⦌) x = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x) := rfl
  refine ⟨fun h ↦ hev ▸ IsFinal.map_iso h he, fun h ↦ ?_⟩
  have h' : IsFinal X (he.inv.app (op ⦋0⦌) (he.hom.app (op ⦋0⦌) x)) :=
    IsFinal.map_iso (hev ▸ h) he.symm
  rwa [Iso.hom_inv_id_app_apply] at h'

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_of_nonempty_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsInitial C x) (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) : IsInitial C y := by
  obtain ⟨ed0, hed0⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let ed : Edge x y := Edge.mk ed0.edge ed0.src_eq ed0.tgt_eq
  have hed : HomotopyCategory.homMk ed = e.hom := hed0
  have h := (areHomotopic_const_of_isIso ed (hed ▸ inferInstance)).comp_left
    (stdSimplex.δ (0 : Fin 2))
  rw [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, ed.tgt_eq,
    show SSet.yonedaEquiv.symm y = SSet.const y from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])] at h
  have hc : IsColimitDiagram (SSet.const x : simplicialRightCone (⊥_ SSet.{u}) ⟶ C) := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).2 ?_
    rwa [show SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const x) = x by
      rw [SSet.comp_const, SSet.yonedaEquiv_const]]
  have h' := (isColimitDiagram_iff_of_areHomotopic
    (h.comp_left (stdSimplex.isTerminalObj₀.from (simplicialRightCone (⊥_ SSet.{u}))))).1 (by
      rwa [SSet.comp_const])
  rw [SSet.comp_const] at h'
  have hi := (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1 h'
  rwa [show SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const y) = y by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]] at hi

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_map_of_isLeftAdjoint {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g) {x : C _⦋0⦌}
    (hx : IsInitial C x) : IsInitial D (f.app (op ⦋0⦌) x) := by
  let c : simplicialRightCone (⊥_ SSet.{u}) ⟶ C := SSet.const x
  have hapex : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ c) = x := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) c).2
      (hapex.symm ▸ hx)
  have hfc := adj.isColimitDiagram_comp c hc
  have hapex' : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ c ≫ f) =
      f.app (op ⦋0⦌) x := by
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
  exact hapex' ▸ (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u}))
    (c ≫ f)).1 hfc

private theorem isFinal_map_of_isRightAdjoint {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g) {y : D _⦋0⦌}
    (hy : IsFinal D y) : IsFinal C (g.app (op ⦋0⦌) y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isFinal_iff_isInitial_op] at hy ⊢
  exact isInitial_map_of_isLeftAdjoint adj.op hy

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_map_of_isLeftExact {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsLeftExact f) {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsFinal D (f.app (op ⦋0⦌) x) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj d) :=
    ⟨fun a ↦ (((initialIsInitial (C := SSet.{u})).isInitialObj (SSet.evaluation.obj d)).to
      PEmpty.{u + 1} a).elim⟩
  have hdim : SSet.HasDimensionLT (⊥_ SSet.{u}) 0 :=
    ⟨fun n _ ↦ by
      ext s
      exact ((hEmpty (op ⦋n⦌)).false s).elim⟩
  have hfin : (⊥_ SSet.{u}).Finite :=
    SSet.finite_of_hasDimensionLT (⊥_ SSet.{u}) 0 fun _ h ↦ absurd h (Nat.not_lt_zero _)
  let c : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C := SSet.const x
  have hInit : Limits.IsInitial (⊥_ SSet.{u}).op :=
    Limits.IsInitial.isInitialObj SSet.opEquivalence.{u}.functor _
      (initialIsInitial (C := SSet.{u}))
  have hc : IsLimitDiagram c := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite]
    refine (isColimitDiagram_iff_isInitial_of_isInitial hInit _).2 ?_
    have hopc : SSet.opFunctor.map c = SSet.const (SSet.opObjEquiv.symm x) :=
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    have hapex : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}).op (Δ[0] : SSet.{u}) ≫
        oppositeLimitConeDiagram c) = SSet.opObjEquiv.symm x := by
      unfold oppositeLimitConeDiagram
      rw [hopc, SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const]
    rw [hapex]
    exact (isFinal_iff_isInitial_op x).1 hx
  have hfc := hf.isLimitDiagram_postcomp hfin hc
  rw [isLimitDiagram_iff_isColimitDiagram_opposite] at hfc
  have hi := (isColimitDiagram_iff_isInitial_of_isInitial hInit _).1 hfc
  have hopcf : SSet.opFunctor.map (c ≫ f) = SSet.const (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x)) := by
    rw [SSet.const_comp]
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hapex' : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}).op (Δ[0] : SSet.{u}) ≫
      oppositeLimitConeDiagram (c ≫ f)) = SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x) := by
    unfold oppositeLimitConeDiagram
    rw [hopcf, SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const]
  rw [hapex'] at hi
  exact (isFinal_iff_isInitial_op _).2 hi

/-- For each `k : ℕ`, the step-function diagram `n ↦ (* if k < n else ∅)` in `SSet.{u}`,
realized cleanly as the constant simplicial set on `ULift (PLift (k < n))`. -/
private def stepDiagram (k : ℕ) : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := (discreteKan (ULift.{u} (PLift (k < n.down)))).obj
  map {_m _n} h :=
    { app _ := ↾fun x ↦ ULift.up (PLift.up (lt_of_lt_of_le x.down.down h.down.down))
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem stepDiagram_kan (k : ℕ) (n : ULift.{u} ℕ) :
    ((stepDiagram.{u} k).obj n).KanComplex :=
  (discreteKan (ULift.{u} (PLift (k < n.down)))).property

/-- The colimit cocone on `stepDiagram k` with apex `onePointSpace`. -/
private def stepCocone (k : ℕ) : Cocone (stepDiagram.{u} k) where
  pt := onePointSpace.{u}.obj
  ι :=
    { app n :=
        { app _ := ↾fun _ ↦ PUnit.unit
          naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
      naturality _ _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl }

private def isColimit_stepCocone (k : ℕ) : IsColimit (stepCocone.{u} k) where
  desc s :=
    { app d := ↾fun _ ↦ (s.ι.app ⟨k + 1⟩).app d
        (ULift.up (PLift.up (Nat.lt_succ_self k)) : ((stepDiagram.{u} k).obj ⟨k + 1⟩).obj d)
      naturality {d e} θ := ConcreteCategory.hom_ext _ _ fun _ ↦
        congrArg (fun φ : ((stepDiagram.{u} k).obj ⟨k + 1⟩).obj d ⟶ s.pt.obj e ↦
            φ (ULift.up (PLift.up (Nat.lt_succ_self k))))
          ((s.ι.app ⟨k + 1⟩).naturality θ) }
  fac s n := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    have hkn : k < n.down := x.down.down
    have hw := congrArg (fun φ : (stepDiagram.{u} k).obj ⟨k + 1⟩ ⟶ s.pt ↦
        φ.app d (ULift.up (PLift.up (Nat.lt_succ_self k))))
      (s.w (homOfLE (show (⟨k + 1⟩ : ULift.{u} ℕ) ≤ n from hkn)))
    exact hw.symm
  uniq s m hm := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro u
    have h1 := congrArg (fun φ : (stepDiagram.{u} k).obj ⟨k + 1⟩ ⟶ s.pt ↦
        φ.app d (ULift.up (PLift.up (Nat.lt_succ_self k))))
      (hm ⟨k + 1⟩)
    exact (congrArg (m.app d) (show u = PUnit.unit from rfl)).trans h1

/-- The `spaces`-valued colimit cocone `stepSpacesCocone k` for coordinate `k`. -/
private def stepSpacesCocone (k : ℕ) :
    simplicialRightCone (UL.obj (nerve (ULift.{u} ℕ))) ⟶ spaces.{u} :=
  strictKanCoconeNerve (stepCocone.{u} k) (stepDiagram_kan k) onePointSpace.{u}.property

private theorem isColimitDiagram_stepSpacesCocone (k : ℕ) :
    IsColimitDiagram (stepSpacesCocone.{u} k) := by
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric (stepCocone.{u} k)
    (stepDiagram_kan k) onePointSpace.{u}.property ?_
  have : IsIso (Limits.colimit.desc (stepDiagram.{u} k) (stepCocone.{u} k)) := by
    have hEq : Limits.colimit.desc (stepDiagram.{u} k) (stepCocone.{u} k) =
        (colimit.isoColimitCocone ⟨stepCocone.{u} k, isColimit_stepCocone k⟩).hom := rfl
    rw [hEq]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The step-function colimit cocone in `tailSliceTopos 0 = ∏_{k ≥ 0} 𝒮`: at stage `n`,
coordinate `k` is `*` for `k < n` and `∅` for `k ≥ n`; its colimit is the terminal object `*`. -/
private def tailStepCocone :
    simplicialRightCone (UL.obj (nerve (ULift.{u} ℕ))) ⟶ tailSliceTopos.{u} 0 :=
  Pi.lift fun i : TailIdx.{u} 0 ↦ stepSpacesCocone.{u} i.down.down.val

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_tailStepCocone : IsColimitDiagram tailStepCocone.{u} :=
  (isColimitDiagram_pi_iff tailStepCocone).2 fun i ↦ by
    have hcomp : tailStepCocone.{u} ≫ Pi.π (fun _ : TailIdx.{u} 0 ↦ spaces.{u}) i =
        stepSpacesCocone.{u} i.down.down.val := by
      rw [tailStepCocone, Pi.lift_comp_π]
    rw [hcomp]
    exact isColimitDiagram_stepSpacesCocone i.down.down.val

set_option backward.isDefEq.respectTransparency false in
private theorem stepSpacesCocone_apex (k : ℕ) :
    colimitConeApex (stepSpacesCocone.{u} k) = spaces.ofKan onePointSpace.{u} := by
  unfold colimitConeApex stepSpacesCocone strictKanCoconeNerve
  have h1 : UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) ≫
      (liftedOrdinaryRightConeIso (ULift.{u} ℕ)).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) := by
    rw [liftedOrdinaryRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      ← Functor.map_comp, nervePoint_eq_const]
    have h2 : SSet.const (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)) :
        OrdinaryRightCone (ULift.{u} ℕ))) ≫ (OrdinaryRightCone.nerveIso (ULift.{u} ℕ)).hom =
        simplicialRightConePoint.app (nerve (ULift.{u} ℕ)) :=
      OrdinaryRightCone.nerveIso_hom_apex (ULift.{u} ℕ)
    rw [h2, uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
    have h3 : UL.map (simplicialJoinInr (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})) ≫
        (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
        simplicialJoinInr (UL.obj (nerve (ULift.{u} ℕ))) (UL.obj (Δ[0] : SSet.{u})) :=
      uliftJoinIso_inr _ _
    rw [show UL.map (simplicialRightConePoint.app (nerve (ULift.{u} ℕ))) ≫
        (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
        simplicialJoinInr (UL.obj (nerve (ULift.{u} ℕ))) (UL.obj (Δ[0] : SSet.{u})) from h3]
    exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
  have h2 : simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      (liftedOrdinaryRightConeIso (ULift.{u} ℕ)).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h3 : SSet.yonedaEquiv ((simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      (liftedOrdinaryRightConeIso (ULift.{u} ℕ)).inv) ≫
      strictKanDiagramNerve (coconeExtendToRightCone (stepCocone.{u} k))
        (coconeExtendToRightCone_kanComplex (stepCocone.{u} k) (stepDiagram_kan k)
          onePointSpace.{u}.property)) = spaces.ofKan onePointSpace.{u} := by
    rw [h2, Category.assoc]
    exact spaces.vertexEquiv.injective rfl
  rw [← Category.assoc]
  exact h3

set_option backward.isDefEq.respectTransparency false in
private theorem stepSpacesCocone_baseVertex_isInitial (k n : ℕ) (hkn : ¬ k < n) :
    IsInitial spaces.{u}
      ((simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
        stepSpacesCocone.{u} k).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩))) := by
  let K0 : KanCat.{u} := ⟨(stepDiagram.{u} k).obj ⟨n⟩, stepDiagram_kan k ⟨n⟩⟩
  have hv : (simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      stepSpacesCocone.{u} k).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩)) =
      spaces.ofKan K0 := by
    rw [stepSpacesCocone, strictKanCoconeNerve_base]
    exact spaces.vertexEquiv.injective rfl
  rw [hv]
  let f : emptyKan.{u} ⟶ K0 := ObjectProperty.homMk
    { app _ := ↾fun x ↦ x.elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ x.elim }
  let g : K0 ⟶ emptyKan.{u} := ObjectProperty.homMk
    { app _ := ↾fun x ↦ (hkn x.down.down).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ (hkn x.down.down).elim }
  have hfg : f ≫ g = 𝟙 emptyKan.{u} :=
    ObjectProperty.hom_ext _ (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.elim)
  have hgf : g ≫ f = 𝟙 K0 :=
    ObjectProperty.hom_ext _ (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (hkn x.down.down).elim)
  have hIso : HomotopyCategory.mk emptySpaceVertex.{u} ≅ HomotopyCategory.mk (spaces.ofKan K0) :=
    { hom := HomotopyCategory.homMk (spacesEdgeOfHom f)
      inv := HomotopyCategory.homMk (spacesEdgeOfHom g)
      hom_inv_id := by rw [← homMk_spacesEdgeOfHom_comp, hfg, homMk_spacesEdgeOfHom_id]
      inv_hom_id := by rw [← homMk_spacesEdgeOfHom_comp, hgf, homMk_spacesEdgeOfHom_id] }
  exact isInitial_of_nonempty_iso isInitial_emptySpaceVertex hIso

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_colimitConeApex_tailStepCocone :
    IsFinal (tailSliceTopos.{u} 0) (colimitConeApex tailStepCocone.{u}) := by
  refine (isFinal_pi_iff _).2 fun i ↦ ?_
  have h : (Pi.π (fun _ : TailIdx.{u} 0 ↦ spaces.{u}) i).app (op ⦋0⦌)
      (colimitConeApex tailStepCocone.{u}) = spaces.ofKan onePointSpace.{u} := by
    have h1 : colimitConeApex (tailStepCocone.{u} ≫ Pi.π _ i) =
        (Pi.π (fun _ : TailIdx.{u} 0 ↦ spaces.{u}) i).app (op ⦋0⦌)
          (colimitConeApex tailStepCocone.{u}) := by
      unfold colimitConeApex
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [← h1]
    have h2 : tailStepCocone.{u} ≫ Pi.π (fun _ : TailIdx.{u} 0 ↦ spaces.{u}) i =
        stepSpacesCocone.{u} i.down.down.val := by
      rw [tailStepCocone, Pi.lift_comp_π]
    rw [h2]
    exact stepSpacesCocone_apex i.down.down.val
  rw [h]
  exact isFinal_onePointSpace

set_option backward.isDefEq.respectTransparency false in
private theorem tailSliceInv_tailStepCocone_baseVertex_isInitial (n : ℕ) :
    IsInitial (tailSliceTopos.{u} n)
      ((tailSliceInv.{u} (Nat.zero_le n)).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
          tailStepCocone.{u}).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩)))) := by
  refine (isInitial_pi_iff _).2 fun j ↦ ?_
  have hcomp : (simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      tailStepCocone.{u}) ≫ tailSliceInv.{u} (Nat.zero_le n) ≫
        Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) j =
      simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
        stepSpacesCocone.{u} j.down.down.val := by
    rw [tailSliceInv, Pi.lift_comp_π, Category.assoc, tailStepCocone, Pi.lift_comp_π]
    rfl
  have hLHS : (Pi.π (fun _ : TailIdx.{u} n ↦ spaces.{u}) j).app (op ⦋0⦌)
      ((tailSliceInv.{u} (Nat.zero_le n)).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
          tailStepCocone.{u}).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩)))) =
      (simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
        stepSpacesCocone.{u} j.down.down.val).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩)) :=
    congrArg (fun φ : UL.obj (nerve (ULift.{u} ℕ)) ⟶ spaces.{u} ↦
      φ.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm ⟨n⟩))) hcomp
  rw [hLHS]
  exact stepSpacesCocone_baseVertex_isInitial j.down.down.val n (not_lt.mpr j.down.down.property)

set_option backward.isDefEq.respectTransparency false in
private theorem mono_simplicialJoinInr_local (L Y : SSet.{u}) :
    Mono (LeanFormalizations.Quasicategories.simplicialJoinInr L Y) := by
  have hMonoInit : Mono (initial.to L) :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 fun a _ _ ↦
      (((initialIsInitial (C := SSet.{u})).isInitialObj (SSet.evaluation.obj d)).to
        PEmpty.{u + 1} a).elim
  have h1 : Mono (simplicialJoinBifunctor.map (initial.to L ×ₘ 𝟙 Y)) :=
    simplicialJoin_map_mono (initial.to L) (𝟙 Y)
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  have hnat := simplicialJoinInr_naturality (initial.to L) (𝟙 Y)
  rw [Category.id_comp] at hnat
  rw [show LeanFormalizations.Quasicategories.simplicialJoinInr L Y = simplicialJoinInr L Y from rfl,
    ← hnat]
  exact ⟨fun {Z} g₁ g₂ hg ↦ (cancel_mono (simplicialJoinInr (⊥_ SSet.{u}) Y)).1
    (h1.right_cancellation _ _ (by simpa only [Category.assoc] using hg))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extending any diagram `K ⟶ X` landing in initial objects of `X` to a cocone whose apex is
also initial in `X` (using contractibility of the full subcategory of strongly final vertices in
`X.op`). -/
private theorem exists_cocone_of_allInitial {K X : SSet.{u}} [X.Quasicategory]
    (p : K ⟶ X) {iX : X _⦋0⦌} (hiX : IsInitial X iX)
    (hp : ∀ k : K _⦋0⦌, IsInitial X (p.app (op ⦋0⦌) k)) :
    ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsInitial X (colimitConeApex c) := by
  have : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let S : SSet.{u} := (fullSubcategory X.op (stronglyFinal X.op) : SSet.{u})
  have hTriv : trivialKanFibrations (terminal.from S) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨HomotopyCategory.mk (SSet.opObjEquiv.symm iX),
        (stronglyFinal_iff_isFinal _).2 ((isInitial_iff_isFinal_op iX).1 hiX)⟩).2
  let pS : K.op ⟶ S :=
    { app d := ↾fun x ↦
        ⟨(SSet.opFunctor.map p).app d x, (mem_fullSubcategory_obj _ _).2 fun v ↦ by
          refine (stronglyFinal_iff_isFinal _).2 ?_
          obtain ⟨k, hk⟩ := SSet.opObjEquiv.symm.surjective (K.op.map v.op x)
          have hmem : X.op.map v.op ((SSet.opFunctor.map p).app d x) =
              SSet.opObjEquiv.symm (p.app (op ⦋0⦌) k) := by
            have hnat : (SSet.opFunctor.map p).app (op ⦋0⦌) (K.op.map v.op x) =
                X.op.map v.op ((SSet.opFunctor.map p).app d x) :=
              ConcreteCategory.congr_hom ((SSet.opFunctor.map p).naturality v.op) x
            rw [← hk] at hnat
            exact hnat.symm
          rw [hmem]
          exact (isInitial_iff_isFinal_op _).1 (hp k)⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
        (ConcreteCategory.congr_hom ((SSet.opFunctor.map p).naturality _) _) }
  have hpS : pS ≫ (fullSubcategory X.op (stronglyFinal X.op)).ι = SSet.opFunctor.map p := rfl
  let j : K.op ⟶ LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.op :=
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K.op
  have hj : Mono j := mono_simplicialJoinInr_local (Δ[0] : SSet.{u}) K.op
  have hsq : CommSq pS j (terminal.from S)
      (terminal.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.op)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  obtain ⟨⟨l⟩⟩ := (hTriv j hj).sq_hasLift hsq
  let qOp : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ X.op :=
    l.l ≫ (fullSubcategory X.op (stronglyFinal X.op)).ι
  let c : simplicialRightCone K ⟶ X :=
    SSet.opEquivalence.{u}.functor.preimage
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ qOp)
  have hcOp : SSet.opFunctor.map c =
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ qOp :=
    SSet.opEquivalence.{u}.functor.map_preimage _
  have hbaseOp : SSet.opFunctor.map (simplicialRightConeDiagram.app K ≫ c) =
      SSet.opFunctor.map p := by
    rw [Functor.map_comp, hcOp, ← Category.assoc]
    change SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})) ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ qOp = _
    rw [← Category.assoc, LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌]
    change (j ≫ l.l) ≫ (fullSubcategory X.op (stronglyFinal X.op)).ι = _
    rw [l.fac_left, hpS]
  have hApexInit : IsInitial X (colimitConeApex c) := by
    rw [isInitial_iff_isFinal_op]
    let v0 : (simplicialRightCone K).op _⦋0⦌ :=
      (SSet.opFunctor.map (simplicialRightConePoint.app K)).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
    let vOp : (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.op) _⦋0⦌ :=
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom.app (op ⦋0⦌) v0
    have hEqV : SSet.opObjEquiv.symm (colimitConeApex c) = qOp.app (op ⦋0⦌) vOp := by
      have h1 : (SSet.opFunctor.map c).app (op ⦋0⦌) v0 = qOp.app (op ⦋0⦌) vOp :=
        ConcreteCategory.congr_hom (congr_app hcOp (op ⦋0⦌)) v0
      have hcol : colimitConeApex c =
          c.app (op ⦋0⦌) ((simplicialRightConePoint.app K).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) := by
        unfold colimitConeApex
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (c.app (op ⦋0⦌))
          (congrArg ((simplicialRightConePoint.app K).app (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))))
      rw [hcol]
      exact h1
    rw [hEqV]
    have hmem := (l.l.app (op ⦋0⦌) vOp).property
    have h0 := (mem_fullSubcategory_obj _ _).1 hmem (𝟙 ⦋0⦌)
    have h0' : IsFinal X.op (X.op.map (𝟙 (op ⦋0⦌)) (qOp.app (op ⦋0⦌) vOp)) :=
      (stronglyFinal_iff_isFinal _).1 h0
    rwa [X.op.map_id] at h0'
  exact ⟨c, SSet.opEquivalence.{u}.functor.map_injective hbaseOp, hApexInit⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Tail-tower collapse to `Δ[0]`.**
Any ∞-topos `X` admitting a homotopy-compatible cone of geometric morphisms
`π n : X ⟶ tailSliceTopos n = ∏_{k ≥ n} 𝒮` along the cofiltered tail tower `{k ≥ n}` is
categorically equivalent to the trivial ∞-topos `Δ[0]`. (Here `∏_{k ≥ n} 𝒮` stands for
`𝒮_{/Tail n}`; identifying `Δ[0]` with `𝒮_{/X̂_tail}` additionally requires the equivalence
`𝒮_{/Tail n} ≃ ∏_{k ≥ n} 𝒮` with transition functors, cofinality of the tail tower in the diagram
classified by `tailGermSpaces`, and the limit property, which remain open.) -/
theorem isCategoricalEquivalence_toPoint_of_tailSliceCone
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (π : ∀ n : ℕ, GeometricMorphism.{u, u + 1} X (tailSliceTopos.{u} n))
    (hcompat : ∀ n : ℕ,
      AreHomotopic ((tailSliceTransition.{u} (Nat.zero_le n)).inverseImage ≫ (π n).inverseImage)
        (π 0).inverseImage) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) := by
  have : X.Quasicategory := hX.quasicategory_carrier
  let K : SSet.{u + 1} := UL.obj (nerve (ULift.{u} ℕ))
  let cX : simplicialRightCone K ⟶ X := tailStepCocone.{u} ≫ (π 0).inverseImage
  have hcX : IsColimitDiagram cX := (π 0).adjunction.isColimitDiagram_comp _ isColimitDiagram_tailStepCocone
  let t : X _⦋0⦌ := colimitConeApex cX
  have ht : IsFinal X t := by
    have ht0 : t = (π 0).inverseImage.app (op ⦋0⦌) (colimitConeApex tailStepCocone.{u}) := by
      dsimp only [t, cX, colimitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [ht0]
    exact isFinal_map_of_isLeftExact (π 0).leftExact isFinal_colimitConeApex_tailStepCocone
  let iX : X _⦋0⦌ := (π 0).inverseImage.app (op ⦋0⦌) (tailSliceInitialVertex.{u} 0)
  have hiX : IsInitial X iX :=
    isInitial_map_of_isLeftAdjoint (π 0).adjunction (isInitial_tailSliceInitialVertex 0)
  let pX : K ⟶ X := simplicialRightConeDiagram.app K ≫ cX
  have hpX : ∀ k : K _⦋0⦌, IsInitial X (pX.app (op ⦋0⦌) k) := by
    intro k
    let n : ULift.{u} ℕ := nerveEquiv k.down
    have hk : k = ULift.up (nerveEquiv.symm n) := by
      apply ULift.ext; exact (nerveEquiv.symm_apply_apply k.down).symm
    rw [hk]
    let v_n : (tailSliceTopos.{u} 0) _⦋0⦌ :=
      (simplicialRightConeDiagram.app K ≫ tailStepCocone.{u}).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm n))
    have hpv : pX.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
        (π 0).inverseImage.app (op ⦋0⦌) v_n := rfl
    rw [hpv]
    have hInitN : IsInitial X (((tailSliceTransition.{u} (Nat.zero_le n.down)).inverseImage ≫
        (π n.down).inverseImage).app (op ⦋0⦌) v_n) := by
      change IsInitial X ((π n.down).inverseImage.app (op ⦋0⦌)
        ((tailSliceInv.{u} (Nat.zero_le n.down)).app (op ⦋0⦌) v_n))
      exact isInitial_map_of_isLeftAdjoint (π n.down).adjunction
        (tailSliceInv_tailStepCocone_baseVertex_isInitial n.down)
    obtain ⟨eFun⟩ := hcompat n.down
    have hEqF := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv
      (tailSliceTopos.{u} 0) X ((tailSliceTransition.{u} (Nat.zero_le n.down)).inverseImage ≫
        (π n.down).inverseImage)
    have hEqG := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv
      (tailSliceTopos.{u} 0) X (π 0).inverseImage
    let ev := mapHomotopyCategory (evalAtVertex v_n X)
    let eEval := ev.mapIso eFun
    have hSrc : (evalAtVertex v_n X).app (op ⦋0⦌)
        ((functorSimplicialSetVertexEquiv (tailSliceTopos.{u} 0) X).symm
          ((tailSliceTransition.{u} (Nat.zero_le n.down)).inverseImage ≫
            (π n.down).inverseImage)) =
        ((tailSliceTransition.{u} (Nat.zero_le n.down)).inverseImage ≫
          (π n.down).inverseImage).app (op ⦋0⦌) v_n := by
      rw [hEqF]; exact evalAtVertex_app_functionSpaceVertexEquiv _ _
    have hTgt : (evalAtVertex v_n X).app (op ⦋0⦌)
        ((functorSimplicialSetVertexEquiv (tailSliceTopos.{u} 0) X).symm (π 0).inverseImage) =
        (π 0).inverseImage.app (op ⦋0⦌) v_n := by
      rw [hEqG]; exact evalAtVertex_app_functionSpaceVertexEquiv _ _
    let eObj : HomotopyCategory.mk (((tailSliceTransition.{u} (Nat.zero_le n.down)).inverseImage ≫
        (π n.down).inverseImage).app (op ⦋0⦌) v_n) ≅
        HomotopyCategory.mk ((π 0).inverseImage.app (op ⦋0⦌) v_n) :=
      eqToIso (congrArg HomotopyCategory.mk hSrc.symm) ≪≫ eEval ≪≫
        eqToIso (congrArg HomotopyCategory.mk hTgt)
    exact isInitial_of_nonempty_iso hInitN eObj
  obtain ⟨cInit, hcInitBase, hiInit⟩ := exists_cocone_of_allInitial pX hiX hpX
  have hInitU : IsInitial (simplicialUndercategory pX)
      ((simplicialUndercategoryVertexEquiv pX).symm ⟨cX, rfl⟩) :=
    (isInfinityColimit_iff_isColimitDiagram pX _).2 (by
      rwa [Equiv.apply_symm_apply])
  obtain ⟨eU, heU_src, heU_tgt⟩ :=
    IsInitial.exists_hom hInitU ((simplicialUndercategoryVertexEquiv pX).symm ⟨cInit, hcInitBase⟩)
  have hProjV : ∀ (q : { f : simplicialRightCone K ⟶ X // simplicialRightConeDiagram.app K ≫ f = pX }),
      (simplicialUndercategoryProjection pX).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv pX).symm q) = colimitConeApex q.val := fun q ↦ by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  let e : Edge t (colimitConeApex cInit) :=
    Edge.mk ((simplicialUndercategoryProjection pX).app (op ⦋1⦌) eU)
      (by
        have h1 : (simplicialUndercategoryProjection pX).app (op ⦋0⦌)
            ((simplicialUndercategory pX).δ 1 eU) =
            X.δ 1 ((simplicialUndercategoryProjection pX).app (op ⦋1⦌) eU) :=
          ConcreteCategory.congr_hom ((simplicialUndercategoryProjection pX).naturality
            (SimplexCategory.δ (n := 0) 1).op) eU
        rw [← h1, heU_src, hProjV ⟨cX, rfl⟩])
      (by
        have h0 : (simplicialUndercategoryProjection pX).app (op ⦋0⦌)
            ((simplicialUndercategory pX).δ 0 eU) =
            X.δ 0 ((simplicialUndercategoryProjection pX).app (op ⦋1⦌) eU) :=
          ConcreteCategory.congr_hom ((simplicialUndercategoryProjection pX).naturality
            (SimplexCategory.δ (n := 0) 0).op) eU
        rw [← h0, heU_tgt, hProjV ⟨cInit, hcInitBase⟩])
  have hDim : HasHomotopyDimensionLE X t ⊥ := (hasHomotopyDimensionLE_bot_iff ht).2 fun x ↦ by
    obtain ⟨f, hf_src, hf_tgt⟩ := IsInitial.exists_hom hiInit x
    exact ⟨e.comp (Edge.mk f hf_src hf_tgt)⟩
  have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦ by
    have hE : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
      ⟨fun a ↦ (((initialIsInitial (C := SSet.{u + 1})).isInitialObj (SSet.evaluation.obj d)).to
        PEmpty.{u + 2} a).elim⟩
    exact ⟨PEmpty.{u + 1}, ⟨⟨fun a ↦ (hE.false a).elim, fun b ↦ b.elim,
      fun a ↦ (hE.false a).elim, fun b ↦ b.elim⟩⟩⟩
  exact (hasHomotopyDimensionLE_bot_iff_isCategoricalEquivalence
    (hX.hasSmallUniversalColimits (⊥_ SSet.{u + 1})) hiX ht).1 hDim

/-- The shape of the trivial ∞-topos `Δ[0]` is literally the constant functor at `*`. -/
theorem shapeFunctor_trivialTopos_eq :
    shapeFunctor trivialToposTerminalMorphism.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u}) :=
  SSet.comp_const _ _

set_option backward.isDefEq.respectTransparency false in
/-- The shape of `Δ[0]` is a Pro-space (left exact and `ℵ₀`-continuous). -/
theorem isProSpace_shapeFunctor_trivialTopos :
    IsProSpace (shapeFunctor trivialToposTerminalMorphism.{u}) := by
  refine ⟨isLeftExact_shapeFunctor trivialToposTerminalMorphism.{u}, Cardinal.aleph0.{u}, ?_⟩
  rw [shapeFunctor_trivialTopos_eq]
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ d ↦ exists_colimitDiagram_spaces d, fun {K} _ hK c _ ↦ ?_⟩
  rw [SSet.comp_const]
  exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible
    (spaces.ofKan onePointSpace.{u})

/-- Any geometric morphism `q : X ⟶ 𝒮` out of an ∞-topos equivalent to `Δ[0]` sends every space
`y` to a final (in particular nonempty) space. -/
theorem nonempty_shapeFunctor_of_isCategoricalEquivalence_toPoint
    {X : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hTriv : SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X))
    (y : spaces.{u} _⦋0⦌) :
    Nonempty ((spaces.vertexEquiv ((shapeFunctor q).app (op ⦋0⦌) y)).obj _⦋0⦌) := by
  have : X.Quasicategory := q.sourceTopos.quasicategory_carrier
  have : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}).Quasicategory :=
    quasicategory_pi_of_factors fun i ↦ i.elim
  have hFinPt : IsFinal (Δ[0] : SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
    let v0 : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}) _⦋0⦌ :=
      emptyProductIsoPoint.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hv0 : IsFinal (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}) v0 :=
      (isFinal_pi_iff v0).2 fun i ↦ i.elim
    have hEq : emptyProductIsoPoint.hom.app (op ⦋0⦌) v0 = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    have hIso : SimplicialMap.IsCategoricalEquivalence emptyProductIsoPoint.hom := .of_isIso _
    exact hEq ▸ (isFinal_iff_of_isCategoricalEquivalence hIso v0).2 hv0
  have hFinX : IsFinal X (q.inverseImage.app (op ⦋0⦌) y) := by
    refine (isFinal_iff_of_isCategoricalEquivalence hTriv _).1 ?_
    have h0 : (stdSimplex.isTerminalObj₀.from X).app (op ⦋0⦌) (q.inverseImage.app (op ⦋0⦌) y) =
        stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    rw [h0]
    exact hFinPt
  have hFinS : IsFinal spaces.{u} ((shapeFunctor q).app (op ⦋0⦌) y) :=
    isFinal_map_of_isRightAdjoint q.adjunction hFinX
  obtain ⟨e, hsrc, htgt⟩ := IsFinal.exists_hom hFinS (spaces.ofKan onePointSpace.{u})
  let f := spacesHom (Edge.mk e hsrc htgt)
  exact ⟨f.hom.app (op ⦋0⦌) PUnit.unit⟩

/-! ### Section 7: HTT Warning 7.1.6.16 main theorems and representable positive contrast -/

/-- The constant-at-`*` enriched endofunctor of `KanCat.{u}`. -/
private def constOnePointEnriched : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj _ := onePointSpace.{u}
  map _ _ :=
    curry (A := onePointSpace.{u}.obj)
      { app _ := ↾fun _ ↦ PUnit.unit
        naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  map_id _ := by
    apply uncurry_injective (A := onePointSpace.{u}.obj)
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp _ _ _ := by
    apply uncurry_injective (A := onePointSpace.{u}.obj)
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialNerve_constOnePointEnriched :
    SimplicialNerve.map constOnePointEnriched.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u}) := by
  ext d c
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  apply uncurry_injective (A := onePointSpace.{u}.obj)
  apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The enriched arrow diagram `tailGermEnriched ⟹ constOnePointEnriched` on `ULift (Fin 2)`. -/
private def tailCounitDiagram : KanEnrichedDiagram (ULift.{u} (Fin 2)) where
  obj p :=
    match p.down with
    | 0 => tailGermEnriched
    | 1 => constOnePointEnriched
  nat {p q} f X :=
    match p, q, f with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 _
    | ⟨0⟩, ⟨1⟩, _ => ObjectProperty.homMk
        { app _ := ↾fun _ ↦ PUnit.unit
          naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
    | ⟨1⟩, ⟨0⟩, f => (by have hle : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd hle (by decide))
    | ⟨1⟩, ⟨1⟩, _ => 𝟙 _
  nat_id p X := by
    obtain ⟨p⟩ := p
    fin_cases p <;> rfl
  nat_comp {p q r} f g X := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; obtain ⟨r⟩ := r
    fin_cases p <;> fin_cases q <;> fin_cases r
    · exact (Category.comp_id _).symm
    · exact ObjectProperty.hom_ext _ (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact ObjectProperty.hom_ext _ (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact (Category.comp_id _).symm
  natural {p q} f X Y := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    fin_cases p <;> fin_cases q
    · simp
    · apply uncurry_injective (A := (tailGermKan X).obj)
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · simp

/-- The morphism `Sh(Δ[0]) ⟶ X̂_tail` in `Pro(𝒮) ⊆ Fun(𝒮, 𝒮)ᵒᵖ` out of the shape of `Δ[0]`
(represented by the unique natural transformation `X̂_tail ⟶ const(*)` in `Fun(𝒮, 𝒮)`). Note that
this constructs the single morphism out of `Sh(Δ[0])` rather than the general counit
`Sh(𝒮_{/X̂}) ⟶ X̂` for arbitrary Pro-spaces `X̂`. -/
def tailShapeCounit :
    ProSpaceMorphism (shapeFunctor trivialToposTerminalMorphism.{u}) tailGermSpaces.{u} :=
  let arr : (UL.obj (nerve (ULift.{u} (Fin 2)))) _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ (homOfLE (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1)))
  let s : ((ihom spaces.{u}).obj spaces.{u}) _⦋1⦌ :=
    tailCounitDiagram.toFunctorSpace.app (op ⦋1⦌) arr
  Edge.mk s
    (by
      have h0 : ((ihom spaces.{u}).obj spaces.{u}).δ 1 s =
          tailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)
            ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 arr) :=
        (SSet.δ_naturality_apply tailCounitDiagram.toFunctorSpace 1 arr).symm
      have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 arr =
          ULift.up (nerveEquiv.symm (⟨0⟩ : ULift.{u} (Fin 2))) :=
        congrArg ULift.up (ComposableArrows.ext₀ rfl)
      have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (KanEnrichedDiagram.toFunctorSpace_vertex tailCounitDiagram ⟨0⟩)
      rw [Equiv.apply_symm_apply] at hv
      exact h0.trans ((congrArg (tailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)) hδ).trans hv))
    (by
      have h1 : ((ihom spaces.{u}).obj spaces.{u}).δ 0 s =
          tailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)
            ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 arr) :=
        (SSet.δ_naturality_apply tailCounitDiagram.toFunctorSpace 0 arr).symm
      have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 arr =
          ULift.up (nerveEquiv.symm (⟨1⟩ : ULift.{u} (Fin 2))) :=
        congrArg ULift.up (ComposableArrows.ext₀ rfl)
      have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (KanEnrichedDiagram.toFunctorSpace_vertex tailCounitDiagram ⟨1⟩)
      rw [Equiv.apply_symm_apply] at hv
      have hTgt : SimplicialNerve.map (tailCounitDiagram.obj ⟨1⟩) =
          shapeFunctor trivialToposTerminalMorphism.{u} := by
        change SimplicialNerve.map constOnePointEnriched.{u} = _
        rw [simplicialNerve_constOnePointEnriched, shapeFunctor_trivialTopos_eq]
      exact h1.trans ((congrArg (tailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)) hδ).trans
        (hv.trans (congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u}) hTgt))))

/-- **Tail-cone shape non-equivalence for `X̂_tail`.**
For ANY ∞-topos `X` admitting a homotopy-compatible cone of geometric morphisms
`X ⟶ tailSliceTopos n = ∏_{k ≥ n} 𝒮` and ANY geometric morphism `q : X ⟶ 𝒮`, the shape `Sh(X)` is
NOT equivalent to `X̂_tail` in `Pro(𝒮)`. -/
theorem not_isEquivProSpace_shape_tailGermSpaces_of_tailSliceCone
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (π : ∀ n : ℕ, GeometricMorphism.{u, u + 1} X (tailSliceTopos.{u} n))
    (hcompat : ∀ n : ℕ,
      AreHomotopic ((tailSliceTransition.{u} (Nat.zero_le n)).inverseImage ≫ (π n).inverseImage)
        (π 0).inverseImage)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    ¬ IsEquivProSpace (shapeFunctor q) tailGermSpaces.{u} :=
  not_isEquivProSpace_of_nonempty_isEmpty (y := emptySpaceVertex)
    (nonempty_shapeFunctor_of_isCategoricalEquivalence_toPoint q
      (isCategoricalEquivalence_toPoint_of_tailSliceCone hX π hcompat) emptySpaceVertex)
    tailGermSpaces_empty_isEmpty

/-- The morphism `tailShapeCounit : Sh(Δ[0]) ⟶ X̂_tail` in `Pro(𝒮)` is NOT an equivalence. -/
theorem not_isEquivalence_tailShapeCounit : ¬ tailShapeCounit.{u}.IsEquivalence := by
  intro hEq
  exact not_isEquivProSpace_shape_tailGermSpaces_of_tailSliceCone
    isInfinityTopos_trivialTopos trivialToposTailCone
    (fun n ↦ (trivialToposTailCone_compat (Nat.zero_le n)) ▸ .refl _)
    trivialToposTerminalMorphism
    (isEquivProSpace_of_proSpaceMorphism_isEquivalence hEq)

/-- Existential witness packaged from `tailGermProSpace`, `Δ[0]`, and `tailShapeCounit`.
Note: the bare existential type does **not** formalize HTT Warning 7.1.6.16, because it does not
relate `X` to `Xhat` (e.g., an unrelated pair such as `Xhat = powerProSpace PUnit` and `X = Δ[0]`
would satisfy the same type once `X` is unrelated, and `Sh(Δ[0])` maps to every functor). For the
actual tail-tower collapse and non-equivalence of `tailShapeCounit`, see
`isCategoricalEquivalence_toPoint_of_tailSliceCone`,
`not_isEquivProSpace_shape_tailGermSpaces_of_tailSliceCone`, and
`not_isEquivalence_tailShapeCounit`. -/
theorem exists_proSpace_shape_not_equiv :
    ∃ (Xhat : ProSpace.{u}) (X : SSet.{u + 1}) (q : GeometricMorphism.{u, u + 1} X spaces.{u}),
      IsProSpace (shapeFunctor q) ∧
      Nonempty (ProSpaceMorphism (shapeFunctor q) Xhat.functor) ∧
      ¬ IsEquivProSpace (shapeFunctor q) Xhat.functor :=
  ⟨tailGermProSpace, Δ[0], trivialToposTerminalMorphism,
    isProSpace_shapeFunctor_trivialTopos, ⟨tailShapeCounit⟩,
    not_isEquivProSpace_shape_tailGermSpaces_of_tailSliceCone
      isInfinityTopos_trivialTopos trivialToposTailCone
      (fun n ↦ (trivialToposTailCone_compat (Nat.zero_le n)) ▸ .refl _)
      trivialToposTerminalMorphism⟩

/-! #### Positive contrast: representable discrete Pro-spaces `powerSpaces A` -/

/-- The product ∞-topos `∏_{a : A} 𝒮` for a `u`-small type `A`, standing for the discrete slice
∞-topos `𝒮_{/A}` (the equivalence `𝒮_{/A} ≃ ∏_A 𝒮` is not formalized here). -/
abbrev discreteSliceTopos (A : Type u) : SSet.{u + 1} :=
  ∏ᶜ fun _ : ULift.{u + 1} A ↦ spaces.{u}

private instance small_uliftType (A : Type u) : Small.{u} (ULift.{u + 1} A) :=
  ⟨A, ⟨Equiv.ulift⟩⟩

/-- `discreteSliceTopos A` is an ∞-topos for every `u`-small type `A`. -/
theorem isInfinityTopos_discreteSliceTopos (A : Type u) :
    IsInfinityTopos.{u, u + 1} (discreteSliceTopos A) :=
  isInfinityTopos_pi fun _ ↦ isInfinityTopos_spaces

instance quasicategory_discreteSliceTopos (A : Type u) :
    (discreteSliceTopos A).Quasicategory :=
  (isInfinityTopos_discreteSliceTopos A).quasicategory_carrier

/-- The constant-family diagonal functor `Δ_A : 𝒮 ⟶ ∏_{a : A} 𝒮`. -/
@[expose] def diagSpaces (A : Type u) : spaces.{u} ⟶ discreteSliceTopos A :=
  Pi.lift fun _ ↦ 𝟙 spaces.{u}

theorem isLeftExact_diagSpaces (A : Type u) : IsLeftExact (diagSpaces A) := by
  refine (isLeftExact_pi_iff (fun _ ↦ inferInstance) admitsFiniteColimits_op_spaces _).2 fun _ ↦ ?_
  rw [diagSpaces, Pi.lift_comp_π]
  exact isLeftExact_of_isCategoricalEquivalence (.of_isIso (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_diagSpaces (A : Type u) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 1} (diagSpaces A) := by
  intro K _ c hc
  refine (isColimitDiagram_pi_iff _).2 fun i ↦ ?_
  have hcomp : (c ≫ diagSpaces A) ≫ Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) i = c := by
    rw [Category.assoc, diagSpaces, Pi.lift_comp_π, Category.comp_id]
  rw [hcomp]
  exact hc

/-- The right adjoint `∏_A : ∏_{a : A} 𝒮 ⟶ 𝒮` to `diagSpaces A`, supplied by the ∞-topos
adjoint functor theorem. -/
def prodSpaces (A : Type u) : discreteSliceTopos A ⟶ spaces.{u} :=
  (isInfinityTopos_spaces.exists_rightAdjoint (isInfinityTopos_discreteSliceTopos A)
    (preservesSmallColimits_diagSpaces A)).choose

theorem isQuasicategoryLeftAdjoint_diagSpaces_prodSpaces (A : Type u) :
    IsQuasicategoryLeftAdjoint (diagSpaces A) (prodSpaces A) :=
  (isInfinityTopos_spaces.exists_rightAdjoint (isInfinityTopos_discreteSliceTopos A)
    (preservesSmallColimits_diagSpaces A)).choose_spec

/-- The canonical geometric morphism `𝒮_{/A} ⟶ 𝒮` for a `u`-small discrete space `A`. -/
@[expose] def representableSliceTerminalMorphism (A : Type u) :
    GeometricMorphism.{u, u + 1} (discreteSliceTopos A) spaces.{u} where
  sourceTopos := isInfinityTopos_discreteSliceTopos A
  targetTopos := isInfinityTopos_spaces
  pushforward := prodSpaces A
  inverseImage := diagSpaces A
  adjunction := isQuasicategoryLeftAdjoint_diagSpaces_prodSpaces A
  leftExact := isLeftExact_diagSpaces A

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate projection enriched arrow `powerEnriched A ⟹ id` on `ULift (Fin 2)`. -/
private def powerEvalDiagram (A : Type u) (a : A) : KanEnrichedDiagram (ULift.{u} (Fin 2)) where
  obj p :=
    match p.down with
    | 0 => powerEnriched A
    | 1 => EnrichedFunctor.id SSet.{u} KanCat.{u}
  nat {p q} f X :=
    match p, q, f with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 _
    | ⟨0⟩, ⟨1⟩, _ => ObjectProperty.homMk (powerEval A X.obj a)
    | ⟨1⟩, ⟨0⟩, f => (by have hle : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd hle (by decide))
    | ⟨1⟩, ⟨1⟩, _ => 𝟙 _
  nat_id p X := by
    obtain ⟨p⟩ := p
    fin_cases p <;> rfl
  nat_comp {p q r} f g X := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; obtain ⟨r⟩ := r
    fin_cases p <;> fin_cases q <;> fin_cases r
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact (Category.id_comp _).symm
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact (Category.comp_id _).symm
  natural {p q} f X Y := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    fin_cases p <;> fin_cases q
    · simp
    · exact powerEval_enrichedNatural A a X Y
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · simp

set_option backward.isDefEq.respectTransparency false in
/-- Two maps `f g : Z ⟶ Y` in `KanCat.{u}` joined by an edge in `ihom Z Y` represent the same
morphism in `spaces.HomotopyCategory`. -/
private theorem homMk_spacesEdgeOfHom_eq_of_edge {Z Y : KanCat.{u}} {f g : Z ⟶ Y}
    (w : (Z ⟶[SSet.{u}] Y) _⦋1⦌)
    (h₁ : (Z ⟶[SSet.{u}] Y).δ 1 w = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
    (h₀ : (Z ⟶[SSet.{u}] Y).δ 0 w = (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit) :
    HomotopyCategory.homMk (spacesEdgeOfHom f) = HomotopyCategory.homMk (spacesEdgeOfHom g) := by
  have : Y.obj.KanComplex := Y.property
  let P : KanCat.{u} := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  have hevEq : HomotopyCategory.homMk (spacesEdgeOfHom (ev 0)) =
      HomotopyCategory.homMk (spacesEdgeOfHom (ev 1)) := by
    let c : Y ⟶ P := ObjectProperty.homMk (SimplicialMappingPath.constantPath Y.obj)
    have hc (i : Fin 2) : c ≫ ev i = 𝟙 Y :=
      ObjectProperty.hom_ext _ (SimplicialMappingPath.constantPath_endpoint Y.obj i)
    have h0 := homMk_spacesEdgeOfHom_comp c (ev 0)
    have h1 := homMk_spacesEdgeOfHom_comp c (ev 1)
    rw [hc, homMk_spacesEdgeOfHom_id] at h0 h1
    have := isIso_homMk_spacesEdgeOfHom (ev 0)
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (LeanFormalizations.Quasicategories.rlp_monomorphisms_sourceEndpoint Y.obj))
    have hc' : HomotopyCategory.homMk (spacesEdgeOfHom c) =
        inv (HomotopyCategory.homMk (spacesEdgeOfHom (ev 0))) :=
      (cancel_mono (HomotopyCategory.homMk (spacesEdgeOfHom (ev 0)))).1
        (h0.symm.trans (IsIso.inv_hom_id _).symm)
    rw [← Category.comp_id (HomotopyCategory.homMk (spacesEdgeOfHom (ev 0))), h1, hc',
      IsIso.hom_inv_id_assoc]
  let H : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj :=
    uncurry (A := Z.obj) (SSet.yonedaEquiv.symm w)
  let γ : Z ⟶ P := ObjectProperty.homMk
    (curry (A := (Δ[1] : SSet.{u})) ((β_ (Δ[1] : SSet.{u}) Z.obj).hom ≫ H))
  have hγ (i : Fin 2) (u : Z ⟶ Y)
      (hu : (Z ⟶[SSet.{u}] Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op w =
        (eHomEquiv SSet.{u} u).app (op ⦋0⦌) PUnit.unit) :
      γ ≫ ev i = u := by
    apply ObjectProperty.hom_ext
    change curry _ ≫ arrowEndpoint Y.obj i = u.hom
    rw [curry_arrowEndpoint, LeanFormalizations.Quasicategories.leftCylinderEndpoint,
      ← Category.assoc]
    have hcomp : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z.obj) ≫
        (β_ (Δ[1] : SSet.{u}) Z.obj).hom ≫ H =
        (ρ_ Z.obj).inv ≫ (Z.obj ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ SSet.yonedaEquiv.symm w)) ≫
          (ihom.ev Z.obj).app Y.obj := by
      dsimp only [H]
      rw [← Category.assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    rw [Category.assoc, hcomp]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (𝟙_ SSet.{u}) ⟶ Δ[1]) ≫
        SSet.yonedaEquiv.symm w = eHomEquiv SSet.{u} u := by
      have hTerm : Limits.IsTerminal (𝟙_ SSet.{u}) :=
        IsTerminal.ofUniqueHom (fun X ↦ toUnit X) fun X f ↦ toUnit_unique f _
      let e0 : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) := hTerm.uniqueUpToIso stdSimplex.isTerminalObj₀
      apply (cancel_epi e0.inv).1
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hConst : e0.inv ≫ (SSet.const (stdSimplex.obj₀Equiv.symm i) : (𝟙_ SSet.{u}) ⟶ Δ[1]) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.comp_const, SSet.yonedaEquiv_const]
        rfl
      rw [hConst, SSet.yonedaEquiv_map]
      have hw : (SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
          (Z ⟶[SSet.{u}] Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op w := rfl
      rw [hw, hu, SSet.yonedaEquiv_comp]
      rfl
    rw [hpt]
    change (ρ_ Z.obj).inv ≫ uncurry (A := Z.obj) (eHomEquiv SSet.{u} u) = u.hom
    have heu : uncurry (A := Z.obj) (eHomEquiv SSet.{u} u) = (ρ_ Z.obj).hom ≫ u.hom :=
      uncurry_curry (A := Z.obj) ((ρ_ Z.obj).hom ≫ u.hom)
    rw [heu, Iso.inv_hom_id_assoc]
  have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (n := 0) 1 := by
    ext x; fin_cases x; rfl
  have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (n := 0) 0 := by
    ext x; fin_cases x; rfl
  have h0' : γ ≫ ev 0 = f := hγ 0 f (hδ1.symm ▸ h₁)
  have h1' : γ ≫ ev 1 = g := hγ 1 g (hδ0.symm ▸ h₀)
  rw [← h0', ← h1', homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp, hevEq]

set_option backward.isDefEq.respectTransparency false in
/-- Product universal property of `powerSpaces A` in `spaces.HomotopyCategory`: morphisms into
`powerKan A Y` are in bijection with `A`-indexed families of morphisms into `Y`. -/
private theorem bijective_powerEval_homotopyCategory (A : Type u) (Z Y : KanCat.{u}) :
    Function.Bijective
      (fun φ : HomotopyCategory.mk (spaces.ofKan Z) ⟶ HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) ↦
        fun a : A ↦ φ ≫ HomotopyCategory.homMk (spacesEdgeOfHom
          (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a)))) := by
  constructor
  · intro φ₁ φ₂ h
    obtain ⟨e₁, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ₁
    obtain ⟨e₂, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ₂
    let f₁ : Z ⟶ powerKan A Y := spacesHom e₁
    let f₂ : Z ⟶ powerKan A Y := spacesHom e₂
    have he₁ : e₁ = spacesEdgeOfHom f₁ := (spacesEdgeOfHom_spacesHom e₁).symm
    have he₂ : e₂ = spacesEdgeOfHom f₂ := (spacesEdgeOfHom_spacesHom e₂).symm
    rw [he₁, he₂] at h ⊢
    have hEdge (a : A) : ∃ w : (Z ⟶[SSet.{u}] Y) _⦋1⦌,
        (Z ⟶[SSet.{u}] Y).δ 1 w =
          (eHomEquiv SSet.{u} (f₁ ≫ ObjectProperty.homMk (powerEval A Y.obj a))).app (op ⦋0⦌) PUnit.unit ∧
        (Z ⟶[SSet.{u}] Y).δ 0 w =
          (eHomEquiv SSet.{u} (f₂ ≫ ObjectProperty.homMk (powerEval A Y.obj a))).app (op ⦋0⦌) PUnit.unit := by
      have ha : HomotopyCategory.homMk (spacesEdgeOfHom (f₁ ≫ ObjectProperty.homMk (powerEval A Y.obj a))) =
          HomotopyCategory.homMk (spacesEdgeOfHom (f₂ ≫ ObjectProperty.homMk (powerEval A Y.obj a))) := by
        rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]
        exact congrFun h a
      have ha' : HomotopyCategory.homMk (spacesEdgeOfHom (f₂ ≫ ObjectProperty.homMk (powerEval A Y.obj a))) ≫
          HomotopyCategory.homMk (Edge.id (spaces.ofKan Y)) =
          HomotopyCategory.homMk (spacesEdgeOfHom (f₁ ≫ ObjectProperty.homMk (powerEval A Y.obj a))) := by
        rw [HomotopyCategory.homMk_id, Category.comp_id, ha]
      obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq ha'
      obtain ⟨w, hw₁, hw₀⟩ := exists_edge_spacesHom_comp t
      refine ⟨w, ?_, ?_⟩
      · simpa only [spaces.vertexEquiv_ofKan, spacesHom_spacesEdgeOfHom] using hw₁
      · simpa only [spaces.vertexEquiv_ofKan, spacesHom_spacesEdgeOfHom, spacesHom_id,
          Category.comp_id] using hw₀
    choose w hw₁ hw₀ using hEdge
    let H : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ powerSSet A Y.obj :=
      powerLift fun a ↦ uncurry (A := Z.obj) (SSet.yonedaEquiv.symm (w a))
    let W : (Z ⟶[SSet.{u}] powerKan A Y) _⦋1⦌ :=
      SSet.yonedaEquiv (curry (A := Z.obj) H)
    have hFace (i : Fin 2) (f : Z ⟶ powerKan A Y)
        (hf : ∀ a : A, (Z ⟶[SSet.{u}] Y).δ i (w a) =
          (eHomEquiv SSet.{u} (f ≫ ObjectProperty.homMk (powerEval A Y.obj a))).app (op ⦋0⦌) PUnit.unit) :
        (Z ⟶[SSet.{u}] powerKan A Y).δ i W =
          (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit := by
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective (A := Z.obj)
      apply power_hom_ext
      intro a
      have hW : SSet.yonedaEquiv.symm ((Z ⟶[SSet.{u}] powerKan A Y).δ i W) =
          SSet.stdSimplex.δ i ≫ curry (A := Z.obj) H := by
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      rw [hW, uncurry_natural_left, Category.assoc, uncurry_curry, powerLift_eval,
        ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm]
      change uncurry (SSet.yonedaEquiv.symm ((Z ⟶[SSet.{u}] Y).δ i (w a))) = _
      rw [hf a]
      have hEqU : ∀ {W' : KanCat.{u}} (u : Z ⟶ W'),
          let v : ((ihom Z.obj).obj W'.obj) _⦋0⦌ := (eHomEquiv SSet.{u} u).app (op ⦋0⦌) PUnit.unit
          uncurry (A := Z.obj) (SSet.yonedaEquiv.symm v) =
            fst Z.obj (Δ[0] : SSet.{u}) ≫ u.hom := fun {W'} u ↦ by
        intro v
        have hTerm : Limits.IsTerminal (𝟙_ SSet.{u}) :=
          IsTerminal.ofUniqueHom (fun X ↦ toUnit X) fun X m ↦ toUnit_unique m _
        let e0 : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) := stdSimplex.isTerminalObj₀.uniqueUpToIso hTerm
        have h1 : SSet.yonedaEquiv.symm v = e0.hom ≫ eHomEquiv SSet.{u} u := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          rfl
        rw [h1, uncurry_natural_left]
        have heu : uncurry (A := Z.obj) (eHomEquiv SSet.{u} u) = (ρ_ Z.obj).hom ≫ u.hom :=
          uncurry_curry (A := Z.obj) ((ρ_ Z.obj).hom ≫ u.hom)
        rw [heu, ← Category.assoc]
        congr 1
      let v1 : ((ihom Z.obj).obj Y.obj) _⦋0⦌ :=
        (eHomEquiv SSet.{u} (f ≫ ObjectProperty.homMk (powerEval A Y.obj a))).app (op ⦋0⦌) PUnit.unit
      let v2 : ((ihom Z.obj).obj (powerKan A Y).obj) _⦋0⦌ :=
        (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit
      change uncurry (A := Z.obj) (SSet.yonedaEquiv.symm v1) =
        uncurry (A := Z.obj) (SSet.yonedaEquiv.symm v2) ≫ powerEval A Y.obj a
      rw [hEqU (f ≫ ObjectProperty.homMk (powerEval A Y.obj a)), hEqU f, Category.assoc]
      rfl
    exact homMk_spacesEdgeOfHom_eq_of_edge W (hFace 1 f₁ hw₁) (hFace 0 f₂ hw₀)
  · intro ψ
    choose e he using fun a ↦
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (ψ a)
    let f : Z ⟶ powerKan A Y := ObjectProperty.homMk (powerLift fun a ↦ (spacesHom (e a)).hom)
    refine ⟨HomotopyCategory.homMk (spacesEdgeOfHom f), funext fun a ↦ ?_⟩
    dsimp only
    have hcomp : f ≫ ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a) =
        spacesHom (e a) :=
      ObjectProperty.hom_ext _ (powerLift_eval _ a)
    rw [← homMk_spacesEdgeOfHom_comp, hcomp, spacesEdgeOfHom_spacesHom, he a]

set_option backward.isDefEq.respectTransparency false in
/-- Product universal property of `HomotopyCategory` on a product of quasicategories: morphisms
into `∏ᶜ C` are in bijection with families of morphisms into the factors `C i`. -/
private theorem bijective_pi_homotopyCategory {ι : Type (u + 1)} {C : ι → SSet.{u + 1}}
    (hC : ∀ i, (C i).Quasicategory) (x y : (∏ᶜ C) _⦋0⦌) :
    have : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors hC
    Function.Bijective
      (fun g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
        fun i : ι ↦ (mapHomotopyCategory (Pi.π C i)).map g) := by
  have : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors hC
  constructor
  · intro g₁ g₂ h
    obtain ⟨e₁', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g₁
    obtain ⟨e₂', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g₂
    let e₁ : Edge x y := Edge.mk e₁'.edge e₁'.src_eq e₁'.tgt_eq
    let e₂ : Edge x y := Edge.mk e₂'.edge e₂'.src_eq e₂'.tgt_eq
    change HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂
    have hTri (i : ι) : ∃ t : Edge.CompStruct (e₁.map (Pi.π C i))
        (Edge.id ((Pi.π C i).app (op ⦋0⦌) y)) (e₂.map (Pi.π C i)), True := by
      have hi : HomotopyCategory.homMk (e₁.map (Pi.π C i)) ≫
          HomotopyCategory.homMk (Edge.id ((Pi.π C i).app (op ⦋0⦌) y)) =
          HomotopyCategory.homMk (e₂.map (Pi.π C i)) := by
        rw [HomotopyCategory.homMk_id, Category.comp_id]
        exact congrFun h i
      obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hi
      exact ⟨t, trivial⟩
    choose t _ using hTri
    let σ : (∏ᶜ C) _⦋2⦌ := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (t i).simplex)
    have hd (k : Fin 3) (f : (Δ[1] : SSet.{u + 1}) ⟶ ∏ᶜ C)
        (hf : ∀ i, (C i).δ k (t i).simplex = SSet.yonedaEquiv (f ≫ Pi.π C i)) :
        (∏ᶜ C).δ k σ = SSet.yonedaEquiv f := by
      apply SSet.yonedaEquiv.symm.injective
      apply Pi.hom_ext
      intro i
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        Pi.lift_comp_π, stdSimplex.δ_comp_yonedaEquiv_symm, hf i, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    have hComp : Edge.CompStruct e₁ (Edge.id y) e₂ :=
      Edge.CompStruct.mk σ
        (by
          rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e₁.edge]
          refine hd 2 _ fun i ↦ ?_
          rw [(t i).d₂, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
        (by
          rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (Edge.id y).edge]
          refine hd 0 _ fun i ↦ ?_
          rw [(t i).d₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact (SSet.σ_naturality_apply (Pi.π C i) 0 y).symm)
        (by
          rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e₂.edge]
          refine hd 1 _ fun i ↦ ?_
          rw [(t i).d₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
    have hEq := HomotopyCategory.homMk_comp_homMk hComp
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at hEq
  · intro ψ
    choose e he using fun i ↦
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (ψ i)
    let ePi_s : (∏ᶜ C) _⦋1⦌ := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
    have hEnd (k : Fin 2) (v : (∏ᶜ C) _⦋0⦌)
        (hv : ∀ i, (C i).δ k (e i).edge = (Pi.π C i).app (op ⦋0⦌) v) :
        (∏ᶜ C).δ k ePi_s = v := by
      apply SSet.yonedaEquiv.symm.injective
      apply Pi.hom_ext
      intro i
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        Pi.lift_comp_π, stdSimplex.δ_comp_yonedaEquiv_symm, hv i, ← SSet.yonedaEquiv_symm_comp]
    let ePi : Edge x y := Edge.mk ePi_s
      (hEnd 1 x fun i ↦ (e i).src_eq) (hEnd 0 y fun i ↦ (e i).tgt_eq)
    refine ⟨HomotopyCategory.homMk ePi, funext fun i ↦ ?_⟩
    have hproj : ePi.map (Pi.π C i) = e i := by
      apply Edge.ext
      change (Pi.π C i).app (op ⦋1⦌) ePi_s = (e i).edge
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ePi_s, ← SSet.yonedaEquiv_comp]
      dsimp only [ePi_s]
      rw [Equiv.symm_apply_apply, Pi.lift_comp_π, Equiv.apply_symm_apply]
    change HomotopyCategory.homMk (ePi.map (Pi.π C i)) = ψ i
    rw [hproj, he i]

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_slice_eq_functionSpaceVertexEquiv_symm {D : SSet.{u + 1}}
    (α : (Δ[0] : SSet.{u + 1}) ⟶ (ihom spaces.{u}).obj D) :
    lift (𝟙 spaces.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      uncurry (A := spaces.{u}) α =
    (functionSpaceVertexEquiv spaces.{u} D).symm (SSet.yonedaEquiv α) := by
  apply (functionSpaceVertexEquiv spaces.{u} D).injective
  rw [Equiv.apply_symm_apply]
  let e := (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u + 1})).uniqueUpToIso
    stdSimplex.isTerminalObj₀
  have hLift : lift (𝟙 spaces.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      (ρ_ spaces.{u}).inv ≫ (spaces.{u} ◁ e.hom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hLift, Category.assoc, ← uncurry_natural_left]
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curry']
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, curry_uncurry, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

private abbrev fin2Arrow : (UL.obj (nerve (ULift.{u} (Fin 2)))) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁
    (homOfLE (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1)))

private def powerEvalSimplex (A : Type u) (a : A) : ((ihom spaces.{u}).obj spaces.{u}) _⦋1⦌ :=
  (powerEvalDiagram A a).toFunctorSpace.app (op ⦋1⦌) fin2Arrow

private def representableEvalMap (A : Type u) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom spaces.{u}).obj (discreteSliceTopos A) :=
  curry (A := spaces.{u}) (Pi.lift fun a : ULift.{u + 1} A ↦
    uncurry (A := spaces.{u}) (SSet.yonedaEquiv.symm (powerEvalSimplex A a.down)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation edge `powerSpaces A ≫ diagSpaces A ⟶ diagSpaces A` in `Fun(𝒮, ∏_A 𝒮)`. -/
private def representableEvalEdge (A : Type u) :
    Edge (((ihom spaces.{u}).map (diagSpaces A)).app (op ⦋0⦌)
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)))
      ((functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)) (diagSpaces A)) :=
  let e_a (a : A) : Edge ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A))
      ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (𝟙 spaces.{u})) :=
    Edge.mk (powerEvalSimplex A a)
      (by
        have h0 : ((ihom spaces.{u}).obj spaces.{u}).δ 1 (powerEvalSimplex A a) =
            (powerEvalDiagram A a).toFunctorSpace.app (op ⦋0⦌)
              ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 fin2Arrow) :=
          (SSet.δ_naturality_apply (powerEvalDiagram A a).toFunctorSpace 1 fin2Arrow).symm
        have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 fin2Arrow =
            ULift.up (nerveEquiv.symm (⟨0⟩ : ULift.{u} (Fin 2))) :=
          congrArg ULift.up (ComposableArrows.ext₀ rfl)
        have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
          (KanEnrichedDiagram.toFunctorSpace_vertex (powerEvalDiagram A a) ⟨0⟩)
        rw [Equiv.apply_symm_apply] at hv
        exact h0.trans ((congrArg ((powerEvalDiagram A a).toFunctorSpace.app (op ⦋0⦌)) hδ).trans hv))
      (by
        have h1 : ((ihom spaces.{u}).obj spaces.{u}).δ 0 (powerEvalSimplex A a) =
            (powerEvalDiagram A a).toFunctorSpace.app (op ⦋0⦌)
              ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 fin2Arrow) :=
          (SSet.δ_naturality_apply (powerEvalDiagram A a).toFunctorSpace 0 fin2Arrow).symm
        have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 fin2Arrow =
            ULift.up (nerveEquiv.symm (⟨1⟩ : ULift.{u} (Fin 2))) :=
          congrArg ULift.up (ComposableArrows.ext₀ rfl)
        have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
          (KanEnrichedDiagram.toFunctorSpace_vertex (powerEvalDiagram A a) ⟨1⟩)
        rw [Equiv.apply_symm_apply] at hv
        have hId : SimplicialNerve.map (EnrichedFunctor.id SSet.{u} KanCat.{u}) = 𝟙 spaces.{u} := by
          ext d c
          exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ by
            rw [eqToHom_refl, Category.comp_id]; rfl
        exact h1.trans ((congrArg ((powerEvalDiagram A a).toFunctorSpace.app (op ⦋0⦌)) hδ).trans
          (hv.trans (congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u}) hId))))
  have hψFace (k : Fin 2) (f : spaces.{u} ⟶ discreteSliceTopos A)
      (hf : ∀ a : ULift.{u + 1} A,
        ((ihom spaces.{u}).obj spaces.{u}).δ k (powerEvalSimplex A a.down) =
          (functionSpaceVertexEquiv spaces.{u} spaces.{u}) (f ≫ Pi.π _ a)) :
      ((ihom spaces.{u}).obj (discreteSliceTopos A)).δ k (SSet.yonedaEquiv (representableEvalMap A)) =
        (functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)) f := by
    apply (functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Pi.hom_ext
    intro a
    have hδ : SSet.yonedaEquiv.symm (((ihom spaces.{u}).obj (discreteSliceTopos A)).δ k
        (SSet.yonedaEquiv (representableEvalMap A))) = SSet.stdSimplex.δ k ≫ representableEvalMap A := by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    have h1 := uncurry_slice_eq_functionSpaceVertexEquiv_symm (SSet.stdSimplex.δ k ≫ representableEvalMap A)
    rw [← hδ, Equiv.apply_symm_apply] at h1
    have h1' : (functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)).symm
        (((ihom spaces.{u}).obj (discreteSliceTopos A)).δ k (SSet.yonedaEquiv (representableEvalMap A))) ≫ Pi.π _ a =
        lift (𝟙 spaces.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          uncurry (SSet.stdSimplex.δ k ≫ representableEvalMap A) ≫ Pi.π _ a := by
      rw [← Category.assoc]
      exact congrArg (· ≫ Pi.π _ a) h1.symm
    rw [h1', uncurry_natural_left, Category.assoc, representableEvalMap, uncurry_curry,
      Pi.lift_comp_π, ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, hf a]
    have h2 := uncurry_slice_eq_functionSpaceVertexEquiv_symm
      (SSet.yonedaEquiv.symm ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (f ≫ Pi.π _ a)))
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h2
  Edge.mk (SSet.yonedaEquiv (representableEvalMap A))
    (by
      rw [SSet.functionSpaceVertexEquiv_post]
      refine hψFace 1 (powerSpaces A ≫ diagSpaces A) fun a ↦ ?_
      rw [Category.assoc, diagSpaces, Pi.lift_comp_π, Category.comp_id]
      exact (e_a a.down).src_eq)
    (by
      refine hψFace 0 (diagSpaces A) fun a ↦ ?_
      rw [diagSpaces, Pi.lift_comp_π]
      exact (e_a a.down).tgt_eq)

set_option backward.isDefEq.respectTransparency false in
private theorem representableEvalEdge_proj_eval (A : Type u) (Y : KanCat.{u}) (a : A) :
    (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)).app (op ⦋1⦌)
      ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌)
        (representableEvalEdge A).edge) =
    (spacesEdgeOfHom (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a))).edge := by
  have hEdgeEq : (representableEvalEdge A).edge = SSet.yonedaEquiv (representableEvalMap A) := rfl
  have h1 : (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)).app (op ⦋1⦌)
      ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌)
        (representableEvalEdge A).edge) =
      (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋1⦌) (powerEvalSimplex A a) := by
    have hcomp : representableEvalMap A ≫
        (ihom spaces.{u}).map (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)) =
        SSet.yonedaEquiv.symm (powerEvalSimplex A a) := by
      apply uncurry_injective (A := spaces.{u})
      rw [uncurry_natural_right, representableEvalMap, uncurry_curry, Pi.lift_comp_π]
    have h2 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋1⦌)
        (((ihom spaces.{u}).map (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).app (op ⦋1⦌)
          (representableEvalEdge A).edge) =
        (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)).app (op ⦋1⦌)
          ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌)
            (representableEvalEdge A).edge) :=
      ConcreteCategory.congr_hom
        (congr_app (ihom_map_comp_evalAtVertex (spaces.ofKan Y)
          (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))) (op ⦋1⦌))
        (representableEvalEdge A).edge
    have h3 : ((ihom spaces.{u}).map (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).app (op ⦋1⦌)
        (representableEvalEdge A).edge = powerEvalSimplex A a := by
      rw [hEdgeEq]
      have h4 := congrArg SSet.yonedaEquiv hcomp
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
      exact h4
    exact h2.symm.trans (congrArg ((evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋1⦌)) h3)
  rw [h1]
  have h2 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋1⦌) (powerEvalSimplex A a) =
      (strictKanDiagramNerve ((powerEvalDiagram A a).evalFunctor Y)
        ((powerEvalDiagram A a).evalFunctor_kan Y)).app (op ⦋1⦌) fin2Arrow :=
    congrArg (fun φ : UL.obj (nerve (ULift.{u} (Fin 2))) ⟶ spaces.{u} ↦ φ.app (op ⦋1⦌) fin2Arrow)
      (KanEnrichedDiagram.toFunctorSpace_evalAtVertex (powerEvalDiagram A a) Y)
  have hLHS : (strictKanDiagramNerve ((powerEvalDiagram A a).evalFunctor Y)
      ((powerEvalDiagram A a).evalFunctor_kan Y)).app (op ⦋1⦌) fin2Arrow =
      ordinaryChainSimplex (fin2Arrow.down ⋙
        strictKanDiagram ((powerEvalDiagram A a).evalFunctor Y)
          ((powerEvalDiagram A a).evalFunctor_kan Y)) := rfl
  have hRHS : (spacesEdgeOfHom
      (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a))).edge =
      ordinaryChainSimplex (ComposableArrows.mk₁
        (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a))) := rfl
  rw [h2, hLHS, hRHS]
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ by
    obtain ⟨⟨i⟩⟩ := i; fin_cases i <;> rfl) fun i j ↦ ?_
  obtain ⟨⟨i⟩⟩ := i; obtain ⟨⟨j⟩⟩ := j
  fin_cases i <;> fin_cases j
  · rw [eqToHom_refl, Category.comp_id,
      ordinaryChainSimplex_map _ _ _ (le_refl _), ordinaryChainSimplex_map _ _ _ (le_refl _)]
    rfl
  · rw [eqToHom_refl, Category.comp_id,
      ordinaryChainSimplex_map _ _ _ (Fin.zero_le 1), ordinaryChainSimplex_map _ _ _ (Fin.zero_le 1)]
    rfl
  · rw [eqToHom_refl, Category.comp_id]
    exact KanEnrichedDiagram.eq_of_map_to_downwardHom (by decide) (𝟙 _) _ _
  · rw [eqToHom_refl, Category.comp_id,
      ordinaryChainSimplex_map _ _ _ (le_refl _), ordinaryChainSimplex_map _ _ _ (le_refl _)]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_adj_representableEvalEdge (A : Type u) (Y : KanCat.{u})
    (adj : mapHomotopyCategory (diagSpaces A) ⊣ mapHomotopyCategory (prodSpaces A)) :
    let ψEdgeY : Edge ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan (powerKan A Y)))
        ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) :=
      Edge.mk ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌)
          (representableEvalEdge A).edge)
        (((representableEvalEdge A).map (evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A))).src_eq.trans
          (by
            rw [SSet.functionSpaceVertexEquiv_post, evalAtVertex_app_functionSpaceVertexEquiv]
            change (diagSpaces A).app (op ⦋0⦌) ((powerSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) = _
            rw [powerSpaces_vertex A Y]))
        (((representableEvalEdge A).map (evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A))).tgt_eq.trans
          (evalAtVertex_app_functionSpaceVertexEquiv (diagSpaces A) (spaces.ofKan Y)))
    IsIso (adj.homEquiv (HomotopyCategory.mk (spaces.ofKan (powerKan A Y)))
      (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))
      (HomotopyCategory.homMk ψEdgeY)) := by
  intro ψEdgeY
  let φY' := adj.homEquiv (HomotopyCategory.mk (spaces.ofKan (powerKan A Y)))
    (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))
    (HomotopyCategory.homMk ψEdgeY)
  have hDiagPi0 (X : KanCat.{u}) (a : ULift.{u + 1} A) :
      (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a).app (op ⦋0⦌)
        ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan X)) = spaces.ofKan X :=
    ConcreteCategory.congr_hom
      (congr_app (Pi.lift_comp_π (fun _ : ULift.{u + 1} A ↦ 𝟙 spaces.{u}) a) (op ⦋0⦌))
      (spaces.ofKan X)
  have hDiagPi (X : KanCat.{u}) (a : ULift.{u + 1} A) :
      (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a)).obj
        (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan X))) =
      HomotopyCategory.mk (spaces.ofKan X) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk (hDiagPi0 X a))
  have hBij (Z : KanCat.{u}) :
      Function.Bijective (fun g : HomotopyCategory.mk (spaces.ofKan Z) ⟶
        HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) ↦ g ≫ φY') := by
    let step1 := (adj.homEquiv (HomotopyCategory.mk (spaces.ofKan Z))
      (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))).symm
    let step2 (h : HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Z)) ⟶
        HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))
        (a : ULift.{u + 1} A) :
        HomotopyCategory.mk (spaces.ofKan Z) ⟶ HomotopyCategory.mk (spaces.ofKan Y) :=
      eqToHom (hDiagPi Z a).symm ≫
        (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a)).map h ≫
        eqToHom (hDiagPi Y a)
    have hStep2Bij : Function.Bijective step2 := by
      have hb := bijective_pi_homotopyCategory (C := fun _ : ULift.{u + 1} A ↦ spaces.{u})
        (fun _ ↦ inferInstance) ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Z))
        ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))
      constructor
      · intro h₁ h₂ hh
        apply hb.1
        funext a
        have hfa := congrFun hh a
        dsimp only [step2] at hfa
        have hfa' : (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a)).map h₁ ≫
            eqToHom (hDiagPi Y a) =
            (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a)).map h₂ ≫
              eqToHom (hDiagPi Y a) :=
          (cancel_epi (eqToHom (hDiagPi Z a).symm)).1 hfa
        exact (cancel_mono (eqToHom (hDiagPi Y a))).1 hfa'
      · intro ψ
        obtain ⟨h, hh⟩ := hb.2 fun a ↦ eqToHom (hDiagPi Z a) ≫ ψ a ≫ eqToHom (hDiagPi Y a).symm
        refine ⟨h, funext fun a ↦ ?_⟩
        dsimp only [step2]
        have hha : (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) a)).map h =
            eqToHom (hDiagPi Z a) ≫ ψ a ≫ eqToHom (hDiagPi Y a).symm := congrFun hh a
        rw [hha]
        simp
    have hCompEq : (fun g : HomotopyCategory.mk (spaces.ofKan Z) ⟶
          HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) ↦
          fun a : A ↦ step2 (step1 (g ≫ φY')) (ULift.up a)) =
        (fun g ↦ fun a : A ↦ g ≫ HomotopyCategory.homMk (spacesEdgeOfHom
          (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a)))) := by
      funext g a
      dsimp only [step1, step2, φY']
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Functor.map_comp]
      have hCast : ∀ {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
          eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ HomotopyCategory.homMk e₁ ≫
            eqToHom (congrArg HomotopyCategory.mk hy) = HomotopyCategory.homMk e₂ := by
        intro x₁ x₂ y₁ y₂ hx hy e₁ e₂ he; subst hx hy; cases Edge.ext he; simp
      have hLeft : eqToHom (hDiagPi Z (ULift.up a)).symm ≫
          (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
            ((mapHomotopyCategory (diagSpaces A)).map g) ≫
          eqToHom (hDiagPi (powerKan A Y) (ULift.up a)) = g := by
        obtain ⟨e0, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
        let e : Edge (spaces.ofKan Z) (spaces.ofKan (powerKan A Y)) :=
          Edge.mk e0.edge e0.src_eq e0.tgt_eq
        have hEdge : ((e.map (diagSpaces A)).map
            (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).edge = e.edge :=
          ConcreteCategory.congr_hom
            (congr_app (Pi.lift_comp_π (fun _ : ULift.{u + 1} A ↦ 𝟙 spaces.{u}) (ULift.up a)) (op ⦋1⦌))
            e.edge
        exact hCast (hDiagPi0 Z (ULift.up a)) (hDiagPi0 (powerKan A Y) (ULift.up a))
          ((e.map (diagSpaces A)).map (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)))
          e hEdge
      have hRight : eqToHom (hDiagPi (powerKan A Y) (ULift.up a)).symm ≫
          (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
            (HomotopyCategory.homMk ψEdgeY) ≫
          eqToHom (hDiagPi Y (ULift.up a)) =
          HomotopyCategory.homMk (spacesEdgeOfHom
            (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a))) :=
        hCast (hDiagPi0 (powerKan A Y) (ULift.up a)) (hDiagPi0 Y (ULift.up a))
          (ψEdgeY.map (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a)))
          (spacesEdgeOfHom (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a)))
          (representableEvalEdge_proj_eval A Y a)
      calc eqToHom (hDiagPi Z (ULift.up a)).symm ≫
            ((mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
              ((mapHomotopyCategory (diagSpaces A)).map g) ≫
            (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
              (HomotopyCategory.homMk ψEdgeY)) ≫ eqToHom (hDiagPi Y (ULift.up a))
          = (eqToHom (hDiagPi Z (ULift.up a)).symm ≫
              (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
                ((mapHomotopyCategory (diagSpaces A)).map g) ≫
              eqToHom (hDiagPi (powerKan A Y) (ULift.up a))) ≫
            (eqToHom (hDiagPi (powerKan A Y) (ULift.up a)).symm ≫
              (mapHomotopyCategory (Pi.π (fun _ : ULift.{u + 1} A ↦ spaces.{u}) (ULift.up a))).map
                (HomotopyCategory.homMk ψEdgeY) ≫
              eqToHom (hDiagPi Y (ULift.up a))) := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = g ≫ HomotopyCategory.homMk (spacesEdgeOfHom
              (ObjectProperty.homMk (X := powerKan A Y) (Y := Y) (powerEval A Y.obj a))) := by
            rw [hLeft, hRight]
    have hOuterBij : Function.Bijective (fun h ↦ fun a : A ↦ step2 (step1 h) (ULift.up a)) := by
      have hULBij : Function.Bijective (fun (f : ULift.{u + 1} A → (HomotopyCategory.mk (spaces.ofKan Z) ⟶
          HomotopyCategory.mk (spaces.ofKan Y))) ↦ fun a : A ↦ f (ULift.up a)) :=
        ⟨fun f₁ f₂ h ↦ funext fun ⟨a⟩ ↦ congrFun h a, fun g ↦ ⟨fun ⟨a⟩ ↦ g a, rfl⟩⟩
      exact hULBij.comp (hStep2Bij.comp step1.bijective)
    have hFullBij : Function.Bijective
        (fun g : HomotopyCategory.mk (spaces.ofKan Z) ⟶
            HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) ↦
          fun a : A ↦ step2 (step1 (g ≫ φY')) (ULift.up a)) := by
      rw [hCompEq]
      exact bijective_powerEval_homotopyCategory A Z Y
    exact (Function.Bijective.of_comp_iff' hOuterBij (fun g ↦ g ≫ φY')).1 hFullBij
  let Z₀ : KanCat.{u} :=
    spaces.vertexEquiv ((prodSpaces A).app (op ⦋0⦌) ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))
  have hZ₀ : HomotopyCategory.mk (spaces.ofKan Z₀) =
      (mapHomotopyCategory (prodSpaces A)).obj
        (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))) :=
    (congrArg HomotopyCategory.mk (spaces.ofKan_vertexEquiv _)).trans
      (SSet.mapHomotopyCategory_obj_mk (prodSpaces A) _).symm
  obtain ⟨inv0, hinv0⟩ := (hBij Z₀).2 (eqToHom hZ₀)
  dsimp only at hinv0
  let invY : (mapHomotopyCategory (prodSpaces A)).obj
        (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))) ⟶
      HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) :=
    eqToHom hZ₀.symm ≫ inv0
  have hR : invY ≫ φY' = 𝟙 _ := by
    dsimp only [invY]
    rw [Category.assoc, hinv0, eqToHom_trans, eqToHom_refl]
  have hL : φY' ≫ invY = 𝟙 _ := by
    apply (hBij (powerKan A Y)).1
    dsimp only
    rw [Category.assoc, hR, Category.comp_id, Category.id_comp]
  exact ⟨⟨invY, hL, hR⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Positive contrast (representable discrete Pro-spaces).**
For every `u`-small type `A`, the shape `Sh(∏_{a : A} 𝒮)` of `discreteSliceTopos A = ∏_{a : A} 𝒮`
(standing for `𝒮_{/A}`) is equivalent in `Pro(𝒮)` to the representable Pro-space `powerSpaces A`
(`Y ↦ Y^A`). -/
theorem isEquivProSpace_representableShape (A : Type u) :
    IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism A)) (powerSpaces A) := by
  have hAdj := isQuasicategoryLeftAdjoint_diagSpaces_prodSpaces A
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨adjK, hadjK⟩ := η.exists_adjunction_postcompose hη spaces.{u}
  let ψEdge := representableEvalEdge A
  have hPostObj : (mapHomotopyCategory ((ihom spaces.{u}).map (prodSpaces A))).obj
        (HomotopyCategory.mk ((functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)) (diagSpaces A))) =
      HomotopyCategory.mk ((functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (shapeFunctor (representableSliceTerminalMorphism A))) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk (SSet.functionSpaceVertexEquiv_post (diagSpaces A) (prodSpaces A)))
  let φ : HomotopyCategory.mk ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)) ⟶
      HomotopyCategory.mk ((functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (shapeFunctor (representableSliceTerminalMorphism A))) :=
    (adjK.homEquiv _ _ (HomotopyCategory.homMk ψEdge)) ≫ eqToHom hPostObj
  have hIso : IsIso φ := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff φ).2 fun y ↦ ?_
    obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
    obtain ⟨adj, hadj⟩ := hη.hasPointwiseCounit.exists_adjunction
    let evS := mapHomotopyCategory (evalAtVertex (spaces.ofKan Y) spaces.{u})
    let φY := evS.map φ
    have hSrcY0 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌)
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)) =
        spaces.ofKan (powerKan A Y) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv, powerSpaces_vertex]
    have hSrcY : evS.obj (HomotopyCategory.mk
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A))) =
        HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) :=
      (SSet.mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk hSrcY0)
    have hTgtY0 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌)
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u})
          (shapeFunctor (representableSliceTerminalMorphism A))) =
        (prodSpaces A).app (op ⦋0⦌) ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]; rfl
    have hTgtY : evS.obj (HomotopyCategory.mk
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u})
          (shapeFunctor (representableSliceTerminalMorphism A)))) =
        (mapHomotopyCategory (prodSpaces A)).obj
          (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))) :=
      (SSet.mapHomotopyCategory_obj_mk _ _).trans
        ((congrArg HomotopyCategory.mk hTgtY0).trans
          (SSet.mapHomotopyCategory_obj_mk (prodSpaces A) _).symm)
    let φY' : HomotopyCategory.mk (spaces.ofKan (powerKan A Y)) ⟶
        (mapHomotopyCategory (prodSpaces A)).obj
          (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))) :=
      eqToHom hSrcY.symm ≫ φY ≫ eqToHom hTgtY
    suffices hIso' : IsIso φY' by
      have hEq : φY = eqToHom hSrcY ≫ φY' ≫ eqToHom hTgtY.symm := by
        simp [φY']
      change IsIso φY
      rw [hEq]
      infer_instance
    let ψEdgeY : Edge ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan (powerKan A Y)))
        ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) :=
      Edge.mk ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌) ψEdge.edge)
        ((ψEdge.map (evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A))).src_eq.trans (by
          rw [SSet.functionSpaceVertexEquiv_post, evalAtVertex_app_functionSpaceVertexEquiv]
          change (diagSpaces A).app (op ⦋0⦌) ((powerSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) = _
          rw [powerSpaces_vertex A Y]))
        ((ψEdge.map (evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A))).tgt_eq.trans
          (evalAtVertex_app_functionSpaceVertexEquiv (diagSpaces A) (spaces.ofKan Y)))
    have hφY'_eq : φY' = adj.homEquiv (HomotopyCategory.mk (spaces.ofKan (powerKan A Y)))
        (HomotopyCategory.mk ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)))
        (HomotopyCategory.homMk ψEdgeY) := by
      have hMidEq0 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌)
            (((ihom spaces.{u}).map (prodSpaces A)).app (op ⦋0⦌)
              (((ihom spaces.{u}).map (diagSpaces A)).app (op ⦋0⦌)
                ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)))) =
          (prodSpaces A).app (op ⦋0⦌) ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan (powerKan A Y))) := by
        rw [SSet.functionSpaceVertexEquiv_post, SSet.functionSpaceVertexEquiv_post,
          evalAtVertex_app_functionSpaceVertexEquiv]
        change (prodSpaces A).app (op ⦋0⦌) ((diagSpaces A).app (op ⦋0⦌)
          ((powerSpaces A).app (op ⦋0⦌) (spaces.ofKan Y))) = _
        rw [powerSpaces_vertex]
      have hMidEq : evS.obj ((mapHomotopyCategory ((ihom spaces.{u}).map (prodSpaces A))).obj
            ((mapHomotopyCategory ((ihom spaces.{u}).map (diagSpaces A))).obj
              (HomotopyCategory.mk ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A))))) =
          (mapHomotopyCategory (prodSpaces A)).obj
            ((mapHomotopyCategory (diagSpaces A)).obj (HomotopyCategory.mk (spaces.ofKan (powerKan A Y)))) := by
        rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
          SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
          SSet.mapHomotopyCategory_obj_mk]
        exact congrArg HomotopyCategory.mk hMidEq0
      have heqL : ∀ {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
          eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ HomotopyCategory.homMk e₁ =
            HomotopyCategory.homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
        intro x₁ x₂ y₁ y₂ hx hy e₁ e₂ he; subst hx hy; cases Edge.ext he; simp
      have heqR : ∀ {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
          HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
            eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e₂ := by
        intro x₁ x₂ y₁ y₂ hx hy e₁ e₂ he; subst hx hy; cases Edge.ext he; simp
      have hUnit : eqToHom hSrcY.symm ≫
          evS.map (adjK.unit.app (HomotopyCategory.mk
            ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)))) =
          adj.unit.app (HomotopyCategory.mk (spaces.ofKan (powerKan A Y))) ≫
            eqToHom hMidEq.symm := by
        rw [hadjK, hadj]
        refine heqL hSrcY0 hMidEq0 _ _ ?_
        have hcomp := η.postcompose_component
          ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)) (spaces.ofKan Y)
        change (((η.postcompose spaces.{u}).component
          ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A))).map
          (evalAtVertex (spaces.ofKan Y) spaces.{u})).edge = _
        rw [hcomp]
        have hsub : ∀ {x₁ x₂ : spaces.{u} _⦋0⦌} (h : x₁ = x₂),
            (η.component x₁).edge = (η.component x₂).edge := fun h ↦ by subst h; rfl
        exact hsub hSrcY0
      have hRight : evS.map ((mapHomotopyCategory ((ihom spaces.{u}).map (prodSpaces A))).map
            (HomotopyCategory.homMk ψEdge)) ≫
          evS.map (eqToHom hPostObj) ≫ eqToHom hTgtY =
          eqToHom hMidEq ≫
            (mapHomotopyCategory (prodSpaces A)).map (HomotopyCategory.homMk ψEdgeY) := by
        have hNat : ((evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋1⦌)
            (((ihom spaces.{u}).map (prodSpaces A)).app (op ⦋1⦌) ψEdge.edge)) =
            (prodSpaces A).app (op ⦋1⦌)
              ((evalAtVertex (spaces.ofKan Y) (discreteSliceTopos A)).app (op ⦋1⦌) ψEdge.edge) :=
          ConcreteCategory.congr_hom
            (congr_app (ihom_map_comp_evalAtVertex (spaces.ofKan Y) (prodSpaces A)) (op ⦋1⦌))
            ψEdge.edge
        have hTgtEq0 : (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌)
            (((ihom spaces.{u}).map (prodSpaces A)).app (op ⦋0⦌)
              ((functionSpaceVertexEquiv spaces.{u} (discreteSliceTopos A)) (diagSpaces A))) =
            (prodSpaces A).app (op ⦋0⦌) ((diagSpaces A).app (op ⦋0⦌) (spaces.ofKan Y)) := by
          rw [SSet.functionSpaceVertexEquiv_post, evalAtVertex_app_functionSpaceVertexEquiv]; rfl
        have hEq1 : evS.map (eqToHom hPostObj) ≫ eqToHom hTgtY =
            eqToHom ((congrArg evS.obj hPostObj).trans hTgtY) := by
          rw [eqToHom_map, eqToHom_trans]
        rw [hEq1]
        exact heqR hMidEq0 hTgtEq0 _ _ hNat
      rw [adj.homEquiv_apply]
      dsimp only [φY', φY, φ]
      rw [adjK.homEquiv_apply, evS.map_comp, evS.map_comp]
      calc eqToHom hSrcY.symm ≫
            ((evS.map (adjK.unit.app (HomotopyCategory.mk
              ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A)))) ≫
            evS.map ((mapHomotopyCategory ((ihom spaces.{u}).map (prodSpaces A))).map
              (HomotopyCategory.homMk ψEdge))) ≫
            evS.map (eqToHom hPostObj)) ≫ eqToHom hTgtY
          = (eqToHom hSrcY.symm ≫
              evS.map (adjK.unit.app (HomotopyCategory.mk
                ((functionSpaceVertexEquiv spaces.{u} spaces.{u}) (powerSpaces A))))) ≫
            (evS.map ((mapHomotopyCategory ((ihom spaces.{u}).map (prodSpaces A))).map
              (HomotopyCategory.homMk ψEdge)) ≫
            evS.map (eqToHom hPostObj) ≫ eqToHom hTgtY) := by
            simp only [Category.assoc]
        _ = (adj.unit.app (HomotopyCategory.mk (spaces.ofKan (powerKan A Y))) ≫
              eqToHom hMidEq.symm) ≫
            (eqToHom hMidEq ≫
              (mapHomotopyCategory (prodSpaces A)).map (HomotopyCategory.homMk ψEdgeY)) := by
            rw [hUnit, hRight]
        _ = adj.unit.app (HomotopyCategory.mk (spaces.ofKan (powerKan A Y))) ≫
              (mapHomotopyCategory (prodSpaces A)).map (HomotopyCategory.homMk ψEdgeY) := by
            simp only [Category.assoc, eqToHom_refl, Category.id_comp]
    rw [hφY'_eq]
    exact isIso_adj_representableEvalEdge A Y adj
  exact ⟨(@asIso _ _ _ _ φ hIso).symm⟩

/-- Positive contrast for `A = *`: `Sh(𝒮_{/*}) ≃ X̂_*` (`𝟙 spaces`). -/
theorem isEquivProSpace_representableShape_punit :
    IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism PUnit.{u + 1}))
      (powerSpaces PUnit.{u + 1}) :=
  isEquivProSpace_representableShape PUnit.{u + 1}

/-- Positive contrast for `A = Fin 2`: `Sh(𝒮_{/2}) ≃ X̂_2` (`Y ↦ Y × Y`). -/
theorem isEquivProSpace_representableShape_fin2 :
    IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism (ULift.{u} (Fin 2))))
      (powerSpaces (ULift.{u} (Fin 2))) :=
  isEquivProSpace_representableShape (ULift.{u} (Fin 2))

/-- Positive contrast for `A = ∅`: `Sh(𝒮_{/∅}) ≃ X̂_∅` (constant `*`). -/
theorem isEquivProSpace_representableShape_pempty :
    IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism PEmpty.{u + 1}))
      (powerSpaces PEmpty.{u + 1}) :=
  isEquivProSpace_representableShape PEmpty.{u + 1}

end

end ProSpaceShapeCounitFailure

end HigherToposTheory
