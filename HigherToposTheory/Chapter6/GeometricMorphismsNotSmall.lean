module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
public import HigherToposTheory.Chapter6.InverseImageFunctors
public import HigherToposTheory.Chapter6.ToposAdjointFunctors
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.EssentiallySmall

import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.CompletelyCompactSpaces
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter6.InverseImageFunctors
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.Basic
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Geometric morphisms between ∞-topoi need not form an essentially small ∞-category

[HTT Warning 6.3.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)
(April 9, 2017, printed p. 602): if `X` and `Y` are ∞-topoi, the ∞-category `Fun_*(X, Y)` of
geometric morphisms from `X` to `Y` is not necessarily small or even equivalent to a small
∞-category.

## Main constructions and results

* `classifyingToposOfSets`: the presheaf ∞-topos `𝒫(N(FinSetᵒᵖ))` on the opposite of the skeletal
  category of finite sets (`FinSetOpCat`), proved to be an ∞-topos
  (`isInfinityTopos_classifyingToposOfSets`).
* `geometricMorphismOfType`: for every `u`-small type `A : Type u`, a geometric morphism
  `𝒮 ⟶ 𝒫(N(FinSetᵒᵖ))` whose inverse image is the filtered colimit of evaluations over the
  category `FinElements A` of finite maps `Fin n → A`.
* `nonempty_iso_inverseImageOfType_universalObject` and `nonempty_spacesπ₀Equiv_inverseImageOfType`:
  evaluating the inverse image of `geometricMorphismOfType A` at the universal discrete presheaf
  `universalObject` (`n ↦ Fin n`) recovers the discrete space `A`, so its `π₀` is in bijection with
  `A`.
* `not_essentiallySmall_homotopyCategory_funLower`, `not_isEssentiallySmallQuasicategory_funLower`,
  `not_essentiallySmall_homotopyCategory_closedComplementSubtopos_geometricMorphisms`,
  `not_isEssentiallySmallQuasicategory_closedComplementSubtopos_geometricMorphisms`,
  `not_essentiallySmall_homotopyCategory_inverseImageFunctors`,
  `not_isEssentiallySmallQuasicategory_inverseImageFunctors`, and
  `exists_infinityTopoi_not_essentiallySmall_geometricMorphisms`: the literal negative statement of
  HTT Warning 6.3.1.12, proving that neither `Fun_*(𝒮, 𝒫(N(FinSetᵒᵖ)))` nor its homotopy category
  (nor the antiequivalent `Fun^*(𝒫(N(FinSetᵒᵖ)), 𝒮)`) is essentially `u`-small.
* `not_essentiallySmall_addCommGrpCat`: the classical abelian-group witness cited in
  Warning 6.3.1.12 (`AddCommGrpCat.{u}` is not essentially `u`-small); and
  `not_essentiallySmall_type`: the additional fact that `Type u` is not essentially `u`-small.
* `idGeometricMorphismSpaces`, `areHomotopic_inverseImage_id_of_spaces`,
  `areHomotopic_pushforward_id_of_spaces`, `isEssentiallySmallQuasicategory_funLower_spaces`, and
  `isEssentiallySmallQuasicategory_inverseImageFunctors_spaces`: positive contrast showing that for
  `X = Y = 𝒮`, geometric morphisms exist (via the identity) and both `Fun_*(𝒮, 𝒮)` and
  `Fun^*(𝒮, 𝒮)` are essentially `u`-small (in fact categorically equivalent to `Δ[0]`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse
  toKanHomotopyCategory exists_edge_of_homotopyCategory_hom
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.GeometricMorphismsNotSmall

noncomputable section

/-! ### Section 1: General non-smallness criterion -/

/-- If a category admits a family of objects indexed by `Cardinal.{u}` with pairwise non-isomorphic
members, then the category is not essentially `u`-small. -/
theorem not_essentiallySmall_of_cardinal_family {C : Type*} [Category* C]
    (F : Cardinal.{u} → C)
    (hinj : ∀ κ₁ κ₂ : Cardinal.{u}, Nonempty (F κ₁ ≅ F κ₂) → κ₁ = κ₂) :
    ¬ EssentiallySmall.{u} C := by
  intro hSmall
  have hSk : Small.{u} (Skeleton C) := small_skeleton_of_essentiallySmall C
  apply _root_.not_small_cardinal.{u, u}
  refine @small_of_injective _ (Skeleton C) hSk
    (fun κ : Cardinal.{u} ↦ (Quotient.mk (isIsomorphicSetoid C) (F κ) : Skeleton C)) ?_
  intro κ₁ κ₂ hq
  exact hinj κ₁ κ₂ (Quotient.exact hq)

/-- If a category admits objects whose `Type u` invariants achieve arbitrarily large cardinalities
and are invariant under isomorphism, then the category is not essentially `u`-small. -/
theorem not_essentiallySmall_of_unbounded_cardinal {C : Type*} [Category* C]
    (inv : C → Cardinal.{u})
    (hinv : ∀ {X Y : C}, Nonempty (X ≅ Y) → inv X = inv Y)
    (hunb : ∀ κ : Cardinal.{u}, ∃ X : C, κ ≤ inv X) :
    ¬ EssentiallySmall.{u} C := by
  intro hSmall
  have : Small.{u} (Skeleton C) := small_skeleton_of_essentiallySmall C
  let e := equivShrink.{u} (Skeleton C)
  let invSk : Skeleton C → Cardinal.{u} :=
    Quotient.lift inv (fun _ _ h ↦ hinv h)
  let κ : Cardinal.{u} := Order.succ (⨆ s : Shrink.{u} (Skeleton C), invSk (e.symm s))
  obtain ⟨X, hX⟩ := hunb κ
  have hle : inv X ≤ ⨆ s : Shrink.{u} (Skeleton C), invSk (e.symm s) := by
    have h1 := le_ciSup (f := fun s : Shrink.{u} (Skeleton C) ↦ invSk (e.symm s))
      Cardinal.bddAbove_of_small (e (Quotient.mk (isIsomorphicSetoid C) X))
    have h2 : e.symm (e (Quotient.mk (isIsomorphicSetoid C) X)) =
        (Quotient.mk (isIsomorphicSetoid C) X : Skeleton C) := e.symm_apply_apply _
    rw [h2] at h1
    exact h1
  exact (Order.lt_succ _).not_ge (hX.trans hle)

/-- An essentially `u`-small quasicategory has an essentially `u`-small homotopy category. -/
theorem essentiallySmall_homotopyCategory_of_isEssentiallySmallQuasicategory
    {C : SSet.{v}} [C.Quasicategory] (hC : IsEssentiallySmallQuasicategory.{u} C) :
    EssentiallySmall.{u} C.HomotopyCategory := by
  obtain ⟨D, hD, hq, f, hf⟩ := hC
  have : D.Quasicategory := hq
  have : (SSet.mapHomotopyCategory f).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf).isEquivalence_mapHomotopyCategory
  rw [essentiallySmall_congr (SSet.mapHomotopyCategory f).asEquivalence.symm]
  have : Small.{u} D.HomotopyCategory := by
    have : Small.{u} (D _⦋0⦌) := hD (op ⦋0⦌)
    exact small_of_injective HomotopyCategory.objEquiv.injective
  have : LocallySmall.{u} D.HomotopyCategory := ⟨fun x y ↦ by
    have : Small.{u} (D _⦋1⦌) := hD (op ⦋1⦌)
    have hEdge : Small.{u} (D.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y)) :=
      small_of_injective (f := fun e ↦ e.edge) (fun _ _ h ↦ Edge.ext h)
    exact @small_of_surjective _ _ hEdge
      (fun e : D.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y) ↦
        HomotopyCategory.homMk e)
      (fun α ↦ exists_edge_of_homotopyCategory_hom α)⟩
  exact essentiallySmall_of_small_of_locallySmall D.HomotopyCategory

/-- Contrapositive: if the homotopy category of a quasicategory is not essentially `u`-small, then
the quasicategory is not essentially `u`-small. -/
theorem not_isEssentiallySmallQuasicategory_of_not_essentiallySmall_homotopyCategory
    {C : SSet.{v}} [C.Quasicategory]
    (h : ¬ EssentiallySmall.{u} C.HomotopyCategory) :
    ¬ IsEssentiallySmallQuasicategory.{u} C :=
  fun hSmall ↦ h (essentiallySmall_homotopyCategory_of_isEssentiallySmallQuasicategory hSmall)

/-! ### Section 2: Scoped `Fun_*(X, Y)` and agreement with `ClosedComplementSubtopos` -/

/-- A functor `f : X ⟶ Y` is a geometric morphism pushforward if it admits a left exact left
adjoint (HTT Definition 6.3.1.1). -/
@[expose] def IsGeometricPushforward {X Y : SSet.{v}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, IsQuasicategoryLeftAdjoint g f ∧ IsLeftExact g

/-- Locally scoped full subcategory `Fun_*(X, Y) ⊆ Fun(X, Y)` spanned by geometric morphisms
`X ⟶ Y` (HTT Definition 6.3.1.10). -/
@[expose] def funLower (X Y : SSet.{v}) : ((ihom X).obj Y).Subcomplex :=
  fullSubcategory ((ihom X).obj Y)
    (fun f ↦ IsGeometricPushforward ((functionSpaceVertexEquiv X Y).symm (HomotopyCategory.objEquiv f)))

theorem quasicategory_funLower (X Y : SSet.{v}) [Y.Quasicategory] :
    (funLower X Y : SSet.{v}).Quasicategory := by
  have := functorSimplicialSet_quasicategory X Y
  exact fullSubcategory_quasicategory _

theorem mem_funLower_obj_zero {X Y : SSet.{v}} {v₀ : ((ihom X).obj Y) _⦋0⦌} :
    v₀ ∈ (funLower X Y).obj (op ⦋0⦌) ↔
      IsGeometricPushforward ((functionSpaceVertexEquiv X Y).symm v₀) := by
  rw [funLower, mem_fullSubcategory_obj_zero]
  rfl

/-- The vertex of `funLower X Y` determined by a `GeometricMorphism X Y`. -/
@[expose] def funLowerVertex {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    (funLower X Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv X Y φ.pushforward,
    mem_funLower_obj_zero.2 (by
      rw [Equiv.symm_apply_apply]
      exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩)⟩

/-- `ClosedComplementSubtopos.functorOfVertex` agrees with `(functionSpaceVertexEquiv X Y).symm`. -/
theorem closedComplementSubtopos_functorOfVertex_eq {X Y : SSet.{v}}
    (f : ((ihom X).obj Y) _⦋0⦌) :
    ClosedComplementSubtopos.functorOfVertex f = (functionSpaceVertexEquiv X Y).symm f := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv X Y).surjective f
  rw [Equiv.symm_apply_apply]
  unfold ClosedComplementSubtopos.functorOfVertex
  change CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X Y F)) = F
  have hu : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X Y F)) =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{v}) ≫ F := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{v})
  rw [hu, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- Our scoped `funLower X Y` is equal as a subcomplex of `Fun(X, Y)` to
`ClosedComplementSubtopos.geometricMorphisms X Y`. -/
theorem funLower_eq_closedComplementSubtopos_geometricMorphisms (X Y : SSet.{v}) :
    funLower X Y = ClosedComplementSubtopos.geometricMorphisms X Y := by
  unfold funLower ClosedComplementSubtopos.geometricMorphisms
  congr 1

/-- Two vertices `funLowerVertex φ` and `funLowerVertex ψ` are isomorphic in
`(funLower X Y).HomotopyCategory` if and only if `φ.pushforward` and `ψ.pushforward` are
homotopic. -/
theorem nonempty_iso_funLowerVertex_iff {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (φ ψ : GeometricMorphism.{u, u + 1} X Y) :
    Nonempty (HomotopyCategory.mk (X := (funLower X Y : SSet.{u + 1})) (funLowerVertex φ) ≅
      HomotopyCategory.mk (X := (funLower X Y : SSet.{u + 1})) (funLowerVertex ψ)) ↔
      AreHomotopic φ.pushforward ψ.pushforward := by
  have := functorSimplicialSet_quasicategory X Y
  have := quasicategory_funLower X Y
  have hff : SimplicialMap.IsFullyFaithful (funLower X Y).ι := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hff.ordinary
  constructor
  · rintro ⟨e⟩
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower X Y).ι (funLowerVertex φ)).symm ≪≫
      (SSet.mapHomotopyCategory (funLower X Y).ι).mapIso e ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower X Y).ι (funLowerVertex ψ))⟩
  · intro h
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
    obtain ⟨e⟩ := h
    exact ⟨ff.preimageIso
      (eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower X Y).ι (funLowerVertex φ)) ≪≫ e ≪≫
        eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower X Y).ι (funLowerVertex ψ)).symm)⟩

/-! ### Section 3: The classifying ∞-topos of sets `𝒫(N(FinSetᵒᵖ))` -/

/-- The opposite of the skeletal category of finite sets, placed in universe `u`.
Objects are `ULift.{u} ℕ` (representing `Fin n`), and morphisms `m ⟶ n` are functions
`Fin n.down → Fin m.down`. -/
@[expose] def FinSetOpCat : Type u := ULift.{u} ℕ

instance : SmallCategory FinSetOpCat.{u} where
  Hom m n := ULift.{u} (Fin n.down → Fin m.down)
  id _ := ULift.up id
  comp f g := ULift.up (f.down ∘ g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The nerve of `FinSetOpCat.{u}`, a small quasicategory in `SSet.{u}`. -/
abbrev finSetOpNerve : SSet.{u} := nerve FinSetOpCat.{u}

/-- Presheaves of `u`-small spaces on `N(FinSetᵒᵖ)` (named `classifyingToposOfSets` by convention;
no classifying universal property is proved here). -/
abbrev classifyingToposOfSets : SSet.{u + 1} :=
  presheaves finSetOpNerve.{u}

/-- `classifyingToposOfSets` is an ∞-topos in `SSet.{u + 1}`. -/
theorem isInfinityTopos_classifyingToposOfSets :
    IsInfinityTopos.{u, u + 1} classifyingToposOfSets.{u} :=
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- The canonical covariant functor `FinSet ⥤ SSet.{u}` sending `n` to the discrete Kan complex
`ULift.{u} (Fin n)`. -/
@[expose] def finSetInclusion : FinSetOpCat.{u}ᵒᵖ ⥤ SSet.{u} where
  obj n := (discreteKan (ULift.{u} (Fin n.unop.down))).obj
  map {X _} f := (discreteKanFunctor.map
    (↾fun (x : ULift.{u} (Fin X.unop.down)) ↦ ULift.up (f.unop.down x.down))).hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem finSetInclusion_kan (n : FinSetOpCat.{u}ᵒᵖ) :
    (finSetInclusion.obj n).KanComplex :=
  (discreteKan (ULift.{u} (Fin n.unop.down))).property

/-- The underlying diagram of the universal discrete presheaf `n ↦ Fin n` in
`classifyingToposOfSets`. -/
def universalObjectDiagram :
    (SSet.uliftFunctor.{u + 1, u}).obj finSetOpNerve.{u}.op ⟶ spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso FinSetOpCat.{u}).inv ≫
    strictKanDiagramNerve finSetInclusion finSetInclusion_kan

/-- The universal discrete presheaf `n ↦ Fin n` as an object of `classifyingToposOfSets`. -/
def universalObject : classifyingToposOfSets.{u} _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ universalObjectDiagram.{u}

/-! ### Section 4: Filtered category of finite elements `FinElements A` and geometric morphisms -/

/-- For a type `A : Type u`, the category of finite families `(n : ℕ, φ : Fin n → A)` with
factorizations over `A`. This is the opposite of the category of elements of `n ↦ (Fin n → A)`. -/
structure FinElements (A : Type u) : Type u where
  /-- The size of the finite indexing set. -/
  len : ℕ
  /-- The finite family of elements in `A`. -/
  val : Fin len → A

/-- A morphism in `FinElements A` from `(m, φ)` to `(n, ψ)` is a function `f : Fin m → Fin n`
satisfying `ψ ∘ f = φ`. -/
structure FinElementsHom {A : Type u} (x y : FinElements A) : Type u where
  /-- The underlying map between finite indexing sets. -/
  toFun : Fin x.len → Fin y.len
  /-- Compatibility with the families into `A`. -/
  comm : ∀ i, y.val (toFun i) = x.val i

@[ext]
theorem FinElementsHom.ext {A : Type u} {x y : FinElements A} {f g : FinElementsHom x y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

instance (A : Type u) : SmallCategory (FinElements A) where
  Hom x y := FinElementsHom x y
  id _ := ⟨id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun i ↦ (g.comm (f.toFun i)).trans (f.comm i)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `FinElements A` is a filtered small category for every `A : Type u`. -/
instance isFiltered_finElements (A : Type u) : CategoryTheory.IsFiltered (FinElements A) where
  cocone_objs x y :=
    ⟨⟨x.len + y.len, Fin.addCases x.val y.val⟩,
      ⟨Fin.castAdd y.len, fun i ↦ by simp [Fin.addCases_left]⟩,
      ⟨Fin.natAdd x.len, fun j ↦ by simp [Fin.addCases_right]⟩, trivial⟩
  cocone_maps {x y} f g := by
    let r : Fin y.len → Fin y.len → Prop :=
      Relation.EqvGen fun a b ↦ ∃ i : Fin x.len, f.toFun i = a ∧ g.toFun i = b
    let s : Setoid (Fin y.len) := ⟨r, Relation.EqvGen.is_equivalence _⟩
    have : Finite (Quotient s) := Quotient.finite s
    obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
    have hval : ∀ a b : Fin y.len, r a b → y.val a = y.val b := by
      intro a b hab
      induction hab with
      | rel a b h =>
        obtain ⟨i, rfl, rfl⟩ := h
        exact (f.comm i).trans (g.comm i).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let z : FinElements A := ⟨q, fun k ↦ Quotient.liftOn (e.symm k) y.val hval⟩
    let h : y ⟶ z := ⟨fun j ↦ e (Quotient.mk s j), fun j ↦ by
      dsimp only [z]
      rw [Equiv.symm_apply_apply]
      rfl⟩
    refine ⟨z, h, ?_⟩
    apply FinElementsHom.ext
    funext i
    change e (Quotient.mk s (f.toFun i)) = e (Quotient.mk s (g.toFun i))
    exact congrArg e (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩))
  nonempty := ⟨⟨0, Fin.elim0⟩⟩

/-- Forgetful functor `FinElements A ⥤ FinSetOpCat.{u}ᵒᵖ` sending `(n, φ)` to `op (ULift.up n)`. -/
@[expose] def forgetFinElements (A : Type u) : FinElements A ⥤ FinSetOpCat.{u}ᵒᵖ where
  obj x := op (ULift.up x.len)
  map f := Quiver.Hom.op (ULift.up f.toFun)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The lifted nerve of `FinElements A`, living in `SSet.{u + 1}` and `u`-small. -/
abbrev finElementsIndex (A : Type u) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve (FinElements A))

instance small_finElementsIndex (A : Type u) : FunctorToTypes.Small.{u} (finElementsIndex A) :=
  fun _ ↦ small_of_injective ULift.down_injective

private theorem isFiltered_finElementsIndex (A : Type u) :
    IsFiltered (finElementsIndex A) := by
  have h₀ : IsFiltered (nerve (FinElements A)) :=
    isFiltered_nerve_iff_ordinary.2 (isFiltered_finElements A)
  have h₁ : IsKappaFiltered (nerve (FinElements A)) Cardinal.aleph0.{u + 1} := by
    have h := isKappaFiltered_lift_iff.{u, u, u + 1} (nerve (FinElements A)) Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h
    exact h.2 h₀
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff
      (nerve (FinElements A)) Cardinal.aleph0.{u + 1}).2
        ((isKappaFiltered_iff_shared _ _).1 h₁))

/-- The reindexing map `finElementsIndex A ⟶ L(finSetOpNerve.op)` induced by `forgetFinElements`. -/
def indexMap (A : Type u) :
    finElementsIndex A ⟶ (SSet.uliftFunctor.{u + 1, u}).obj finSetOpNerve.{u}.op :=
  (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (forgetFinElements A)) ≫
    (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso FinSetOpCat.{u}).hom

/-- The inverse image functor `𝒫(N(FinSetᵒᵖ)) ⟶ 𝒮` associated to a type `A : Type u`:
restrict along `indexMap A` and take the filtered colimit in `𝒮`. -/
def inverseImageOfType (A : Type u) : classifyingToposOfSets.{u} ⟶ spaces.{u} :=
  (pre (indexMap A)).app spaces.{u} ≫ spaceColimitFunctor (finElementsIndex A)

set_option backward.isDefEq.respectTransparency false in
/-- `spaceColimitFunctor I` preserves all `u`-small colimits (colimits commute with colimits). -/
private theorem preservesSmallColimits_spaceColimitFunctor (I : SSet.{u + 1})
    [FunctorToTypes.Small.{u} I] :
    PresheafAmbient.PreservesSmallColimits.{u} (spaceColimitFunctor I) := by
  intro K _ c hc
  have hbase : ∀ i : I _⦋0⦌,
      (functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u}).symm
        ((simplicialRightConeDiagram.app I ≫ spaceColimitCone I).app (op ⦋0⦌) i) =
      evalAtVertex i spaces.{u} := by
    intro i
    rw [spaceColimitCone_base]
    apply (functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hu : uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u} (evalAtVertex i spaces.{u}))) =
        CartesianMonoidalCategory.fst ((ihom I).obj spaces.{u}) (Δ[0] : SSet.{u + 1}) ≫
          evalAtVertex i spaces.{u} := by
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [h0, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
          (evalAtVertex i spaces.{u}) (Δ[0] : SSet.{u + 1})
    change (((ihom I).obj spaces.{u}) ◁ SSet.yonedaEquiv.symm i) ≫
      (β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u} =
      uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u} (evalAtVertex i spaces.{u})))
    rw [hu, comp_evalAtVertex, ← Category.assoc]
    have hcomp :
        (((ihom I).obj spaces.{u}) ◁ SSet.yonedaEquiv.symm i) ≫
          (β_ ((ihom I).obj spaces.{u}) I).hom =
        CartesianMonoidalCategory.fst ((ihom I).obj spaces.{u}) (Δ[0] : SSet.{u + 1}) ≫
          CartesianMonoidalCategory.lift (SSet.const i) (𝟙 ((ihom I).obj spaces.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp
    rw [hcomp, Category.assoc]
    rfl
  have hcol := isColimitDiagram_comp_of_pointwise c (spaceColimitCone I)
    (fun x ↦ (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone I) _)
    (fun i ↦ by
      change IsColimitDiagram (c ≫ (functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u}).symm
        ((simplicialRightConeDiagram.app I ≫ spaceColimitCone I).app (op ⦋0⦌) i))
      rw [hbase i]
      exact (isColimitDiagram_functorSpaces_iff c).1 hc i)
  exact hcol

set_option backward.isDefEq.respectTransparency false in
/-- `inverseImageOfType A` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_inverseImageOfType (A : Type u) :
    PresheafAmbient.PreservesSmallColimits.{u} (inverseImageOfType A) := by
  intro K _ c hc
  have hc' : IsColimitDiagram (c ≫ (pre (indexMap A)).app spaces.{u}) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun i ↦ ?_
    rw [Category.assoc, evalAtVertex_pre]
    exact (isColimitDiagram_functorSpaces_iff c).1 hc ((indexMap A).app (op ⦋0⦌) i)
  have h := preservesSmallColimits_spaceColimitFunctor (finElementsIndex A) _ hc'
  rwa [Category.assoc] at h

set_option backward.isDefEq.respectTransparency false in
/-- `pre (indexMap A)` is left exact because limits in functor quasicategories are pointwise. -/
private theorem isLeftExact_pre_indexMap (A : Type u) :
    IsLeftExact ((pre (indexMap A)).app spaces.{u}) := by
  have hAdm : AdmitsFiniteColimits classifyingToposOfSets.{u}.op :=
    FunctorFilteredColimits.admitsFiniteLimits_functor _ spaces.{u} admitsFiniteColimits_op_spaces
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hAdm]
  intro K _ q hq
  apply isLimitDiagram_functor_of_pointwise
  intro i
  rw [Category.assoc, evalAtVertex_pre]
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) := fun n ↦
    (show Small.{u} (K.obj n) from inferInstance)
  exact (isLimitDiagram_functor_iff q fun a ↦ by
    obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces
      ((simplicialLeftConeDiagram.app K ≫ q) ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hlim⟩).1 hq ((indexMap A).app (op ⦋0⦌) i)

/-- `inverseImageOfType A` is left exact. -/
theorem isLeftExact_inverseImageOfType (A : Type u) :
    IsLeftExact (inverseImageOfType A) := by
  have hCol : IsLeftExact (spaceColimitFunctor (finElementsIndex A)) := by
    rw [← FunctorFilteredColimits.colimitFunctorFromSection_spacesLeftExactColimit
      (finElementsIndex A) (isFiltered_finElementsIndex A)]
    exact (FunctorFilteredColimits.spacesLeftExactColimit
      (finElementsIndex A) (isFiltered_finElementsIndex A)).leftExact
  exact (isLeftExact_pre_indexMap A).comp hCol

/-- `inverseImageOfType A` is an inverse image functor (`IsInverseImageFunctor`). -/
theorem isInverseImageFunctor_inverseImageOfType (A : Type u) :
    IsInverseImageFunctor (inverseImageOfType A) :=
  ⟨preservesSmallColimits_inverseImageOfType A, isLeftExact_inverseImageOfType A⟩

/-- The geometric morphism `𝒮 ⟶ 𝒫(N(FinSetᵒᵖ))` corresponding to a `u`-small type `A`, obtained by
applying the adjoint functor theorem for ∞-topoi (`IsInfinityTopos.exists_rightAdjoint`) to
`inverseImageOfType A`. -/
def geometricMorphismOfType (A : Type u) :
    GeometricMorphism.{u, u + 1} spaces.{u} classifyingToposOfSets.{u} :=
  let hAdj := IsInfinityTopos.exists_rightAdjoint isInfinityTopos_classifyingToposOfSets.{u}
    isInfinityTopos_spaces.{u} (preservesSmallColimits_inverseImageOfType A)
  { sourceTopos := isInfinityTopos_spaces.{u}
    targetTopos := isInfinityTopos_classifyingToposOfSets.{u}
    pushforward := hAdj.choose
    inverseImage := inverseImageOfType A
    adjunction := hAdj.choose_spec
    leftExact := isLeftExact_inverseImageOfType A }

@[simp]
theorem geometricMorphismOfType_inverseImage (A : Type u) :
    (geometricMorphismOfType A).inverseImage = inverseImageOfType A := by
  rfl

/-! ### Section 5: Evaluating `inverseImageOfType A` at `universalObject` recovers `A` -/

/-- The strict cocone in `SSet.{u}` from `forgetFinElements A ⋙ finSetInclusion` to the discrete
Kan complex `discreteKan A`. -/
def finElementsCocone (A : Type u) :
    Cocone (forgetFinElements A ⋙ finSetInclusion) where
  pt := (discreteKan A).obj
  ι :=
    { app := fun x ↦ (discreteKanFunctor.map
        (↾fun (i : ULift.{u} (Fin x.len)) ↦ x.val i.down)).hom
      naturality := fun _ _ f ↦ by
        ext n (i : ULift.{u} (Fin _))
        exact f.comm i.down }

/-- `finElementsCocone A` is a colimit cocone in `SSet.{u}`. -/
private def isColimit_finElementsCocone (A : Type u) :
    IsColimit (finElementsCocone A) := by
  refine evaluationJointlyReflectsColimits _ fun n ↦
    IsColimit.mk (fun s ↦ ↾fun (a : A) ↦ s.ι.app ⟨1, fun _ ↦ a⟩ (ULift.up (0 : Fin 1)))
    (fun s x ↦ by
      ext (i : ULift.{u} (Fin x.len))
      let z : FinElements A := ⟨1, fun _ ↦ x.val i.down⟩
      let f : z ⟶ x := ⟨fun _ ↦ i.down, fun _ ↦ rfl⟩
      have hw : (((forgetFinElements A ⋙ finSetInclusion) ⋙
          (evaluation SimplexCategoryᵒᵖ (Type u)).obj n).map f ≫ s.ι.app x)
            (ULift.up (0 : Fin 1)) =
          s.ι.app z (ULift.up (0 : Fin 1)) :=
        congrArg (fun g ↦ g (ULift.up (0 : Fin 1))) (s.w f)
      exact hw.symm)
    (fun s m hm ↦ by
      ext a
      exact congrArg (fun g ↦ g (ULift.up (0 : Fin 1))) (hm ⟨1, fun _ ↦ a⟩))

/-- The base of `finElementsCocone A` equals `indexMap A ≫ universalObjectDiagram`. -/
private theorem indexMap_comp_universalObjectDiagram (A : Type u) :
    indexMap A ≫ universalObjectDiagram.{u} =
      strictKanDiagramNerve (forgetFinElements A ⋙ finSetInclusion)
        (fun x ↦ finSetInclusion_kan (forgetFinElements A |>.obj x)) := by
  unfold indexMap universalObjectDiagram
  rw [Category.assoc, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso _).hom),
    ← Functor.map_comp, Iso.hom_inv_id (nerveOpIso FinSetOpCat.{u}),
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact strictKanDiagramNerve_restrict (forgetFinElements A) finSetInclusion finSetInclusion_kan

/-- The cone point of `strictKanCoconeNerve` is the discrete Kan complex at the cocone apex. -/
private theorem colimitConeApex_strictKanCoconeNerve {C : Type u} [SmallCategory C]
    {F : C ⥤ SSet.{u}} (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    colimitConeApex (strictKanCoconeNerve c hF hc) =
      spaces.ofKan (⟨c.pt, hc⟩ : KanCat.{u}) := by
  let e := liftedOrdinaryRightConeIso C
  have hApex : e.inv.app (op ⦋0⦌) (simplicialRightConeVertex _) =
      ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)) := by
    suffices h : simplicialRightConeVertex _ =
        e.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) by
      rw [h]
      exact e.hom_inv_id_app_apply (op ⦋0⦌) _
    rcases simplicialJoin_vertex_mem_range _ _
      (e.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)))) with
      ⟨x, hx⟩ | ⟨y, hy⟩
    · exfalso
      have h₁ := ConcreteCategory.congr_hom
        (NatTrans.congr_app (liftedOrdinaryRightConeIso_base C) (op ⦋0⦌)) x
      have h₂ := congrArg (e.inv.app (op ⦋0⦌)) (h₁.trans hx)
      have h₃ := (e.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
        (h₂.trans (e.hom_inv_id_app_apply (op ⦋0⦌) _))
      have h₄ := congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
        z.down.obj 0) h₃
      cases h₄
    · rw [← hy]
      refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [colimitConeApex_eq_app_coneApex]
  unfold strictKanCoconeNerve
  simp only [NatTrans.comp_app, types_comp_apply]
  have hvc : FunctorFilteredColimits.coneApex ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) =
      simplicialRightConeVertex ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) :=
    congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [hvc, hApex]
  exact strictKanDiagramNerve_vertex (coconeExtendToRightCone c)
    (coconeExtendToRightCone_kanComplex c hF hc) (OrdinaryRightCone.apex C)

/-- Evaluating `inverseImageOfType A` at `universalObject` gives a space equivalent to the
discrete space `A` in the homotopy category of `spaces`. -/
theorem nonempty_iso_inverseImageOfType_universalObject (A : Type u) :
    Nonempty (HomotopyCategory.mk ((inverseImageOfType A).app (op ⦋0⦌) universalObject) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan A))) := by
  let b := indexMap A ≫ universalObjectDiagram.{u}
  have hpre : ((pre (indexMap A)).app spaces.{u}).app (op ⦋0⦌) universalObject =
      functionSpaceVertexEquiv (finElementsIndex A) spaces.{u} b :=
    functionSpaceVertexEquiv_pre (indexMap A) universalObjectDiagram.{u}
  obtain ⟨hbase, hqCol, hapex⟩ := spaceColimitFunctor_vertex b
  have hval : (inverseImageOfType A).app (op ⦋0⦌) universalObject =
      colimitConeApex (spaceColimitCone (finElementsIndex A) ≫
        evalAtVertex (functionSpaceVertexEquiv (finElementsIndex A) spaces.{u} b) spaces.{u}) := by
    change (spaceColimitFunctor (finElementsIndex A)).app (op ⦋0⦌)
      (((pre (indexMap A)).app spaces.{u}).app (op ⦋0⦌) universalObject) = _
    rw [hpre]
    exact hapex
  let hF : ∀ x : FinElements A, ((forgetFinElements A ⋙ finSetInclusion).obj x).KanComplex :=
    fun x ↦ finSetInclusion_kan ((forgetFinElements A).obj x)
  have hIso : IsIso (colimit.desc (forgetFinElements A ⋙ finSetInclusion) (finElementsCocone A)) :=
    ⟨⟨(isColimit_finElementsCocone A).desc (colimit.cocone _),
      colimit.hom_ext fun x ↦ by simp,
      (isColimit_finElementsCocone A).hom_ext fun x ↦ by simp⟩⟩
  have hrCol : IsColimitDiagram
      (strictKanCoconeNerve (finElementsCocone A) hF (discreteKan A).property) :=
    isColimitDiagram_strictKanCoconeNerve_of_geometric (finElementsCocone A) hF
      (discreteKan A).property (simplicialGeometricWeakEquivalences.of_isIso _)
  have hsame : simplicialRightConeDiagram.app (finElementsIndex A) ≫
      (spaceColimitCone (finElementsIndex A) ≫
        evalAtVertex (functionSpaceVertexEquiv (finElementsIndex A) spaces.{u} b) spaces.{u}) =
      simplicialRightConeDiagram.app (finElementsIndex A) ≫
        strictKanCoconeNerve (finElementsCocone A) hF (discreteKan A).property := by
    rw [hbase]
    exact (indexMap_comp_universalObjectDiagram A).trans
      (strictKanCoconeNerve_base (finElementsCocone A) hF (discreteKan A).property).symm
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex hqCol hrCol hsame
  have hrapex : colimitConeApex
      (strictKanCoconeNerve (finElementsCocone A) hF (discreteKan A).property) =
      spaces.ofKan (discreteKan A) :=
    colimitConeApex_strictKanCoconeNerve (finElementsCocone A) hF (discreteKan A).property
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hval) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk hrapex)⟩

/-- The path components of `(inverseImageOfType A)(universalObject)` are in bijection with `A`. -/
theorem nonempty_spacesπ₀Equiv_inverseImageOfType (A : Type u) :
    Nonempty (spacesπ₀.obj (HomotopyCategory.mk ((inverseImageOfType A).app (op ⦋0⦌)
      universalObject)) ≃ A) := by
  obtain ⟨e⟩ := nonempty_iso_inverseImageOfType_universalObject A
  exact ⟨((spacesπ₀.mapIso e).toEquiv).trans (π₀DiscreteKanEquiv A)⟩

/-- If `inverseImageOfType A` and `inverseImageOfType B` are homotopic, then `A` and `B` have the
same cardinality. -/
theorem cardinal_eq_of_areHomotopic_inverseImageOfType {A B : Type u}
    (h : AreHomotopic (inverseImageOfType A) (inverseImageOfType B)) :
    Cardinal.mk A = Cardinal.mk B := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  have ev := (SSet.mapHomotopyCategory (evalAtVertex universalObject.{u} spaces.{u})).mapIso e
  have hA : (evalAtVertex universalObject.{u} spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (inverseImageOfType A)) =
      (inverseImageOfType A).app (op ⦋0⦌) universalObject :=
    evalAtVertex_app_functionSpaceVertexEquiv (inverseImageOfType A) universalObject
  have hB : (evalAtVertex universalObject.{u} spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (inverseImageOfType B)) =
      (inverseImageOfType B).app (op ⦋0⦌) universalObject :=
    evalAtVertex_app_functionSpaceVertexEquiv (inverseImageOfType B) universalObject
  have eObj : HomotopyCategory.mk ((inverseImageOfType A).app (op ⦋0⦌) universalObject) ≅
      HomotopyCategory.mk ((inverseImageOfType B).app (op ⦋0⦌) universalObject) :=
    eqToIso (congrArg HomotopyCategory.mk hA.symm) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk _ _).symm ≪≫ ev ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk _ _) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hB)
  obtain ⟨eA⟩ := nonempty_spacesπ₀Equiv_inverseImageOfType A
  obtain ⟨eB⟩ := nonempty_spacesπ₀Equiv_inverseImageOfType B
  exact Cardinal.mk_congr (eA.symm.trans ((spacesπ₀.mapIso eObj).toEquiv.trans eB))

/-- If the geometric morphisms `geometricMorphismOfType A` and `geometricMorphismOfType B` have
homotopic pushforwards, then `A` and `B` have the same cardinality. -/
theorem cardinal_eq_of_areHomotopic_pushforward {A B : Type u}
    (h : AreHomotopic (geometricMorphismOfType A).pushforward
      (geometricMorphismOfType B).pushforward) :
    Cardinal.mk A = Cardinal.mk B :=
  cardinal_eq_of_areHomotopic_inverseImageOfType
    (((geometricMorphismOfType A).areHomotopic_pushforward_iff_inverseImage
      (geometricMorphismOfType B)).1 h)

/-! ### Section 6: HTT Warning 6.3.1.12 — Main Non-Smallness Theorems -/

/-- **HTT Warning 6.3.1.12 (homotopy category of `Fun_*`).** The homotopy category of
`Fun_*(𝒮, 𝒫(N(FinSetᵒᵖ)))` is not essentially `u`-small. -/
theorem not_essentiallySmall_homotopyCategory_funLower :
    ¬ EssentiallySmall.{u}
      (funLower spaces.{u} classifyingToposOfSets.{u} : SSet.{u + 1}).HomotopyCategory := by
  have := quasicategory_funLower spaces.{u} classifyingToposOfSets.{u}
  refine not_essentiallySmall_of_cardinal_family
    (fun κ : Cardinal.{u} ↦
      HomotopyCategory.mk (X := (funLower spaces.{u} classifyingToposOfSets.{u} : SSet.{u + 1}))
        (funLowerVertex (geometricMorphismOfType κ.out))) ?_
  intro κ₁ κ₂ h
  have hhom := (nonempty_iso_funLowerVertex_iff
    (geometricMorphismOfType κ₁.out) (geometricMorphismOfType κ₂.out)).1 h
  have hmk := cardinal_eq_of_areHomotopic_pushforward hhom
  simpa only [Cardinal.mk_out] using hmk

/-- **HTT Warning 6.3.1.12 (`Fun_*`).** The ∞-category `Fun_*(𝒮, 𝒫(N(FinSetᵒᵖ)))` of geometric
morphisms from `𝒮` to `𝒫(N(FinSetᵒᵖ))` is not essentially `u`-small. -/
theorem not_isEssentiallySmallQuasicategory_funLower :
    ¬ IsEssentiallySmallQuasicategory.{u}
      (funLower spaces.{u} classifyingToposOfSets.{u} : SSet.{u + 1}) := by
  have := quasicategory_funLower spaces.{u} classifyingToposOfSets.{u}
  exact not_isEssentiallySmallQuasicategory_of_not_essentiallySmall_homotopyCategory
    not_essentiallySmall_homotopyCategory_funLower

/-- The homotopy category of `ClosedComplementSubtopos.geometricMorphisms 𝒮 𝒫(N(FinSetᵒᵖ))` is not
essentially `u`-small. -/
theorem not_essentiallySmall_homotopyCategory_closedComplementSubtopos_geometricMorphisms :
    ¬ EssentiallySmall.{u}
      (ClosedComplementSubtopos.geometricMorphisms spaces.{u} classifyingToposOfSets.{u} :
        SSet.{u + 1}).HomotopyCategory := by
  rw [← funLower_eq_closedComplementSubtopos_geometricMorphisms]
  exact not_essentiallySmall_homotopyCategory_funLower

/-- `ClosedComplementSubtopos.geometricMorphisms 𝒮 𝒫(N(FinSetᵒᵖ))` is not essentially `u`-small. -/
theorem not_isEssentiallySmallQuasicategory_closedComplementSubtopos_geometricMorphisms :
    ¬ IsEssentiallySmallQuasicategory.{u}
      (ClosedComplementSubtopos.geometricMorphisms spaces.{u} classifyingToposOfSets.{u} :
        SSet.{u + 1}) := by
  rw [← funLower_eq_closedComplementSubtopos_geometricMorphisms]
  exact not_isEssentiallySmallQuasicategory_funLower

/-- **HTT Warning 6.3.1.12 (homotopy category of `Fun^*`).** The homotopy category of
`Fun^*(𝒫(N(FinSetᵒᵖ)), 𝒮)` is not essentially `u`-small. -/
theorem not_essentiallySmall_homotopyCategory_inverseImageFunctors :
    ¬ EssentiallySmall.{u}
      (inverseImageFunctors classifyingToposOfSets.{u} spaces.{u} : SSet.{u + 1}).HomotopyCategory := by
  have := quasicategory_inverseImageFunctors classifyingToposOfSets.{u} spaces.{u}
  have := functorSimplicialSet_quasicategory classifyingToposOfSets.{u} spaces.{u}
  refine not_essentiallySmall_of_cardinal_family
    (fun κ : Cardinal.{u} ↦
      HomotopyCategory.mk
        (X := (inverseImageFunctors classifyingToposOfSets.{u} spaces.{u} : SSet.{u + 1}))
        (inverseImageVertex (isInverseImageFunctor_inverseImageOfType κ.out))) ?_
  intro κ₁ κ₂ ⟨e⟩
  let ι := (inverseImageFunctors classifyingToposOfSets.{u} spaces.{u}).ι
  have h1 : ι.app (op ⦋0⦌) (inverseImageVertex (isInverseImageFunctor_inverseImageOfType κ₁.out)) =
      functionSpaceVertexEquiv _ _ (inverseImageOfType κ₁.out) :=
    inverseImageVertex_val (isInverseImageFunctor_inverseImageOfType κ₁.out)
  have h2 : ι.app (op ⦋0⦌) (inverseImageVertex (isInverseImageFunctor_inverseImageOfType κ₂.out)) =
      functionSpaceVertexEquiv _ _ (inverseImageOfType κ₂.out) :=
    inverseImageVertex_val (isInverseImageFunctor_inverseImageOfType κ₂.out)
  have hhom : AreHomotopic (inverseImageOfType κ₁.out) (inverseImageOfType κ₂.out) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk ι _).symm ≪≫
      (SSet.mapHomotopyCategory ι).mapIso e ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk ι _) ≪≫
      eqToIso (congrArg HomotopyCategory.mk h2)⟩
  have hmk := cardinal_eq_of_areHomotopic_inverseImageOfType hhom
  simpa only [Cardinal.mk_out] using hmk

/-- **HTT Warning 6.3.1.12 (`Fun^*`).** The ∞-category `Fun^*(𝒫(N(FinSetᵒᵖ)), 𝒮)` of inverse
image functors is not essentially `u`-small. -/
theorem not_isEssentiallySmallQuasicategory_inverseImageFunctors :
    ¬ IsEssentiallySmallQuasicategory.{u}
      (inverseImageFunctors classifyingToposOfSets.{u} spaces.{u} : SSet.{u + 1}) := by
  have := quasicategory_inverseImageFunctors classifyingToposOfSets.{u} spaces.{u}
  exact not_isEssentiallySmallQuasicategory_of_not_essentiallySmall_homotopyCategory
    not_essentiallySmall_homotopyCategory_inverseImageFunctors

/-- **HTT Warning 6.3.1.12 (existential capstone).** There exist ∞-topoi `X` and `Y` such that
`Fun_*(X, Y)` (and its homotopy category) is not essentially `u`-small. -/
theorem exists_infinityTopoi_not_essentiallySmall_geometricMorphisms :
    ∃ (X Y : SSet.{u + 1}),
      IsInfinityTopos.{u, u + 1} X ∧ IsInfinityTopos.{u, u + 1} Y ∧
        ¬ IsEssentiallySmallQuasicategory.{u} (funLower X Y : SSet.{u + 1}) ∧
        ¬ EssentiallySmall.{u} (funLower X Y : SSet.{u + 1}).HomotopyCategory :=
  ⟨spaces.{u}, classifyingToposOfSets.{u},
    isInfinityTopos_spaces.{u}, isInfinityTopos_classifyingToposOfSets.{u},
    not_isEssentiallySmallQuasicategory_funLower.{u},
    not_essentiallySmall_homotopyCategory_funLower.{u}⟩

/-! ### Section 7: Classical abelian-group witness and additional non-smallness of `Type u` -/

/-- The ordinary category `Type u` of `u`-small sets is not essentially `u`-small. -/
theorem not_essentiallySmall_type : ¬ EssentiallySmall.{u} (Type u) :=
  not_essentiallySmall_of_unbounded_cardinal
    (fun A : Type u ↦ Cardinal.mk A)
    (fun ⟨e⟩ ↦ Cardinal.mk_congr e.toEquiv)
    (fun κ ↦ ⟨κ.out, (Cardinal.mk_out κ).ge⟩)

/-- **HTT Warning 6.3.1.12 (classical abelian-group witness).** The ordinary category
`AddCommGrpCat.{u}` of `u`-small abelian groups is not essentially `u`-small. -/
theorem not_essentiallySmall_addCommGrpCat : ¬ EssentiallySmall.{u} AddCommGrpCat.{u} :=
  not_essentiallySmall_of_unbounded_cardinal
    (fun G : AddCommGrpCat.{u} ↦ Cardinal.mk G)
    (fun ⟨e⟩ ↦ Cardinal.mk_congr ((forget AddCommGrpCat.{u}).mapIso e).toEquiv)
    (fun κ ↦ ⟨AddCommGrpCat.of (κ.out →₀ ℤ), by
      have hinj : Function.Injective (fun x : κ.out ↦ Finsupp.single x (1 : ℤ)) :=
        fun x y h ↦ by
          by_contra hne
          have h0 := congrFun (congrArg DFunLike.coe h) x
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h0
          exact one_ne_zero h0
      exact (Cardinal.mk_out κ).symm.le.trans (Cardinal.mk_le_of_injective hinj)⟩)

/-! ### Section 8: Positive contrast — `Fun_*(𝒮, 𝒮)` IS essentially small -/

/-- The identity geometric morphism on `spaces.{u}`. -/
def idGeometricMorphismSpaces :
    GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} :=
  (exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u} isInfinityTopos_spaces.{u}
    (categoricalEquivalences.id_mem spaces.{u})).choose

theorem idGeometricMorphismSpaces_pushforward :
    idGeometricMorphismSpaces.{u}.pushforward = 𝟙 spaces.{u} :=
  (exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u} isInfinityTopos_spaces.{u}
    (categoricalEquivalences.id_mem spaces.{u})).choose_spec.1

theorem areHomotopic_idGeometricMorphismSpaces_inverseImage :
    AreHomotopic idGeometricMorphismSpaces.{u}.inverseImage (𝟙 spaces.{u}) := by
  have h := (exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u}
    isInfinityTopos_spaces.{u} (categoricalEquivalences.id_mem spaces.{u})).choose_spec.2.1
  rwa [Category.id_comp] at h

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the unique point gives an isomorphism `Fun(L(Δ[0]), spaces) ≅ spaces`. -/
private def evalPointIso :
    ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))).obj spaces.{u}) ≅ spaces.{u} where
  hom := evalAtVertex (ULift.up (stdSimplex.obj₀Equiv.symm 0)) spaces.{u}
  inv := curry (CartesianMonoidalCategory.snd _ spaces.{u})
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev,
      CartesianMonoidalCategory.whiskerLeft_snd,
      ← Category.id_comp (evalAtVertex _ spaces.{u}), comp_evalAtVertex, uncurry_id_eq_ev,
      ← Category.assoc]
    have h1 : CartesianMonoidalCategory.snd
        ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))).obj spaces.{u}) ≫
        CartesianMonoidalCategory.lift
          (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · ext n x
        apply ULift.ext
        exact stdSimplex.objEquiv.injective (by ext; simp)
      · simp
    rw [h1, Category.id_comp]
  inv_hom_id := by
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

private theorem evalPointIso_hom_app
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}) ⟶ spaces.{u}) :
    evalPointIso.{u}.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ G) =
      G.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0)) :=
  evalAtVertex_app_functionSpaceVertexEquiv G (ULift.up (stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
/-- Every small-colimit-preserving, left exact endofunctor of `spaces.{u}` is homotopic to the
identity functor. -/
theorem areHomotopic_id_of_isInverseImageFunctor_spaces {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsInverseImageFunctor F) : AreHomotopic F (𝟙 spaces.{u}) := by
  have hColimS : PresheafUniversalProperty.AdmitsSmallColimits spaces.{u} :=
    fun {_} _ d ↦ exists_colimitDiagram_spaces d
  have hEquiv := PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction
    (Δ[0] : SSet.{u}) hColimS
  let colimSub := PresheafUniversalProperty.colimitPreservingFunctors (Δ[0] : SSet.{u}) spaces.{u}
  have : (colimSub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hPresId : PresheafUniversalProperty.PreservesSmallColimits
      (presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}) := by
    intro K _ q hq
    rw [Category.comp_id]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso presheaves.pointIso.{u}.hom) q).2 hq
  have hPresF : PresheafUniversalProperty.PreservesSmallColimits
      (presheaves.pointIso.{u}.hom ≫ F) := by
    intro K _ q hq
    have h1 : IsColimitDiagram (q ≫ presheaves.pointIso.{u}.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso presheaves.pointIso.{u}.hom) q).2 hq
    have h2 := hF.1 _ h1
    rwa [Category.assoc] at h2
  let v₁ : (colimSub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (presheaves.pointIso.{u}.hom ≫ F),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change PresheafUniversalProperty.PreservesSmallColimits
          ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ _))
        rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (colimSub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change PresheafUniversalProperty.PreservesSmallColimits
          ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ _))
        rwa [Equiv.symm_apply_apply])⟩
  let pt : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})) _⦋0⦌ :=
    ULift.up (stdSimplex.obj₀Equiv.symm 0)
  have hFinal₀ : IsFinal spaces.{u}
      ((printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom).app (op ⦋0⦌) pt) :=
    isFinal_of_nonempty_iso isFinal_onePointSpace.{u} ⟨printedPointYonedaIsoOnePoint.{u}.symm⟩
  have hFinalF : IsFinal spaces.{u}
      ((printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ F).app (op ⦋0⦌) pt) :=
    hF.2.isFinal_image hFinal₀
  have hRestrIso : Nonempty
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ F)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}))) := by
    have : (SSet.mapHomotopyCategory evalPointIso.{u}.hom).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_isIso evalPointIso.{u}.hom).isEquivalence_mapHomotopyCategory
    let ffEval := Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory evalPointIso.{u}.hom)
    have hTermF : IsTerminal (HomotopyCategory.mk
        ((printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ F).app (op ⦋0⦌) pt)) :=
      ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinalF)).isTerminal_homotopyCategory.some
    have hTerm₀ : IsTerminal (HomotopyCategory.mk
        ((printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}).app (op ⦋0⦌) pt)) := by
      rw [Category.comp_id]
      exact ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinal₀)).isTerminal_homotopyCategory.some
    exact ⟨ffEval.preimageIso (eqToIso (SSet.mapHomotopyCategory_obj_mk evalPointIso.{u}.hom _) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (evalPointIso_hom_app _)) ≪≫
      hTermF.uniqueUpToIso hTerm₀ ≪≫
      eqToIso (congrArg HomotopyCategory.mk (evalPointIso_hom_app _).symm) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk evalPointIso.{u}.hom _).symm)⟩
  obtain ⟨hFull⟩ := (fullyFaithful_of_categorical _ hEquiv).ordinary
  obtain ⟨iso⟩ := hRestrIso
  have hv1 : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{u}) spaces.{u})).obj
      (HomotopyCategory.mk v₁) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ F)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change HomotopyCategory.mk (((pre (printedYonedaEmbedding _)).app spaces.{u}).app
      (op ⦋0⦌) (functionSpaceVertexEquiv _ _ _)) = _
    exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  have hv2 : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{u}) spaces.{u})).obj
      (HomotopyCategory.mk v₂) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u})) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change HomotopyCategory.mk (((pre (printedYonedaEmbedding _)).app spaces.{u}).app
      (op ⦋0⦌) (functionSpaceVertexEquiv _ _ _)) = _
    exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  let isoSub : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ :=
    hFull.preimageIso (eqToIso hv1 ≪≫ iso ≪≫ eqToIso hv2.symm)
  have hHomPre : AreHomotopic (presheaves.pointIso.{u}.hom ≫ F)
      (presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₁).symm ≪≫
      (SSet.mapHomotopyCategory colimSub.ι).mapIso isoSub ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₂)⟩
  have hCancel := hHomPre.comp_left presheaves.pointIso.{u}.inv
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hCancel

/-- Every geometric morphism `𝒮 ⟶ 𝒮` has inverse image homotopic to `𝟙 𝒮`. -/
theorem areHomotopic_inverseImage_id_of_spaces
    (φ : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u}) :
    AreHomotopic φ.inverseImage (𝟙 spaces.{u}) :=
  areHomotopic_id_of_isInverseImageFunctor_spaces (IsInverseImageFunctor.of_geometricMorphism φ)

/-- Every geometric morphism `𝒮 ⟶ 𝒮` has pushforward homotopic to `𝟙 𝒮`. -/
theorem areHomotopic_pushforward_id_of_spaces
    (φ : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u}) :
    AreHomotopic φ.pushforward (𝟙 spaces.{u}) := by
  have h1 := areHomotopic_inverseImage_id_of_spaces φ
  have h2 := areHomotopic_idGeometricMorphismSpaces_inverseImage.{u}
  have h3 := (φ.areHomotopic_pushforward_iff_inverseImage idGeometricMorphismSpaces.{u}).2
    (h1.trans h2.symm)
  rwa [idGeometricMorphismSpaces_pushforward] at h3

/-- A quasicategory whose homotopy category has a single isomorphism class represented by `x` and
whose endomorphism mapping space `rightMappingSpace x x` is weakly contractible is categorically
equivalent to `Δ[0]`, hence essentially `u`-small. -/
private theorem isEssentiallySmallQuasicategory_of_contractible_point {Q : SSet.{u + 1}}
    [Q.Quasicategory] (x : Q _⦋0⦌)
    (hSurj : ∀ y : Q _⦋0⦌, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y))
    (hContr : IsWeaklyContractible (rightMappingSpace x x)) :
    IsEssentiallySmallQuasicategory.{u} Q := by
  have : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  have hConstApp (v : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Q).app (op ⦋0⦌) v = x := by
    change Q.map _ x = x
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
    exact ConcreteCategory.congr_hom (Q.map_id _) x
  refine ⟨Δ[0], smallStdSimplex 0, inferInstance, SSet.const x, ?_⟩
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun z ↦ ?_⟩, fun a b ↦ ?_⟩
  · obtain ⟨e⟩ := hSurj (HomotopyCategory.objEquiv z)
    refine ⟨HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0), ⟨?_⟩⟩
    exact eqToIso (SSet.mapHomotopyCategory_obj_mk (SSet.const x) _) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hConstApp _)) ≪≫
      e ≪≫ eqToIso (HomotopyCategory.objEquiv.symm_apply_apply z)
  · have : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    have : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((SSet.const x).app (op ⦋0⦌) a) ((SSet.const x).app (op ⦋0⦌) b)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hSrc : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace a b) := by
      have hTerm : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace a b) :=
        IsTerminal.ofUniqueHom
          (fun T ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T a b).symm
            ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
              stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
          (fun T f ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T a b).injective
            (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      have eTerm : LeanFormalizations.Quasicategories.rightMappingSpace a b ≅
          (Δ[0] : SSet.{u + 1}) :=
        hTerm.uniqueUpToIso stdSimplex.isTerminalObj₀
      have heq : stdSimplex.isTerminalObj₀.from
          (LeanFormalizations.Quasicategories.rightMappingSpace a b) = eTerm.hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [IsWeaklyContractible, heq]
      exact simplicialGeometricWeakEquivalences.of_isIso _
    have hTgt : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace
        ((SSet.const x).app (op ⦋0⦌) a) ((SSet.const x).app (op ⦋0⦌) b)) := by
      rw [hConstApp a, hConstApp b]
      exact (isWeaklyContractible_iff_of_iso (rightMappingSpaceIso x x)).1 hContr
    rw [← geometricEquivalence_iff_homotopyInverse]
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    let K := toKanHomotopyCategory.{u + 1}
    have : IsIso (K.map
        (stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.rightMappingSpace a b))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hSrc
    have : IsIso (K.map
        (stdSimplex.isTerminalObj₀.from
          (LeanFormalizations.Quasicategories.rightMappingSpace
            ((SSet.const x).app (op ⦋0⦌) a) ((SSet.const x).app (op ⦋0⦌) b)))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hTgt
    have htri : LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.const x) a b ≫
        stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have htri' : K.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.const x) a b) ≫
        K.map (stdSimplex.isTerminalObj₀.from _) =
        K.map (stdSimplex.isTerminalObj₀.from _) := by
      rw [← Functor.map_comp, htri]
    have : IsIso (K.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.const x) a b) ≫
        K.map (stdSimplex.isTerminalObj₀.from _)) := htri'.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (K.map (stdSimplex.isTerminalObj₀.from _))

set_option backward.isDefEq.respectTransparency false in
/-- The endomorphism mapping space `rightMappingSpace (𝟙 𝒮) (𝟙 𝒮)` in `Fun(𝒮, 𝒮)` is weakly
contractible, by HTT Theorem 5.1.5.6. -/
private theorem isWeaklyContractible_rightMappingSpace_id_spaces :
    IsWeaklyContractible
      (rightMappingSpace (C := (ihom spaces.{u}).obj spaces.{u})
        (functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u}))
        (functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u}))) := by
  have hColimS : PresheafUniversalProperty.AdmitsSmallColimits spaces.{u} :=
    fun {_} _ d ↦ exists_colimitDiagram_spaces d
  have hEquiv := PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction
    (Δ[0] : SSet.{u}) hColimS
  let colimSub := PresheafUniversalProperty.colimitPreservingFunctors (Δ[0] : SSet.{u}) spaces.{u}
  have : (colimSub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom (printedPresheaves (Δ[0] : SSet.{u}))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : ((ihom spaces.{u}).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let ePre : ((ihom spaces.{u}).obj spaces.{u}) ≅
      ((ihom (printedPresheaves (Δ[0] : SSet.{u}))).obj spaces.{u}) :=
    (internalHom.mapIso presheaves.pointIso.{u}.op).app spaces.{u}
  let vId : ((ihom spaces.{u}).obj spaces.{u}) _⦋0⦌ :=
    functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u})
  let vPre : ((ihom (printedPresheaves (Δ[0] : SSet.{u}))).obj spaces.{u}) _⦋0⦌ :=
    functionSpaceVertexEquiv _ _ (presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u})
  have hePreApp : ePre.hom.app (op ⦋0⦌) vId = vPre :=
    functionSpaceVertexEquiv_pre presheaves.pointIso.{u}.hom (𝟙 spaces.{u})
  have hPresId : PresheafUniversalProperty.PreservesSmallColimits
      (presheaves.pointIso.{u}.hom ≫ 𝟙 spaces.{u}) := by
    intro K _ q hq
    rw [Category.comp_id]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso presheaves.pointIso.{u}.hom) q).2 hq
  let vColim : (colimSub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨vPre, (mem_fullSubcategory_obj_zero _ _).2 (by
      change PresheafUniversalProperty.PreservesSmallColimits
        ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ _))
      rwa [Equiv.symm_apply_apply])⟩
  have h1 : IsWeaklyContractible (rightMappingSpace vId vId) ↔
      IsWeaklyContractible (rightMappingSpace vPre vPre) := by
    have hMap : HasSimplicialHomotopyInverse (rightMappingSpaceMap ePre.hom vId vId) :=
      (rightMappingInverse_iff_shared ePre.hom vId vId).2
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
          (categoricalEquivalences.of_isIso ePre.hom)).2 vId vId)
    have : (rightMappingSpace vId vId).KanComplex := rightMappingSpace_kanComplex _ _
    have : (rightMappingSpace (ePre.hom.app (op ⦋0⦌) vId) (ePre.hom.app (op ⦋0⦌) vId)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hEq := (geometricEquivalence_iff_homotopyInverse _).2 hMap
    have hIff := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hEq
    simpa only [hePreApp] using hIff
  have h2 : IsWeaklyContractible (rightMappingSpace vColim vColim) ↔
      IsWeaklyContractible (rightMappingSpace vPre vPre) := by
    have : IsIso (rightMappingSpaceMap colimSub.ι vColim vColim) :=
      isIso_bookRightMap_full _ vColim vColim
    exact isWeaklyContractible_iff_of_iso (asIso (rightMappingSpaceMap colimSub.ι vColim vColim))
  let Φ : (colimSub : SSet.{u + 1}) ⟶ spaces.{u} :=
    PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{u}) spaces.{u} ≫ evalPointIso.{u}.hom
  have hΦEquiv : categoricalEquivalences Φ :=
    categoricalEquivalences.comp_mem _ _ hEquiv (categoricalEquivalences.of_isIso evalPointIso.{u}.hom)
  have h3 : IsWeaklyContractible (rightMappingSpace vColim vColim) ↔
      IsWeaklyContractible (rightMappingSpace (Φ.app (op ⦋0⦌) vColim) (Φ.app (op ⦋0⦌) vColim)) := by
    have hMap : HasSimplicialHomotopyInverse (rightMappingSpaceMap Φ vColim vColim) :=
      (rightMappingInverse_iff_shared Φ vColim vColim).2
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hΦEquiv).2
          vColim vColim)
    have : (rightMappingSpace vColim vColim).KanComplex := rightMappingSpace_kanComplex _ _
    have : (rightMappingSpace (Φ.app (op ⦋0⦌) vColim) (Φ.app (op ⦋0⦌) vColim)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      ((geometricEquivalence_iff_homotopyInverse _).2 hMap)
  have hΦVal : Φ.app (op ⦋0⦌) vColim =
      (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom).app (op ⦋0⦌)
        (ULift.up (stdSimplex.obj₀Equiv.symm 0)) := by
    change evalPointIso.{u}.hom.app (op ⦋0⦌)
      (((pre (printedYonedaEmbedding (Δ[0] : SSet.{u}))).app spaces.{u}).app (op ⦋0⦌) vPre) = _
    rw [functionSpaceVertexEquiv_pre, evalPointIso_hom_app]
    simp only [Category.comp_id]
  have hFinal : IsFinal spaces.{u} (Φ.app (op ⦋0⦌) vColim) := by
    rw [hΦVal]
    exact isFinal_of_nonempty_iso isFinal_onePointSpace.{u} ⟨printedPointYonedaIsoOnePoint.{u}.symm⟩
  have hrlp := (LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace
    (Φ.app (op ⦋0⦌) vColim)).1 hFinal (Φ.app (op ⦋0⦌) vColim)
  have : (LeanFormalizations.Quasicategories.rightMappingSpace
      (Φ.app (op ⦋0⦌) vColim) (Φ.app (op ⦋0⦌) vColim)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hContrShared : IsWeaklyContractible
      (LeanFormalizations.Quasicategories.rightMappingSpace
        (Φ.app (op ⦋0⦌) vColim) (Φ.app (op ⦋0⦌) vColim)) :=
    (isWeaklyContractible_iff_shared _).2
      ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).2 hrlp)
  have hContrBook : IsWeaklyContractible
      (rightMappingSpace (Φ.app (op ⦋0⦌) vColim) (Φ.app (op ⦋0⦌) vColim)) :=
    (isWeaklyContractible_iff_of_iso (rightMappingSpaceIso _ _)).2 hContrShared
  exact h1.2 (h2.1 (h3.2 hContrBook))

/-- Positive contrast: `Fun_*(𝒮, 𝒮)` IS essentially `u`-small. -/
theorem isEssentiallySmallQuasicategory_funLower_spaces :
    IsEssentiallySmallQuasicategory.{u} (funLower spaces.{u} spaces.{u} : SSet.{u + 1}) := by
  have := functorSimplicialSet_quasicategory spaces.{u} spaces.{u}
  have := quasicategory_funLower spaces.{u} spaces.{u}
  let x₀ : (funLower spaces.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u}),
      mem_funLower_obj_zero.2 (by
        rw [Equiv.symm_apply_apply]
        have h := idGeometricMorphismSpaces_pushforward.{u}
        exact ⟨idGeometricMorphismSpaces.{u}.inverseImage,
          h ▸ idGeometricMorphismSpaces.{u}.adjunction,
          idGeometricMorphismSpaces.{u}.leftExact⟩)⟩
  refine isEssentiallySmallQuasicategory_of_contractible_point x₀ (fun y ↦ ?_) ?_
  · obtain ⟨g, hadj, hlex⟩ := mem_funLower_obj_zero.1 y.property
    let φ : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} :=
      { sourceTopos := isInfinityTopos_spaces.{u}
        targetTopos := isInfinityTopos_spaces.{u}
        pushforward := (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm y.val
        inverseImage := g
        adjunction := hadj
        leftExact := hlex }
    have hHom : AreHomotopic (𝟙 spaces.{u}) φ.pushforward :=
      (areHomotopic_pushforward_id_of_spaces φ).symm
    have hff : SimplicialMap.IsFullyFaithful (funLower spaces.{u} spaces.{u}).ι :=
      isFullyFaithful_fullSubcategory_ι _
    obtain ⟨ff⟩ := hff.ordinary
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hHom
    obtain ⟨e⟩ := hHom
    have hy : functionSpaceVertexEquiv spaces.{u} spaces.{u} φ.pushforward = y.val :=
      Equiv.apply_symm_apply _ y.val
    rw [hy] at e
    exact ⟨ff.preimageIso
      (eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower spaces.{u} spaces.{u}).ι x₀) ≪≫ e ≪≫
        eqToIso (SSet.mapHomotopyCategory_obj_mk (funLower spaces.{u} spaces.{u}).ι y).symm)⟩
  · have : IsIso (rightMappingSpaceMap (funLower spaces.{u} spaces.{u}).ι x₀ x₀) :=
      isIso_bookRightMap_full _ x₀ x₀
    exact (isWeaklyContractible_iff_of_iso
      (asIso (rightMappingSpaceMap (funLower spaces.{u} spaces.{u}).ι x₀ x₀))).2
        isWeaklyContractible_rightMappingSpace_id_spaces

/-- Positive contrast: the homotopy category of `Fun_*(𝒮, 𝒮)` IS essentially `u`-small. -/
theorem essentiallySmall_homotopyCategory_funLower_spaces :
    EssentiallySmall.{u} (funLower spaces.{u} spaces.{u} : SSet.{u + 1}).HomotopyCategory := by
  have := quasicategory_funLower spaces.{u} spaces.{u}
  exact essentiallySmall_homotopyCategory_of_isEssentiallySmallQuasicategory
    isEssentiallySmallQuasicategory_funLower_spaces

/-- Positive contrast: `Fun^*(𝒮, 𝒮)` IS essentially `u`-small. -/
theorem isEssentiallySmallQuasicategory_inverseImageFunctors_spaces :
    IsEssentiallySmallQuasicategory.{u}
      (inverseImageFunctors spaces.{u} spaces.{u} : SSet.{u + 1}) := by
  have := functorSimplicialSet_quasicategory spaces.{u} spaces.{u}
  have := quasicategory_inverseImageFunctors spaces.{u} spaces.{u}
  have hIdInv : IsInverseImageFunctor (𝟙 spaces.{u}) :=
    ⟨fun {_} _ q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
      isLeftExact_of_isIso (𝟙 spaces.{u})⟩
  let x₀ : (inverseImageFunctors spaces.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    inverseImageVertex hIdInv
  refine isEssentiallySmallQuasicategory_of_contractible_point x₀ (fun y ↦ ?_) ?_
  · have hInv : IsInverseImageFunctor
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm y.val) :=
      mem_inverseImageFunctors.1 y.property
    have hHom : AreHomotopic (𝟙 spaces.{u})
        ((functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm y.val) :=
      (areHomotopic_id_of_isInverseImageFunctor_spaces hInv).symm
    have hff : SimplicialMap.IsFullyFaithful (inverseImageFunctors spaces.{u} spaces.{u}).ι :=
      isFullyFaithful_fullSubcategory_ι _
    obtain ⟨ff⟩ := hff.ordinary
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply] at hHom
    obtain ⟨e⟩ := hHom
    exact ⟨ff.preimageIso
      (eqToIso (SSet.mapHomotopyCategory_obj_mk
        (inverseImageFunctors spaces.{u} spaces.{u}).ι x₀) ≪≫ e ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk
        (inverseImageFunctors spaces.{u} spaces.{u}).ι y).symm)⟩
  · have : IsIso (rightMappingSpaceMap (inverseImageFunctors spaces.{u} spaces.{u}).ι x₀ x₀) :=
      isIso_bookRightMap_full _ x₀ x₀
    exact (isWeaklyContractible_iff_of_iso
      (asIso (rightMappingSpaceMap (inverseImageFunctors spaces.{u} spaces.{u}).ι x₀ x₀))).2
        isWeaklyContractible_rightMappingSpace_id_spaces

/-- Positive contrast: the homotopy category of `Fun^*(𝒮, 𝒮)` IS essentially `u`-small. -/
theorem essentiallySmall_homotopyCategory_inverseImageFunctors_spaces :
    EssentiallySmall.{u}
      (inverseImageFunctors spaces.{u} spaces.{u} : SSet.{u + 1}).HomotopyCategory := by
  have := quasicategory_inverseImageFunctors spaces.{u} spaces.{u}
  exact essentiallySmall_homotopyCategory_of_isEssentiallySmallQuasicategory
    isEssentiallySmallQuasicategory_inverseImageFunctors_spaces

end

end HigherToposTheory.GeometricMorphismsNotSmall
