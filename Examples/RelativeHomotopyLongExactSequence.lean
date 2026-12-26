module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.RelativeHomotopyLongExactSequence
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Example: An exact sequence of relative homotopy objects in `spaces`

We instantiate `IsInfinityTopos.exists_relativeHomotopyLongExactSequence` on a concrete composable
pair of morphisms in `spaces.{u}` where every morphism in the triangle is a genuine non-equivalence:

* `f : Bool ⟶ *` collapses the two-point discrete Kan complex to a point,
* `g : * ⟶ Bool` includes the point as `true`,
* `h = g ∘ f : Bool ⟶ Bool` is the constant map to `true`.

Using the `spacesπ₀` functor on `ho(spaces.{u})`, we verify `¬ IsIso (homMk f)`,
`¬ IsIso (homMk g)`, and `¬ IsIso (homMk h)`, and obtain a
`RelativeHomotopyLongExactSequence` in `pointSlice spaces.{u} (spaces.ofKan Bool)` and in the
ordinary topos `discreteObjectsCategory (pointSlice spaces.{u} (spaces.ofKan Bool))`, with all
three term identifications, exactness of the consecutive pairs, and the degree-zero operation with orbit
exactness. The inputs are discrete, so the example has trivial positive-degree homotopy groups.
-/

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open HigherToposTheory
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeHomotopyLongExactSequence

noncomputable section

/-- The two-point discrete Kan complex in `KanCat.{u}`. -/
abbrev boolSpace : KanCat.{u} := discreteKan (ULift.{u} Bool)

/-- Collapse `Bool ⟶ *` in `KanCat.{u}`. -/
def collapseBool : boolSpace.{u} ⟶ onePointSpace.{u} :=
  ⟨(Functor.isTerminalConst _ Types.isTerminalPUnit).from _⟩

/-- Point inclusion `* ⟶ Bool` at `true` in `KanCat.{u}`. -/
def includeTrue : onePointSpace.{u} ⟶ boolSpace.{u} :=
  ⟨discreteKanPoint (⟨true⟩ : ULift.{u} Bool)⟩

/-- Constant map `Bool ⟶ Bool` at `true` in `KanCat.{u}`. -/
def constTrue : boolSpace.{u} ⟶ boolSpace.{u} :=
  collapseBool ≫ includeTrue

/-- Composable triangle `σ : Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g))`
in `spaces.{u}` for any composable morphisms `f, g` in `KanCat.{u}`. -/
def spacesCompStruct {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) := by
  let N := ordinaryToSimplicialNerve KanCat.{u}
  let s : (nerve KanCat.{u}) _⦋2⦌ := ComposableArrows.mk₂ f g
  refine ⟨N.app (op ⦋2⦌) s, ?_, ?_, ?_⟩
  · change spaces.{u}.δ 2 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ f)
    rw [← SSet.δ_naturality_apply N 2 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact Category.comp_id f))
  · change spaces.{u}.δ 0 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ g)
    rw [← SSet.δ_naturality_apply N 0 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl))
  · change spaces.{u}.δ 1 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g))
    rw [← SSet.δ_naturality_apply N 1 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl))

private theorem not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
    {X Y : KanCat.{u}} (p : X ⟶ Y) (h : ¬ Function.Bijective (mapπ₀ p.hom)) :
    ¬ IsIso (homMk (spacesEdgeOfHom p)) := by
  intro hIso
  have hBij : Function.Bijective (spacesπ₀.map (homMk (spacesEdgeOfHom p))) :=
    (isIso_iff_bijective _).1 inferInstance
  have hMap : ∀ c : X.obj.π₀,
      spacesπ₀.map (homMk (spacesEdgeOfHom p)) c = mapπ₀ p.hom c := fun c ↦ by
    change mapπ₀ (spacesHom (spacesEdgeOfHom p)).hom c = mapπ₀ p.hom c
    rw [spacesHom_spacesEdgeOfHom p]
    rfl
  refine h ⟨fun a b hab ↦ hBij.1 ((hMap a).trans (hab.trans (hMap b).symm)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hBij.2 y
  exact ⟨x, (hMap x).symm.trans hx⟩

/-- Collapse `Bool ⟶ *` is not an equivalence in `spaces.{u}` (its `π₀`-map is not injective). -/
theorem not_isIso_collapseBool : ¬ IsIso (homMk (spacesEdgeOfHom collapseBool.{u})) := by
  apply not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
  intro hBij
  have hEq : π₀.mk (X := boolSpace.{u}.obj) (⟨true⟩ : ULift.{u} Bool) =
      π₀.mk (X := boolSpace.{u}.obj) (⟨false⟩ : ULift.{u} Bool) := by
    apply hBij.1
    rw [mapπ₀_mk, mapπ₀_mk]
    rfl
  have hVal := congrArg (π₀.lift (X := boolSpace.{u}.obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hEq
  simp at hVal

/-- Point inclusion `* ⟶ Bool` at `true` is not an equivalence in `spaces.{u}` (its `π₀`-map is
not surjective). -/
theorem not_isIso_includeTrue : ¬ IsIso (homMk (spacesEdgeOfHom includeTrue.{u})) := by
  apply not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
  intro hBij
  obtain ⟨u, hu⟩ := hBij.2 (π₀.mk (X := boolSpace.{u}.obj) (⟨false⟩ : ULift.{u} Bool))
  obtain ⟨v, rfl⟩ := π₀.mk_surjective u
  rw [mapπ₀_mk] at hu
  have hVal := congrArg (π₀.lift (X := boolSpace.{u}.obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hu
  simp [includeTrue, discreteKanPoint] at hVal

/-- Constant map `Bool ⟶ Bool` at `true` is not an equivalence in `spaces.{u}`. -/
theorem not_isIso_constTrue : ¬ IsIso (homMk (spacesEdgeOfHom constTrue.{u})) := by
  apply not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
  intro hBij
  have hEq : π₀.mk (X := boolSpace.{u}.obj) (⟨true⟩ : ULift.{u} Bool) =
      π₀.mk (X := boolSpace.{u}.obj) (⟨false⟩ : ULift.{u} Bool) := by
    apply hBij.1
    rw [mapπ₀_mk, mapπ₀_mk]
    rfl
  have hVal := congrArg (π₀.lift (X := boolSpace.{u}.obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hEq
  simp at hVal

/-- The exact-sequence existence result in `spaces.{u}` for the composable pair
`Bool --collapse--> * --true--> Bool`. All three maps are non-equivalences, and the
result includes the term identifications for the first map and the composite. -/
theorem exists_nontrivial_relativeHomotopyLongExactSequence_spaces :
    ∃ (L : RelativeHomotopyLongExactSequence
        (spacesCompStruct collapseBool.{u} includeTrue.{u})),
      ¬ IsIso (homMk (spacesEdgeOfHom collapseBool.{u})) ∧
      ¬ IsIso (homMk (spacesEdgeOfHom includeTrue.{u})) ∧
      ¬ IsIso (homMk (spacesEdgeOfHom constTrue.{u})) ∧
      (∀ n : ℕ, IsRelativeSphereHomotopyGroup (spacesEdgeOfHom collapseBool.{u}) n
        (boundaryLastVertex n) (L.relObj n).point) ∧
      (∀ n : ℕ, IsRelativeSphereHomotopyGroup (spacesEdgeOfHom constTrue.{u}) n
        (boundaryLastVertex n) (L.compObj n).point) := by
  obtain ⟨L⟩ := IsInfinityTopos.exists_relativeHomotopyLongExactSequence isInfinityTopos_spaces.{u}
    (spacesCompStruct collapseBool.{u} includeTrue.{u})
  exact ⟨L, not_isIso_collapseBool, not_isIso_includeTrue, not_isIso_constTrue,
    L.isRelativeSphereHomotopyGroup_rel, L.isRelativeSphereHomotopyGroup_comp⟩

end

end HigherToposTheory.Examples.RelativeHomotopyLongExactSequence
