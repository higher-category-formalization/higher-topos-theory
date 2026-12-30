module

import HigherToposTheory.Chapter4.WeakExponentialLimit.CombinatorialTransfer
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationCounterexample
import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement
import HigherToposTheory.Chapter1.WeakExponentialInvariance
import Mathlib.CategoryTheory.Limits.Lattice
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput

/-!
# A moving fixture for HTT Proposition A.3.6.15

On the chain `A = Fin 4` with the trivial model structure (HTT Example A.2.1.2), the
categorical product is the minimum. Take `X = 1`, `Y = (0, 1, 3, 3)` and
`Z(a) = (Y(a) ⇒ 1) = (3, 3, 1, 1)`, with `P(a, b) = Z(a) ⊓ Y(b)` and its two projections and
evaluation. All four hypotheses of the printed statement hold, the diagram `Z` is not constant
on the elements below the top, and `isHomotopyLimit_zCone` gives the homotopy limit.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite OrderDual
open HigherToposTheory HigherToposTheory.WeakExponentialLimit

namespace WeakExponentialPrintedStatementExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev A := Fin 4

local instance : ModelCategory A := trivialModelStructure A
local instance (W : A) : IsFibrant W := (isFibrant_iff W).2 (trivialModelStructure_fibration _ _)
local instance : IsLocallyPresentable.{0} A :=
  HomotopyLeftKanReplacement.isLocallyPresentable_of_finite A
local instance (W : MorphismProperty A) : IsSmall.{0} W := ⟨inferInstance⟩
local instance : (𝟭 A).IsLocalization (weakEquivalences A) :=
  CategoryTheory.Functor.IsLocalization.for_id _ fun _ _ _ h ↦ h

local notation "Q" => MorphismProperty.Q (weakEquivalences A)

private instance : (Q).IsEquivalence := by
  have : (Q ⋙ Localization.Construction.lift (𝟭 A)
      (Localization.inverts (𝟭 A) (weakEquivalences A))).IsEquivalence := by
    rw [Localization.Construction.fac]
    infer_instance
  exact CategoryTheory.Functor.isEquivalence_of_comp_right (Q)
    (Localization.Construction.lift (𝟭 A) (Localization.inverts (𝟭 A) (weakEquivalences A)))

/-- Heyting implication on the chain. -/
private def implication (a b : A) : A := if a ≤ b then ⊤ else b

private theorem implication_gc (a : A) :
    GaloisConnection (fun b : A ↦ min b a) (implication a) := by
  intro b c
  rw [min_le_iff]
  by_cases h : a ≤ c <;> simp [implication, h]

/-- `Y = (0, 1, 3, 3)`. -/
private def fixtureY : A ⥤ A :=
  (show Monotone (fun a : A ↦ if a ≤ 1 then a else 3) from by
    intro a b hab
    dsimp
    split_ifs with ha hb hb
    · exact hab
    · exact le_top
    · exact absurd (hab.trans hb) ha
    · exact le_rfl).functor

/-- `Z(a) = (Y(a) ⇒ 1) = (3, 3, 1, 1)`. -/
private def fixtureZ : Aᵒᵖ ⥤ A where
  obj a := implication (fixtureY.obj a.unop) 1
  map {a _} f := homOfLE ((implication_gc _ _ _).1 ((min_le_min_left _
    (leOfHom (fixtureY.map f.unop))).trans ((implication_gc (fixtureY.obj a.unop) _ 1).2 le_rfl)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- `P(a, b) = Z(a) ⊓ Y(b)`. -/
private def fixtureP : Index A ⥤ A where
  obj i := min (fixtureZ.obj (first.obj i)) (fixtureY.obj (second.obj i))
  map f := homOfLE (min_le_min (leOfHom (fixtureZ.map (first.map f)))
    (leOfHom (fixtureY.map (second.map f))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The moving input with the projections of `P(a, b) = Z(a) ⊓ Y(b)` and its evaluation. -/
private def fixture : ModelDiagram A A where
  X := 1
  Y := fixtureY
  Z := fixtureZ
  P := fixtureP
  fst := { app := fun _ ↦ homOfLE (min_le_left _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  snd := { app := fun _ ↦ homOfLE (min_le_right _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  eval :=
    { app := fun i ↦ homOfLE (by
        change min (implication (fixtureY.obj (ofDual i.val.1)) 1) (fixtureY.obj i.val.2) ≤ 1
        have hY : fixtureY.obj i.val.2 ≤ fixtureY.obj (ofDual i.val.1) :=
          leOfHom (fixtureY.map (homOfLE i.property))
        exact (min_le_min_left _ hY).trans
          ((implication_gc (fixtureY.obj (ofDual i.val.1)) _ 1).2 le_rfl))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- Hypothesis (i): the minimum is the categorical product, which is a homotopy product. -/
private theorem fixture_product (i : Index A) :
    PresentsHomotopyProduct (fixture.fst.app i) (fixture.snd.app i) := by
  rw [presentsHomotopyProduct_iff_weakEquivalence, trivialModelStructure_weakEquivalence_iff]
  have h : (fixtureZ.obj (first.obj i) ⨯ fixtureY.obj (second.obj i)) ≤ fixtureP.obj i := by
    rw [CompleteLattice.prod_eq_inf]
    exact le_rfl
  exact ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Hypothesis (ii): each diagonal span is an exponential, by the Heyting adjunction. -/
private theorem fixture_weakExponential (a : A) :
    ExhibitsWeakExponential (prod.lift (fixture.fst.app (diagonal a))
      (fixture.snd.app (diagonal a))) (fixture.eval.app (diagonal a)) := by
  rw [exhibitsWeakExponential_iff_isExponentialSpan, prod.lift_fst, prod.lift_snd,
    isExponentialSpan_map_iff (Q)]
  have h : IsLimit (BinaryFan.mk (fixture.fst.app (diagonal a)) (fixture.snd.app (diagonal a))) :=
    BinaryFan.isLimitMk (fun c ↦ homOfLE (le_min (leOfHom c.fst) (leOfHom c.snd)))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  refine ⟨h, fun W d hd ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun g ↦ ⟨homOfLE ?_,
    Subsingleton.elim _ _⟩⟩⟩
  have hW : min W (fixtureY.obj a) ≤ d.pt :=
    leOfHom (hd.lift (BinaryFan.mk (homOfLE (min_le_left W (fixtureY.obj a)))
      (homOfLE (min_le_right W (fixtureY.obj a)))))
  exact (implication_gc (fixtureY.obj a) W 1).1 (hW.trans (leOfHom g))

/-- Hypothesis (iii): the chain is a frame. -/
private theorem fixture_multiplication : MultiplicationPreservesHomotopyColimitsForAll.{0} A :=
  fun Y _ ↦ multiplicationPreservesHomotopyColimits_trivialModelStructure Y

/-- Hypothesis (iv): `Y(⊤) = 3 = Y(2)` is the colimit of `Y` below the top. -/
private theorem fixture_colimit : ModelIsHomotopyColimit fixture.yCocone := by
  refine ⟨belowTopInclusion ⋙ fixtureY, 𝟙 _, ?_, ?_, ?_⟩
  · intro X Y p hp
    have h (j : BelowTop A) : Y.obj j ≤ X.obj j := by
      have : IsIso (p.app j) := (trivialModelStructure_weakEquivalence_iff _ _).1
        ((weakEquivalence_iff _).2 (hp.2 j))
      exact leOfHom (inv (p.app j))
    refine ⟨fun {_ g} _ ↦ CommSq.HasLift.mk' ⟨g ≫ { app := fun j ↦ homOfLE (h j) }, ?_, ?_⟩⟩
    · exact initial.hom_ext _ _
    · ext j
      exact Subsingleton.elim _ _
  · exact (diagramWeakEquivalences_iff _).2 fun j ↦
      (trivialModelStructure_weakEquivalence_iff _ _).2 (by
        rw [NatTrans.id_app]
        infer_instance)
  · rw [trivialModelStructure_weakEquivalence_iff]
    have h₂ : (belowTopInclusion ⋙ fixtureY).obj ⟨2, by decide⟩ ≤
        colimit (belowTopInclusion ⋙ fixtureY) := leOfHom (colimit.ι _ _)
    have e : fixture.yCocone.pt = (belowTopInclusion ⋙ fixtureY).obj ⟨2, by decide⟩ := by
      decide
    exact ⟨homOfLE (e.le.trans h₂), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **HTT Proposition A.3.6.15 on a moving fixture.** The diagram `Z = (3, 3, 1, 1)` moves
below the top, and the printed statement shows that `Z(⊤) = 1` is its homotopy limit. -/
example : fixture.Z.obj (op 0) ≠ fixture.Z.obj (op 2) ∧ IsHomotopyLimit fixture.zCone :=
  ⟨by decide, isHomotopyLimit_zCone (cofibrations_rlp A) (trivialCofibrations_rlp A) fixture
    fixture_product fixture_weakExponential fixture_multiplication fixture_colimit⟩

end

end WeakExponentialPrintedStatementExamples
