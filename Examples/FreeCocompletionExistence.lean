module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# A free cocompletion with relations

Let `A` be a small simplicial set. We freely adjoin colimits of prescribed small shapes, among them
the empty one, subject to the relation that every object of `A` becomes initial
(`exists_isFreeCocompletion_emptyCones`).

The example shows that condition (3) needs its hypothesis. For `A = Δ[1]` there is no morphism
from `1` to `0`, but there is one between their images, so `j` is not fully faithful
(`exists_not_isFullyFaithful`). The empty cones are not colimit diagrams in `Δ[1]`, since `1` is not
initial.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.Examples.FreeCocompletionExistence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The empty cones at the objects of `A`. They become colimit diagrams exactly when all objects of
`A` become initial. -/
def emptyCones (A : SSet.{v}) : DiagramCollection A :=
  {x | ∃ a : A _⦋0⦌, x = ⟨⊥_ SSet.{v}, SSet.const a⟩}

theorem isColimitDiagram_emptyCone_iff {X : SSet.{v}} (q : simplicialRightCone (⊥_ SSet.{v}) ⟶ X) :
    IsColimitDiagram q ↔ IsInitial X (colimitConeApex q) :=
  isColimitDiagram_iff_isInitial_of_isInitial.{v} (K := ⊥_ SSet.{v}) initialIsInitial q

theorem colimitConeApex_const {X K : SSet.{v}} (x : X _⦋0⦌) :
    colimitConeApex (SSet.const x : simplicialRightCone K ⟶ X) = x := by
  change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ SSet.const x) = x
  rw [SSet.comp_const, SSet.yonedaEquiv_const]

theorem carriesToColimits_emptyCones_iff {A D : SSet.{v}} (g : A ⟶ D) :
    CarriesToColimits (emptyCones A) g ↔ ∀ a, IsInitial D (g.app (op ⦋0⦌) a) := by
  have h (a : A _⦋0⦌) : IsColimitDiagram
      ((SSet.const a : simplicialRightCone (⊥_ SSet.{v}) ⟶ A) ≫ g) ↔
        IsInitial D (g.app (op ⦋0⦌) a) := by
    rw [isColimitDiagram_emptyCone_iff, SSet.const_comp, colimitConeApex_const]
  refine ⟨fun H a ↦ (h a).1 (H _ ⟨a, rfl⟩), fun H K p ⟨a, ha⟩ ↦ ?_⟩
  cases ha
  exact (h a).2 (H a)

/-- An instance of **HTT Proposition 5.3.6.2** with relations. -/
theorem exists_isFreeCocompletion_emptyCones (A : SSet.{u}) {𝒦 : ObjectProperty SSet.{u + 1}}
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) (h : 𝒦 (⊥_ SSet.{u + 1})) :
    ∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P),
      IsFreeCocompletion 𝒦 (emptyCones _) j ∧ ∀ a, IsInitial P (j.app (op ⦋0⦌) a) := by
  have : Small.{u} (emptyCones ((SSet.uliftFunctor.{u + 1, u}).obj A)) :=
    small_of_surjective (f := fun a : A _⦋0⦌ ↦ (⟨⟨⊥_ _, SSet.const (ULift.up a)⟩, _, rfl⟩ :
      emptyCones ((SSet.uliftFunctor.{u + 1, u}).obj A))) fun ⟨_, a, ha⟩ ↦
        ⟨a.down, Subtype.ext ha.symm⟩
  have hR : ∀ x ∈ emptyCones ((SSet.uliftFunctor.{u + 1, u}).obj A), 𝒦 x.1 := by
    rintro _ ⟨a, rfl⟩
    exact h
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion h𝒦 hR
  exact ⟨P, j, hj, (carriesToColimits_emptyCones_iff _).1 hj.carriesToColimits⟩

/-- In a free cocompletion which makes all objects of `A` initial there is a morphism between the
images of any two objects of `A`. So `j` is not fully faithful if some objects `a` and `b` of `A`
have no morphism from `a` to `b`: in condition (3) of HTT Proposition 5.3.6.2 the diagrams in `R`
must be colimit diagrams. -/
theorem not_isFullyFaithful {A P : SSet.{v}} [A.Quasicategory] {𝒦 : ObjectProperty SSet.{v}}
    {j : A ⟶ P} (hj : IsFreeCocompletion 𝒦 (emptyCones A) j) {a b : A _⦋0⦌}
    (h : IsEmpty (A.Edge a b)) : ¬ SimplicialMap.IsFullyFaithful j := by
  intro hff
  let := hj.quasicategory
  obtain ⟨ff⟩ := hff.ordinary
  have ha := (carriesToColimits_emptyCones_iff _).1 hj.carriesToColimits a
  obtain ⟨i⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ha).isInitial_homotopyCategory
  obtain ⟨w, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (ff.preimage (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) (i.to _))
  exact h.false w

/-- The hypotheses hold for `A = Δ[1]`: its arrow goes to an equivalence, and `j` is not fully
faithful. -/
theorem exists_not_isFullyFaithful {𝒦 : ObjectProperty SSet.{u + 1}}
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) (h : 𝒦 (⊥_ SSet.{u + 1})) :
    ∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ P),
      IsFreeCocompletion 𝒦 (emptyCones _) j ∧ ¬ SimplicialMap.IsFullyFaithful j := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u})).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion_emptyCones (Δ[1] : SSet.{u}) h𝒦 h
  refine ⟨P, j, hj, not_isFullyFaithful hj (a := ULift.up (stdSimplex.obj₀Equiv.symm 1))
    (b := ULift.up (stdSimplex.obj₀Equiv.symm 0)) ⟨fun e ↦ ?_⟩⟩
  let w : (Δ[1] : SSet.{u}) _⦋1⦌ := e.edge.down
  have h₁ : (Δ[1] : SSet.{u}).δ 1 w = stdSimplex.obj₀Equiv.symm 1 := congrArg ULift.down e.src_eq
  have h₀ : (Δ[1] : SSet.{u}).δ 0 w = stdSimplex.obj₀Equiv.symm 0 := congrArg ULift.down e.tgt_eq
  have hm := (stdSimplex.objEquiv w).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have e₁ : (stdSimplex.objEquiv w).toOrderHom 0 = 1 :=
    congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h₁
  have e₀ : (stdSimplex.objEquiv w).toOrderHom 1 = 0 :=
    congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h₀
  rw [e₁, e₀] at hm
  exact absurd hm (by decide)

end

end HigherToposTheory.Examples.FreeCocompletionExistence
