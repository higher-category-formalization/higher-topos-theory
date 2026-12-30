module

public import LeanFormalizations.Quasicategories.ExInfinityFibrant
public import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Ex∞ completion of simplicial enrichments

The actual Ex sequence preserves finite products and its stage-zero unit is bijective
on vertices. Transporting enrichment along it gives Kan mapping complexes and keeps
the original ordinary category.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace HigherToposTheory.HypercoverExInfinity

open LeanFormalizations.Quasicategories

universe u v h

noncomputable section

/-- The monoidal structure on the actual sequential Ex∞ for the existing simplicial
cartesian tensor. Its finite-limit preservation comes from the pinned Shared construction. -/
scoped instance exInfinityMonoidal : exInfinity.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

theorem tensorComparison (A B : SSet.{u}) :
    Functor.LaxMonoidal.μ exInfinity A B = (prodComparisonIso exInfinity A B).inv :=
  Functor.Monoidal.μ_of_cartesianMonoidalCategory _ _ _

theorem terminalComparison :
    Functor.LaxMonoidal.ε exInfinity.{u} = (preservesTerminalIso exInfinity.{u}).inv :=
  Functor.Monoidal.ε_of_cartesianMonoidalCategory _

theorem unitAtTerminal :
    exInfinityUnit.{u}.app (𝟙_ SSet.{u}) = Functor.LaxMonoidal.ε exInfinity := by
  simpa using (NatTrans.IsMonoidal.unit (τ := exInfinityUnit.{u}))

theorem unitAtProduct (A B : SSet.{u}) :
    exInfinityUnit.app (A ⊗ B) =
      (exInfinityUnit.app A ⊗ₘ exInfinityUnit.app B) ≫
        Functor.LaxMonoidal.μ exInfinity A B := by
  simpa using (NatTrans.IsMonoidal.tensor (τ := exInfinityUnit.{u}) A B)

abbrev Completed (D : Type v) := TransportEnrichment exInfinity.{u} D

section Enriched

variable {D : Type v} [EnrichedCategory SSet.{u} D]

theorem hom_eq (x y : D) :
    ((show Completed.{u} D from x) ⟶[SSet.{u}] (show Completed.{u} D from y)) =
      exInfinity.obj (x ⟶[SSet.{u}] y) := rfl

theorem kan_hom (x y : Completed.{u} D) : (x ⟶[SSet.{u}] y).KanComplex :=
  kanComplex_exInfinity _

/-- The enriched functor with the original objects and the actual stage-zero inclusion on homs. -/
def unit : EnrichedFunctor SSet.{u} D (Completed.{u} D) where
  obj x := x
  map x y := exInfinityUnit.app (x ⟶[SSet.{u}] y)
  map_id x := by
    change eId SSet.{u} x ≫ exInfinityUnit.app _ =
      Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map (eId SSet.{u} x)
    rw [← unitAtTerminal]
    exact exInfinityUnit.naturality (eId SSet.{u} x)
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ exInfinityUnit.app _ =
      (exInfinityUnit.app _ ⊗ₘ exInfinityUnit.app _) ≫
        Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (eComp SSet.{u} x y z)
    rw [← Category.assoc, ← unitAtProduct]
    exact exInfinityUnit.naturality (eComp SSet.{u} x y z)

end Enriched

def pointEquiv (A : SSet.{u}) : ((𝟙_ SSet.{u}) ⟶ A) ≃ A _⦋0⦌ :=
  (Iso.homCongr
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm
    (Iso.refl A)).trans SSet.yonedaEquiv

private theorem pointEquiv_comp {A B : SSet.{u}} (p : (𝟙_ SSet.{u}) ⟶ A) (f : A ⟶ B) :
    pointEquiv B (p ≫ f) = f.app (op ⦋0⦌) (pointEquiv A p) := by
  change SSet.yonedaEquiv (_ ≫ (p ≫ f)) = f.app (op ⦋0⦌) (SSet.yonedaEquiv (_ ≫ p))
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- Ex∞ retains precisely the original global points, via its actual unit. -/
@[no_expose]
def points (A : SSet.{u}) :
    ((𝟙_ SSet.{u}) ⟶ A) ≃ ((𝟙_ SSet.{u}) ⟶ exInfinity.obj A) :=
  letI := isIso_exInfinityUnit_app_zero A
  (pointEquiv A).trans <|
    (asIso ((exInfinityUnit.app A).app (op ⦋0⦌))).toEquiv.trans
      (pointEquiv (exInfinity.obj A)).symm

theorem points_apply (A : SSet.{u}) (p : (𝟙_ SSet.{u}) ⟶ A) :
    points A p = p ≫ exInfinityUnit.app A := by
  apply (pointEquiv (exInfinity.obj A)).injective
  rw [pointEquiv_comp]
  exact (pointEquiv (exInfinity.obj A)).apply_symm_apply _

section Ordinary

variable {D : Type v} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{u} D]

/-- The ordinary arrows of the completed enrichment are literally the original arrows. -/
scoped instance completedOrdinary : EnrichedOrdinaryCategory SSet.{u} (Completed.{u} D) :=
  TransportEnrichment.enrichedOrdinaryCategory D exInfinity points fun A p => by
    rw [points_apply, ← unitAtTerminal]
    exact exInfinityUnit.naturality p

theorem completedPoint {x y : D} (f : x ⟶ y) :
    eHomEquiv SSet.{u} (C := Completed.{u} D)
      (X := (show Completed.{u} D from x)) (Y := (show Completed.{u} D from y)) f =
      eHomEquiv SSet.{u} (C := D) f ≫ exInfinityUnit.app (x ⟶[SSet.{u}] y) :=
  points_apply _ _

/-- Precomposition by the retained ordinary refinement is Ex∞ of original precomposition. -/
theorem precomp {x y : D} (f : x ⟶ y) (z : D) :
    eHomWhiskerRight SSet.{u} (C := Completed.{u} D)
      (X := (show Completed.{u} D from x)) (X' := (show Completed.{u} D from y)) f
      (show Completed.{u} D from z) =
      exInfinity.map (eHomWhiskerRight SSet.{u} f z) := by
  let B := y ⟶[SSet.{u}] z
  let p := eHomEquiv SSet.{u} (C := D) f
  have hp : eHomEquiv SSet.{u} (C := Completed.{u} D)
      (X := (show Completed.{u} D from x)) (Y := (show Completed.{u} D from y)) f =
      Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map p := by
    rw [completedPoint, ← unitAtTerminal]
    exact exInfinityUnit.naturality p
  simp only [eHomWhiskerRight, hp,
    comp_whiskerRight, Category.assoc, Functor.map_comp]
  change (λ_ (exInfinity.obj B)).inv ≫ Functor.LaxMonoidal.ε exInfinity ▷ exInfinity.obj B ≫
      exInfinity.map p ▷ exInfinity.obj B ≫ Functor.LaxMonoidal.μ exInfinity _ B ≫
        exInfinity.map (eComp SSet.{u} x y z) =
    exInfinity.map (λ_ B).inv ≫ exInfinity.map (p ▷ B) ≫ exInfinity.map (eComp SSet.{u} x y z)
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

end Ordinary

end

end HigherToposTheory.HypercoverExInfinity
