module

import all Examples.SpacesCotensorPoints
import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.GeometricKanLifting

/-!
# Discrete sets need not preserve geometric realizations

In [HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530)
(April 2017, printed p. 512), changing the codomain from sets to spaces changes the
realization test. The levels of the nerve of the two-element group have singleton colimit
in sets. Regarded as discrete spaces, their homotopy colimit maps isomorphically to the
diagonal, which is the group nerve itself. The comparison to the image of the chosen
Set-colimit cannot be an isomorphism: otherwise the nonextendible boundary loop from
`Examples.SpacesCotensorPoints` would have a filler.

Adapted from [Yonoha's implementation handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3724#issuecomment-7973933895).
This example concerns only the discrete embedding, not either projectivity criterion.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace DiscreteSetRealizationExample

noncomputable section

abbrev discreteRows (K : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} := K ⋙ Functor.const _
abbrev point : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u+1}

abbrev pointCocone (K : SSet.{u}) : Cocone K where
  pt := PUnit
  ι := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }

def pointCoconeIsColimit (K : SSet.{u}) [Unique (K _⦋0⦌)] : IsColimit (pointCocone K) where
  desc c := ↾fun _ ↦ c.ι.app (op ⦋0⦌) default
  fac c j := by
    apply ConcreteCategory.hom_ext
    intro x
    let v : j ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ j.unop 0).op
    exact (congrArg (c.ι.app (op ⦋0⦌)) (Subsingleton.elim _ (K.map v x))).trans
      (ConcreteCategory.congr_hom (c.w v) x)
  uniq c m h := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x
    exact ConcreteCategory.congr_hom (h (op ⦋0⦌)) default

def diagIso (K : SSet.{u}) : diagonal.obj (discreteRows K) ≅ K :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

def diagPointMap (K : SSet.{u}) : diagonal.obj (discreteRows K) ⟶ point where
  app n := (pointCocone K).ι.app n
  naturality _ _ _ := rfl

def pointIsTerminal : IsTerminal point.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl })
    (fun _ _ ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact Subsingleton.elim (α := PUnit) _ _)

/-- The degree-n comparison leg is exactly the leg of the image cocone, evaluated in degree n. -/
theorem diagPointMap_eq_cocone_leg (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (diagPointMap K).app n =
      (((Functor.const SimplexCategoryᵒᵖ).mapCocone (pointCocone K)).ι.app n).app n := rfl

section lifting
variable {A B K : SSet.{u}} (i : A ⟶ B) (loop : A ⟶ K)
theorem not_lift_collapse (h : ∀ g : B ⟶ K, i ≫ g ≠ loop) :
    ¬ HasLiftingProperty i (terminal.from K) := by
  intro hi
  let sq : CommSq loop i (terminal.from K) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact h sq.lift sq.fac_left
end lifting

open SpacesCotensorPointsExample
abbrev BG : SSet.{0} := nerve G

/-- Computed on all simplicial operators, not only a reflexive coequalizer. -/
def setColimit : IsColimit (pointCocone BG) := by
  letI : Unique (BG _⦋0⦌) := nerveEquiv.unique
  exact pointCoconeIsColimit BG

/-- The actual boundary square in BG has no filler. -/
theorem noLift : ¬ HasLiftingProperty (boundary 2).ι (terminal.from BG) :=
  not_lift_collapse _ loop loop_not_extends

/-- A weak collapse between these Kan complexes would fill the nonextendible loop. -/
theorem not_iso_collapse : ¬ IsIso (toKanHomotopyCategory.map (terminal.from BG)) := by
  intro h
  have hw := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
    (terminal.from BG)).2 h
  have hr := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration
    (terminal.from BG)).2 hw
  exact noLift (hr (boundary 2).ι (by infer_instance : Mono (boundary 2).ι))

/-- Pull the actual image of the singleton Set-colimit back along the projective resolution. -/
abbrev resolvedPointCocone (K : SSet.{u}) : Cocone (projectiveResolution (discreteRows K)) where
  pt := point
  ι := projectiveResolutionTo (discreteRows K) ≫
    ((Functor.const SimplexCategoryᵒᵖ).mapCocone (pointCocone K)).ι

/-- The canonical realization comparison is induced by the legs of this cocone. -/
def realizationComparison : homotopyColimit (discreteRows BG) ⟶ toKanHomotopyCategory.obj point :=
  toKanHomotopyCategory.map (colimit.desc _ (resolvedPointCocone BG))

/-- Read the comparison on each original stage of the chosen resolution. -/
theorem realizationComparison_leg (j : SimplexCategoryᵒᵖ) :
    toKanHomotopyCategory.map (colimit.ι (projectiveResolution (discreteRows BG)) j) ≫
        realizationComparison = toKanHomotopyCategory.map
          ((projectiveResolutionTo (discreteRows BG)).app j ≫
            ((Functor.const SimplexCategoryᵒᵖ).mapCocone (pointCocone BG)).ι.app j) := by
  rw [realizationComparison, ← Functor.map_comp, colimit.ι_desc]
  rfl

/-- Factor the very same comparison through the diagonal. The maps before localization
agree because their common target is the discrete singleton. -/
theorem realizationComparison_eq_gamma : realizationComparison =
    gamma (discreteRows BG) ≫ toKanHomotopyCategory.map (diagPointMap BG) := by
  let Z := discreteRows BG
  have h : IsIso (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution Z))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (realizationToColimit_projectiveResolution_weak Z)
  apply (cancel_epi (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution Z)))).1
  rw [← Category.assoc, gamma_fac, realizationComparison, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f => toKanHomotopyCategory.map f) (pointIsTerminal.hom_ext _ _)

/-- The discrete embedding does not preserve this geometric realization. -/
theorem realizationComparison_not_isIso : ¬ IsIso realizationComparison := by
  intro h
  rw [realizationComparison_eq_gamma] at h
  let := isIso_gamma (discreteRows BG)
  have : IsIso (toKanHomotopyCategory.map (diagPointMap BG)) := (isIso_comp_left_iff _ _).1 h
  let e := pointIsTerminal.uniqueUpToIso (terminalIsTerminal (C := SSet.{0}))
  have he : terminal.from BG = (diagIso BG).inv ≫ diagPointMap BG ≫ e.hom := terminal.hom_ext _ _
  apply not_iso_collapse
  rw [he, Functor.map_comp, Functor.map_comp]
  infer_instance

end

end DiscreteSetRealizationExample
