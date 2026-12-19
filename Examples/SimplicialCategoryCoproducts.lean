module

import HigherToposTheory.Chapter1.SimplicialCategoryCoproducts
import HigherToposTheory.Chapter1.RealizedLiftingTests
import LeanFormalizations.Quasicategories.SimplicialWalkingArrow

open CategoryTheory Limits MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.SimplicialCategoryCoproduct
open LeanFormalizations.Quasicategories SimplicialWalkingArrow
open scoped Simplicial

private abbrev K : SSet.{0} := Λ[1, 0]
private abbrev L : SSet.{0} := Δ[1]
private abbrev A : SmallSimplicialCategory := asSCat K
private abbrev B : SmallSimplicialCategory := asSCat L
private noncomputable abbrev f : A ⟶ B := walkingSimplicialArrow.map (horn 1 0).ι

private theorem hf : SimplicialFunctor.IsGeometricEquivalence f := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rintro (a | a) (b | b)
    · change IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 (𝟙_ SSet.{0})))
      infer_instance
    · change IsIso (simplicialGeometricWeakEquivalences.Q.map (horn 1 0).ι)
      exact Localization.inverts _ _ _ <|
        simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions.horn_ι 0)
    · change IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 ((⊥ :
        (𝟙_ SSet.{0}).Subcomplex) : SSet.{0})))
      infer_instance
    · change IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 (𝟙_ SSet.{0})))
      infer_instance
  · apply Functor.essSurj_of_surj
    rintro (a | a)
    · exact ⟨SimplicialComponents.of (.source : A), rfl⟩
    · exact ⟨SimplicialComponents.of (.target : A), rfl⟩

private abbrev oldSource : adjoinIsolated B Bool := (oldInclusion B Bool).obj .source
private abbrev firstIsolated : adjoinIsolated B Bool := ⟨some false, PUnit.unit⟩
private abbrev secondIsolated : adjoinIsolated B Bool := ⟨some true, PUnit.unit⟩

-- The old forward Hom changes from the endpoint horn to the interval, and
-- the two distinct added vertices have empty cross Homs, even to the old summand.
example :
    IsPushout (oldInclusion A Bool) f (adjoinMap f Bool) (oldInclusion B Bool) ∧
      SimplicialFunctor.IsGeometricEquivalence (adjoinMap f Bool) ∧
      Nonempty (IsInitial (oldSource ⟶[SSet.{0}] firstIsolated)) ∧
      Nonempty (IsInitial (firstIsolated ⟶[SSet.{0}] secondIsolated)) :=
  ⟨isPushout_adjoinMap f Bool, adjoinMap_isGeometricEquivalence f Bool hf,
    ⟨isInitial_hom_of_ne (isolatedFamily B) (by decide)⟩,
    ⟨isInitial_hom_of_ne (isolatedFamily B) (by decide)⟩⟩
