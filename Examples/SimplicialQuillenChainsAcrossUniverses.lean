module

import all Examples.SimplicialQuillenEquivalenceChains
import HigherToposTheory.Appendix.SimplicialQuillenChainsAcrossUniverses

/-!
A chain of simplicial Quillen equivalences whose endpoints have their objects in different
universes. It starts at the walking arrow with all morphisms as cofibrations, with objects in
`Type 0`, passes backwards to the walking arrow with only the isomorphisms as cofibrations,
then forwards to the category `false ⟶ true`, and ends at the object presentation of that
category in `Type 1`. The relation `SimplicialModelCat.IsJoinedTo` cannot express this chain,
since it requires all vertices to have their objects in one universe.

The weak equivalences still matter. The walking arrow with only the isomorphisms as weak
equivalences is not joined to the first three categories by a chain across universes with
interior vertices in `Type 0`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory Bifibrant)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The category `false ⟶ true` with its objects placed in `Type 1`. -/
private abbrev largeBoolCat : SimplicialModelCat.{0, 1} :=
  SimplicialModelCat.liftObjects.{0, 0, 1} boolCat

/-- The last step changes the object universe. -/
private theorem bool_largeBool : boolCat.IsQuillenEquivalentToAcross largeBoolCat :=
  boolCat.isQuillenEquivalentToAcross_liftObjects

/-- A chain with one endpoint in `Type 0` and the other in `Type 1`. The first step points
backwards and the interior vertices are `fewCat` and `boolCat`. -/
private theorem many_largeBool :
    SimplicialModelCat.IsJoinedToAcross.{0, 0, 1, 0} manyCat largeBoolCat :=
  ⟨fewCat, boolCat, .inr few_many, few_bool.isJoinedTo, .inl bool_largeBool⟩

/-- The chain gives an equivalence of the underlying ∞-categories, after the simplices of the
first are placed in the universe of the second. -/
example : ∃ f : (SSet.uliftFunctor.{1, 0}).obj manyCat.bifibrantNerve ⟶
    (SSet.uliftFunctor.{1, 1}).obj largeBoolCat.bifibrantNerve, categoricalEquivalences f :=
  many_largeBool.exists_categoricalEquivalence

/-- The chain corresponds to a bundled chain between the object presentations in `Type 1`. -/
example : (SimplicialModelCat.liftObjects.{0, 0, 1} manyCat).IsJoinedTo
    (SimplicialModelCat.liftObjects.{0, 1, 1} largeBoolCat) :=
  many_largeBool.liftObjects

/-- A single step across universes is not a step of the bundled relation, but a step within
one universe is. -/
example : fewCat.IsQuillenEquivalentToAcross boolCat :=
  SimplicialModelCat.isQuillenEquivalentToAcross_iff.2 few_bool

/-- Within one universe the bundled chain of the earlier example is a chain across universes. -/
example : SimplicialModelCat.IsJoinedToAcross.{0, 0, 0, 0} manyCat boolCat :=
  many_bool.isJoinedToAcross

/-- The weak equivalences matter: no chain across universes with interior vertices in `Type 0`
joins `fewCat` to `trivialCat`. -/
example : ¬ SimplicialModelCat.IsJoinedToAcross.{0, 0, 0, 0} fewCat trivialCat := by
  intro h
  obtain ⟨f, hf⟩ :=
    (SimplicialModelCat.isJoinedToAcross_iff_isJoinedTo.1 h).exists_categoricalEquivalence
  have hE : (mapHomotopyCategory f).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2
      hf).isEquivalence_mapHomotopyCategory
  have hs (a b : fewCat.bifibrantNerve _⦋0⦌) : a = b :=
    (simplicialNerveVertexEquiv _).injective
      (Subtype.ext ((eq_zero _).trans (eq_zero _).symm))
  have hi (a b : trivialCat.bifibrantNerve.HomotopyCategory) : Nonempty (a ≅ b) := by
    let F := mapHomotopyCategory f
    have h : F.objPreimage a = F.objPreimage b := HomotopyCategory.objEquiv.injective (hs _ _)
    exact ⟨(F.objObjPreimageIso a).symm ≪≫ eqToIso (congrArg F.obj h) ≪≫ F.objObjPreimageIso b⟩
  let : ModelCategory (Underlying (Fin 2)) := trivialModelStructure _
  let v (i : Fin 2) : trivialCat.bifibrantNerve.HomotopyCategory := HomotopyCategory.mk
    ((simplicialNerveVertexEquiv _).symm
      (bifibrantObject (P := Fin 2) ((originalInverse (Fin 2)).obj i)))
  obtain ⟨e⟩ := hi (v 0) (v 1)
  have h₁ : (0 : Fin 2) = 1 := eq_of_localized_iso (P := Fin 2)
    (x := (originalInverse (Fin 2)).obj 0) (y := (originalInverse (Fin 2)).obj 1)
    ((bifibrantNerveToLocalization (C := Disc (Fin 2)) (latticeModel (P := Fin 2))).mapIso e)
  exact absurd h₁ (by decide)
