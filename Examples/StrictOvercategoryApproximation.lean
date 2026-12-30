module

import HigherToposTheory.Chapter1.StrictOvercategoryApproximation
import HigherToposTheory.Chapter1.TrivialModelStructure

/-!
The indiscrete category on two objects with point mapping simplices and the
trivial model structure is a simplicial model category. Over either object the
strict slice comparison of HTT Remark 1.2.9.1, restricted to the bifibrant
objects of the induced model slice, is a categorical equivalence.

The indiscrete simplicial model category follows
`Examples/SimplicialQuillenEquivalenceNerve.lean`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictOvercategoryApproximation

noncomputable section

private inductive Two | first | second

private instance : Category.{0} Two where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance {X Y : Two} : Unique (X ⟶ Y) := inferInstanceAs (Unique PUnit)

private instance {X Y : Two} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private instance {J : Type} [Category J] : HasLimitsOfShape J Two where
  has_limit F := HasLimit.mk
    ⟨⟨.first, ⟨fun _ ↦ default, by intros; apply Subsingleton.elim⟩⟩,
      ⟨fun _ ↦ default, by intros; apply Subsingleton.elim,
        by intros; apply Subsingleton.elim⟩⟩

private instance {J : Type} [Category J] : HasColimitsOfShape J Two where
  has_colimit F := HasColimit.mk
    ⟨⟨.first, ⟨fun _ ↦ default, by intros; apply Subsingleton.elim⟩⟩,
      ⟨fun _ ↦ default, by intros; apply Subsingleton.elim,
        by intros; apply Subsingleton.elim⟩⟩

private instance : HasLimitsOfSize.{0,0} Two where
  has_limits_of_shape _ := inferInstance

private instance : HasColimitsOfSize.{0,0} Two where
  has_colimits_of_shape _ := inferInstance

private instance : ModelCategory Two := trivialModelStructure Two

private abbrev point : SSet.{0} := 𝟙_ SSet.{0}

private instance (K : SSet.{0}) : Unique (K ⟶ point) where
  default := isTerminalTensorUnit.from K
  uniq _ := isTerminalTensorUnit.hom_ext _ _

private instance : EnrichedOrdinaryCategory SSet.{0} Two where
  Hom _ _ := point
  id _ := 𝟙 _
  comp _ _ _ := isTerminalTensorUnit.from _
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _
  homEquiv := Equiv.ofUnique _ _
  homEquiv_id _ := Subsingleton.elim _ _
  homEquiv_comp _ _ := Subsingleton.elim _ _

private def twoTensors : SimplicialTensorCotensor (C := Two) where
  tensor := Functor.const _
  cotensor := (Functor.const _).obj (𝟭 Two)
  tensorHom := ParametrizedAdjunction.mk'
    (fun X ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun K _ ↦ Equiv.ofUnique _ (K ⟶ point)
        homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
        homEquiv_naturality_right := by
          intro K X Y f g
          exact Subsingleton.elim (α := K ⟶ point) _ _ })
    (by
      intro X X' f K Y g
      exact Subsingleton.elim (α := K ⟶ point) _ _)
  tensorCotensor := ParametrizedAdjunction.mk'
    (fun _ ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
        homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
        homEquiv_naturality_right := by intros; apply Subsingleton.elim })
    (by intros; apply Subsingleton.elim)
  isIso_tensor X Y K := by
    change IsIso (X := point) (Y := (ihom K).obj point) _
    exact isIso_of_isTerminal isTerminalTensorUnit
      (isTerminalTensorUnit.isTerminalObj (ihom K)) _
  isIso_cotensor X Y K := by
    change IsIso (X := point) (Y := (ihom K).obj point) _
    exact isIso_of_isTerminal isTerminalTensorUnit
      (isTerminalTensorUnit.isTerminalObj (ihom K)) _

private theorem twoCompatible : IsSimplicialModelCategory.{0} Two := by
  refine ⟨twoTensors, ?_, ?_⟩
  · intro A B K L i j hi hj
    exact ⟨trivial⟩
  · intro A B K L i j hi hj hw
    exact (mem_trivialCofibrations_iff _).2
      ⟨⟨trivial⟩, (trivialModelStructure_weakEquivalence_iff Two _).2 inferInstance⟩

private theorem bifibrant (X : Two) : IsCofibrant X ∧ IsFibrant X := ⟨⟨trivial⟩, ⟨trivial⟩⟩

attribute [local instance] BifibrantSliceNerve.liftedModelCategory

example (X : Two) : SimplicialMap.IsCategoricalEquivalence
    (StrictOvercategory.bifibrantComparison (BifibrantSliceNerve.liftedApex Two X (bifibrant X))) :=
  StrictOvercategory.isCategoricalEquivalence_bifibrantComparisonInObjectUniverse Two
    twoCompatible X (bifibrant X)

end

end HigherToposTheory.Examples.StrictOvercategoryApproximation
