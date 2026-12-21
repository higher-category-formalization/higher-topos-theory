module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses

/-!
A complete simplicial Quillen input with objects in `Type 0` and simplicial Homs
in `SSet.{1}`. Its tensors and cotensors take every parameter in `SSet.{1}`.
The same construction also checks a pair whose target objects are in `Type 2`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open CartesianMonoidalCategory (isTerminalTensorUnit toUnit)
open Opposite
open scoped Simplicial

noncomputable section

universe v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "V" => SSet.{1}
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{1}

private def PointObjects (T : Type v) : Type v := T

variable {T : Type v} {R : Type w} [Inhabited T] [Inhabited R]

private instance : EnrichedCategory V (PointObjects T) where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := isTerminalTensorUnit.hom_ext _ _
  comp_id _ _ := isTerminalTensorUnit.hom_ext _ _
  assoc _ _ _ _ := isTerminalTensorUnit.hom_ext _ _

private def point : U (PointObjects T) := (default : T)

private instance unitHomUnique (K : V) : Unique (K ⟶ 𝟙_ V) where
  default := toUnit K
  uniq _ := isTerminalTensorUnit.hom_ext _ _

private instance pointHomUnique (X Y : U (PointObjects T)) : Unique (X ⟶ Y) where
  default := ForgetEnrichment.homOf V (𝟙 _)
  uniq f := congrArg (ForgetEnrichment.homOf V)
    (isTerminalTensorUnit.hom_ext (ForgetEnrichment.homTo V f) (𝟙 _))

private instance pointLimits : HasFiniteLimits (U (PointObjects T)) where
  out _ _ _ := ⟨fun _ ↦ ⟨⟨
    { pt := point
      π := { app := fun _ ↦ default, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } },
    { lift := fun _ ↦ default
      fac := fun _ _ ↦ Subsingleton.elim _ _
      uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩⟩⟩

private instance pointColimits : HasFiniteColimits (U (PointObjects T)) where
  out _ _ _ := ⟨fun _ ↦ ⟨⟨
    { pt := point
      ι := { app := fun _ ↦ default, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } },
    { desc := fun _ ↦ default
      fac := fun _ _ ↦ Subsingleton.elim _ _
      uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩⟩⟩

private instance pointIsIso {X Y : U (PointObjects T)} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private instance pointModel : ModelCategory (U (PointObjects T)) := trivialModelStructure _

private def pointTensorCotensor : SimplicialTensorCotensor (C := U (PointObjects T)) where
  tensor := (Functor.const _).obj ((Functor.const _).obj point)
  cotensor := (Functor.const _).obj ((Functor.const _).obj point)
  tensorHom := ParametrizedAdjunction.mk' (fun _ ↦ CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun K _ ↦ Equiv.ofUnique _ (K ⟶ 𝟙_ V)
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ (isTerminalTensorUnit : IsTerminal (𝟙_ V)).hom_ext _ _ })
    (by intros; exact (isTerminalTensorUnit : IsTerminal (𝟙_ V)).hom_ext _ _)
  tensorCotensor := ParametrizedAdjunction.mk' (fun _ ↦ CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ })
    (by intros; exact Subsingleton.elim _ _)
  isIso_tensor _ _ K := isIso_of_isTerminal isTerminalTensorUnit
    (isTerminalTensorUnit.isTerminalObj (ihom K) _) _
  isIso_cotensor _ _ K := isIso_of_isTerminal isTerminalTensorUnit
    (isTerminalTensorUnit.isTerminalObj (ihom K) _) _

private theorem pointSimplicialModel : IsSimplicialModelCategory.{1} (U (PointObjects T)) := by
  refine ⟨pointTensorCotensor, ?_, ?_⟩
  · intro _ _ _ _ i j _ _
    exact trivialModelStructure_cofibration _ _
  · intro _ _ _ _ i j _ _ _
    exact ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ _),
      (weakEquivalence_iff _).1 ((trivialModelStructure_weakEquivalence_iff _ _).2 inferInstance)⟩

private def pointFunctor (T : Type v) (R : Type w) [Inhabited R] : EnrichedFunctor V (PointObjects T) (PointObjects R) where
  obj _ := (default : R)
  map _ _ := 𝟙 _
  map_id _ := isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

private def pointAdjunction (T : Type v) (R : Type w) [Inhabited T] [Inhabited R] :
    (pointFunctor T R).forget ⊣ (pointFunctor R T).forget :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

private def pointEnrichedAdjunction (T : Type v) (R : Type w) [Inhabited T] [Inhabited R] :
    HigherToposTheory.SplitUniverseQuillen.ObjectPresentation.Adjunction
      (pointFunctor T R) (pointFunctor R T) where
  counit := ⟨fun _ ↦ 𝟙 _, fun _ _ ↦ isTerminalTensorUnit.hom_ext _ _⟩
  isIso_mate _ _ := isIso_of_isTerminal isTerminalTensorUnit isTerminalTensorUnit _

private theorem pointQuillen (T : Type v) (R : Type w) [Inhabited T] [Inhabited R] :
    IsQuillenAdjunction (pointAdjunction T R) where
  map_cofibration {_ _} _ _ := (cofibration_iff _).1 (trivialModelStructure_cofibration _ _)
  map_trivialCofibration {_ _} _ _ := ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ _),
    (weakEquivalence_iff _).1 ((trivialModelStructure_weakEquivalence_iff _ _).2 inferInstance)⟩

private def pointBifibrant : BifibrantCategory (PointObjects T) :=
  ⟨(default : T), ⟨trivial⟩, ⟨trivial⟩⟩

-- In the orientation that previously failed, both cylinders lie over the literal interval.
example : leftEdge (pointQuillen Unit Unit) pointBifibrant ≫ (correspondence (pointFunctor Unit Unit)).projection =
    𝟙 (Δ[1] : SSet.{1}) ∧
    rightEdge (pointQuillen Unit Unit) (pointEnrichedAdjunction Unit Unit) pointBifibrant ≫
      (correspondence (pointFunctor Unit Unit)).projection = 𝟙 (Δ[1] : SSet.{1}) := by
  obtain ⟨_, _, K, J, hK, hJ⟩ := exists_originalCylinders (pointQuillen Unit Unit) (pointEnrichedAdjunction Unit Unit)
    pointSimplicialModel pointSimplicialModel
  constructor
  · rw [← hK pointBifibrant, Category.assoc, K.over]
    simp [IntervalCorrespondence.intervalEdge]
  · rw [← hJ pointBifibrant, Category.assoc, J.over]
    simp [IntervalCorrespondence.intervalEdge]

private instance : Inhabited (Type 1) := ⟨PUnit⟩

-- The total object is literally the original nerve with `Unit` and `Type 1` as object types.
example : (originalAdjunction (pointQuillen Unit (Type 1)) (pointEnrichedAdjunction Unit (Type 1))
      pointSimplicialModel pointSimplicialModel).total =
    SimplicialNerve (U (Collage (pointFunctor Unit (Type 1)))) := rfl

-- Both literal endpoint nerves are accepted with Hom universe 1 and object universe 0.
example : QuasicategoryAdjunction
    (SimplicialNerve (U (BifibrantCategory (PointObjects Unit))))
    (SimplicialNerve (U (BifibrantCategory (PointObjects Unit)))) :=
  originalAdjunctionOnNerves (pointQuillen Unit Unit) (pointEnrichedAdjunction Unit Unit)
    pointSimplicialModel pointSimplicialModel
